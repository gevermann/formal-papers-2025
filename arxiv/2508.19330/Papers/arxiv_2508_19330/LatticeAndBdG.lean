module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Lattice Attractive Hubbard–Impurity Model and Semiclassical BdG Analysis

This module formalizes Section S.5 of the Supplementary Material, covering both the semiclassical
Bogoliubov–de Gennes (BdG) impurity analysis and the exact finite-size attractive Hubbard chain
coupled to a boundary spin-$1/2$ impurity.

## Main declarations

- Semiclassical Dirac BdG bulk Hamiltonian and dispersion:
  `bdgBulkMatrix`, `bdgBulkMatrix_isHermitian`, `bdgBulkMatrix_sq`,
  `det_smul_one_sub_bdgBulkMatrix`, `charpoly_bdgBulkMatrix`, `bdgBulkMatrix_eigenvalue_iff`.
- Local Green's function, classical impurity self-energy, and Yu–Shiba–Rusinov bound states:
  `bdgLocalGreens`, `bdgLocalGreensInv`, `bdgLocalGreens_mul_inv`, `bdgLocalGreensInv_mul`,
  `bdgSelfEnergy`, `alphaParam`, `ysrBound`, `ysr_secular_eq_iff`,
  `ysr_secular_eq_iff_of_pos`, `abs_ysrBound_lt`, `ysrBound_one`,
  `bdg_secular_ne_zero_of_alpha_zero`.
- Jordan–Wigner fermion algebra and Canonical Anticommutation Relations on
  `QubitSpace (2 * L + 1)`:
  `siteMode`, `upIdx`, `dnIdx`, `impMode`, `jwSign`, `jwStringOp`, `jwAnnihilate`, `jwCreate`,
  `jwNumberOp`, `jwCreate_adjoint_action`, `anticommutator_jwAnnihilate_jwAnnihilate`,
  `anticommutator_jwCreate_jwCreate`, `anticommutator_jwAnnihilate_jwCreate`.
- Lattice site spin, impurity spin, conserved charges, and Hubbard–impurity Hamiltonians
  (bridging the Eq. (S.51) `-U, S · s` and Eq. (S.61) `+U, 2 S · s` conventions):
  `latticeSpinX`, `latticeSpinY`, `latticeSpinZ`, `impSpinX`, `impSpinY`, `impSpinZ`,
  `totalNumberOp`, `totalSpinZOp`, `dotSpinImpSite`, `ladderSpinImpSite`,
  `ladderSpinImpSite_eq_two_smul_dotSpinImpSite`, `hubbardImpurityHamiltonian`,
  `hubbardImpurityHamiltonianS61`, `hubbardImpurityHamiltonianS61_eq`,
  `hubbardImpurityHamiltonian_isSymmetric`, `commutator_hubbard_totalNumberOp`,
  `commutator_hubbard_totalSpinZOp`.
- Finite-size exact diagonalization witness at $L = 1$:
  `l1TripletPlus`, `l1TripletZero`, `l1TripletMinus`, `l1Singlet`, `l1DoubletUp`,
  `l1DoubletDn`, singlet vs. triplet eigenvalues ($-3 J_{\mathrm{imp}}/4$ vs.
  $J_{\mathrm{imp}}/4$), and doublet-to-singlet ground-state level crossing.

## Source correspondence

- `main.tex`, Section S.5 (`main.tex:1134--1301`),
  including Eqs. (S.51) and (S.61) and Fig. `fig:YSR-cs`.

## Formalization notes

- None; proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_19330

open Complex Matrix QuantumInformation
open scoped BigOperators InnerProductSpace ComplexConjugate

/-! ### Semiclassical Dirac BdG Bulk Hamiltonian and YSR Bound States -/

/-- Fourier-space $4 \times 4$ Dirac Bogoliubov–de Gennes bulk Hamiltonian at momentum $k$ and
mass gap $m$, built from two $2 \times 2$ blocks
$\begin{pmatrix} k & m \\ m & -k \end{pmatrix}$ (`main.tex:1183--1189`). -/
def bdgBulkMatrix (k m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => (k : ℂ)  | 0, 1 => (m : ℂ)  | 1, 0 => (m : ℂ)  | 1, 1 => -(k : ℂ)
    | 2, 2 => (k : ℂ)  | 2, 3 => (m : ℂ)  | 3, 2 => (m : ℂ)  | 3, 3 => -(k : ℂ)
    | _, _ => 0

theorem bdgBulkMatrix_def (k m : ℝ) : bdgBulkMatrix k m =
    Matrix.of fun i j => match i, j with
      | 0, 0 => (k : ℂ)  | 0, 1 => (m : ℂ)  | 1, 0 => (m : ℂ)  | 1, 1 => -(k : ℂ)
      | 2, 2 => (k : ℂ)  | 2, 3 => (m : ℂ)  | 3, 2 => (m : ℂ)  | 3, 3 => -(k : ℂ)
      | _, _ => 0 := by rfl

/-- The $4 \times 4$ Dirac BdG bulk matrix is Hermitian for all real $k, m$. -/
theorem bdgBulkMatrix_isHermitian (k m : ℝ) : (bdgBulkMatrix k m).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bdgBulkMatrix_def]

/-- The square of `bdgBulkMatrix k m` is $(k^2 + m^2) I_4$. -/
theorem bdgBulkMatrix_sq (k m : ℝ) :
    bdgBulkMatrix k m * bdgBulkMatrix k m =
      ((k ^ 2 + m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bdgBulkMatrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private def bdgBlock2 (lam : ℂ) (k m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => lam - (k : ℂ) | 0, 1 => -(m : ℂ)
    | 1, 0 => -(m : ℂ)      | 1, 1 => lam + (k : ℂ)

/-- Exact characteristic determinant $\det(\lambda I_4 - \mathcal{H}_{\mathrm{bulk}}(k, m)) =
(\lambda^2 - (k^2 + m^2))^2$. -/
theorem det_smul_one_sub_bdgBulkMatrix (lam : ℂ) (k m : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bdgBulkMatrix k m).det =
      (lam ^ 2 - ((k ^ 2 + m ^ 2 : ℝ) : ℂ)) ^ 2 := by
  let B := bdgBlock2 lam k m
  have h0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 1 = Sum.inl 1 := rfl
  have h2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 2 = Sum.inr 0 := rfl
  have h3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 3 = Sum.inr 1 := rfl
  have hre : lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bdgBulkMatrix k m =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B 0 0 B) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, bdgBlock2, bdgBulkMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks,
        h0, h1, h2, h3]
  rw [hre, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hB : B.det = lam ^ 2 - ((k ^ 2 + m ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp [B, bdgBlock2]; ring
  rw [hB]; ring

/-- Characteristic polynomial of the $4 \times 4$ Dirac BdG bulk Hamiltonian (`main.tex:1195`). -/
theorem charpoly_bdgBulkMatrix (k m : ℝ) :
    (bdgBulkMatrix k m).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((k ^ 2 + m ^ 2 : ℝ) : ℂ)) ^ 2 := by
  apply Polynomial.funext; intro lam; rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsc : Matrix.scalar (Fin 4) lam = lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hsc]; exact det_smul_one_sub_bdgBulkMatrix lam k m

/-- Bulk BdG eigenvalues are $E = \pm\sqrt{k^2 + m^2}$ (`main.tex:1195`). -/
theorem bdgBulkMatrix_eigenvalue_iff (k m E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - bdgBulkMatrix k m).det = 0 ↔
      E = Real.sqrt (k ^ 2 + m ^ 2) ∨ E = -Real.sqrt (k ^ 2 + m ^ 2) := by
  rw [det_smul_one_sub_bdgBulkMatrix, pow_eq_zero_iff (by norm_num), sub_eq_zero]
  have hcast : ((E : ℂ) ^ 2 = ((k ^ 2 + m ^ 2 : ℝ) : ℂ)) ↔ E ^ 2 = k ^ 2 + m ^ 2 := by
    norm_cast
  have hsq : Real.sqrt (k ^ 2 + m ^ 2) ^ 2 = k ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  rw [hcast]; nth_rw 1 [← hsq]; exact sq_eq_sq_iff_eq_or_eq_neg

/-- Local Green's function at the impurity site,
$G_{0,\sigma}(\omega) = -\frac{1}{2\sqrt{m^2-\omega^2}}(\omega \tau_0 + m \tau_x)$
(`main.tex:1200`). -/
def bdgLocalGreens (m ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-1 / (2 * Real.sqrt (m ^ 2 - ω ^ 2)) : ℝ) : ℂ) •
    ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (m : ℂ) • TauCeti.pauli ![1, 0, 0])

theorem bdgLocalGreens_def (m ω : ℝ) : bdgLocalGreens m ω =
    ((-1 / (2 * Real.sqrt (m ^ 2 - ω ^ 2)) : ℝ) : ℂ) •
      ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (m : ℂ) • TauCeti.pauli ![1, 0, 0]) := by rfl

/-- Explicit inverse local Green's function
$G_{0,\sigma}^{-1}(\omega) = \frac{2}{\sqrt{m^2-\omega^2}}(\omega \tau_0 - m \tau_x)$
for $|\omega| < m$. -/
def bdgLocalGreensInv (m ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / Real.sqrt (m ^ 2 - ω ^ 2) : ℝ) : ℂ) •
    ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (m : ℂ) • TauCeti.pauli ![1, 0, 0])

theorem bdgLocalGreensInv_def (m ω : ℝ) : bdgLocalGreensInv m ω =
    ((2 / Real.sqrt (m ^ 2 - ω ^ 2) : ℝ) : ℂ) •
      ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (m : ℂ) • TauCeti.pauli ![1, 0, 0]) := by rfl

private lemma pauli_x_sq :
    TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![1, 0, 0] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := TauCeti.pauli_mul_self ![1, 0, 0]
  have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot] at h; simpa using h

private lemma bdg_greens_coeff {m ω : ℝ} (hω : |ω| < m) :
    ((-1 / (2 * Real.sqrt (m ^ 2 - ω ^ 2)) : ℝ) : ℂ) *
      ((2 / Real.sqrt (m ^ 2 - ω ^ 2) : ℝ) : ℂ) * ((ω ^ 2 - m ^ 2 : ℝ) : ℂ) = 1 := by
  have hpos : 0 < m ^ 2 - ω ^ 2 := by nlinarith [abs_lt.mp hω]
  have hsq : Real.sqrt (m ^ 2 - ω ^ 2) ^ 2 = m ^ 2 - ω ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (m ^ 2 - ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1; field_simp [hne]; rw [hsq]; ring

private lemma bdg_mat_mul_conj (ω m : ℝ) :
    ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (m : ℂ) • TauCeti.pauli ![1, 0, 0]) *
      ((ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (m : ℂ) • TauCeti.pauli ![1, 0, 0]) =
      ((ω ^ 2 - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pauli_x_sq]
  rw [show ((ω ^ 2 - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    ((ω : ℂ) ^ 2 - (m : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by push_cast; rfl]; module

/-- For $|\omega| < m$ (hence $0 < m$), `bdgLocalGreens m ω * bdgLocalGreensInv m ω = 1`. -/
theorem bdgLocalGreens_mul_inv {m ω : ℝ} (hω : |ω| < m) :
    bdgLocalGreens m ω * bdgLocalGreensInv m ω = 1 := by
  rw [bdgLocalGreens_def, bdgLocalGreensInv_def, smul_mul_smul_comm, bdg_mat_mul_conj,
    smul_smul, bdg_greens_coeff hω, one_smul]

/-- For $|\omega| < m$ (hence $0 < m$), `bdgLocalGreensInv m ω * bdgLocalGreens m ω = 1`. -/
theorem bdgLocalGreensInv_mul {m ω : ℝ} (hω : |ω| < m) :
    bdgLocalGreensInv m ω * bdgLocalGreens m ω = 1 := by
  rw [bdgLocalGreensInv_def, bdgLocalGreens_def, smul_mul_smul_comm]
  have hmat := bdg_mat_mul_conj ω (-m)
  simp only [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add, neg_sq] at hmat
  rw [hmat, smul_smul, mul_comm ((2 / Real.sqrt (m ^ 2 - ω ^ 2) : ℝ) : ℂ),
    bdg_greens_coeff hω, one_smul]

/-- Impurity self-energy matrix $\Sigma_\sigma = -J S_{\mathrm{imp}}^z \sigma_z \tau_0$
(`main.tex:1206`). -/
def bdgSelfEnergy (σz J S_z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-(J * S_z * σz) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem bdgSelfEnergy_def (σz J S_z : ℝ) : bdgSelfEnergy σz J S_z =
    ((-(J * S_z * σz) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Dimensionless YSR coupling parameter $\alpha = \frac{1}{2} J S_{\mathrm{imp}}^z$
(`main.tex:1221`). -/
def alphaParam (J S_z : ℝ) : ℝ := J * S_z / 2
theorem alphaParam_def (J S_z : ℝ) : alphaParam J S_z = J * S_z / 2 := by rfl

/-- Semiclassical YSR bound-state energy $\sigma_z m \frac{1 - \alpha^2}{1 + \alpha^2}$
(`main.tex:1221`, Fig. `fig:YSR-cs`). -/
def ysrBound (σz m α : ℝ) : ℝ := σz * m * (1 - α ^ 2) / (1 + α ^ 2)
theorem ysrBound_def (σz m α : ℝ) :
    ysrBound σz m α = σz * m * (1 - α ^ 2) / (1 + α ^ 2) := by rfl

private lemma det_bdg_dyson (m ω σz J S_z : ℝ) :
    (bdgLocalGreensInv m ω - bdgSelfEnergy σz J S_z).det =
      (((2 * ω / Real.sqrt (m ^ 2 - ω ^ 2) + J * S_z * σz) ^ 2 -
        (2 * m / Real.sqrt (m ^ 2 - ω ^ 2)) ^ 2 : ℝ) : ℂ) := by
  rw [bdgLocalGreensInv_def, bdgSelfEnergy_def, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, TauCeti.pauli_apply,
    smul_eq_mul]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact YSR secular equation (`main.tex:1217--1221`): for $|\omega| < m$ (hence $0 < m$),
$\sigma_z \in \{1, -1\}$, and $\alpha = \frac{1}{2} J S_z \ne 0$,
$\det(G_{0,\sigma}^{-1}(\omega) - \Sigma_\sigma) = 0$ if and only if
$\omega = \sigma_z \, \mathrm{sgn}(\alpha) \, m \frac{1 - \alpha^2}{1 + \alpha^2}$. -/
theorem ysr_secular_eq_iff {m ω σz J S_z : ℝ} (hω : |ω| < m)
    (hσ : σz = 1 ∨ σz = -1) (hα : alphaParam J S_z ≠ 0) :
    (bdgLocalGreensInv m ω - bdgSelfEnergy σz J S_z).det = 0 ↔
      ω = σz * (if 0 < alphaParam J S_z then (1 : ℝ) else -1) *
        m * (1 - alphaParam J S_z ^ 2) / (1 + alphaParam J S_z ^ 2) := by
  have hm : 0 < m := lt_of_le_of_lt (abs_nonneg ω) hω
  set α := alphaParam J S_z; set s := Real.sqrt (m ^ 2 - ω ^ 2)
  have hpos : 0 < m ^ 2 - ω ^ 2 := by nlinarith [abs_lt.mp hω]
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : s ^ 2 = m ^ 2 - ω ^ 2 := Real.sq_sqrt hpos.le
  have hσ_sq : σz ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hJ : J * S_z = 2 * α := by dsimp [α]; rw [alphaParam_def]; ring
  rw [det_bdg_dyson, Complex.ofReal_eq_zero, hJ]
  have hdet_eq : (2 * ω / s + 2 * α * σz) ^ 2 - (2 * m / s) ^ 2 =
      4 * (2 * α * σz * ω - (1 - α ^ 2) * s) / s := by
    field_simp [hs_ne]; ring_nf; rw [hσ_sq, hs_sq]; ring
  rw [hdet_eq, div_eq_zero_iff, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, hs_ne, or_false, sub_eq_zero]
  set sgn : ℝ := if 0 < α then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 < α <;> simp [sgn, h]
  have hα_sgn : α * sgn = |α| := by
    by_cases h : 0 < α
    · simp [sgn, h, abs_of_pos h]
    · simp [sgn, h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hα)]
  have hden_pos : 0 < 1 + α ^ 2 := by positivity
  set ω₀ : ℝ := σz * sgn * m * (1 - α ^ 2) / (1 + α ^ 2)
  have hs₀_sq : m ^ 2 - ω₀ ^ 2 = (2 * |α| * m / (1 + α ^ 2)) ^ 2 := by
    dsimp [ω₀]; field_simp [hden_pos.ne']; simp only [hσ_sq, hsgn_sq, sq_abs]; ring
  have hmul_val : 2 * α * σz * ω₀ = 2 * |α| * m * (1 - α ^ 2) / (1 + α ^ 2) := by
    dsimp [ω₀]; calc 2 * α * σz * (σz * sgn * m * (1 - α ^ 2) / (1 + α ^ 2))
        = 2 * σz ^ 2 * (α * sgn) * m * (1 - α ^ 2) / (1 + α ^ 2) := by ring
      _ = 2 * |α| * m * (1 - α ^ 2) / (1 + α ^ 2) := by rw [hσ_sq, hα_sgn]; ring
  constructor
  · intro hlin
    have hsq_ω : (1 + α ^ 2) ^ 2 * ω ^ 2 = (1 - α ^ 2) ^ 2 * m ^ 2 := by
      have hsq1 : (2 * α * σz * ω) ^ 2 = ((1 - α ^ 2) * s) ^ 2 := congrArg (· ^ 2) hlin
      simp only [mul_pow, hσ_sq, hs_sq] at hsq1; linarith
    have hsq_ω₀ : ω ^ 2 = ω₀ ^ 2 := by
      dsimp [ω₀]; field_simp [hden_pos.ne']; simp only [hσ_sq, hsgn_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_ω₀ with rfl | hneg
    · rfl
    · have hs_val : s = 2 * |α| * m / (1 + α ^ 2) := by
        dsimp [s]; rw [show m ^ 2 - ω ^ 2 = m ^ 2 - ω₀ ^ 2 by rw [hneg, neg_sq],
          hs₀_sq, Real.sqrt_sq (by positivity)]
      rw [hneg, hs_val, show 2 * α * σz * (-ω₀) = -(2 * α * σz * ω₀) by ring, hmul_val] at hlin
      have h1α : 1 - α ^ 2 = 0 := by field_simp [hden_pos.ne'] at hlin; nlinarith
      have hω₀_zero : ω₀ = 0 := by simp [ω₀, h1α]
      rw [hneg, hω₀_zero, neg_zero]
  · intro hω_eq
    have hs_val : s = 2 * |α| * m / (1 + α ^ 2) := by
      dsimp [s]; rw [hω_eq, hs₀_sq, Real.sqrt_sq (by positivity)]
    rw [hω_eq, hs_val, hmul_val]; ring

/-- Positive-$\alpha$ form of the YSR secular equation matching Fig. `fig:YSR-cs`. -/
theorem ysr_secular_eq_iff_of_pos {m ω σz J S_z : ℝ} (hω : |ω| < m)
    (hσ : σz = 1 ∨ σz = -1) (hα : 0 < alphaParam J S_z) :
    (bdgLocalGreensInv m ω - bdgSelfEnergy σz J S_z).det = 0 ↔
      ω = ysrBound σz m (alphaParam J S_z) := by
  rw [ysr_secular_eq_iff hω hσ hα.ne']; simp only [hα, ↓reduceIte, mul_one, ysrBound_def]

/-- The YSR bound-state energy lies strictly inside the superconducting gap when $0 < m$ and
$\alpha \ne 0$: $|\epsilon_{\mathrm{YSR}}| < m$ (`main.tex:1215--1222`). -/
theorem abs_ysrBound_lt {σz m α : ℝ} (hσ : |σz| = 1) (hm : 0 < m) (hα : α ≠ 0) :
    |ysrBound σz m α| < m := by
  rw [ysrBound_def, abs_div, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hm]
  have hden : 0 < 1 + α ^ 2 := by positivity
  rw [abs_of_pos hden, div_lt_iff₀ hden]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have habs : |1 - α ^ 2| < 1 + α ^ 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Level crossing of the semiclassical YSR bound states at $\alpha = 1$ (`main.tex:1224`,
Fig. `fig:YSR-cs`). -/
@[simp] theorem ysrBound_one (σz m : ℝ) : ysrBound σz m 1 = 0 := by simp [ysrBound_def]
/-- Level crossing at $\alpha = -1$. -/
@[simp] theorem ysrBound_neg_one (σz m : ℝ) : ysrBound σz m (-1) = 0 := by simp [ysrBound_def]

/-- When $\alpha = 0$ ($J S_z = 0$), the in-gap Dyson determinant never vanishes. -/
theorem bdg_secular_ne_zero_of_alpha_zero {m ω σz J S_z : ℝ} (hω : |ω| < m)
    (hα : alphaParam J S_z = 0) :
    (bdgLocalGreensInv m ω - bdgSelfEnergy σz J S_z).det ≠ 0 := by
  have hpos : 0 < m ^ 2 - ω ^ 2 := by nlinarith [abs_lt.mp hω]
  have hs_sq : Real.sqrt (m ^ 2 - ω ^ 2) ^ 2 = m ^ 2 - ω ^ 2 := Real.sq_sqrt hpos.le
  have hs_ne : Real.sqrt (m ^ 2 - ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hJ : J * S_z = 0 := by have := congrArg (· * 2) hα; rw [alphaParam_def] at this; linarith
  rw [det_bdg_dyson, hJ, zero_mul, add_zero]; intro hzero; rw [Complex.ofReal_eq_zero] at hzero
  have heq : 4 * (ω ^ 2 - m ^ 2) / Real.sqrt (m ^ 2 - ω ^ 2) ^ 2 = 0 := by
    have : (2 * ω / Real.sqrt (m ^ 2 - ω ^ 2)) ^ 2 - (2 * m / Real.sqrt (m ^ 2 - ω ^ 2)) ^ 2 =
        4 * (ω ^ 2 - m ^ 2) / Real.sqrt (m ^ 2 - ω ^ 2) ^ 2 := by field_simp [hs_ne]; ring
    linarith
  rw [hs_sq] at heq
  have h4 : 4 * (ω ^ 2 - m ^ 2) / (m ^ 2 - ω ^ 2) = -4 := by field_simp [hpos.ne']; ring
  linarith

/-! ### Jordan–Wigner Fermions and Canonical Anticommutation Relations -/

/-- Fermionic orbital index `2 * j + σ` for site `j : Fin L` and spin `σ : Fin 2`
(`0` = spin up, `1` = spin down). -/
def siteMode (L : ℕ) (j : Fin L) (σ : Fin 2) : Fin (2 * L) := ⟨2 * j.val + σ.val, by omega⟩
theorem siteMode_def (L : ℕ) (j : Fin L) (σ : Fin 2) :
    siteMode L j σ = ⟨2 * j.val + σ.val, by omega⟩ := by rfl
@[simp] theorem siteMode_val (L : ℕ) (j : Fin L) (σ : Fin 2) :
    (siteMode L j σ).val = 2 * j.val + σ.val := by rfl

theorem siteMode_injective {L : ℕ} {j₁ j₂ : Fin L} {σ₁ σ₂ : Fin 2}
    (h : siteMode L j₁ σ₁ = siteMode L j₂ σ₂) : j₁ = j₂ ∧ σ₁ = σ₂ := by
  have hv := congrArg Fin.val h; simp only [siteMode_val] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Spin-up fermionic orbital index at site `j`. -/
def upIdx (L : ℕ) (j : Fin L) : Fin (2 * L) := siteMode L j 0
/-- Spin-down fermionic orbital index at site `j`. -/
def dnIdx (L : ℕ) (j : Fin L) : Fin (2 * L) := siteMode L j 1
theorem upIdx_def (L : ℕ) (j : Fin L) : upIdx L j = siteMode L j 0 := by rfl
theorem dnIdx_def (L : ℕ) (j : Fin L) : dnIdx L j = siteMode L j 1 := by rfl
theorem upIdx_ne_dnIdx (L : ℕ) (j : Fin L) : upIdx L j ≠ dnIdx L j := fun h =>
  absurd (siteMode_injective h).2 (by decide)

/-- Qubit index `2 * L` representing the spin-$1/2$ impurity in `QubitSpace (2 * L + 1)`. -/
def impMode (L : ℕ) : Fin (2 * L + 1) := Fin.last (2 * L)
theorem impMode_def (L : ℕ) : impMode L = Fin.last (2 * L) := by rfl
@[simp] theorem impMode_val (L : ℕ) : (impMode L).val = 2 * L := by rfl
theorem castSucc_ne_impMode (L : ℕ) (i : Fin (2 * L)) : i.castSucc ≠ impMode L := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Jordan–Wigner parity sign $\prod_{k < i} Z_k(x) \in \{1, -1\}$. -/
def jwSign (L : ℕ) (i : Fin (2 * L)) (x : Fin (2 * L + 1) → Bool) : ℝ :=
  ∏ k : Fin i.val, bitSpin (x ⟨k.val, by omega⟩)
theorem jwSign_def (L : ℕ) (i : Fin (2 * L)) (x : Fin (2 * L + 1) → Bool) :
    jwSign L i x = ∏ k : Fin i.val, bitSpin (x ⟨k.val, by omega⟩) := by rfl

theorem jwSign_sq (L : ℕ) (i : Fin (2 * L)) (x : Fin (2 * L + 1) → Bool) :
    jwSign L i x ^ 2 = 1 := by
  rw [jwSign_def, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => by cases x ⟨k.val, by omega⟩ <;> simp

private lemma jwSign_bitFlip_of_ge {L : ℕ} {i : Fin (2 * L)} {p : Fin (2 * L + 1)}
    (hp : i.val ≤ p.val) (x : Fin (2 * L + 1) → Bool) :
    jwSign L i (bitFlip p x) = jwSign L i x :=
  Finset.prod_congr rfl fun k _ => congrArg bitSpin (bitFlip_ne x fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega)

private lemma jwSign_bitFlip_self (L : ℕ) (i : Fin (2 * L)) (x : Fin (2 * L + 1) → Bool) :
    jwSign L i (bitFlip i.castSucc x) = jwSign L i x := jwSign_bitFlip_of_ge (le_refl i.val) x

private lemma jwSign_bitFlip_castSucc {L : ℕ} {i j : Fin (2 * L)} (hij : i ≤ j)
    (x : Fin (2 * L + 1) → Bool) : jwSign L i (bitFlip j.castSucc x) = jwSign L i x :=
  jwSign_bitFlip_of_ge hij x

private lemma jwSign_bitFlip_of_lt {L : ℕ} {i j : Fin (2 * L)} (hij : j < i)
    (x : Fin (2 * L + 1) → Bool) : jwSign L i (bitFlip j.castSucc x) = -jwSign L i x := by
  rw [jwSign_def, jwSign_def]
  let k₀ : Fin i.val := ⟨j.val, hij⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hhead : bitSpin (bitFlip j.castSucc x ⟨k₀.val, by omega⟩) =
      -bitSpin (x ⟨k₀.val, by omega⟩) := by
    have hk : (⟨k₀.val, by omega⟩ : Fin (2 * L + 1)) = j.castSucc := rfl
    rw [hk, bitFlip_same]; cases x j.castSucc <;> simp
  have htail : ∏ k ∈ Finset.univ.erase k₀, bitSpin (bitFlip j.castSucc x ⟨k.val, by omega⟩) =
      ∏ k ∈ Finset.univ.erase k₀, bitSpin (x ⟨k.val, by omega⟩) :=
    Finset.prod_congr rfl fun k hk => congrArg bitSpin (bitFlip_ne x fun h =>
      (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa [k₀] using congrArg Fin.val h)))
  rw [hhead, htail, neg_mul]

private def zPrefixOp (L : ℕ) : (n : ℕ) → n ≤ 2 * L + 1 →
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1)
  | 0, _ => LinearMap.id
  | n + 1, hn => zPrefixOp L n (Nat.le_of_succ_le hn) ∘ₗ pauliZOp ⟨n, hn⟩

private lemma zPrefixOp_apply (L : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ 2 * L + 1) (ψ : QubitSpace (2 * L + 1)) (x : Fin (2 * L + 1) → Bool),
      (zPrefixOp L n hn ψ).ofLp x =
        ((∏ k : Fin n, bitSpin (x ⟨k.val, by omega⟩) : ℝ) : ℂ) * ψ.ofLp x
  | 0, _, ψ, x => by simp [zPrefixOp]
  | n + 1, hn, ψ, x => by
    simp only [zPrefixOp, LinearMap.comp_apply, zPrefixOp_apply, pauliZOp_apply]
    rw [Fin.prod_univ_castSucc, Complex.ofReal_mul, mul_assoc]; rfl

/-- Jordan–Wigner string operator $Z_0 Z_1 \cdots Z_{i-1}$ on `QubitSpace (2 * L + 1)`. -/
def jwStringOp (L : ℕ) (i : Fin (2 * L)) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) := zPrefixOp L i.val (by omega)

@[simp] theorem jwStringOp_apply (L : ℕ) (i : Fin (2 * L)) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (jwStringOp L i ψ).ofLp x = (jwSign L i x : ℂ) * ψ.ofLp x :=
  zPrefixOp_apply L i.val (by omega) ψ x

theorem jwStringOp_eq_diagBasisOp (L : ℕ) (i : Fin (2 * L)) :
    jwStringOp L i = diagBasisOp (jwSign L i) := by ext ψ x; simp

/-- Jordan–Wigner fermionic annihilation operator
$c_i = \left(\prod_{k < i} Z_k\right)\frac{X_i + i Y_i}{2}$. -/
def jwAnnihilate (L : ℕ) (i : Fin (2 * L)) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  jwStringOp L i ∘ₗ ((1 / 2 : ℂ) • (pauliXOp i.castSucc + Complex.I • pauliYOp i.castSucc))

/-- Jordan–Wigner fermionic creation operator
$c_i^\dagger = \left(\prod_{k < i} Z_k\right)\frac{X_i - i Y_i}{2}$. -/
def jwCreate (L : ℕ) (i : Fin (2 * L)) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  jwStringOp L i ∘ₗ ((1 / 2 : ℂ) • (pauliXOp i.castSucc - Complex.I • pauliYOp i.castSucc))

theorem jwAnnihilate_def (L : ℕ) (i : Fin (2 * L)) : jwAnnihilate L i = jwStringOp L i ∘ₗ
    ((1 / 2 : ℂ) • (pauliXOp i.castSucc + Complex.I • pauliYOp i.castSucc)) := by rfl
theorem jwCreate_def (L : ℕ) (i : Fin (2 * L)) : jwCreate L i = jwStringOp L i ∘ₗ
    ((1 / 2 : ℂ) • (pauliXOp i.castSucc - Complex.I • pauliYOp i.castSucc)) := by rfl

@[simp] theorem jwAnnihilate_apply (L : ℕ) (i : Fin (2 * L)) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (jwAnnihilate L i ψ).ofLp x = if x i.castSucc then 0
      else (jwSign L i x : ℂ) * ψ.ofLp (bitFlip i.castSucc x) := by
  rw [jwAnnihilate_def, LinearMap.comp_apply, jwStringOp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    pauliXOp_apply, pauliYOp_apply]
  cases x i.castSucc <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_neg,
      Complex.ofReal_one]; ring_nf; rw [Complex.I_sq]; ring)

@[simp] theorem jwCreate_apply (L : ℕ) (i : Fin (2 * L)) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (jwCreate L i ψ).ofLp x = if x i.castSucc then
      (jwSign L i x : ℂ) * ψ.ofLp (bitFlip i.castSucc x) else 0 := by
  rw [jwCreate_def, LinearMap.comp_apply, jwStringOp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    pauliXOp_apply, pauliYOp_apply]
  cases x i.castSucc <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_neg,
      Complex.ofReal_one]; ring_nf; rw [Complex.I_sq]; ring)

/-- Exact Hilbert-space adjoint relation $\langle \varphi, c_i^\dagger \psi \rangle =
\langle c_i \varphi, \psi \rangle$. -/
theorem jwCreate_adjoint_action (L : ℕ) (i : Fin (2 * L)) (φ ψ : QubitSpace (2 * L + 1)) :
    ⟪φ, jwCreate L i ψ⟫_ℂ = ⟪jwAnnihilate L i φ, ψ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (bitFlipEquiv i.castSucc) _ _ fun x => ?_
  simp only [bitFlipEquiv_apply, RCLike.inner_apply, jwCreate_apply, jwAnnihilate_apply,
    bitFlip_same, bitFlip_bitFlip, jwSign_bitFlip_self]
  cases x i.castSucc <;> simp; ring

theorem jwAnnihilate_adjoint_action (L : ℕ) (i : Fin (2 * L)) (φ ψ : QubitSpace (2 * L + 1)) :
    ⟪φ, jwAnnihilate L i ψ⟫_ℂ = ⟪jwCreate L i φ, ψ⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (jwCreate_adjoint_action L i ψ φ)
  simpa [inner_conj_symm] using h.symm

private lemma bitFlip_comm {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (x : Fin n → Bool) :
    bitFlip p (bitFlip q x) = bitFlip q (bitFlip p x) := by
  ext k; rw [bitFlip_eval, bitFlip_eval]
  by_cases hkp : k = p
  · subst hkp; simp [hpq, bitFlip_eval]
  · by_cases hkq : k = q
    · subst hkq; simp [hpq.symm, bitFlip_eval]
    · simp [hkp, hkq, bitFlip_eval]

private lemma anticommutatorOp_comm {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (A B : V →ₗ[ℂ] V) : anticommutatorOp A B = anticommutatorOp B A := by
  ext v; simp [anticommutatorOp_apply, add_comm]

theorem jwAnnihilate_comp_self (L : ℕ) (i : Fin (2 * L)) :
    jwAnnihilate L i ∘ₗ jwAnnihilate L i = 0 := by
  ext ψ x; simp only [LinearMap.comp_apply, jwAnnihilate_apply, bitFlip_same,
    LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]; cases x i.castSucc <;> simp

theorem jwCreate_comp_self (L : ℕ) (i : Fin (2 * L)) : jwCreate L i ∘ₗ jwCreate L i = 0 := by
  ext ψ x; simp only [LinearMap.comp_apply, jwCreate_apply, bitFlip_same,
    LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]; cases x i.castSucc <;> simp

private lemma anticommutator_jwAnnihilate_lt {L : ℕ} {i j : Fin (2 * L)} (hij : i < j) :
    anticommutatorOp (jwAnnihilate L i) (jwAnnihilate L j) = 0 := by
  ext ψ x; have hne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne hij.ne
  simp only [anticommutatorOp_apply, PiLp.add_apply, jwAnnihilate_apply, LinearMap.zero_apply,
    WithLp.ofLp_zero, Pi.zero_apply, bitFlip_ne x hne, bitFlip_ne x hne.symm,
    jwSign_bitFlip_castSucc hij.le, jwSign_bitFlip_of_lt hij, bitFlip_comm hne]
  cases x i.castSucc <;> cases x j.castSucc <;> simp; ring

private lemma anticommutator_jwCreate_lt {L : ℕ} {i j : Fin (2 * L)} (hij : i < j) :
    anticommutatorOp (jwCreate L i) (jwCreate L j) = 0 := by
  ext ψ x; have hne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne hij.ne
  simp only [anticommutatorOp_apply, PiLp.add_apply, jwCreate_apply, LinearMap.zero_apply,
    WithLp.ofLp_zero, Pi.zero_apply, bitFlip_ne x hne, bitFlip_ne x hne.symm,
    jwSign_bitFlip_castSucc hij.le, jwSign_bitFlip_of_lt hij, bitFlip_comm hne]
  cases x i.castSucc <;> cases x j.castSucc <;> simp; ring

/-- Canonical anticommutation relation $\{c_i, c_j\} = 0$. -/
theorem anticommutator_jwAnnihilate_jwAnnihilate (L : ℕ) (i j : Fin (2 * L)) :
    anticommutatorOp (jwAnnihilate L i) (jwAnnihilate L j) = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact anticommutator_jwAnnihilate_lt hij
  · simp [anticommutatorOp_def, jwAnnihilate_comp_self]
  · rw [anticommutatorOp_comm]; exact anticommutator_jwAnnihilate_lt hij

/-- Canonical anticommutation relation $\{c_i^\dagger, c_j^\dagger\} = 0$. -/
theorem anticommutator_jwCreate_jwCreate (L : ℕ) (i j : Fin (2 * L)) :
    anticommutatorOp (jwCreate L i) (jwCreate L j) = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact anticommutator_jwCreate_lt hij
  · simp [anticommutatorOp_def, jwCreate_comp_self]
  · rw [anticommutatorOp_comm]; exact anticommutator_jwCreate_lt hij

/-- Canonical anticommutation relation $\{c_i, c_j^\dagger\} = \delta_{ij} I$. -/
theorem anticommutator_jwAnnihilate_jwCreate (L : ℕ) (i j : Fin (2 * L)) :
    anticommutatorOp (jwAnnihilate L i) (jwCreate L j) = if i = j then LinearMap.id else 0 := by
  ext ψ x; simp only [anticommutatorOp_apply, PiLp.add_apply, jwAnnihilate_apply, jwCreate_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, LinearMap.id_apply, bitFlip_same, bitFlip_bitFlip, jwSign_bitFlip_self]
    have hsq : (jwSign L i x : ℂ) * (jwSign L i x : ℂ) = 1 := by
      simpa [sq] using congrArg (fun r : ℝ => (r : ℂ)) (jwSign_sq L i x)
    cases x i.castSucc <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, add_zero,
        zero_add]; rw [← mul_assoc, hsq, one_mul])
  · have hne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne hij
    simp only [hij, ↓reduceIte, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
      bitFlip_ne x hne, bitFlip_ne x hne.symm, bitFlip_comm hne]
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      (simp only [jwSign_bitFlip_castSucc hlt.le, jwSign_bitFlip_of_lt hlt]
       cases x i.castSucc <;> cases x j.castSucc <;> simp; ring)

/-- Fermionic mode number operator $\hat{n}_i = c_i^\dagger c_i$. -/
def jwNumberOp (L : ℕ) (i : Fin (2 * L)) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) := jwCreate L i ∘ₗ jwAnnihilate L i
theorem jwNumberOp_def (L : ℕ) (i : Fin (2 * L)) :
    jwNumberOp L i = jwCreate L i ∘ₗ jwAnnihilate L i := by rfl

@[simp] theorem jwNumberOp_apply (L : ℕ) (i : Fin (2 * L)) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (jwNumberOp L i ψ).ofLp x = (if x i.castSucc then (1 : ℂ) else 0) * ψ.ofLp x := by
  rw [jwNumberOp_def, LinearMap.comp_apply, jwCreate_apply]
  cases hx : x i.castSucc
  · simp
  · simp only [hx, ↓reduceIte, jwAnnihilate_apply, bitFlip_same, Bool.not_true,
      Bool.false_eq_true, bitFlip_bitFlip, jwSign_bitFlip_self]
    have hsq : (jwSign L i x : ℂ) * (jwSign L i x : ℂ) = 1 := by
      simpa [sq] using congrArg (fun r : ℝ => (r : ℂ)) (jwSign_sq L i x)
    rw [← mul_assoc, hsq, one_mul]

theorem jwNumberOp_eq_projector (L : ℕ) (i : Fin (2 * L)) :
    jwNumberOp L i = (1 / 2 : ℂ) • (LinearMap.id - pauliZOp i.castSucc) := by
  ext ψ x; simp only [jwNumberOp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, pauliZOp_apply]
  cases x i.castSucc <;> simp; ring

/-! ### Site Spin, Impurity Spin, Hubbard–Impurity Hamiltonian, and Symmetries -/

/-- Site-$j$ electron spin-$x$ operator $s_j^x$ (`main.tex:1142`). -/
def latticeSpinX (L : ℕ) (j : Fin L) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (1 / 2 : ℂ) • (jwCreate L (upIdx L j) ∘ₗ jwAnnihilate L (dnIdx L j) +
    jwCreate L (dnIdx L j) ∘ₗ jwAnnihilate L (upIdx L j))

/-- Site-$j$ electron spin-$y$ operator $s_j^y$ (`main.tex:1142`). -/
def latticeSpinY (L : ℕ) (j : Fin L) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (-Complex.I / 2 : ℂ) • (jwCreate L (upIdx L j) ∘ₗ jwAnnihilate L (dnIdx L j) -
    jwCreate L (dnIdx L j) ∘ₗ jwAnnihilate L (upIdx L j))

/-- Site-$j$ electron spin-$z$ operator $s_j^z$ (`main.tex:1142`). -/
def latticeSpinZ (L : ℕ) (j : Fin L) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (1 / 2 : ℂ) • (jwNumberOp L (upIdx L j) - jwNumberOp L (dnIdx L j))

/-- Site-$j$ electron spin raising operator $s_j^+ = s_j^x + i s_j^y$. -/
def latticeSpinPlus (L : ℕ) (j : Fin L) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  latticeSpinX L j + Complex.I • latticeSpinY L j

/-- Site-$j$ electron spin lowering operator $s_j^- = s_j^x - i s_j^y$. -/
def latticeSpinMinus (L : ℕ) (j : Fin L) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  latticeSpinX L j - Complex.I • latticeSpinY L j

theorem latticeSpinX_def (L : ℕ) (j : Fin L) : latticeSpinX L j = (1 / 2 : ℂ) •
    (jwCreate L (upIdx L j) ∘ₗ jwAnnihilate L (dnIdx L j) +
      jwCreate L (dnIdx L j) ∘ₗ jwAnnihilate L (upIdx L j)) := by rfl
theorem latticeSpinY_def (L : ℕ) (j : Fin L) : latticeSpinY L j = (-Complex.I / 2 : ℂ) •
    (jwCreate L (upIdx L j) ∘ₗ jwAnnihilate L (dnIdx L j) -
      jwCreate L (dnIdx L j) ∘ₗ jwAnnihilate L (upIdx L j)) := by rfl
theorem latticeSpinZ_def (L : ℕ) (j : Fin L) : latticeSpinZ L j =
    (1 / 2 : ℂ) • (jwNumberOp L (upIdx L j) - jwNumberOp L (dnIdx L j)) := by rfl
theorem latticeSpinPlus_def (L : ℕ) (j : Fin L) :
    latticeSpinPlus L j = latticeSpinX L j + Complex.I • latticeSpinY L j := by rfl
theorem latticeSpinMinus_def (L : ℕ) (j : Fin L) :
    latticeSpinMinus L j = latticeSpinX L j - Complex.I • latticeSpinY L j := by rfl

@[simp] theorem latticeSpinZ_apply (L : ℕ) (j : Fin L) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (latticeSpinZ L j ψ).ofLp x =
      (1 / 2 : ℂ) * ((if x (upIdx L j).castSucc then (1 : ℂ) else 0) -
        (if x (dnIdx L j).castSucc then (1 : ℂ) else 0)) * ψ.ofLp x := by
  simp only [latticeSpinZ_def, LinearMap.smul_apply, LinearMap.sub_apply, PiLp.smul_apply,
    PiLp.sub_apply, jwNumberOp_apply, smul_eq_mul]; ring

theorem latticeSpinPlus_eq (L : ℕ) (j : Fin L) :
    latticeSpinPlus L j = jwCreate L (upIdx L j) ∘ₗ jwAnnihilate L (dnIdx L j) := by
  rw [latticeSpinPlus_def, latticeSpinX_def, latticeSpinY_def]; ext ψ x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

theorem latticeSpinMinus_eq (L : ℕ) (j : Fin L) :
    latticeSpinMinus L j = jwCreate L (dnIdx L j) ∘ₗ jwAnnihilate L (upIdx L j) := by
  rw [latticeSpinMinus_def, latticeSpinX_def, latticeSpinY_def]; ext ψ x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- Impurity spin-$1/2$ $x$-operator $S_{\mathrm{imp}}^x$ on qubit `2 * L`. -/
def impSpinX (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (1 / 2 : ℂ) • pauliXOp (impMode L)
/-- Impurity spin-$1/2$ $y$-operator $S_{\mathrm{imp}}^y$ on qubit `2 * L`. -/
def impSpinY (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (1 / 2 : ℂ) • pauliYOp (impMode L)
/-- Impurity spin-$1/2$ $z$-operator $S_{\mathrm{imp}}^z$ on qubit `2 * L`. -/
def impSpinZ (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (1 / 2 : ℂ) • pauliZOp (impMode L)
/-- Impurity spin raising operator
$S_{\mathrm{imp}}^+ = S_{\mathrm{imp}}^x + i S_{\mathrm{imp}}^y$. -/
def impSpinPlus (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  impSpinX L + Complex.I • impSpinY L
/-- Impurity spin lowering operator
$S_{\mathrm{imp}}^- = S_{\mathrm{imp}}^x - i S_{\mathrm{imp}}^y$. -/
def impSpinMinus (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  impSpinX L - Complex.I • impSpinY L

theorem impSpinX_def (L : ℕ) : impSpinX L = (1 / 2 : ℂ) • pauliXOp (impMode L) := by rfl
theorem impSpinY_def (L : ℕ) : impSpinY L = (1 / 2 : ℂ) • pauliYOp (impMode L) := by rfl
theorem impSpinZ_def (L : ℕ) : impSpinZ L = (1 / 2 : ℂ) • pauliZOp (impMode L) := by rfl
theorem impSpinPlus_def (L : ℕ) : impSpinPlus L = impSpinX L + Complex.I • impSpinY L := by rfl
theorem impSpinMinus_def (L : ℕ) : impSpinMinus L = impSpinX L - Complex.I • impSpinY L := by rfl

@[simp] theorem impSpinX_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1)) (x : Fin (2 * L + 1) → Bool) :
    (impSpinX L ψ).ofLp x = (1 / 2 : ℂ) * ψ.ofLp (bitFlip (impMode L) x) := by
  simp [impSpinX_def]

@[simp] theorem impSpinY_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1)) (x : Fin (2 * L + 1) → Bool) :
    (impSpinY L ψ).ofLp x =
      (-Complex.I / 2 : ℂ) * (bitSpin (x (impMode L)) : ℂ) * ψ.ofLp (bitFlip (impMode L) x) := by
  simp [impSpinY_def]; ring

@[simp] theorem impSpinZ_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1)) (x : Fin (2 * L + 1) → Bool) :
    (impSpinZ L ψ).ofLp x = (1 / 2 : ℂ) * (bitSpin (x (impMode L)) : ℂ) * ψ.ofLp x := by
  simp [impSpinZ_def, mul_assoc]

@[simp] theorem impSpinPlus_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (impSpinPlus L ψ).ofLp x =
      if x (impMode L) then 0 else ψ.ofLp (bitFlip (impMode L) x) := by
  rw [impSpinPlus_def, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, impSpinX_apply, impSpinY_apply]
  cases x (impMode L) <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_neg,
      Complex.ofReal_one]; ring_nf; rw [Complex.I_sq]; ring)

@[simp] theorem impSpinMinus_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (impSpinMinus L ψ).ofLp x =
      if x (impMode L) then ψ.ofLp (bitFlip (impMode L) x) else 0 := by
  rw [impSpinMinus_def, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, impSpinX_apply, impSpinY_apply]
  cases x (impMode L) <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_neg,
      Complex.ofReal_one]; ring_nf; rw [Complex.I_sq]; ring)

/-- Total fermion number operator $\hat{N}_{\mathrm{tot}} = \sum_{i=0}^{2L-1} \hat{n}_i$. -/
def totalNumberOp (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  ∑ i : Fin (2 * L), jwNumberOp L i
theorem totalNumberOp_def (L : ℕ) :
    totalNumberOp L = ∑ i : Fin (2 * L), jwNumberOp L i := by rfl

@[simp] theorem totalNumberOp_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (totalNumberOp L ψ).ofLp x =
      (∑ i : Fin (2 * L), if x i.castSucc then (1 : ℂ) else 0) * ψ.ofLp x := by
  rw [totalNumberOp_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => jwNumberOp_apply L i ψ x

/-- Total $z$-spin projection $S_{\mathrm{tot}}^z = \sum_{j=0}^{L-1} s_j^z + S_{\mathrm{imp}}^z$
(`main.tex:1284--1285`). -/
def totalSpinZOp (L : ℕ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (∑ j : Fin L, latticeSpinZ L j) + impSpinZ L
theorem totalSpinZOp_def (L : ℕ) :
    totalSpinZOp L = (∑ j : Fin L, latticeSpinZ L j) + impSpinZ L := by rfl

@[simp] theorem totalSpinZOp_apply (L : ℕ) (ψ : QubitSpace (2 * L + 1))
    (x : Fin (2 * L + 1) → Bool) :
    (totalSpinZOp L ψ).ofLp x =
      ((∑ j : Fin L, (1 / 2 : ℂ) * ((if x (upIdx L j).castSucc then (1 : ℂ) else 0) -
        (if x (dnIdx L j).castSucc then (1 : ℂ) else 0))) +
        (1 / 2 : ℂ) * (bitSpin (x (impMode L)) : ℂ)) * ψ.ofLp x := by
  rw [totalSpinZOp_def, LinearMap.add_apply, PiLp.add_apply, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, add_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => latticeSpinZ_apply L j ψ x
  · exact impSpinZ_apply L ψ x

/-- Nearest-neighbor hopping term
$-t \sum_{j=0}^{L-2} \sum_{\sigma} (c_{j,\sigma}^\dagger c_{j+1,\sigma} + \mathrm{h.c.})$. -/
def hubbardHoppingTerm (L : ℕ) (t : ℝ) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (-(t : ℂ)) • ∑ j : Fin (L - 1), ∑ σ : Fin 2,
    let j₀ : Fin L := ⟨j.val, by omega⟩
    let j₁ : Fin L := ⟨j.val + 1, by omega⟩
    jwCreate L (siteMode L j₀ σ) ∘ₗ jwAnnihilate L (siteMode L j₁ σ) +
      jwCreate L (siteMode L j₁ σ) ∘ₗ jwAnnihilate L (siteMode L j₀ σ)

theorem hubbardHoppingTerm_def (L : ℕ) (t : ℝ) :
    hubbardHoppingTerm L t = (-(t : ℂ)) • ∑ j : Fin (L - 1), ∑ σ : Fin 2,
      let j₀ : Fin L := ⟨j.val, by omega⟩
      let j₁ : Fin L := ⟨j.val + 1, by omega⟩
      jwCreate L (siteMode L j₀ σ) ∘ₗ jwAnnihilate L (siteMode L j₁ σ) +
        jwCreate L (siteMode L j₁ σ) ∘ₗ jwAnnihilate L (siteMode L j₀ σ) := by rfl

theorem hubbardHoppingTerm_one (t : ℝ) : hubbardHoppingTerm 1 t = 0 := by
  rw [hubbardHoppingTerm_def, Finset.sum_eq_zero fun j => absurd j.isLt (by omega), smul_zero]

/-- Onsite Hubbard double-occupancy operator
$U \sum_{j=0}^{L-1} n_{j\uparrow} n_{j\downarrow}$. -/
def hubbardOnsiteInteraction (L : ℕ) (U : ℝ) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  (U : ℂ) • ∑ j : Fin L, jwNumberOp L (upIdx L j) ∘ₗ jwNumberOp L (dnIdx L j)
theorem hubbardOnsiteInteraction_def (L : ℕ) (U : ℝ) : hubbardOnsiteInteraction L U =
    (U : ℂ) • ∑ j : Fin L, jwNumberOp L (upIdx L j) ∘ₗ jwNumberOp L (dnIdx L j) := by rfl

/-- Spin-exchange dot product $\bm{S}_{\mathrm{imp}} \cdot \bm{s}_j$. -/
def dotSpinImpSite (L : ℕ) (j : Fin L) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  impSpinX L ∘ₗ latticeSpinX L j + impSpinY L ∘ₗ latticeSpinY L j +
    impSpinZ L ∘ₗ latticeSpinZ L j

/-- Spin-exchange ladder coupling $S_{\mathrm{imp}}^+ s_j^- + S_{\mathrm{imp}}^- s_j^+ +
2 S_{\mathrm{imp}}^z s_j^z$. -/
def ladderSpinImpSite (L : ℕ) (j : Fin L) : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  impSpinPlus L ∘ₗ latticeSpinMinus L j + impSpinMinus L ∘ₗ latticeSpinPlus L j +
    (2 : ℂ) • (impSpinZ L ∘ₗ latticeSpinZ L j)

theorem dotSpinImpSite_def (L : ℕ) (j : Fin L) : dotSpinImpSite L j =
    impSpinX L ∘ₗ latticeSpinX L j + impSpinY L ∘ₗ latticeSpinY L j +
      impSpinZ L ∘ₗ latticeSpinZ L j := by rfl
theorem ladderSpinImpSite_def (L : ℕ) (j : Fin L) : ladderSpinImpSite L j =
    impSpinPlus L ∘ₗ latticeSpinMinus L j + impSpinMinus L ∘ₗ latticeSpinPlus L j +
      (2 : ℂ) • (impSpinZ L ∘ₗ latticeSpinZ L j) := by rfl

/-- Exact algebraic equivalence $S_{\mathrm{imp}}^+ s_j^- + S_{\mathrm{imp}}^- s_j^+ +
2 S_{\mathrm{imp}}^z s_j^z = 2\,(\bm{S}_{\mathrm{imp}} \cdot \bm{s}_j)$ (`main.tex:1256`). -/
theorem ladderSpinImpSite_eq_two_smul_dotSpinImpSite (L : ℕ) (j : Fin L) :
    ladderSpinImpSite L j = (2 : ℂ) • dotSpinImpSite L j := by
  rw [ladderSpinImpSite_def, dotSpinImpSite_def, impSpinPlus_def, impSpinMinus_def,
    latticeSpinPlus_def, latticeSpinMinus_def]; ext ψ x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, map_add, map_sub, map_smul, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- Finite-size attractive Hubbard Hamiltonian with spin-$1/2$ boundary impurity at site $0$,
Eq. (S.51) (`main.tex:1138--1140`). -/
def hubbardImpurityHamiltonian (L : ℕ) (t U J_imp : ℝ) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  hubbardHoppingTerm L t - hubbardOnsiteInteraction L U +
    if hL : 0 < L then (J_imp : ℂ) • dotSpinImpSite L ⟨0, hL⟩ else 0
theorem hubbardImpurityHamiltonian_def (L : ℕ) (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian L t U J_imp =
      hubbardHoppingTerm L t - hubbardOnsiteInteraction L U +
        if hL : 0 < L then (J_imp : ℂ) • dotSpinImpSite L ⟨0, hL⟩ else 0 := by rfl

/-- Exact-diagonalization form of the Hubbard–impurity Hamiltonian from Eq. (S.61)
(`main.tex:1254--1257`), using $+U$ for onsite pairing ($U < 0$ attractive) and the spin-ladder
coupling $J_{\mathrm{imp}}(S^+ s^- + S^- s^+ + 2 S^z s^z)$. -/
def hubbardImpurityHamiltonianS61 (L : ℕ) (t U J_imp : ℝ) :
    QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1) :=
  hubbardHoppingTerm L t + hubbardOnsiteInteraction L U +
    if hL : 0 < L then (J_imp : ℂ) • ladderSpinImpSite L ⟨0, hL⟩ else 0
theorem hubbardImpurityHamiltonianS61_def (L : ℕ) (t U J_imp : ℝ) :
    hubbardImpurityHamiltonianS61 L t U J_imp =
      hubbardHoppingTerm L t + hubbardOnsiteInteraction L U +
        if hL : 0 < L then (J_imp : ℂ) • ladderSpinImpSite L ⟨0, hL⟩ else 0 := by rfl

/-- Exact parameter correspondence between Eq. (S.61) and Eq. (S.51):
`hubbardImpurityHamiltonianS61 L t U J_imp = hubbardImpurityHamiltonian L t (-U) (2 * J_imp)`. -/
theorem hubbardImpurityHamiltonianS61_eq (L : ℕ) (t U J_imp : ℝ) :
    hubbardImpurityHamiltonianS61 L t U J_imp =
      hubbardImpurityHamiltonian L t (-U) (2 * J_imp) := by
  rw [hubbardImpurityHamiltonianS61_def, hubbardImpurityHamiltonian_def]
  have hU : hubbardOnsiteInteraction L (-U) = -hubbardOnsiteInteraction L U := by
    rw [hubbardOnsiteInteraction_def, hubbardOnsiteInteraction_def]; push_cast; rw [neg_smul]
  rw [hU, sub_neg_eq_add]
  by_cases hL : 0 < L
  · simp only [hL, ↓reduceDIte, ladderSpinImpSite_eq_two_smul_dotSpinImpSite, smul_smul]
    push_cast; rw [mul_comm (J_imp : ℂ) 2]
  · simp [hL]

/-! #### Hermiticity and Conservation Laws -/

private lemma isSymmetric_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) : (A + B).IsSymmetric :=
  fun u v => by simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hA u v, hB u v]

private lemma isSymmetric_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) : (A - B).IsSymmetric :=
  fun u v => by simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hA u v, hB u v]

private lemma isSymmetric_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℝ) {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) : ((c : ℂ) • A).IsSymmetric := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hA u v]

private lemma isSymmetric_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (f : ι → E →ₗ[ℂ] E) (hf : ∀ i ∈ s, (f i).IsSymmetric) :
    (∑ i ∈ s, f i).IsSymmetric := by
  classical
  induction s using Finset.induction with
  | empty => intro u v; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSymmetric_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isSymmetric_comp_of_commute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAB : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := fun u v => by
  calc ⟪(A ∘ₗ B) u, v⟫_ℂ = ⟪B u, A v⟫_ℂ := hA (B u) v
    _ = ⟪u, B (A v)⟫_ℂ := hB u (A v)
    _ = ⟪u, (A ∘ₗ B) v⟫_ℂ := by change ⟪u, (B ∘ₗ A) v⟫_ℂ = ⟪u, (A ∘ₗ B) v⟫_ℂ; rw [hAB]

private lemma isSymmetric_bilin_add (L : ℕ) (i j : Fin (2 * L)) :
    (jwCreate L i ∘ₗ jwAnnihilate L j + jwCreate L j ∘ₗ jwAnnihilate L i).IsSymmetric := by
  intro u v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
  rw [← jwAnnihilate_adjoint_action L i, ← jwCreate_adjoint_action L j,
    ← jwAnnihilate_adjoint_action L j, ← jwCreate_adjoint_action L i, add_comm]

theorem jwNumberOp_isSymmetric (L : ℕ) (i : Fin (2 * L)) : (jwNumberOp L i).IsSymmetric :=
  fun u v => by
    rw [jwNumberOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
      ← jwAnnihilate_adjoint_action, ← jwCreate_adjoint_action]

theorem latticeSpinX_isSymmetric (L : ℕ) (j : Fin L) : (latticeSpinX L j).IsSymmetric := by
  rw [latticeSpinX_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact isSymmetric_smul_real (1 / 2) (isSymmetric_bilin_add L (upIdx L j) (dnIdx L j))

theorem latticeSpinY_isSymmetric (L : ℕ) (j : Fin L) : (latticeSpinY L j).IsSymmetric := by
  rw [latticeSpinY_def]; intro u v
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  have hstar : starRingEnd ℂ (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
    rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring
  rw [hstar, ← jwAnnihilate_adjoint_action L (upIdx L j),
    ← jwCreate_adjoint_action L (dnIdx L j), ← jwAnnihilate_adjoint_action L (dnIdx L j),
    ← jwCreate_adjoint_action L (upIdx L j)]; ring

theorem latticeSpinZ_isSymmetric (L : ℕ) (j : Fin L) : (latticeSpinZ L j).IsSymmetric := by
  rw [latticeSpinZ_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact isSymmetric_smul_real (1 / 2)
    (isSymmetric_sub (jwNumberOp_isSymmetric L _) (jwNumberOp_isSymmetric L _))

theorem impSpinX_isSymmetric (L : ℕ) : (impSpinX L).IsSymmetric := by
  intro u v; rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (bitFlipEquiv (impMode L)) _ _ fun x => ?_
  simp only [bitFlipEquiv_apply, RCLike.inner_apply, impSpinX_apply, bitFlip_bitFlip,
    starRingEnd_apply, star_mul', show star (1 / 2 : ℂ) = 1 / 2 by norm_num]; ring

theorem impSpinY_isSymmetric (L : ℕ) : (impSpinY L).IsSymmetric := by
  intro u v; rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (bitFlipEquiv (impMode L)) _ _ fun x => ?_
  simp only [bitFlipEquiv_apply, RCLike.inner_apply, impSpinY_apply, bitFlip_bitFlip,
    bitFlip_same, starRingEnd_apply, star_mul',
    show star (-Complex.I / 2 : ℂ) = Complex.I / 2 by
      rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring]
  cases x (impMode L) <;> (simp; ring)

theorem impSpinZ_isSymmetric (L : ℕ) : (impSpinZ L).IsSymmetric := by
  intro u v; rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [RCLike.inner_apply, impSpinZ_apply, starRingEnd_apply, star_mul']
  cases x (impMode L) <;> (simp; ring)

private lemma impSpin_commute_jw (L : ℕ) (i : Fin (2 * L)) :
    (impSpinX L ∘ₗ jwCreate L i = jwCreate L i ∘ₗ impSpinX L ∧
      impSpinY L ∘ₗ jwCreate L i = jwCreate L i ∘ₗ impSpinY L ∧
      impSpinZ L ∘ₗ jwCreate L i = jwCreate L i ∘ₗ impSpinZ L) ∧
    (impSpinX L ∘ₗ jwAnnihilate L i = jwAnnihilate L i ∘ₗ impSpinX L ∧
      impSpinY L ∘ₗ jwAnnihilate L i = jwAnnihilate L i ∘ₗ impSpinY L ∧
      impSpinZ L ∘ₗ jwAnnihilate L i = jwAnnihilate L i ∘ₗ impSpinZ L) := by
  have hne : i.castSucc ≠ impMode L := castSucc_ne_impMode L i
  have hge : i.val ≤ (impMode L).val := by simp [impMode_val]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · ext ψ x; simp only [LinearMap.comp_apply, impSpinX_apply, impSpinY_apply, impSpinZ_apply,
      jwCreate_apply, jwAnnihilate_apply, bitFlip_ne x hne, bitFlip_ne x hne.symm,
      jwSign_bitFlip_of_ge hge, bitFlip_comm hne]
    cases x i.castSucc <;> cases x (impMode L) <;> simp <;> ring

private lemma impSpin_commute_bilin {L : ℕ}
    {S : QubitSpace (2 * L + 1) →ₗ[ℂ] QubitSpace (2 * L + 1)} {a b : Fin (2 * L)}
    (ha : S ∘ₗ jwCreate L a = jwCreate L a ∘ₗ S)
    (hb : S ∘ₗ jwAnnihilate L b = jwAnnihilate L b ∘ₗ S) :
    S ∘ₗ (jwCreate L a ∘ₗ jwAnnihilate L b) = (jwCreate L a ∘ₗ jwAnnihilate L b) ∘ₗ S := by
  change S * (jwCreate L a * jwAnnihilate L b) = (jwCreate L a * jwAnnihilate L b) * S
  change S * jwCreate L a = jwCreate L a * S at ha
  change S * jwAnnihilate L b = jwAnnihilate L b * S at hb
  rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

theorem dotSpinImpSite_isSymmetric (L : ℕ) (j : Fin L) : (dotSpinImpSite L j).IsSymmetric := by
  rw [dotSpinImpSite_def]; have h := impSpin_commute_jw L
  have hx : impSpinX L ∘ₗ latticeSpinX L j = latticeSpinX L j ∘ₗ impSpinX L := by
    rw [latticeSpinX_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add,
      LinearMap.add_comp, impSpin_commute_bilin (h _).1.1 (h _).2.1,
      impSpin_commute_bilin (h _).1.1 (h _).2.1]
  have hy : impSpinY L ∘ₗ latticeSpinY L j = latticeSpinY L j ∘ₗ impSpinY L := by
    rw [latticeSpinY_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub,
      LinearMap.sub_comp, impSpin_commute_bilin (h _).1.2.1 (h _).2.2.1,
      impSpin_commute_bilin (h _).1.2.1 (h _).2.2.1]
  have hz : impSpinZ L ∘ₗ latticeSpinZ L j = latticeSpinZ L j ∘ₗ impSpinZ L := by
    rw [latticeSpinZ_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub,
      LinearMap.sub_comp, jwNumberOp_def, jwNumberOp_def,
      impSpin_commute_bilin (h _).1.2.2 (h _).2.2.2,
      impSpin_commute_bilin (h _).1.2.2 (h _).2.2.2]
  exact isSymmetric_add (isSymmetric_add
    (isSymmetric_comp_of_commute (impSpinX_isSymmetric L) (latticeSpinX_isSymmetric L j) hx)
    (isSymmetric_comp_of_commute (impSpinY_isSymmetric L) (latticeSpinY_isSymmetric L j) hy))
    (isSymmetric_comp_of_commute (impSpinZ_isSymmetric L) (latticeSpinZ_isSymmetric L j) hz)

/-- Hermiticity (self-adjointness) of the finite-size Hubbard–impurity Hamiltonian
Eq. (S.51) for all real couplings $t, U, J_{\mathrm{imp}}$. -/
theorem hubbardImpurityHamiltonian_isSymmetric (L : ℕ) (t U J_imp : ℝ) :
    (hubbardImpurityHamiltonian L t U J_imp).IsSymmetric := by
  rw [hubbardImpurityHamiltonian_def]
  have hhop : (hubbardHoppingTerm L t).IsSymmetric := by
    rw [hubbardHoppingTerm_def, ← Complex.ofReal_neg]
    exact isSymmetric_smul_real (-t) (isSymmetric_sum _ _ fun j _ =>
      isSymmetric_sum _ _ fun σ _ => isSymmetric_bilin_add L _ _)
  have hint : (hubbardOnsiteInteraction L U).IsSymmetric := by
    rw [hubbardOnsiteInteraction_def]
    exact isSymmetric_smul_real U (isSymmetric_sum _ _ fun j _ =>
      isSymmetric_comp_of_commute (jwNumberOp_isSymmetric L _) (jwNumberOp_isSymmetric L _)
        (by ext ψ x; simp only [LinearMap.comp_apply, jwNumberOp_apply]; ring))
  have himp :
      (if hL : 0 < L then (J_imp : ℂ) • dotSpinImpSite L ⟨0, hL⟩ else 0).IsSymmetric := by
    split_ifs with hL
    · exact isSymmetric_smul_real J_imp (dotSpinImpSite_isSymmetric L ⟨0, hL⟩)
    · intro u v; simp
  exact isSymmetric_add (isSymmetric_sub hhop hint) himp

theorem hubbardImpurityHamiltonianS61_isSymmetric (L : ℕ) (t U J_imp : ℝ) :
    (hubbardImpurityHamiltonianS61 L t U J_imp).IsSymmetric := by
  rw [hubbardImpurityHamiltonianS61_eq]
  exact hubbardImpurityHamiltonian_isSymmetric L t (-U) (2 * J_imp)

private lemma commutatorOp_add_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : V →ₗ[ℂ] V) : commutatorOp (A + B) C = commutatorOp A C + commutatorOp B C := by
  ext v; simp [commutatorOp_apply]; module
private lemma commutatorOp_sub_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : V →ₗ[ℂ] V) : commutatorOp (A - B) C = commutatorOp A C - commutatorOp B C := by
  ext v; simp [commutatorOp_apply]; module
private lemma commutatorOp_smul_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (A B : V →ₗ[ℂ] V) : commutatorOp (c • A) B = c • commutatorOp A B := by
  ext v; simp [commutatorOp_apply]; module
private lemma commutatorOp_sum_left {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → V →ₗ[ℂ] V) (B : V →ₗ[ℂ] V) :
    commutatorOp (∑ i ∈ s, f i) B = ∑ i ∈ s, commutatorOp (f i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, commutatorOp_add_left, ih]
private lemma commutatorOp_comp_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : V →ₗ[ℂ] V) : commutatorOp (A ∘ₗ B) C =
      A ∘ₗ commutatorOp B C + commutatorOp A C ∘ₗ B := by ext v; simp [commutatorOp_apply]

private lemma sum_bitFlip_mode (L : ℕ) (a : Fin (2 * L)) (x : Fin (2 * L + 1) → Bool) :
    (∑ k : Fin (2 * L), if bitFlip a.castSucc x k.castSucc then (1 : ℂ) else 0) =
      (∑ k : Fin (2 * L), if x k.castSucc then (1 : ℂ) else 0) +
        (if x a.castSucc then (-1 : ℂ) else 1) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have htail : ∑ k ∈ Finset.univ.erase a,
      (if bitFlip a.castSucc x k.castSucc then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.univ.erase a, (if x k.castSucc then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun k hk => by
      rw [bitFlip_ne x ((Fin.castSucc_injective _).ne (Finset.mem_erase.mp hk).1)]
  rw [htail, bitFlip_same]; cases x a.castSucc <;> simp; ring

private lemma commutator_bilin_totalNumberOp (L : ℕ) (a b : Fin (2 * L)) :
    commutatorOp (jwCreate L a ∘ₗ jwAnnihilate L b) (totalNumberOp L) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, PiLp.sub_apply, LinearMap.comp_apply, jwCreate_apply,
    jwAnnihilate_apply, totalNumberOp_apply, LinearMap.zero_apply, WithLp.ofLp_zero,
    Pi.zero_apply]
  by_cases hab : a = b
  · subst hab; simp [bitFlip_same, bitFlip_bitFlip]; ring
  · simp only [bitFlip_ne x ((Fin.castSucc_injective _).ne (Ne.symm hab)), sum_bitFlip_mode]
    (cases x a.castSucc <;> cases x b.castSucc <;> simp); ring

/-- Exact $U(1)$ charge conservation $[H, \hat{N}_{\mathrm{tot}}] = 0$. -/
theorem commutator_hubbard_totalNumberOp (L : ℕ) (t U J_imp : ℝ) :
    commutatorOp (hubbardImpurityHamiltonian L t U J_imp) (totalNumberOp L) = 0 := by
  rw [hubbardImpurityHamiltonian_def, commutatorOp_add_left, commutatorOp_sub_left]
  have hhop : commutatorOp (hubbardHoppingTerm L t) (totalNumberOp L) = 0 := by
    rw [hubbardHoppingTerm_def, commutatorOp_smul_left, commutatorOp_sum_left]
    refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun j _ => ?_))
    rw [commutatorOp_sum_left]; refine Finset.sum_eq_zero fun σ _ => ?_
    rw [commutatorOp_add_left, commutator_bilin_totalNumberOp, commutator_bilin_totalNumberOp,
      add_zero]
  have hint : commutatorOp (hubbardOnsiteInteraction L U) (totalNumberOp L) = 0 := by
    ext ψ x; simp only [commutatorOp_apply, PiLp.sub_apply, hubbardOnsiteInteraction_def,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, jwNumberOp_apply, totalNumberOp_apply,
      LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have himp :
      commutatorOp (if hL : 0 < L then (J_imp : ℂ) • dotSpinImpSite L ⟨0, hL⟩ else 0)
        (totalNumberOp L) = 0 := by
    split_ifs with hL
    · rw [commutatorOp_smul_left, dotSpinImpSite_def, commutatorOp_add_left,
        commutatorOp_add_left]
      have hne : ∀ k : Fin (2 * L), k.castSucc ≠ impMode L := castSucc_ne_impMode L
      have ⟨hix, hiy, hiz⟩ : commutatorOp (impSpinX L) (totalNumberOp L) = 0 ∧
          commutatorOp (impSpinY L) (totalNumberOp L) = 0 ∧
          commutatorOp (impSpinZ L) (totalNumberOp L) = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> (ext ψ x; simp only [commutatorOp_apply, PiLp.sub_apply,
          impSpinX_apply, impSpinY_apply, impSpinZ_apply, totalNumberOp_apply,
          LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, bitFlip_ne x (hne _)]; ring)
      have hlx : commutatorOp (latticeSpinX L ⟨0, hL⟩) (totalNumberOp L) = 0 := by
        simp [latticeSpinX_def, commutatorOp_smul_left, commutatorOp_add_left,
          commutator_bilin_totalNumberOp]
      have hly : commutatorOp (latticeSpinY L ⟨0, hL⟩) (totalNumberOp L) = 0 := by
        simp [latticeSpinY_def, commutatorOp_smul_left, commutatorOp_sub_left,
          commutator_bilin_totalNumberOp]
      have hlz : commutatorOp (latticeSpinZ L ⟨0, hL⟩) (totalNumberOp L) = 0 := by
        ext ψ x; simp; ring
      rw [commutatorOp_comp_left, hlx, hix, commutatorOp_comp_left, hly, hiy,
        commutatorOp_comp_left, hlz, hiz]; simp
    · simp
  rw [hhop, hint, himp, sub_zero, add_zero]

theorem commutator_hubbardS61_totalNumberOp (L : ℕ) (t U J_imp : ℝ) :
    commutatorOp (hubbardImpurityHamiltonianS61 L t U J_imp) (totalNumberOp L) = 0 := by
  rw [hubbardImpurityHamiltonianS61_eq]
  exact commutator_hubbard_totalNumberOp L t (-U) (2 * J_imp)

private lemma fin2_eq_zero_or_one (σ : Fin 2) : σ = 0 ∨ σ = 1 := by fin_cases σ <;> simp

private lemma sum_sz_bitFlip (L : ℕ) (j : Fin L) (σ : Fin 2) (x : Fin (2 * L + 1) → Bool) :
    ((∑ k : Fin L, (1 / 2 : ℂ) * ((if bitFlip (siteMode L j σ).castSucc x
        (upIdx L k).castSucc then (1 : ℂ) else 0) -
      (if bitFlip (siteMode L j σ).castSucc x (dnIdx L k).castSucc then (1 : ℂ) else 0))) +
      (1 / 2 : ℂ) * (bitSpin (bitFlip (siteMode L j σ).castSucc x (impMode L)) : ℂ)) =
    ((∑ k : Fin L, (1 / 2 : ℂ) * ((if x (upIdx L k).castSucc then (1 : ℂ) else 0) -
      (if x (dnIdx L k).castSucc then (1 : ℂ) else 0))) +
      (1 / 2 : ℂ) * (bitSpin (x (impMode L)) : ℂ)) +
      (if x (siteMode L j σ).castSucc then (-1 : ℂ) else 1) *
        (if σ = 0 then (1 / 2 : ℂ) else -1 / 2) := by
  have himp : (impMode L) ≠ (siteMode L j σ).castSucc := (castSucc_ne_impMode L _).symm
  rw [bitFlip_ne x himp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have htail : ∑ k ∈ Finset.univ.erase j, (1 / 2 : ℂ) *
      ((if bitFlip (siteMode L j σ).castSucc x (upIdx L k).castSucc then (1 : ℂ) else 0) -
        (if bitFlip (siteMode L j σ).castSucc x (dnIdx L k).castSucc then (1 : ℂ) else 0)) =
      ∑ k ∈ Finset.univ.erase j, (1 / 2 : ℂ) *
        ((if x (upIdx L k).castSucc then (1 : ℂ) else 0) -
          (if x (dnIdx L k).castSucc then (1 : ℂ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hku : (upIdx L k).castSucc ≠ (siteMode L j σ).castSucc :=
      fun h => hkj (siteMode_injective (Fin.castSucc_injective _ h)).1
    have hkd : (dnIdx L k).castSucc ≠ (siteMode L j σ).castSucc :=
      fun h => hkj (siteMode_injective (Fin.castSucc_injective _ h)).1
    rw [bitFlip_ne x hku, bitFlip_ne x hkd]
  rw [htail]; rcases fin2_eq_zero_or_one σ with rfl | rfl
  · have hup : (upIdx L j).castSucc = (siteMode L j 0).castSucc := rfl
    have hdn : (dnIdx L j).castSucc ≠ (siteMode L j 0).castSucc :=
      (Fin.castSucc_injective _).ne (upIdx_ne_dnIdx L j).symm
    rw [hup, bitFlip_same, bitFlip_ne x hdn]
    cases x (siteMode L j 0).castSucc <;> cases x (dnIdx L j).castSucc <;> simp <;> ring
  · have hdn : (dnIdx L j).castSucc = (siteMode L j 1).castSucc := rfl
    have hup : (upIdx L j).castSucc ≠ (siteMode L j 1).castSucc :=
      (Fin.castSucc_injective _).ne (upIdx_ne_dnIdx L j)
    rw [hdn, bitFlip_same, bitFlip_ne x hup]
    cases x (siteMode L j 1).castSucc <;> cases x (upIdx L j).castSucc <;> simp <;> ring

private lemma commutator_siteBilin_totalSpinZOp (L : ℕ) (j₀ j₁ : Fin L) (σ₀ σ₁ : Fin 2) :
    commutatorOp (jwCreate L (siteMode L j₀ σ₀) ∘ₗ jwAnnihilate L (siteMode L j₁ σ₁))
        (totalSpinZOp L) =
      ((if σ₁ = 0 then (1 / 2 : ℂ) else -1 / 2) -
        (if σ₀ = 0 then (1 / 2 : ℂ) else -1 / 2)) •
        (jwCreate L (siteMode L j₀ σ₀) ∘ₗ jwAnnihilate L (siteMode L j₁ σ₁)) := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, LinearMap.comp_apply, jwCreate_apply,
    jwAnnihilate_apply, totalSpinZOp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hab : siteMode L j₀ σ₀ = siteMode L j₁ σ₁
  · obtain ⟨rfl, rfl⟩ := siteMode_injective hab; simp [bitFlip_same, bitFlip_bitFlip]; ring
  · have hne : (siteMode L j₁ σ₁).castSucc ≠ (siteMode L j₀ σ₀).castSucc :=
      (Fin.castSucc_injective _).ne (Ne.symm hab)
    simp only [bitFlip_ne x hne, sum_sz_bitFlip]
    rcases fin2_eq_zero_or_one σ₀ with rfl | rfl <;>
      rcases fin2_eq_zero_or_one σ₁ with rfl | rfl <;>
      (cases x (siteMode L j₀ _).castSucc <;> cases x (siteMode L j₁ _).castSucc <;> simp) <;>
      ring

private lemma commutator_impSpinPlus_totalSpinZOp (L : ℕ) :
    commutatorOp (impSpinPlus L) (totalSpinZOp L) = -impSpinPlus L := by
  ext ψ x
  have hup : ∀ j : Fin L, (upIdx L j).castSucc ≠ impMode L := fun j => castSucc_ne_impMode L _
  have hdn : ∀ j : Fin L, (dnIdx L j).castSucc ≠ impMode L := fun j => castSucc_ne_impMode L _
  simp only [commutatorOp_apply, PiLp.sub_apply, impSpinPlus_apply, totalSpinZOp_apply,
    PiLp.neg_apply, LinearMap.neg_apply, bitFlip_same, bitFlip_ne x (hup _), bitFlip_ne x (hdn _)]
  cases x (impMode L) <;> simp; ring

private lemma commutator_impSpinMinus_totalSpinZOp (L : ℕ) :
    commutatorOp (impSpinMinus L) (totalSpinZOp L) = impSpinMinus L := by
  ext ψ x
  have hup : ∀ j : Fin L, (upIdx L j).castSucc ≠ impMode L := fun j => castSucc_ne_impMode L _
  have hdn : ∀ j : Fin L, (dnIdx L j).castSucc ≠ impMode L := fun j => castSucc_ne_impMode L _
  simp only [commutatorOp_apply, PiLp.sub_apply, impSpinMinus_apply, totalSpinZOp_apply,
    bitFlip_same, bitFlip_ne x (hup _), bitFlip_ne x (hdn _)]
  cases x (impMode L) <;> simp; ring

/-- Exact total spin-$z$ conservation $[H, S_{\mathrm{tot}}^z] = 0$. -/
theorem commutator_hubbard_totalSpinZOp (L : ℕ) (t U J_imp : ℝ) :
    commutatorOp (hubbardImpurityHamiltonian L t U J_imp) (totalSpinZOp L) = 0 := by
  rw [hubbardImpurityHamiltonian_def, commutatorOp_add_left, commutatorOp_sub_left]
  have hhop : commutatorOp (hubbardHoppingTerm L t) (totalSpinZOp L) = 0 := by
    rw [hubbardHoppingTerm_def, commutatorOp_smul_left, commutatorOp_sum_left]
    refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun j _ => ?_))
    rw [commutatorOp_sum_left]; refine Finset.sum_eq_zero fun σ _ => ?_
    rw [commutatorOp_add_left, commutator_siteBilin_totalSpinZOp,
      commutator_siteBilin_totalSpinZOp]; simp
  have hint : commutatorOp (hubbardOnsiteInteraction L U) (totalSpinZOp L) = 0 := by
    ext ψ x; simp only [commutatorOp_apply, PiLp.sub_apply, hubbardOnsiteInteraction_def,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, jwNumberOp_apply, totalSpinZOp_apply,
      LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
      mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_; congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have himp :
      commutatorOp (if hL : 0 < L then (J_imp : ℂ) • dotSpinImpSite L ⟨0, hL⟩ else 0)
        (totalSpinZOp L) = 0 := by
    split_ifs with hL
    · rw [commutatorOp_smul_left]
      have hladder : commutatorOp (ladderSpinImpSite L ⟨0, hL⟩) (totalSpinZOp L) = 0 := by
        rw [ladderSpinImpSite_def, commutatorOp_add_left, commutatorOp_add_left,
          commutatorOp_smul_left]
        have hlm : commutatorOp (latticeSpinMinus L ⟨0, hL⟩) (totalSpinZOp L) =
            latticeSpinMinus L ⟨0, hL⟩ := by
          rw [latticeSpinMinus_eq, dnIdx_def, upIdx_def, commutator_siteBilin_totalSpinZOp]
          norm_num
        have hlp : commutatorOp (latticeSpinPlus L ⟨0, hL⟩) (totalSpinZOp L) =
            -latticeSpinPlus L ⟨0, hL⟩ := by
          rw [latticeSpinPlus_eq, upIdx_def, dnIdx_def, commutator_siteBilin_totalSpinZOp]
          norm_num
        have hpm :
            commutatorOp (impSpinPlus L ∘ₗ latticeSpinMinus L ⟨0, hL⟩) (totalSpinZOp L) = 0 := by
          rw [commutatorOp_comp_left, hlm, commutator_impSpinPlus_totalSpinZOp]; ext ψ x; simp
        have hmp :
            commutatorOp (impSpinMinus L ∘ₗ latticeSpinPlus L ⟨0, hL⟩) (totalSpinZOp L) = 0 := by
          rw [commutatorOp_comp_left, hlp, commutator_impSpinMinus_totalSpinZOp]; ext ψ x; simp
        have hzz : commutatorOp (impSpinZ L ∘ₗ latticeSpinZ L ⟨0, hL⟩) (totalSpinZOp L) = 0 := by
          ext ψ x; simp [LinearMap.comp_apply]; ring
        rw [hpm, hmp, hzz, smul_zero, add_zero, add_zero]
      have hdot : commutatorOp (dotSpinImpSite L ⟨0, hL⟩) (totalSpinZOp L) = 0 := by
        have h := congrArg ((1 / 2 : ℂ) • ·) hladder
        rw [← commutatorOp_smul_left, ladderSpinImpSite_eq_two_smul_dotSpinImpSite,
          smul_smul] at h
        norm_num at h; exact h
      rw [hdot, smul_zero]
    · simp
  rw [hhop, hint, himp, sub_zero, add_zero]

theorem commutator_hubbardS61_totalSpinZOp (L : ℕ) (t U J_imp : ℝ) :
    commutatorOp (hubbardImpurityHamiltonianS61 L t U J_imp) (totalSpinZOp L) = 0 := by
  rw [hubbardImpurityHamiltonianS61_eq]
  exact commutator_hubbard_totalSpinZOp L t (-U) (2 * J_imp)

/-! ### Finite-Size $L = 1$ Singlet vs. Triplet & Doublet Level-Crossing Witness -/

/-- $L = 1, N = 1$ basis state $|e_\uparrow, \mathrm{imp}_\uparrow\rangle$. -/
def l1UpImpUp : QubitSpace 3 := ket ![true, false, false]
/-- $L = 1, N = 1$ basis state $|e_\uparrow, \mathrm{imp}_\downarrow\rangle$. -/
def l1UpImpDn : QubitSpace 3 := ket ![true, false, true]
/-- $L = 1, N = 1$ basis state $|e_\downarrow, \mathrm{imp}_\uparrow\rangle$. -/
def l1DnImpUp : QubitSpace 3 := ket ![false, true, false]
/-- $L = 1, N = 1$ basis state $|e_\downarrow, \mathrm{imp}_\downarrow\rangle$. -/
def l1DnImpDn : QubitSpace 3 := ket ![false, true, true]
/-- $L = 1, N = 1$ triplet state $|T_+\rangle$ ($S_{\mathrm{tot}}^z = +1$). -/
def l1TripletPlus : QubitSpace 3 := l1UpImpUp
/-- $L = 1, N = 1$ triplet state $|T_0\rangle$ ($S_{\mathrm{tot}}^z = 0$). -/
def l1TripletZero : QubitSpace 3 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (l1UpImpDn + l1DnImpUp)
/-- $L = 1, N = 1$ triplet state $|T_-\rangle$ ($S_{\mathrm{tot}}^z = -1$). -/
def l1TripletMinus : QubitSpace 3 := l1DnImpDn
/-- $L = 1, N = 1$ screened singlet state $|S\rangle$ ($S_{\mathrm{tot}}^z = 0$). -/
def l1Singlet : QubitSpace 3 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (l1UpImpDn - l1DnImpUp)
/-- $L = 1, N = 2$ paired doublet state
$|e_{\uparrow\downarrow}, \mathrm{imp}_\uparrow\rangle$. -/
def l1DoubletUp : QubitSpace 3 := ket ![true, true, false]
/-- $L = 1, N = 2$ paired doublet state
$|e_{\uparrow\downarrow}, \mathrm{imp}_\downarrow\rangle$. -/
def l1DoubletDn : QubitSpace 3 := ket ![true, true, true]

private lemma inner_ket_eq_ite (a b : Fin 3 → Bool) :
    ⟪ket a, ket b⟫_ℂ = if a = b then (1 : ℂ) else 0 := by rw [inner_ket_left, ket_apply]

private lemma l1_pair_ortho :
    ⟪l1UpImpDn, l1UpImpDn⟫_ℂ = 1 ∧ ⟪l1DnImpUp, l1DnImpUp⟫_ℂ = 1 ∧
    ⟪l1UpImpDn, l1DnImpUp⟫_ℂ = 0 ∧ ⟪l1DnImpUp, l1UpImpDn⟫_ℂ = 0 := by
  refine ⟨by rw [l1UpImpDn, inner_ket_eq_ite]; simp,
    by rw [l1DnImpUp, inner_ket_eq_ite]; simp, ?_, ?_⟩
  · rw [l1UpImpDn, l1DnImpUp, inner_ket_eq_ite, ite_eq_right_iff]
    exact fun h => absurd (congrFun h 0) (by decide)
  · rw [l1DnImpUp, l1UpImpDn, inner_ket_eq_ite, ite_eq_right_iff]
    exact fun h => absurd (congrFun h 0) (by decide)

private lemma isNormalized_of_inner_one {ψ : QubitSpace 3} (h : ⟪ψ, ψ⟫_ℂ = 1) :
    IsNormalizedState ψ := by
  rw [isNormalizedState_iff]
  have hsq : (‖ψ‖ : ℂ) ^ 2 = 1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans h
  have hsqR : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg ψ, hsqR]

private lemma inner_one_of_isNormalized {ψ : QubitSpace 3} (h : IsNormalizedState ψ) :
    ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [isNormalizedState_iff] at h; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, h]; norm_num

theorem l1TripletPlus_isNormalized : IsNormalizedState l1TripletPlus :=
  isNormalized_of_inner_one (by rw [l1TripletPlus, l1UpImpUp, inner_ket_eq_ite]; simp)
theorem l1TripletMinus_isNormalized : IsNormalizedState l1TripletMinus :=
  isNormalized_of_inner_one (by rw [l1TripletMinus, l1DnImpDn, inner_ket_eq_ite]; simp)
theorem l1TripletZero_isNormalized : IsNormalizedState l1TripletZero := by
  refine isNormalized_of_inner_one ?_; have ⟨h11, h22, h12, h21⟩ := l1_pair_ortho
  simp only [l1TripletZero, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    h11, h22, h12, h21, Complex.conj_ofReal, add_zero, zero_add]
  ring_nf; rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem l1Singlet_isNormalized : IsNormalizedState l1Singlet := by
  refine isNormalized_of_inner_one ?_; have ⟨h11, h22, h12, h21⟩ := l1_pair_ortho
  simp only [l1Singlet, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    h11, h22, h12, h21, Complex.conj_ofReal, sub_zero, zero_sub]
  ring_nf; rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem l1Singlet_inner_l1TripletZero : ⟪l1Singlet, l1TripletZero⟫_ℂ = 0 := by
  have ⟨h11, h22, h12, h21⟩ := l1_pair_ortho
  simp only [l1Singlet, l1TripletZero, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_add_right, h11, h22, h12, h21, Complex.conj_ofReal]; ring

private lemma upIdx_l1 : (upIdx 1 0).castSucc = (0 : Fin 3) := by rfl
private lemma dnIdx_l1 : (dnIdx 1 0).castSucc = (1 : Fin 3) := by rfl
private lemma impMode_l1 : impMode 1 = (2 : Fin 3) := by rfl

private lemma totalNumberOp_l1_ket (a : Fin 3 → Bool) :
    totalNumberOp 1 (ket a) = ((if a 0 then (1 : ℂ) else 0) + (if a 1 then (1 : ℂ) else 0)) •
      ket a := by
  ext x; rw [totalNumberOp_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  have h0 : (0 : Fin (2 * 1)).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin (2 * 1)).castSucc = (1 : Fin 3) := rfl
  rw [h0, h1]; by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa]

private lemma totalSpinZOp_l1_ket (a : Fin 3 → Bool) :
    totalSpinZOp 1 (ket a) =
      ((1 / 2 : ℂ) * ((if a 0 then (1 : ℂ) else 0) - (if a 1 then (1 : ℂ) else 0)) +
        (1 / 2 : ℂ) * (bitSpin (a 2) : ℂ)) • ket a := by
  ext x; rw [totalSpinZOp_apply, Fin.sum_univ_one]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, upIdx_l1, dnIdx_l1, impMode_l1]
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte, mul_one]
  · simp [hxa]

theorem totalNumberOp_l1TripletPlus : totalNumberOp 1 l1TripletPlus = l1TripletPlus := by
  rw [l1TripletPlus, l1UpImpUp, totalNumberOp_l1_ket]; simp
theorem totalNumberOp_l1TripletZero : totalNumberOp 1 l1TripletZero = l1TripletZero := by
  rw [l1TripletZero, l1UpImpDn, l1DnImpUp, map_smul, map_add, totalNumberOp_l1_ket,
    totalNumberOp_l1_ket]; simp
theorem totalNumberOp_l1TripletMinus : totalNumberOp 1 l1TripletMinus = l1TripletMinus := by
  rw [l1TripletMinus, l1DnImpDn, totalNumberOp_l1_ket]; simp
theorem totalNumberOp_l1Singlet : totalNumberOp 1 l1Singlet = l1Singlet := by
  rw [l1Singlet, l1UpImpDn, l1DnImpUp, map_smul, map_sub, totalNumberOp_l1_ket,
    totalNumberOp_l1_ket]; simp
theorem totalSpinZOp_l1TripletPlus : totalSpinZOp 1 l1TripletPlus = l1TripletPlus := by
  rw [l1TripletPlus, l1UpImpUp, totalSpinZOp_l1_ket]; norm_num
theorem totalSpinZOp_l1TripletZero : totalSpinZOp 1 l1TripletZero = 0 := by
  rw [l1TripletZero, l1UpImpDn, l1DnImpUp, map_smul, map_add, totalSpinZOp_l1_ket,
    totalSpinZOp_l1_ket]; norm_num
theorem totalSpinZOp_l1TripletMinus :
    totalSpinZOp 1 l1TripletMinus = (-1 : ℂ) • l1TripletMinus := by
  rw [l1TripletMinus, l1DnImpDn, totalSpinZOp_l1_ket]; norm_num
theorem totalSpinZOp_l1Singlet : totalSpinZOp 1 l1Singlet = 0 := by
  rw [l1Singlet, l1UpImpDn, l1DnImpUp, map_smul, map_sub, totalSpinZOp_l1_ket,
    totalSpinZOp_l1_ket]; norm_num

private lemma ext_fin3 {ψ₁ ψ₂ : QubitSpace 3}
    (h : ∀ b0 b1 b2 : Bool, ψ₁.ofLp ![b0, b1, b2] = ψ₂.ofLp ![b0, b1, b2]) : ψ₁ = ψ₂ := by
  ext x; rw [show x = ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl]; exact h (x 0) (x 1) (x 2)

private lemma l1_ket_eval (a b c : Bool) (x : Fin 3 → Bool) :
    (ket ![a, b, c]).ofLp x = if x 0 = a ∧ x 1 = b ∧ x 2 = c then (1 : ℂ) else 0 := by
  rw [ket_apply]
  have heq : (x = ![a, b, c]) ↔ (x 0 = a ∧ x 1 = b ∧ x 2 = c) :=
    ⟨fun h => by subst h; simp, fun ⟨h0, h1, h2⟩ => by ext i; fin_cases i <;> simp [h0, h1, h2]⟩
  simp only [heq]

private lemma jwSign_l1_zero (x : Fin 3 → Bool) : jwSign 1 (upIdx 1 0) x = 1 := by
  rw [jwSign_def]
  exact Finset.prod_eq_one fun k _ => absurd (k.isLt : k.val < 0) (Nat.not_lt_zero _)

private lemma jwSign_l1_one (x : Fin 3 → Bool) : jwSign 1 (dnIdx 1 0) x = bitSpin (x 0) := by
  rw [jwSign_def]; have h1 : (dnIdx 1 0).val = 1 := rfl
  rw [Finset.prod_eq_single ⟨0, by rw [h1]; decide⟩]
  · rfl
  · intro k _ hk; exfalso; apply hk; ext; have := k.isLt; omega
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hubbard_l1_ofLp (t U J_imp : ℝ) (ψ : QubitSpace 3) (b0 b1 b2 : Bool) :
    (hubbardImpurityHamiltonian 1 t U J_imp ψ).ofLp ![b0, b1, b2] =
      if b0 ∧ b1 then -(U : ℂ) * ψ.ofLp ![b0, b1, b2]
      else if !b0 ∧ !b1 then 0
      else if b1 = b2 then ((J_imp / 4 : ℝ) : ℂ) * ψ.ofLp ![b0, b1, b2]
      else ((J_imp / 4 : ℝ) : ℂ) * (2 * ψ.ofLp ![!b0, !b1, !b2] - ψ.ofLp ![b0, b1, b2]) := by
  have hdot : dotSpinImpSite 1 0 = (1 / 2 : ℂ) • ladderSpinImpSite 1 0 := by
    rw [ladderSpinImpSite_eq_two_smul_dotSpinImpSite, smul_smul]; norm_num
  have hb : bitFlip 0 (bitFlip 1 (bitFlip 2 ![false, true, false])) = ![true, false, true] := by
    ext i; fin_cases i <;> simp [bitFlip_eval]
  have hc : bitFlip 1 (bitFlip 0 (bitFlip 2 ![true, false, true])) = ![false, true, false] := by
    ext i; fin_cases i <;> simp [bitFlip_eval]
  rw [hubbardImpurityHamiltonian_def, hubbardHoppingTerm_one, zero_sub,
    hubbardOnsiteInteraction_def]
  simp only [zero_lt_one, ↓reduceDIte]
  rw [show (⟨0, zero_lt_one⟩ : Fin 1) = (0 : Fin 1) by rfl, hdot, Fin.sum_univ_one]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, jwNumberOp_apply, ladderSpinImpSite_def,
    latticeSpinPlus_eq, latticeSpinMinus_eq, impSpinPlus_apply, impSpinMinus_apply,
    impSpinZ_apply, latticeSpinZ_apply, jwCreate_apply, jwAnnihilate_apply, jwSign_l1_zero,
    jwSign_l1_one, bitFlip_eval, upIdx_l1, dnIdx_l1, impMode_l1, smul_eq_mul]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [hb, hc] <;> ring

/-- Triplet $|T_+\rangle$ eigenvalue $J_{\mathrm{imp}}/4$ at $L = 1, N = 1$. -/
theorem hubbard_l1TripletPlus_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1TripletPlus =
      ((J_imp / 4 : ℝ) : ℂ) • l1TripletPlus := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, smul_eq_mul, l1TripletPlus, l1UpImpUp, l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp

/-- Triplet $|T_0\rangle$ eigenvalue $J_{\mathrm{imp}}/4$ at $L = 1, N = 1$. -/
theorem hubbard_l1TripletZero_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1TripletZero =
      ((J_imp / 4 : ℝ) : ℂ) • l1TripletZero := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, l1TripletZero, l1UpImpDn, l1DnImpUp,
    l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [-mul_eq_mul_left_iff] <;> ring

/-- Triplet $|T_-\rangle$ eigenvalue $J_{\mathrm{imp}}/4$ at $L = 1, N = 1$. -/
theorem hubbard_l1TripletMinus_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1TripletMinus =
      ((J_imp / 4 : ℝ) : ℂ) • l1TripletMinus := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, smul_eq_mul, l1TripletMinus, l1DnImpDn, l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp

/-- Screened singlet $|S\rangle$ eigenvalue $-3 J_{\mathrm{imp}}/4$ at $L = 1, N = 1$. -/
theorem hubbard_l1Singlet_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1Singlet =
      ((-(3 * J_imp / 4) : ℝ) : ℂ) • l1Singlet := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, l1Singlet, l1UpImpDn, l1DnImpUp,
    l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp <;> ring

private lemma l1_exp_singlet (t U J_imp : ℝ) :
    expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet = -(3 * J_imp / 4) := by
  rw [expectationValue_apply, hubbard_l1Singlet_eigen, inner_smul_right,
    inner_one_of_isNormalized l1Singlet_isNormalized, mul_one]; norm_cast

private lemma l1_exp_tripletZero (t U J_imp : ℝ) :
    expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1TripletZero = J_imp / 4 := by
  rw [expectationValue_apply, hubbard_l1TripletZero_eigen, inner_smul_right,
    inner_one_of_isNormalized l1TripletZero_isNormalized, mul_one]; norm_cast

theorem l1_singlet_lt_triplet_of_pos (t U J_imp : ℝ) (hJ : 0 < J_imp) :
    expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet <
      expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1TripletZero := by
  rw [l1_exp_singlet, l1_exp_tripletZero]; linarith

theorem l1_triplet_lt_singlet_of_neg (t U J_imp : ℝ) (hJ : J_imp < 0) :
    expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1TripletZero <
      expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet := by
  rw [l1_exp_singlet, l1_exp_tripletZero]; linarith

theorem totalNumberOp_l1DoubletUp : totalNumberOp 1 l1DoubletUp = (2 : ℂ) • l1DoubletUp := by
  rw [l1DoubletUp, totalNumberOp_l1_ket]; norm_num
theorem totalNumberOp_l1DoubletDn : totalNumberOp 1 l1DoubletDn = (2 : ℂ) • l1DoubletDn := by
  rw [l1DoubletDn, totalNumberOp_l1_ket]; norm_num
theorem totalSpinZOp_l1DoubletUp : totalSpinZOp 1 l1DoubletUp = (1 / 2 : ℂ) • l1DoubletUp := by
  rw [l1DoubletUp, totalSpinZOp_l1_ket]; norm_num
theorem totalSpinZOp_l1DoubletDn : totalSpinZOp 1 l1DoubletDn = (-1 / 2 : ℂ) • l1DoubletDn := by
  rw [l1DoubletDn, totalSpinZOp_l1_ket]; norm_num

/-- Paired $N = 2$ doublet eigenvalue $-U$ at $L = 1$ (spin up). -/
theorem hubbard_l1DoubletUp_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1DoubletUp = ((-U : ℝ) : ℂ) • l1DoubletUp := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, smul_eq_mul, l1DoubletUp, l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Complex.ofReal_neg]

/-- Paired $N = 2$ doublet eigenvalue $-U$ at $L = 1$ (spin down). -/
theorem hubbard_l1DoubletDn_eigen (t U J_imp : ℝ) :
    hubbardImpurityHamiltonian 1 t U J_imp l1DoubletDn = ((-U : ℝ) : ℂ) • l1DoubletDn := by
  apply ext_fin3; intro b0 b1 b2; rw [hubbard_l1_ofLp]
  simp only [PiLp.smul_apply, smul_eq_mul, l1DoubletDn, l1_ket_eval]
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Complex.ofReal_neg]

/-- Exact $L = 1$ doublet-to-singlet ground-state level crossing at $J_{\mathrm{imp}} =
\frac{4}{3} U$ (`main.tex:1261--1286`). -/
theorem l1_doublet_singlet_level_crossing (t U J_imp : ℝ) :
    (J_imp < 4 * U / 3 →
      expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1DoubletUp <
        expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet) ∧
    (J_imp = 4 * U / 3 →
      expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1DoubletUp =
        expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet) ∧
    (4 * U / 3 < J_imp →
      expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1Singlet <
        expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1DoubletUp) := by
  have hd : ⟪l1DoubletUp, l1DoubletUp⟫_ℂ = 1 := by rw [l1DoubletUp, inner_ket_eq_ite]; simp
  have hed : expectationValue (hubbardImpurityHamiltonian 1 t U J_imp) l1DoubletUp = -U := by
    rw [expectationValue_apply, hubbard_l1DoubletUp_eigen, inner_smul_right, hd, mul_one]
    norm_cast
  rw [hed, l1_exp_singlet]
  refine ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩

end Papers.arxiv_2508_19330
end
end
