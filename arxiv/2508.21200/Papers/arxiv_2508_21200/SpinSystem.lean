module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_21200.ContinuousDynamics
public import Papers.arxiv_2508_21200.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Quantum Spin Systems, Partial Traces, and Spin Hamiltonians

Memory-efficient low-rank observable expectation formulas, $n$-qubit spin operators and
magnetization matrices, two-spin reduced density matrices via partial trace (with canonical
`TauCeti.QuantumSpin.partialTrace` bridge and sparse basis-observable support count), and
Heisenberg–DMI–Zeeman spin Hamiltonians with physical constants from Mirzaei, Hashemi, and
Azimi-Mousolou, *LREI: A fast numerical solver for quantum Landau–Lifshitz equations*
(`arXiv:2508.21200`).

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `lowRankExpectation`, `trace_mul_mul_diagonal_mul_conjTranspose`,
  `IsLowRankEigenDecomp.trace_mul_eq_lowRankExpectation`,
  `im_lowRankExpectation_eq_zero_of_isHermitian`: low-rank observable expectation formula
  $\mathrm{Tr}(\Lambda_0(V_1^{\mathrm{H}}(A V_1)))$ and real-valuedness for Hermitian observables.
- `SpinAxis`, `pauliAxisOp`, `spinSiteOp`,
  `singleQubitPauliMat`, `singleQubitPauliEntry`,
  `spinSiteMatrix`, `magnetizationMatrix`: $n$-qubit site
  spin operators, Kronecker entrywise factorization, `Matrix.toEuclideanLin` bridge, Hermiticity,
  tracelessness, sitewise commutation relations, and magnetization observables.
- `twoSiteUpdate`, `twoSitePartialTrace`, `twoSiteConfigEquiv`, `fullSpinConfigEquiv`,
  `twoSitePartialTrace_eq_quantumSpin_partialTrace`, `twoSiteBasisObservable`,
  `card_support_twoSiteBasisObservable`: two-spin reduced density matrix $R_{kl}$ via partial
  trace, canonical `TauCeti.QuantumSpin.partialTrace` equivalence, sparse 16-entry observable
  representation with support size $2^{n-2}$, trace preservation, and preservation of
  `Matrix.IsHermitian`, `Matrix.PosSemidef`, and `IsDensityMatrix`.
- `spinDotMatrix`, `spinCrossMatrix`,
  `spinHamiltonian`, `uniformSpinHamiltonian`,
  `bohrMagneton`, `landeGFactor`, `gyromagneticConstant`,
  `isHermitian_spinHamiltonian`,
  `isHermitian_uniformSpinHamiltonian`: Heisenberg, Dzyaloshinskii–Moriya, and
  Zeeman spin Hamiltonians, benchmark physical constants, and Hermiticity under antisymmetric DMI
  couplings.

## Source correspondence

- `main_doc.tex`: Subsection 3.6 (`\label{sect:rho-computation}`, lines 415–450) and Section 5
  (`\label{sect:numerical}`, lines 588–599).

## Formalization notes

None. Sections 5.2–5.4 benchmark states, mixed-state non-coincidence, and Werner reduction reside
in `Papers.arxiv_2508_21200.BenchmarkAndWerner`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

open Matrix QuantumInformation

namespace Papers.arxiv_2508_21200

/-! ### 1. Low-Rank Observable Expectation Formula -/

section LowRankExpectation

variable {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]

/-- Low-rank expectation $\mathrm{Tr}(\mathrm{diag}(\lambda_0)(V_1^{\mathrm{H}}(AV_1)))$. -/
def lowRankExpectation (A : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) : ℂ :=
  (diagonal (fun k ↦ (lam₀ k : ℂ)) * (V₁ᴴ * (A * V₁))).trace
/-- Definitional formula for `lowRankExpectation`. -/
@[grind =]
lemma lowRankExpectation_def (A : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation A V₁ lam₀ =
      (diagonal (fun k ↦ (lam₀ k : ℂ)) * (V₁ᴴ * (A * V₁))).trace := by rfl
@[simp, grind =]
lemma lowRankExpectation_zero_left (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation (0 : Matrix N N ℂ) V₁ lam₀ = 0 := by simp [lowRankExpectation_def]
@[simp, grind =]
lemma lowRankExpectation_zero_right (A : Matrix N N ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation A (0 : Matrix N r ℂ) lam₀ = 0 := by simp [lowRankExpectation_def]
@[simp, grind =]
lemma lowRankExpectation_zero_lam (A : Matrix N N ℂ) (V₁ : Matrix N r ℂ) :
    lowRankExpectation A V₁ (0 : r → ℝ) = 0 := by simp [lowRankExpectation_def]
/-- Diagonal-sum expansion $\sum_k \lambda_{0,k} (V_1^{\mathrm{H}}(A V_1))_{k k}$. -/
theorem lowRankExpectation_eq_sum (A : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation A V₁ lam₀ = ∑ k : r, (lam₀ k : ℂ) * (V₁ᴴ * (A * V₁)) k k := by
  rw [lowRankExpectation_def, Matrix.trace]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.diagonal_mul]
/-- Additivity of `lowRankExpectation` in the observable $A$. -/
theorem lowRankExpectation_add_left (A B : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation (A + B) V₁ lam₀ =
      lowRankExpectation A V₁ lam₀ + lowRankExpectation B V₁ lam₀ := by
  rw [lowRankExpectation_def, lowRankExpectation_def, lowRankExpectation_def,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add]
/-- Homogeneity of `lowRankExpectation` in the observable $A$. -/
theorem lowRankExpectation_smul_left (c : ℂ) (A : Matrix N N ℂ)
    (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    lowRankExpectation (c • A) V₁ lam₀ = c * lowRankExpectation A V₁ lam₀ := by
  rw [lowRankExpectation_def, lowRankExpectation_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
/-- Cyclic trace identity $\mathrm{Tr}(A(V_1 \mathrm{diag}(\lambda_0) V_1^{\mathrm{H}})) =
\mathrm{Tr}(\mathrm{diag}(\lambda_0)(V_1^{\mathrm{H}}(A V_1)))$. -/
theorem trace_mul_mul_diagonal_mul_conjTranspose (A : Matrix N N ℂ)
    (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    (A * (V₁ * diagonal (fun k ↦ (lam₀ k : ℂ)) * V₁ᴴ)).trace =
      lowRankExpectation A V₁ lam₀ := by
  calc
    (A * (V₁ * diagonal (fun k ↦ (lam₀ k : ℂ)) * V₁ᴴ)).trace
      = (((A * V₁) * diagonal (fun k ↦ (lam₀ k : ℂ))) * V₁ᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (V₁ᴴ * ((A * V₁) * diagonal (fun k ↦ (lam₀ k : ℂ)))).trace := Matrix.trace_mul_comm _ V₁ᴴ
    _ = ((V₁ᴴ * (A * V₁)) * diagonal (fun k ↦ (lam₀ k : ℂ))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (diagonal (fun k ↦ (lam₀ k : ℂ)) * (V₁ᴴ * (A * V₁))).trace := Matrix.trace_mul_comm _ _
    _ = lowRankExpectation A V₁ lam₀ := (lowRankExpectation_def A V₁ lam₀).symm
/-- For $\rho = V_1 \mathrm{diag}(\lambda_0) V_1^{\mathrm{H}}$, $\mathrm{Tr}(A\rho) =
\mathrm{lowRankExpectation}(A, V_1, \lambda_0)$. -/
theorem IsLowRankEigenDecomp.trace_mul_eq_lowRankExpectation {ρ : Matrix N N ℂ}
    {V₁ : Matrix N r ℂ} {lam₀ : r → ℝ} (h : IsLowRankEigenDecomp ρ V₁ lam₀)
    (A : Matrix N N ℂ) : (A * ρ).trace = lowRankExpectation A V₁ lam₀ := by
  rw [h.eq_mul_diagonal_mul_conjTranspose, trace_mul_mul_diagonal_mul_conjTranspose]
/-- Right-multiplied observable expectation $\mathrm{Tr}(\rho A) =
\mathrm{lowRankExpectation}(A, V_1, \lambda_0)$. -/
theorem IsLowRankEigenDecomp.trace_mul_right_eq_lowRankExpectation {ρ : Matrix N N ℂ}
    {V₁ : Matrix N r ℂ} {lam₀ : r → ℝ} (h : IsLowRankEigenDecomp ρ V₁ lam₀)
    (A : Matrix N N ℂ) : (ρ * A).trace = lowRankExpectation A V₁ lam₀ := by
  rw [Matrix.trace_mul_comm, h.trace_mul_eq_lowRankExpectation]
/-- When $A \in M_N(\mathbb{C})$ is Hermitian, `lowRankExpectation A V₁ lam₀` is real. -/
theorem im_lowRankExpectation_eq_zero_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian)
    (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    (lowRankExpectation A V₁ lam₀).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [lowRankExpectation_def, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
    diagonal_conjTranspose, show star (fun k : r ↦ (lam₀ k : ℂ)) = fun k ↦ (lam₀ k : ℂ) from
      funext fun k ↦ Complex.conj_ofReal (lam₀ k),
    Matrix.mul_assoc V₁ᴴ A V₁, Matrix.trace_mul_comm]
/-- When $A$ is Hermitian, `lowRankExpectation A V₁ lam₀` equals the cast of its real part. -/
theorem coe_re_lowRankExpectation_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian)
    (V₁ : Matrix N r ℂ) (lam₀ : r → ℝ) :
    ((lowRankExpectation A V₁ lam₀).re : ℂ) = lowRankExpectation A V₁ lam₀ :=
  Complex.ext (by simp) (by simp [im_lowRankExpectation_eq_zero_of_isHermitian hA V₁ lam₀])
/-- Positive combinations $\sum_k w_k |\psi_k\rangle\langle\psi_k|$ of an orthonormal family admit
a canonical partial low-rank eigendecomposition. -/
theorem isLowRankEigenDecomp_sum_pureStateDensity {ψ : r → EuclideanSpace ℂ N}
    (hψ : Orthonormal ℂ ψ) {w : r → ℝ} (hw : ∀ k, 0 < w k) :
    IsLowRankEigenDecomp (∑ k : r, w k • pureStateDensity (ψ k))
      (of fun x k ↦ (ψ k).ofLp x) w := by
  rw [isLowRankEigenDecomp_iff]; refine ⟨?_, hw, ?_⟩
  · rw [isUnitaryCols_iff]; ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : (∑ x : N, star ((ψ k).ofLp x) * (ψ l).ofLp x) = ⟪ψ k, ψ l⟫_ℂ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hψ k l]
  · ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureStateDensity_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.real_smul_eq_coe_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte]; rw [← mul_assoc]; congr 1; exact mul_comm _ _

end LowRankExpectation

/-! ### 2. Multi-Qubit Spin Operators, Pauli Bridge, and Magnetization -/

section SpinOperators

variable {n : ℕ}

/-- Multi-qubit site Pauli linear operator $\sigma_i^v$ on `QubitSpace n`. -/
noncomputable def pauliAxisOp (v : SpinAxis) (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  match v with | .x => pauliXOp i | .y => pauliYOp i | .z => pauliZOp i
/-- Definitional formula for `pauliAxisOp`. -/
lemma pauliAxisOp_def (v : SpinAxis) (i : Fin n) :
    pauliAxisOp v i = match v with | .x => pauliXOp i | .y => pauliYOp i | .z => pauliZOp i := by
  rfl
@[simp, grind =] lemma pauliAxisOp_x (i : Fin n) : pauliAxisOp .x i = pauliXOp i := by rfl
@[simp, grind =] lemma pauliAxisOp_y (i : Fin n) : pauliAxisOp .y i = pauliYOp i := by rfl
@[simp, grind =] lemma pauliAxisOp_z (i : Fin n) : pauliAxisOp .z i = pauliZOp i := by rfl
/-- Every site Pauli operator $\sigma_i^v$ is symmetric on `QubitSpace n`. -/
theorem isSymmetric_pauliAxisOp (v : SpinAxis) (i : Fin n) : (pauliAxisOp v i).IsSymmetric := by
  cases v
  · rw [pauliAxisOp_x]; exact isSymmetric_pauliXOp i
  · rw [pauliAxisOp_y]; exact isSymmetric_pauliYOp i
  · rw [pauliAxisOp_z]; exact isSymmetric_pauliZOp i
/-- Every site Pauli operator $\sigma_i^v$ is an involution. -/
@[simp]
theorem pauliAxisOp_comp_self (v : SpinAxis) (i : Fin n) :
    pauliAxisOp v i ∘ₗ pauliAxisOp v i = LinearMap.id := by cases v <;> simp
/-- Site Pauli operators at distinct sites $i \ne j$ commute across all axes $u, v$. -/
theorem commutatorOp_pauliAxisOp_of_ne {i j : Fin n} (hij : i ≠ j) (u v : SpinAxis) :
    commutatorOp (pauliAxisOp u i) (pauliAxisOp v j) = 0 := by
  cases u <;> cases v
  · rw [pauliAxisOp_x, pauliAxisOp_x]; exact commutatorOp_pauliXOp i j
  · rw [pauliAxisOp_x, pauliAxisOp_y]; exact commutatorOp_pauliXOp_pauliYOp_of_ne hij
  · rw [pauliAxisOp_x, pauliAxisOp_z]; exact commutatorOp_pauliXOp_pauliZOp_of_ne hij
  · rw [pauliAxisOp_y, pauliAxisOp_x, commutatorOp_skew,
      commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm, neg_zero]
  · rw [pauliAxisOp_y, pauliAxisOp_y]; exact commutatorOp_pauliYOp i j
  · rw [pauliAxisOp_y, pauliAxisOp_z]; exact commutatorOp_pauliYOp_pauliZOp_of_ne hij
  · rw [pauliAxisOp_z, pauliAxisOp_x, commutatorOp_skew,
      commutatorOp_pauliXOp_pauliZOp_of_ne hij.symm, neg_zero]
  · rw [pauliAxisOp_z, pauliAxisOp_y, commutatorOp_skew,
      commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm, neg_zero]
  · rw [pauliAxisOp_z, pauliAxisOp_z]; exact commutatorOp_pauliZOp i j

/-- Multi-qubit spin-$\frac{1}{2}$ operator $S_i^v = \frac{\hslash}{2} \sigma_i^v$ on
`QubitSpace n`. -/
noncomputable def spinSiteOp (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := ((hbar / 2 : ℝ) : ℂ) • pauliAxisOp v i
/-- Definitional formula for `spinSiteOp`. -/
lemma spinSiteOp_def (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    spinSiteOp hbar v i = ((hbar / 2 : ℝ) : ℂ) • pauliAxisOp v i := by rfl
@[simp, grind =]
lemma spinSiteOp_apply (hbar : ℝ) (v : SpinAxis) (i : Fin n) (ψ : QubitSpace n) :
    spinSiteOp hbar v i ψ = ((hbar / 2 : ℝ) : ℂ) • pauliAxisOp v i ψ := by rfl
/-- Every site spin operator $S_i^v$ is symmetric on `QubitSpace n`. -/
theorem isSymmetric_spinSiteOp (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    (spinSiteOp hbar v i).IsSymmetric := by
  intro ψ φ; simp only [spinSiteOp_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [isSymmetric_pauliAxisOp v i ψ φ]
/-- Spin operators on distinct sites $i \ne j$ commute: $[S_i^u, S_j^v] = 0$. -/
theorem commutatorOp_spinSiteOp_of_ne (hbar : ℝ) {i j : Fin n} (hij : i ≠ j) (u v : SpinAxis) :
    commutatorOp (spinSiteOp hbar u i) (spinSiteOp hbar v j) = 0 := by
  rw [spinSiteOp_def, spinSiteOp_def, commutatorOp_smul_left, commutatorOp_smul_right,
    commutatorOp_pauliAxisOp_of_ne hij u v, smul_zero, smul_zero]

/-- Single-qubit complex Pauli matrix $\sigma_v \in M_2(\mathbb{C})$ along axis $v$. -/
noncomputable def singleQubitPauliMat (v : SpinAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  match v with
  | .x => pauliXMat.map Complex.ofReal
  | .y => pauliYMat
  | .z => pauliZMat.map Complex.ofReal
/-- Definitional formula for `singleQubitPauliMat`. -/
lemma singleQubitPauliMat_def (v : SpinAxis) :
    singleQubitPauliMat v =
      match v with
      | .x => pauliXMat.map Complex.ofReal
      | .y => pauliYMat
      | .z => pauliZMat.map Complex.ofReal := by rfl
@[simp, grind =]
lemma singleQubitPauliMat_x : singleQubitPauliMat .x = pauliXMat.map Complex.ofReal := by rfl
@[simp, grind =]
lemma singleQubitPauliMat_y : singleQubitPauliMat .y = pauliYMat := by rfl
@[simp, grind =]
lemma singleQubitPauliMat_z : singleQubitPauliMat .z = pauliZMat.map Complex.ofReal := by rfl

/-- Single-qubit Pauli matrix entry $\langle a | \sigma_v | b \rangle$ via `false ↦ 0, true ↦ 1`. -/
noncomputable def singleQubitPauliEntry (v : SpinAxis) (a b : Bool) : ℂ :=
  singleQubitPauliMat v (if a then 1 else 0) (if b then 1 else 0)
/-- Definitional formula for `singleQubitPauliEntry`. -/
lemma singleQubitPauliEntry_def (v : SpinAxis) (a b : Bool) :
    singleQubitPauliEntry v a b =
      singleQubitPauliMat v (if a then 1 else 0) (if b then 1 else 0) := by rfl
@[simp, grind =]
lemma singleQubitPauliEntry_apply (v : SpinAxis) (a b : Bool) :
    singleQubitPauliEntry v a b =
      singleQubitPauliMat v (if a then 1 else 0) (if b then 1 else 0) := by rfl

/-- Computational-basis matrix $S_i^v \in M_{2^n}(\mathbb{C})$ of `spinSiteOp hbar v i`. -/
noncomputable def spinSiteMatrix (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ⟪ket x, spinSiteOp hbar v i (ket y)⟫_ℂ
/-- Definitional formula for `spinSiteMatrix`. -/
lemma spinSiteMatrix_def (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    spinSiteMatrix hbar v i = Matrix.of fun x y ↦ ⟪ket x, spinSiteOp hbar v i (ket y)⟫_ℂ := by rfl
@[simp, grind =]
lemma spinSiteMatrix_apply (hbar : ℝ) (v : SpinAxis) (i : Fin n) (x y : Fin n → Bool) :
    spinSiteMatrix hbar v i x y = ⟪ket x, spinSiteOp hbar v i (ket y)⟫_ℂ := by rfl

private lemma prod_erase_ite_eq (i : Fin n) (x y : Fin n → Bool) :
    (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : ℂ) else 0) =
      if ∀ j ∈ Finset.univ.erase i, x j = y j then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj ↦ by simp [h j hj]
  · push Not at h; obtain ⟨j, hj, hne⟩ := h; exact Finset.prod_eq_zero hj (by simp [hne])

private lemma inner_ket_pauliAxisOp_ket (v : SpinAxis) (i : Fin n) (x y : Fin n → Bool) :
    ⟪ket x, pauliAxisOp v i (ket y)⟫_ℂ =
      (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : ℂ) else 0) *
        singleQubitPauliEntry v (x i) (y i) := by
  rw [prod_erase_ite_eq]; split_ifs with hrest
  · rw [one_mul]
    have hx_eq_y : (x = y) ↔ (x i = y i) :=
      ⟨fun h ↦ congr_fun h i, fun hij ↦ funext fun j ↦
        if hji : j = i then hji ▸ hij else hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩
    have hx_eq_flip : (x = bitFlip i y) ↔ (x i = !y i) :=
      ⟨fun h ↦ (congr_fun h i).trans (bitFlip_same i y), fun hij ↦ funext fun j ↦
        if hji : j = i then hji ▸ hij.trans (bitFlip_same i y).symm
        else (hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).trans
          (bitFlip_ne y hji).symm⟩
    cases v <;> cases hxi : x i <;> cases hyi : y i <;>
      simp [pauliXOp_ket, pauliYOp_ket, pauliZOp_ket, inner_smul_right, inner_ket_ket,
        hx_eq_y, hx_eq_flip, hxi, hyi]
  · rw [zero_mul]; push Not at hrest; obtain ⟨j, hj, hne⟩ := hrest
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hxy : x ≠ y := fun h ↦ hne (congr_fun h j)
    have hxflip : x ≠ bitFlip i y := fun h ↦ hne ((congr_fun h j).trans (bitFlip_ne y hj_ne))
    cases v
    · rw [pauliAxisOp_x, pauliXOp_ket, inner_ket_of_ne hxflip]
    · rw [pauliAxisOp_y, pauliYOp_ket, inner_smul_right, inner_ket_of_ne hxflip, mul_zero]
    · rw [pauliAxisOp_z, pauliZOp_ket, inner_smul_right, inner_ket_of_ne hxy, mul_zero]

/-- Entrywise Kronecker-product factorization of `spinSiteMatrix hbar v i` matching
$I^{\otimes (i-1)} \otimes \frac{\hslash}{2}\sigma_v \otimes I^{\otimes (n-i)}$. -/
theorem spinSiteMatrix_apply_eq_prod (hbar : ℝ) (v : SpinAxis) (i : Fin n)
    (x y : Fin n → Bool) :
    spinSiteMatrix hbar v i x y =
      (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : ℂ) else 0) *
        (((hbar / 2 : ℝ) : ℂ) * singleQubitPauliEntry v (x i) (y i)) := by
  rw [spinSiteMatrix_apply, spinSiteOp_apply, inner_smul_right, inner_ket_pauliAxisOp_ket]; ring

private lemma qubitSpace_eq_sum_ket (ψ : QubitSpace n) :
    ψ = ∑ y : Fin n → Bool, ψ.ofLp y • ket y := by
  ext x; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma toEuclideanLin_of_inner_ket (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    (Matrix.of fun x y : Fin n → Bool ↦ ⟪ket x, T (ket y)⟫_ℂ).toEuclideanLin = T := by
  ext ψ x
  have hT : (T ψ).ofLp x = ∑ y : Fin n → Bool, ⟪ket x, T (ket y)⟫_ℂ * ψ.ofLp y := by
    rw [← inner_ket_left x (T ψ)]; conv_lhs => rw [qubitSpace_eq_sum_ket ψ]
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [hT]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Operator-matrix bridge `(spinSiteMatrix hbar v i).toEuclideanLin = spinSiteOp hbar v i`. -/
@[simp]
theorem toEuclideanLin_spinSiteMatrix (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    (spinSiteMatrix hbar v i).toEuclideanLin = spinSiteOp hbar v i :=
  toEuclideanLin_of_inner_ket (spinSiteOp hbar v i)
/-- Matrix-vector multiplication by `spinSiteMatrix hbar v i` implements `spinSiteOp hbar v i`. -/
theorem mulVec_spinSiteMatrix (hbar : ℝ) (v : SpinAxis) (i : Fin n) (ψ : QubitSpace n) :
    spinSiteMatrix hbar v i *ᵥ ψ.ofLp = (spinSiteOp hbar v i ψ).ofLp := by
  rw [← toEuclideanLin_spinSiteMatrix hbar v i]; rfl
/-- Every site spin matrix $S_i^v$ is Hermitian. -/
theorem isHermitian_spinSiteMatrix (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    (spinSiteMatrix hbar v i).IsHermitian := by
  ext x y; simp only [Matrix.conjTranspose_apply, spinSiteMatrix_apply, RCLike.star_def]
  rw [inner_conj_symm, isSymmetric_spinSiteOp hbar v i (ket x) (ket y)]
/-- Every site spin matrix $S_i^v$ has trace zero. -/
@[simp]
theorem trace_spinSiteMatrix (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    (spinSiteMatrix hbar v i).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, spinSiteMatrix_apply_eq_prod, ↓reduceIte, Finset.prod_const_one,
    one_mul]
  cases v
  · exact Finset.sum_eq_zero fun x _ ↦ by cases x i <;> simp
  · exact Finset.sum_eq_zero fun x _ ↦ by cases x i <;> simp
  · have hsum : (∑ x : Fin n → Bool, singleQubitPauliEntry .z (x i) (x i)) = 0 := by
      have heq : ∀ b : Bool, singleQubitPauliEntry .z b b = (bitSpin b : ℂ) := fun b ↦ by
        cases b <;> simp
      simp_rw [heq]
      have hflip : (∑ x : Fin n → Bool, (bitSpin (x i) : ℂ)) =
          -(∑ x : Fin n → Bool, (bitSpin (x i) : ℂ)) := by
        conv_lhs =>
          rw [← Equiv.sum_comp (bitFlipEquiv i) (fun x : Fin n → Bool ↦ (bitSpin (x i) : ℂ))]
        simp only [bitFlipEquiv_apply, bitFlip_same, bitSpin_not, Complex.ofReal_neg,
          Finset.sum_neg_distrib]
      exact CharZero.eq_neg_self_iff.mp hflip
    rw [← Finset.mul_sum, hsum, mul_zero]
/-- Square identity $(S_i^v)^2 = \frac{\hslash^2}{4} I$ for every site spin matrix. -/
theorem spinSiteMatrix_mul_self (hbar : ℝ) (v : SpinAxis) (i : Fin n) :
    spinSiteMatrix hbar v i * spinSiteMatrix hbar v i =
      ((hbar ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  apply Matrix.toEuclideanLin.injective
  have hcomp : spinSiteOp hbar v i ∘ₗ spinSiteOp hbar v i =
      ((hbar ^ 2 / 4 : ℝ) : ℂ) • (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
    ext ψ x
    have hinv : pauliAxisOp v i (pauliAxisOp v i ψ) = ψ :=
      DFunLike.congr_fun (pauliAxisOp_comp_self v i) ψ
    simp only [LinearMap.comp_apply, spinSiteOp_apply, map_smul, hinv, LinearMap.id_apply,
      LinearMap.smul_apply, smul_smul, PiLp.smul_apply, smul_eq_mul]
    congr 1; push_cast; ring
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_spinSiteMatrix, hcomp]; ext ψ x; simp
/-- Site spin matrices on the same axis commute for all sites $i, j$: $[S_i^v, S_j^v] = 0$. -/
theorem commute_spinSiteMatrix_same_axis (hbar : ℝ) (v : SpinAxis) (i j : Fin n) :
    Commute (spinSiteMatrix hbar v i) (spinSiteMatrix hbar v j) := by
  rw [commute_iff_eq, ← sub_eq_zero]; apply Matrix.toEuclideanLin.injective
  have hlie := toEuclideanLin_lie (spinSiteMatrix hbar v i) (spinSiteMatrix hbar v j)
  rw [Ring.lie_def] at hlie
  rw [hlie, map_zero, toEuclideanLin_spinSiteMatrix, toEuclideanLin_spinSiteMatrix,
    spinSiteOp_def, spinSiteOp_def, commutatorOp_smul_left, commutatorOp_smul_right]
  cases v <;> simp
/-- Lie commutator `[spinSiteMatrix hbar u i, spinSiteMatrix hbar v j] = 0` for $i \ne j$. -/
theorem lie_spinSiteMatrix_of_ne (hbar : ℝ) {i j : Fin n} (hij : i ≠ j) (u v : SpinAxis) :
    ⁅spinSiteMatrix hbar u i, spinSiteMatrix hbar v j⁆ = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_lie, map_zero, toEuclideanLin_spinSiteMatrix,
    toEuclideanLin_spinSiteMatrix, commutatorOp_spinSiteOp_of_ne hbar hij u v]
/-- Site spin matrices at distinct sites $i \ne j$ commute across all spatial axes $u, v$. -/
theorem commute_spinSiteMatrix_of_ne (hbar : ℝ) {i j : Fin n} (hij : i ≠ j) (u v : SpinAxis) :
    Commute (spinSiteMatrix hbar u i) (spinSiteMatrix hbar v j) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def]; exact lie_spinSiteMatrix_of_ne hbar hij u v

/-- Magnetization observable $M_v = \frac{1}{n} \sum_{i=1}^n S_i^v$ along axis $v$. -/
noncomputable def magnetizationMatrix (hbar : ℝ) (v : SpinAxis) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n, spinSiteMatrix hbar v i
/-- Definitional formula for `magnetizationMatrix`. -/
lemma magnetizationMatrix_def (hbar : ℝ) (v : SpinAxis) :
    magnetizationMatrix (n := n) hbar v =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n, spinSiteMatrix hbar v i := by rfl
@[simp, grind =]
lemma magnetizationMatrix_apply (hbar : ℝ) (v : SpinAxis) (x y : Fin n → Bool) :
    magnetizationMatrix (n := n) hbar v x y =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, spinSiteMatrix hbar v i x y := by
  simp [magnetizationMatrix_def, Matrix.sum_apply]
/-- For every $n$, `hbar`, and axis $v$, `magnetizationMatrix hbar v` is Hermitian. -/
theorem isHermitian_magnetizationMatrix (hbar : ℝ) (v : SpinAxis) :
    (magnetizationMatrix (n := n) hbar v).IsHermitian := by
  rw [magnetizationMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hstar : star (((n : ℝ)⁻¹ : ℝ) : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hstar]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_spinSiteMatrix hbar v i).eq
/-- Every magnetization matrix $M_v$ has trace zero. -/
@[simp]
theorem trace_magnetizationMatrix (hbar : ℝ) (v : SpinAxis) :
    (magnetizationMatrix (n := n) hbar v).trace = 0 := by
  rw [magnetizationMatrix_def, Matrix.trace_smul, Matrix.trace_sum]; simp
/-- Low-rank magnetization expectation $\mathrm{Tr}(M_v \rho) =
\mathrm{lowRankExpectation}(M_v, V_1, \lambda_0)$. -/
theorem trace_magnetizationMatrix_mul_eq_lowRankExpectation {r : Type*} [Fintype r]
    [DecidableEq r] (hbar : ℝ) (v : SpinAxis)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {V₁ : Matrix (Fin n → Bool) r ℂ} {lam₀ : r → ℝ}
    (h : IsLowRankEigenDecomp ρ V₁ lam₀) :
    (magnetizationMatrix hbar v * ρ).trace =
      lowRankExpectation (magnetizationMatrix hbar v) V₁ lam₀ :=
  h.trace_mul_eq_lowRankExpectation (magnetizationMatrix hbar v)
/-- For $n > 0$, $\mathrm{Tr}(M_z |0\dots 0\rangle\langle 0\dots 0|) = \frac{\hslash}{2}$. -/
theorem trace_magnetizationMatrix_z_ferromagnetic (hn : 0 < n) (hbar : ℝ) :
    (magnetizationMatrix (n := n) hbar .z *
        pureStateDensity (ket (fun _ : Fin n ↦ false))).trace =
      ((hbar / 2 : ℝ) : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set z₀ : Fin n → Bool := fun _ ↦ false
  rw [magnetizationMatrix_def, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul,
    Matrix.trace_sum, smul_eq_mul]
  have hsite : ∀ i : Fin n,
      (spinSiteMatrix hbar .z i * pureStateDensity (ket z₀)).trace =
        ((hbar / 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Matrix.trace]
    have hdiag : ∀ x : Fin n → Bool,
        (spinSiteMatrix hbar .z i * pureStateDensity (ket z₀)) x x =
          if x = z₀ then spinSiteMatrix hbar .z i z₀ z₀ else 0 := fun x ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
      · by_cases hx : x = z₀ <;> simp [hx]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [spinSiteMatrix_apply, spinSiteOp_apply, pauliAxisOp_z, pauliZOp_ket,
      inner_smul_right, inner_smul_right, inner_ket_self]; simp [z₀]
  simp_rw [hsite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  exact inv_mul_cancel_left₀ hn_ne _

end SpinOperators

/-! ### 3. Two-Spin Reduced Density Matrix $R_{kl}$ via Partial Trace -/

section TwoSpinPartialTrace

variable {n : ℕ}

/-- Coordinate update setting site $k$ to `ab.1` and site $l$ to `ab.2`. -/
def twoSiteUpdate (k l : Fin n) (x : Fin n → Bool) (ab : Bool × Bool) : Fin n → Bool :=
  Function.update (Function.update x k ab.1) l ab.2
/-- Definitional formula for `twoSiteUpdate`. -/
lemma twoSiteUpdate_def (k l : Fin n) (x : Fin n → Bool) (ab : Bool × Bool) :
    twoSiteUpdate k l x ab = Function.update (Function.update x k ab.1) l ab.2 := by rfl
@[simp, grind =]
lemma twoSiteUpdate_apply (k l : Fin n) (x : Fin n → Bool) (ab : Bool × Bool) (i : Fin n) :
    twoSiteUpdate k l x ab i = if i = l then ab.2 else if i = k then ab.1 else x i := by
  simp [twoSiteUpdate_def, Function.update_apply]
@[simp]
lemma twoSiteUpdate_twoSiteUpdate (k l : Fin n) (x : Fin n → Bool) (ab ab' : Bool × Bool) :
    twoSiteUpdate k l (twoSiteUpdate k l x ab) ab' = twoSiteUpdate k l x ab' := by
  ext i; by_cases hil : i = l <;> by_cases hik : i = k <;> simp [hil, hik]
lemma twoSiteUpdate_self_of_eq {k l : Fin n} {x : Fin n → Bool} {ab : Bool × Bool}
    (hk : x k = ab.1) (hl : x l = ab.2) : twoSiteUpdate k l x ab = x := by
  ext i; by_cases hil : i = l
  · subst hil; simp [hl]
  · by_cases hik : i = k
    · subst hik; simp [hil, hk]
    · simp [hil, hik]

/-- Two-spin reduced density matrix $R_{kl} = \mathrm{Tr}_{i \ne k, l}(\rho)$. -/
def twoSitePartialTrace (k l : Fin n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun ab ab' ↦
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = ab.1 ∧ x l = ab.2),
      ρ x (twoSiteUpdate k l x ab')
/-- Definitional formula for `twoSitePartialTrace`. -/
lemma twoSitePartialTrace_def (k l : Fin n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    twoSitePartialTrace k l ρ =
      Matrix.of fun ab ab' ↦
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = ab.1 ∧ x l = ab.2),
          ρ x (twoSiteUpdate k l x ab') := by rfl
@[simp, grind =]
lemma twoSitePartialTrace_apply (k l : Fin n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ab ab' : Bool × Bool) :
    twoSitePartialTrace k l ρ ab ab' =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = ab.1 ∧ x l = ab.2),
        ρ x (twoSiteUpdate k l x ab') := by rfl

/-- Canonical equivalence between spin configurations on `{k, l}` (with `k ≠ l`) and
`Bool × Bool`. -/
def twoSiteConfigEquiv {k l : Fin n} (hkl : k ≠ l) :
    (↥({k, l} : Finset (Fin n)) → Bool) ≃ Bool × Bool where
  toFun σ := (σ ⟨k, by simp⟩, σ ⟨l, by simp⟩)
  invFun ab i := if i.1 = k then ab.1 else ab.2
  left_inv σ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp
    · simp [hkl.symm]
  right_inv ab := by ext <;> simp [hkl.symm]
/-- Definitional formula for `twoSiteConfigEquiv`. -/
lemma twoSiteConfigEquiv_def {k l : Fin n} (hkl : k ≠ l) :
    twoSiteConfigEquiv hkl =
      { toFun := fun σ ↦ (σ ⟨k, by simp⟩, σ ⟨l, by simp⟩)
        invFun := fun ab i ↦ if i.1 = k then ab.1 else ab.2
        left_inv := fun σ ↦ by
          ext ⟨i, hi⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [hkl.symm]
        right_inv := fun ab ↦ by ext <;> simp [hkl.symm] } := by rfl
@[simp, grind =]
lemma twoSiteConfigEquiv_apply {k l : Fin n} (hkl : k ≠ l)
    (σ : ↥({k, l} : Finset (Fin n)) → Bool) :
    twoSiteConfigEquiv hkl σ = (σ ⟨k, by simp⟩, σ ⟨l, by simp⟩) := by rfl
@[simp, grind =]
lemma twoSiteConfigEquiv_symm_apply {k l : Fin n} (hkl : k ≠ l) (ab : Bool × Bool)
    (i : ↥({k, l} : Finset (Fin n))) :
    (twoSiteConfigEquiv hkl).symm ab i = if i.1 = k then ab.1 else ab.2 := by rfl

/-- Canonical equivalence between spin configurations `Fin n → Bool` and configurations on
`Finset.univ : Finset (Fin n)`. -/
def fullSpinConfigEquiv (n : ℕ) :
    (Fin n → Bool) ≃ (↥(Finset.univ : Finset (Fin n)) → Bool) where
  toFun x i := x i.1
  invFun σ i := σ ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Definitional formula for `fullSpinConfigEquiv`. -/
lemma fullSpinConfigEquiv_def (n : ℕ) :
    fullSpinConfigEquiv n =
      { toFun := fun x i ↦ x i.1
        invFun := fun σ i ↦ σ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl
@[simp, grind =]
lemma fullSpinConfigEquiv_apply (n : ℕ) (x : Fin n → Bool)
    (i : ↥(Finset.univ : Finset (Fin n))) :
    fullSpinConfigEquiv n x i = x i.1 := by rfl
@[simp, grind =]
lemma fullSpinConfigEquiv_symm_apply (n : ℕ)
    (σ : ↥(Finset.univ : Finset (Fin n)) → Bool) (i : Fin n) :
    (fullSpinConfigEquiv n).symm σ i = σ ⟨i, Finset.mem_univ i⟩ := by rfl

/-- Canonical bridge identifying `twoSitePartialTrace k l ρ` with `TauCeti.QuantumSpin.partialTrace`
under `twoSiteConfigEquiv` and `fullSpinConfigEquiv`. -/
theorem twoSitePartialTrace_eq_quantumSpin_partialTrace {k l : Fin n} (hkl : k ≠ l)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    twoSitePartialTrace k l ρ =
      Matrix.reindex (twoSiteConfigEquiv hkl) (twoSiteConfigEquiv hkl)
        (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ {k, l})
          (Matrix.reindex (fullSpinConfigEquiv n) (fullSpinConfigEquiv n) ρ)) := by
  ext ab ab'
  rw [twoSitePartialTrace_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    TauCeti.QuantumSpin.partialTrace_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  let f : (Fin n → Bool) →
      ({i : ↥(Finset.univ : Finset (Fin n)) // (i : Fin n) ∉ ({k, l} : Finset (Fin n))} →
        Bool) :=
    fun x j ↦ x j.1.1
  refine Finset.sum_nbij f ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx₁ hx₂
    ext m
    by_cases hmk : m = k
    · subst hmk; exact hx₁.1.trans hx₂.1.symm
    · by_cases hml : m = l
      · subst hml; exact hx₁.2.trans hx₂.2.symm
      · have hm : (⟨m, Finset.mem_univ m⟩ : ↥(Finset.univ : Finset (Fin n))).1 ∉
            ({k, l} : Finset (Fin n)) := by simp [hmk, hml]
        exact congr_fun heq ⟨⟨m, Finset.mem_univ m⟩, hm⟩
  · intro ζ _
    refine ⟨fun m ↦ if hm : m = k then ab.1 else if hm' : m = l then ab.2 else
        ζ ⟨⟨m, Finset.mem_univ m⟩, by simp [hm, hm']⟩, ?_, ?_⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      exact ⟨by simp, by simp [hkl.symm]⟩
    · ext j
      have hj_ne : j.1.1 ≠ k ∧ j.1.1 ≠ l := by
        have hmem := j.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact hmem
      simp [f, hj_ne.1, hj_ne.2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    congr 1
    · ext m
      rw [fullSpinConfigEquiv_symm_apply]
      by_cases hm : m ∈ ({k, l} : Finset (Fin n))
      · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hm]
        dsimp only
        rw [twoSiteConfigEquiv_symm_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · simp [hx.1]
        · simp [hkl.symm, hx.2]
      · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hm]
    · ext m
      rw [fullSpinConfigEquiv_symm_apply]
      by_cases hm : m ∈ ({k, l} : Finset (Fin n))
      · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hm]
        dsimp only
        rw [twoSiteConfigEquiv_symm_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · simp [hkl]
        · simp [hkl.symm]
      · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [f, hm.1, hm.2]

/-- Sparse computational-basis observable extracting entry $(ab, ab')$ of $R_{kl}$. -/
def twoSiteBasisObservable (k l : Fin n) (ab ab' : Bool × Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    if x k = ab.1 ∧ x l = ab.2 ∧ y = twoSiteUpdate k l x ab' then 1 else 0
/-- Definitional formula for `twoSiteBasisObservable`. -/
lemma twoSiteBasisObservable_def (k l : Fin n) (ab ab' : Bool × Bool) :
    twoSiteBasisObservable k l ab ab' =
      Matrix.of fun y x ↦
        if x k = ab.1 ∧ x l = ab.2 ∧ y = twoSiteUpdate k l x ab' then 1 else 0 := by rfl
@[simp, grind =]
lemma twoSiteBasisObservable_apply (k l : Fin n) (ab ab' : Bool × Bool) (y x : Fin n → Bool) :
    twoSiteBasisObservable k l ab ab' y x =
      if x k = ab.1 ∧ x l = ab.2 ∧ y = twoSiteUpdate k l x ab' then 1 else 0 := by rfl
/-- Tensor characterization of `twoSiteBasisObservable` for distinct sites $k \ne l$. -/
theorem twoSiteBasisObservable_apply_of_ne {k l : Fin n} (hkl : k ≠ l)
    (ab ab' : Bool × Bool) (y x : Fin n → Bool) :
    twoSiteBasisObservable k l ab ab' y x =
      if x k = ab.1 ∧ x l = ab.2 ∧ y k = ab'.1 ∧ y l = ab'.2 ∧
          ∀ i : Fin n, i ≠ k → i ≠ l → y i = x i
      then 1 else 0 := by
  rw [twoSiteBasisObservable_apply]; congr 1
  refine propext ⟨fun ⟨hxk, hxl, hy⟩ ↦ ⟨hxk, hxl, by simp [hy, hkl], by simp [hy],
    fun i hik hil ↦ by simp [hy, hil, hik]⟩, fun ⟨hxk, hxl, hyk, hyl, hrest⟩ ↦ ⟨hxk, hxl, ?_⟩⟩
  ext i; by_cases hil : i = l
  · subst hil; simp [hyl]
  · by_cases hik : i = k
    · subst hik; simp [hil, hyk]
    · simp [hil, hik, hrest i hik hil]
/-- For distinct sites $k \ne l$, `twoSiteBasisObservable k l ab ab'` has exactly $2^{n - 2}$
nonzero entries. -/
theorem card_support_twoSiteBasisObservable {k l : Fin n} (hkl : k ≠ l) (ab ab' : Bool × Bool) :
    (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      twoSiteBasisObservable k l ab ab' p.1 p.2 ≠ 0).card = 2 ^ (n - 2) := by
  have hcard :
      (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦
        twoSiteBasisObservable k l ab ab' p.1 p.2 ≠ 0).card =
        (Finset.univ : Finset ({i : Fin n // i ≠ k ∧ i ≠ l} → Bool)).card := by
    refine Finset.card_bij (fun p _ ↦ fun i : {i : Fin n // i ≠ k ∧ i ≠ l} ↦ p.2 i.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoSiteBasisObservable_apply,
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := by
        ext m
        by_cases hmk : m = k
        · subst hmk; exact hp₁.1.trans hp₂.1.symm
        · by_cases hml : m = l
          · subst hml; exact hp₁.2.1.trans hp₂.2.1.symm
          · exact congr_fun heq ⟨m, hmk, hml⟩
      exact Prod.ext (hp₁.2.2.trans (h2 ▸ hp₂.2.2.symm)) h2
    · intro f _
      let x : Fin n → Bool := fun m ↦
        if hm : m = k then ab.1 else if hm' : m = l then ab.2 else f ⟨m, hm, hm'⟩
      refine ⟨(twoSiteUpdate k l x ab', x), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoSiteBasisObservable_apply,
          ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
        exact ⟨by simp [x], by simp [x, hkl.symm], trivial⟩
      · ext i
        simp [x, i.2.1, i.2.2]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hequiv : {i : Fin n // i ≠ k ∧ i ≠ l} ≃ {i : Fin n // ¬ (i = k ∨ i = l)} :=
    Equiv.subtypeEquivRight fun _ ↦ not_or.symm
  rw [Fintype.card_congr hequiv, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne hkl, Fintype.card_fin]
/-- Each of the 16 entries of $R_{kl}$ equals $\mathrm{Tr}(A^{(k, l)}_{ab, ab'} \rho)$. -/
theorem twoSitePartialTrace_eq_trace_mul (k l : Fin n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ab ab' : Bool × Bool) :
    twoSitePartialTrace k l ρ ab ab' = (twoSiteBasisObservable k l ab ab' * ρ).trace := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, twoSiteBasisObservable_apply]
  rw [Finset.sum_comm, twoSitePartialTrace_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (twoSiteUpdate k l x ab')]
  · by_cases hx : x k = ab.1 ∧ x l = ab.2 <;> simp [hx]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- Low-rank computation formula for the 16 entries of $R_{kl}$. -/
theorem twoSitePartialTrace_eq_lowRankExpectation {r : Type*} [Fintype r] [DecidableEq r]
    (k l : Fin n) {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {V₁ : Matrix (Fin n → Bool) r ℂ} {lam₀ : r → ℝ}
    (h : IsLowRankEigenDecomp ρ V₁ lam₀) (ab ab' : Bool × Bool) :
    twoSitePartialTrace k l ρ ab ab' =
      lowRankExpectation (twoSiteBasisObservable k l ab ab') V₁ lam₀ := by
  rw [twoSitePartialTrace_eq_trace_mul, h.trace_mul_eq_lowRankExpectation]
/-- Two-spin partial trace preserves trace: $\mathrm{Tr}(R_{kl}) = \mathrm{Tr}(\rho)$. -/
@[simp]
theorem trace_twoSitePartialTrace (k l : Fin n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (twoSitePartialTrace k l ρ).trace = ρ.trace := by
  rw [Matrix.trace, Matrix.trace]; simp only [Matrix.diag_apply, twoSitePartialTrace_apply]
  calc
    (∑ ab : Bool × Bool,
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = ab.1 ∧ x l = ab.2),
          ρ x (twoSiteUpdate k l x ab))
      = ∑ ab : Bool × Bool, ∑ x : Fin n → Bool, if (x k, x l) = ab then ρ x x else 0 := by
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x k = ab.1 ∧ x l = ab.2
        · have hab : (x k, x l) = ab := Prod.ext hx.1 hx.2
          rw [twoSiteUpdate_self_of_eq hx.1 hx.2, ← hab]; simp [hx]
        · have hnab : (x k, x l) ≠ ab := fun h ↦ hx ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
          simp [hx, hnab]
    _ = ∑ x : Fin n → Bool, ρ x x := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ by simp
/-- Principal-submatrix Kraus decomposition of `twoSitePartialTrace k l ρ` when $k \ne l$. -/
theorem twoSitePartialTrace_eq_sum_submatrix {k l : Fin n} (hkl : k ≠ l)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    twoSitePartialTrace k l ρ =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ z k = false ∧ z l = false),
        ρ.submatrix (twoSiteUpdate k l z) (twoSiteUpdate k l z) := by
  ext ab ab'; rw [twoSitePartialTrace_apply, Matrix.sum_apply]; simp only [Matrix.submatrix_apply]
  symm; refine Finset.sum_nbij (fun z ↦ twoSiteUpdate k l z ab) ?_ ?_ ?_ ?_
  · intro z _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp [hkl], by simp⟩
  · intro z₁ hz₁ z₂ hz₂ heq; dsimp only at heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hz₁ hz₂
    have h1 := twoSiteUpdate_self_of_eq (ab := (false, false)) hz₁.1 hz₁.2
    have h2 := twoSiteUpdate_self_of_eq (ab := (false, false)) hz₂.1 hz₂.2
    calc
      z₁ = twoSiteUpdate k l (twoSiteUpdate k l z₁ ab) (false, false) := by
        rw [twoSiteUpdate_twoSiteUpdate, h1]
      _ = twoSiteUpdate k l (twoSiteUpdate k l z₂ ab) (false, false) := by rw [heq]
      _ = z₂ := by rw [twoSiteUpdate_twoSiteUpdate, h2]
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨twoSiteUpdate k l x (false, false), ⟨by simp [hkl], by simp⟩, ?_⟩
    dsimp only; rw [twoSiteUpdate_twoSiteUpdate]; exact twoSiteUpdate_self_of_eq hx.1 hx.2
  · intro z _; rw [twoSiteUpdate_twoSiteUpdate]
/-- For distinct sites $k \ne l$, `twoSitePartialTrace k l` preserves Hermiticity. -/
theorem isHermitian_twoSitePartialTrace {k l : Fin n} (hkl : k ≠ l)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (twoSitePartialTrace k l ρ).IsHermitian := by
  rw [twoSitePartialTrace_eq_sum_submatrix hkl, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun z _ ↦ (hρ.submatrix (twoSiteUpdate k l z)).eq
/-- For distinct sites $k \ne l$, `twoSitePartialTrace k l` preserves positive semidefiniteness. -/
theorem posSemidef_twoSitePartialTrace {k l : Fin n} (hkl : k ≠ l)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (twoSitePartialTrace k l ρ).PosSemidef := by
  rw [twoSitePartialTrace_eq_sum_submatrix hkl]
  exact Matrix.posSemidef_sum _ fun z _ ↦ hρ.submatrix (twoSiteUpdate k l z)
/-- For distinct sites $k \ne l$, `twoSitePartialTrace k l` preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_twoSitePartialTrace {k l : Fin n} (hkl : k ≠ l)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (twoSitePartialTrace k l ρ) := by
  rw [isDensityMatrix_iff]
  exact ⟨posSemidef_twoSitePartialTrace hkl hρ.posSemidef,
    (trace_twoSitePartialTrace k l ρ).trans hρ.trace_eq_one⟩

end TwoSpinPartialTrace

/-! ### 4. Heisenberg + DMI + Zeeman Spin Hamiltonian -/

section SpinHamiltonian

variable {n : ℕ}

/-- Heisenberg two-site spin dot-product matrix $\mathbf{S}_i \cdot \mathbf{S}_j$. -/
noncomputable def spinDotMatrix (hbar : ℝ) (i j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ v : SpinAxis, spinSiteMatrix hbar v i * spinSiteMatrix hbar v j
/-- Definitional formula for `spinDotMatrix`. -/
lemma spinDotMatrix_def (hbar : ℝ) (i j : Fin n) :
    spinDotMatrix hbar i j = ∑ v : SpinAxis, spinSiteMatrix hbar v i * spinSiteMatrix hbar v j := by
  rfl
@[simp, grind =]
lemma spinDotMatrix_apply (hbar : ℝ) (i j : Fin n) (x y : Fin n → Bool) :
    spinDotMatrix hbar i j x y =
      ∑ v : SpinAxis, (spinSiteMatrix hbar v i * spinSiteMatrix hbar v j) x y := by
  simp [spinDotMatrix_def, Matrix.sum_apply]
/-- Symmetry $\mathbf{S}_i \cdot \mathbf{S}_j = \mathbf{S}_j \cdot \mathbf{S}_i$. -/
theorem spinDotMatrix_comm (hbar : ℝ) (i j : Fin n) :
    spinDotMatrix hbar i j = spinDotMatrix hbar j i := by
  rw [spinDotMatrix_def, spinDotMatrix_def]
  exact Finset.sum_congr rfl fun v _ ↦ (commute_spinSiteMatrix_same_axis hbar v i j).eq
/-- Conjugate transpose $(\mathbf{S}_i \cdot \mathbf{S}_j)^{\mathrm{H}} = \mathbf{S}_j \cdot
\mathbf{S}_i$. -/
theorem conjTranspose_spinDotMatrix (hbar : ℝ) (i j : Fin n) :
    (spinDotMatrix hbar i j)ᴴ = spinDotMatrix hbar j i := by
  rw [spinDotMatrix_def, spinDotMatrix_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.conjTranspose_mul, (isHermitian_spinSiteMatrix hbar v j).eq,
    (isHermitian_spinSiteMatrix hbar v i).eq]
/-- Every Heisenberg spin dot-product matrix $\mathbf{S}_i \cdot \mathbf{S}_j$ is Hermitian. -/
theorem isHermitian_spinDotMatrix (hbar : ℝ) (i j : Fin n) :
    (spinDotMatrix hbar i j).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_spinDotMatrix, spinDotMatrix_comm]
/-- Casimir identity $\mathbf{S}_i \cdot \mathbf{S}_i = \frac{3\hslash^2}{4} I$. -/
theorem spinDotMatrix_same (hbar : ℝ) (i : Fin n) :
    spinDotMatrix hbar i i =
      ((3 * hbar ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [spinDotMatrix_def, SpinAxis.sum_univ, spinSiteMatrix_mul_self, spinSiteMatrix_mul_self,
    spinSiteMatrix_mul_self, ← add_smul, ← add_smul]
  congr 1; push_cast; ring
/-- Normalized Casimir identity $\frac{2}{\hslash^2}(\mathbf{S}_i \cdot \mathbf{S}_i) =
\frac{3}{2}I$ when $\hslash \ne 0$. -/
theorem two_div_sq_smul_spinDotMatrix_same {hbar : ℝ} (hhbar : hbar ≠ 0) (i : Fin n) :
    ((2 / hbar ^ 2 : ℝ) : ℂ) • spinDotMatrix hbar i i =
      ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have hsq : hbar ^ 2 ≠ 0 := pow_ne_zero 2 hhbar
  rw [spinDotMatrix_same, smul_smul]; congr 1
  have hreal : (2 / hbar ^ 2) * (3 * hbar ^ 2 / 4) = (3 / 2 : ℝ) := by field_simp [hsq]; ring
  exact_mod_cast hreal

/-- $v$-component $(\mathbf{S}_i \times \mathbf{S}_j)_v$ of the quantum spin cross product. -/
noncomputable def spinCrossMatrix (hbar : ℝ) (i j : Fin n) (v : SpinAxis) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  match v with
  | .x => spinSiteMatrix hbar .y i * spinSiteMatrix hbar .z j -
      spinSiteMatrix hbar .z i * spinSiteMatrix hbar .y j
  | .y => spinSiteMatrix hbar .z i * spinSiteMatrix hbar .x j -
      spinSiteMatrix hbar .x i * spinSiteMatrix hbar .z j
  | .z => spinSiteMatrix hbar .x i * spinSiteMatrix hbar .y j -
      spinSiteMatrix hbar .y i * spinSiteMatrix hbar .x j
/-- Definitional formula for `spinCrossMatrix`. -/
lemma spinCrossMatrix_def (hbar : ℝ) (i j : Fin n) (v : SpinAxis) :
    spinCrossMatrix hbar i j v =
      match v with
      | .x => spinSiteMatrix hbar .y i * spinSiteMatrix hbar .z j -
          spinSiteMatrix hbar .z i * spinSiteMatrix hbar .y j
      | .y => spinSiteMatrix hbar .z i * spinSiteMatrix hbar .x j -
          spinSiteMatrix hbar .x i * spinSiteMatrix hbar .z j
      | .z => spinSiteMatrix hbar .x i * spinSiteMatrix hbar .y j -
          spinSiteMatrix hbar .y i * spinSiteMatrix hbar .x j := by rfl
@[simp, grind =]
lemma spinCrossMatrix_x (hbar : ℝ) (i j : Fin n) :
    spinCrossMatrix hbar i j .x =
      spinSiteMatrix hbar .y i * spinSiteMatrix hbar .z j -
        spinSiteMatrix hbar .z i * spinSiteMatrix hbar .y j := by rfl
@[simp, grind =]
lemma spinCrossMatrix_y (hbar : ℝ) (i j : Fin n) :
    spinCrossMatrix hbar i j .y =
      spinSiteMatrix hbar .z i * spinSiteMatrix hbar .x j -
        spinSiteMatrix hbar .x i * spinSiteMatrix hbar .z j := by rfl
@[simp, grind =]
lemma spinCrossMatrix_z (hbar : ℝ) (i j : Fin n) :
    spinCrossMatrix hbar i j .z =
      spinSiteMatrix hbar .x i * spinSiteMatrix hbar .y j -
        spinSiteMatrix hbar .y i * spinSiteMatrix hbar .x j := by rfl
/-- Conjugate transpose $((\mathbf{S}_i \times \mathbf{S}_j)_v)^{\mathrm{H}} =
-(\mathbf{S}_j \times \mathbf{S}_i)_v$. -/
theorem conjTranspose_spinCrossMatrix (hbar : ℝ) (i j : Fin n) (v : SpinAxis) :
    (spinCrossMatrix hbar i j v)ᴴ = -spinCrossMatrix hbar j i v := by
  cases v <;>
    simp only [spinCrossMatrix_x, spinCrossMatrix_y, spinCrossMatrix_z, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, (isHermitian_spinSiteMatrix _ _ _).eq, neg_sub]

/-- Heterogeneous Heisenberg + DMI + Zeeman spin Hamiltonian. -/
noncomputable def spinHamiltonian (hbar : ℝ) (J : Fin n → Fin n → ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 / hbar ^ 2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) • spinDotMatrix hbar i j +
    ((2 / hbar ^ 2 : ℝ) : ℂ) •
      ∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis, (d i j v : ℂ) • spinCrossMatrix hbar i j v -
    (mu : ℂ) • ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i
/-- Definitional formula for `spinHamiltonian`. -/
lemma spinHamiltonian_def (hbar : ℝ) (J : Fin n → Fin n → ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) :
    spinHamiltonian hbar J d mu b =
      ((2 / hbar ^ 2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) • spinDotMatrix hbar i j +
        ((2 / hbar ^ 2 : ℝ) : ℂ) •
          ∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis, (d i j v : ℂ) • spinCrossMatrix hbar i j v -
        (mu : ℂ) • ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i := by rfl
@[simp, grind =]
lemma spinHamiltonian_apply (hbar : ℝ) (J : Fin n → Fin n → ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) (x y : Fin n → Bool) :
    spinHamiltonian hbar J d mu b x y =
      ((2 / hbar ^ 2 : ℝ) : ℂ) *
          (∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) * spinDotMatrix hbar i j x y) +
        ((2 / hbar ^ 2 : ℝ) : ℂ) *
          (∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis,
            (d i j v : ℂ) * spinCrossMatrix hbar i j v x y) -
        (mu : ℂ) * ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) * spinSiteMatrix hbar v i x y := by
  simp [spinHamiltonian_def, Matrix.sum_apply]

/-- Uniform-coupling Heisenberg + DMI + Zeeman spin Hamiltonian. -/
noncomputable def uniformSpinHamiltonian (hbar J : ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 * J / hbar ^ 2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ j : Fin n, spinDotMatrix hbar i j +
    ((2 / hbar ^ 2 : ℝ) : ℂ) •
      ∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis, (d i j v : ℂ) • spinCrossMatrix hbar i j v -
    (mu : ℂ) • ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i
/-- Definitional formula for `uniformSpinHamiltonian`. -/
lemma uniformSpinHamiltonian_def (hbar J : ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) :
    uniformSpinHamiltonian (n := n) hbar J d mu b =
      ((2 * J / hbar ^ 2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ j : Fin n, spinDotMatrix hbar i j +
        ((2 / hbar ^ 2 : ℝ) : ℂ) •
          ∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis, (d i j v : ℂ) • spinCrossMatrix hbar i j v -
        (mu : ℂ) • ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i := by rfl
@[simp, grind =]
lemma uniformSpinHamiltonian_apply (hbar J : ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) (x y : Fin n → Bool) :
    uniformSpinHamiltonian (n := n) hbar J d mu b x y =
      ((2 * J / hbar ^ 2 : ℝ) : ℂ) * (∑ i : Fin n, ∑ j : Fin n, spinDotMatrix hbar i j x y) +
        ((2 / hbar ^ 2 : ℝ) : ℂ) *
          (∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis,
            (d i j v : ℂ) * spinCrossMatrix hbar i j v x y) -
        (mu : ℂ) * ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) * spinSiteMatrix hbar v i x y := by
  simp [uniformSpinHamiltonian_def, Matrix.sum_apply]
/-- `uniformSpinHamiltonian` is the constant-coupling specialization `J_{ij} = J`. -/
theorem uniformSpinHamiltonian_eq_spinHamiltonian (hbar J : ℝ)
    (d : Fin n → Fin n → SpinAxis → ℝ) (mu : ℝ) (b : SpinAxis → ℝ) :
    uniformSpinHamiltonian (n := n) hbar J d mu b =
      spinHamiltonian hbar (fun _ _ ↦ J) d mu b := by
  rw [uniformSpinHamiltonian_def, spinHamiltonian_def]; congr 2
  simp_rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
/-- Whenever $\mathbf{d}_{ij} = -\mathbf{d}_{ji}$, `spinHamiltonian hbar J d mu b` is Hermitian. -/
theorem isHermitian_spinHamiltonian (hbar : ℝ) (J : Fin n → Fin n → ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd : ∀ i j v, d i j v = -d j i v)
    (mu : ℝ) (b : SpinAxis → ℝ) :
    (spinHamiltonian hbar J d mu b).IsHermitian := by
  have hstar_pre : star ((2 / hbar ^ 2 : ℝ) : ℂ) = ((2 / hbar ^ 2 : ℝ) : ℂ) := by simp
  have hstar_mu : star (mu : ℂ) = (mu : ℂ) := by simp
  have hheis : (∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) • spinDotMatrix hbar i j)ᴴ =
      ∑ i : Fin n, ∑ j : Fin n, (J i j : ℂ) • spinDotMatrix hbar i j := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, (isHermitian_spinDotMatrix hbar _ _).eq]
  have hdmi : (∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis,
        (d i j v : ℂ) • spinCrossMatrix hbar i j v)ᴴ =
      ∑ i : Fin n, ∑ j : Fin n, ∑ v : SpinAxis, (d i j v : ℂ) • spinCrossMatrix hbar i j v := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, conjTranspose_spinCrossMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hd j i v, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
  have hzee : (∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i)ᴴ =
      ∑ i : Fin n, ∑ v : SpinAxis, (b v : ℂ) • spinSiteMatrix hbar v i := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, (isHermitian_spinSiteMatrix hbar _ _).eq]
  rw [spinHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    hstar_pre, hstar_mu, hheis, hdmi, hzee]
/-- Whenever $\mathbf{d}_{ij} = -\mathbf{d}_{ji}$, `uniformSpinHamiltonian` is Hermitian. -/
theorem isHermitian_uniformSpinHamiltonian (hbar J : ℝ)
    {d : Fin n → Fin n → SpinAxis → ℝ} (hd : ∀ i j v, d i j v = -d j i v)
    (mu : ℝ) (b : SpinAxis → ℝ) :
    (uniformSpinHamiltonian (n := n) hbar J d mu b).IsHermitian := by
  rw [uniformSpinHamiltonian_eq_spinHamiltonian]
  exact isHermitian_spinHamiltonian hbar (fun _ _ ↦ J) hd mu b
/-- Pure-state time-rescaling equivalence from q-LL to q-LLG under `uniformSpinHamiltonian`. -/
theorem to_isQLLGSolution_uniformSpinHamiltonian_of_isPureDensityMatrix
    {hbar kappa J mu : ℝ} {d : Fin n → Fin n → SpinAxis → ℝ} {b : SpinAxis → ℝ}
    {ρ₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {ρ : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hhbar : hbar ≠ 0) (hd : ∀ i j v, d i j v = -d j i v) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hρ : IsQLLSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b) ρ₀ ρ) :
    IsQLLGSolution hbar kappa (uniformSpinHamiltonian hbar J d mu b) ρ₀
      (fun t ↦ ρ (t / (1 + kappa ^ 2)))
      (fun t ↦ ((1 + kappa ^ 2)⁻¹ : ℝ) •
        qLLRHS hbar kappa (uniformSpinHamiltonian hbar J d mu b)
          (ρ (t / (1 + kappa ^ 2)))) :=
  hρ.to_isQLLGSolution_of_isPureDensityMatrix hhbar
    (isHermitian_uniformSpinHamiltonian hbar J hd mu b) hρ₀

/-- Bohr magneton physical constant $\mu_B = 5.8 \times 10^{-2}\,\mathrm{meV/T}$. -/
def bohrMagneton : ℝ := 5.8e-2
/-- Definitional formula for `bohrMagneton`. -/
lemma bohrMagneton_def : bohrMagneton = 5.8e-2 := by rfl

/-- Electron Landé $g$-factor $g = 2$. -/
def landeGFactor : ℝ := 2
/-- Definitional formula for `landeGFactor`. -/
lemma landeGFactor_def : landeGFactor = 2 := by rfl

/-- Gyromagnetic constant $\mu = -\frac{\mu_B g}{\hslash}$. -/
noncomputable def gyromagneticConstant (muB g hbar : ℝ) : ℝ := -(muB * g) / hbar
/-- Definitional formula for `gyromagneticConstant`. -/
lemma gyromagneticConstant_def (muB g hbar : ℝ) :
    gyromagneticConstant muB g hbar = -(muB * g) / hbar := by rfl

/-- Benchmark evaluation $\mu = -0.116 / \hslash$ at $\mu_B = 5.8 \times 10^{-2}$ and $g = 2$. -/
theorem gyromagneticConstant_benchmark (hbar : ℝ) :
    gyromagneticConstant bohrMagneton landeGFactor hbar = -(0.116 : ℝ) / hbar := by
  rw [gyromagneticConstant_def, bohrMagneton_def, landeGFactor_def]
  norm_num

end SpinHamiltonian

end Papers.arxiv_2508_21200
