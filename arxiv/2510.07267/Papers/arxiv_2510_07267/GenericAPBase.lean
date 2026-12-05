module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.Defs
public import PaperLib.Analysis.Analytic.ZeroSet
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Data.Finset.NoncommProd

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Multiset.MapFold
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Spectral Analyticity and Qubit Tensor Operators for Generic AP Absence

Provides the shared multi-qubit tensor/site/edge/field/product operator API, Hadamard unitary
conjugation lemmas, symmetric-polynomial trace representations of `noThreeAPProd` and
`noRepeatedEigProd`, Mityagin analytic zero-set criteria for affine Hermitian families, and
existence of $\mathbb{Z}$-linearly independent real tuples for `arXiv:2510.07267v1`.

## Main declarations

- `isHermitian_sum`, `isHermitian_smul_real`, `isHermitian_affine`: Hermiticity closure helpers
  for real-linear combinations and affine families.
- `Papers.arxiv_2510_07267.qubitTensorProd`, `Papers.arxiv_2510_07267.qubitTensorPow`,
  `Papers.arxiv_2510_07267.qubitSiteOp`, `Papers.arxiv_2510_07267.hadamardMat`,
  `Papers.arxiv_2510_07267.hadamardUnitary`, `Papers.arxiv_2510_07267.qubitSiteProd`,
  `Papers.arxiv_2510_07267.qubitEdgeOp`, `Papers.arxiv_2510_07267.qubitFieldSum`,
  `Papers.arxiv_2510_07267.pauliXProdSum`: multi-qubit operator constructions and spectral
  evaluations.
- `Papers.arxiv_2510_07267.noThreeAPProd`, `Papers.arxiv_2510_07267.noRepeatedEigProd`,
  `Papers.arxiv_2510_07267.analyticOnNhd_noThreeAPProd_affine`,
  `Papers.arxiv_2510_07267.analyticOnNhd_noRepeatedEigProd_affine`: real-analyticity of the
  3-AP and repeated-eigenvalue discriminants on affine Hermitian families.
- `Papers.arxiv_2510_07267.exists_pos_scale_ap3_ne_zero`,
  `Papers.arxiv_2510_07267.exists_pos_scale_ap3_and_simple_ne_zero`,
  `Papers.arxiv_2510_07267.measure_zero_hasMultisetAP_of_affine`,
  `Papers.arxiv_2510_07267.measure_zero_hasMultisetAP_or_not_simple_of_affine`: zero-eigenvalue
  rescaling and Lebesgue measure-zero criteria.
- `Papers.arxiv_2510_07267.exists_zLinearIndependent_real`,
  `Papers.arxiv_2510_07267.exists_zLinearIndependent_real_of_finite`: existence of
  $\mathbb{Z}$-linearly independent real families.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixGroups

namespace Papers.arxiv_2510_07267

open QuantumInformation

lemma isHermitian_sum {ι α : Type*} {s : Finset α} {f : α → Matrix ι ι ℂ}
    (h : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (h a ha).eq

lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  simpa [Matrix.IsHermitian] using congrArg ((r : ℂ) • ·) hH.eq

section QubitSiteAndHadamard

/-- Tensor product $\bigotimes_{j=0}^{n-1} M_j$ on computational-basis bitstrings `Fin n → Bool`. -/
def qubitTensorProd {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦ ∏ j : Fin n, M j (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))

lemma qubitTensorProd_def {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n → Bool) :
    qubitTensorProd M a b =
      ∏ j : Fin n, M j (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j)) := by rfl

lemma qubitTensorProd_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorProd M * qubitTensorProd N = qubitTensorProd fun j ↦ M j * N j := by
  classical
  ext a c
  rw [Matrix.mul_apply, qubitTensorProd_def]
  have hsum : (∑ b : Fin n → Bool, qubitTensorProd M a b * qubitTensorProd N b c) =
      ∑ b : Fin n → Bool, ∏ j : Fin n, M j (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j)) *
        N j (finTwoEquiv.symm (b j)) (finTwoEquiv.symm (c j)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [qubitTensorProd_def, qubitTensorProd_def, Finset.prod_mul_distrib]
  rw [hsum, ← Fintype.prod_sum fun j x ↦ M j (finTwoEquiv.symm (a j)) (finTwoEquiv.symm x) *
    N j (finTwoEquiv.symm x) (finTwoEquiv.symm (c j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_equiv finTwoEquiv.symm _ (fun k ↦
    M j (finTwoEquiv.symm (a j)) k * N j k (finTwoEquiv.symm (c j))) (fun _ ↦ rfl),
    ← Matrix.mul_apply]

lemma qubitTensorProd_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitTensorProd M)ᴴ = qubitTensorProd fun j ↦ (M j)ᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply, qubitTensorProd_def, qubitTensorProd_def, star_prod]
  rfl

lemma qubitTensorProd_one {n : ℕ} : qubitTensorProd (n := n) (fun _ ↦ 1) = 1 := by
  classical
  ext a b; rw [qubitTensorProd_def]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hj)])

private lemma qubitTensorProd_isHermitian {n : ℕ} {M : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ j, (M j).IsHermitian) : (qubitTensorProd M).IsHermitian := by
  rw [Matrix.IsHermitian, qubitTensorProd_conjTranspose]
  congr 1; exact funext fun j ↦ (hM j).eq

private lemma qubitTensorProd_diagonal {n : ℕ} (d : Fin n → Fin 2 → ℂ) :
    qubitTensorProd (fun j ↦ Matrix.diagonal (d j)) =
      Matrix.diagonal fun z : Fin n → Bool ↦ ∏ j : Fin n, d j (finTwoEquiv.symm (z j)) := by
  classical
  ext a b; rw [qubitTensorProd_def]
  by_cases hab : a = b
  · subst hab; simp [Matrix.diagonal_apply_eq]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    rw [Matrix.diagonal_apply_ne _ hab]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Matrix.diagonal_apply_ne _ (finTwoEquiv.symm.injective.ne hj))

/-- $n$-fold tensor power $U^{\otimes n} \in \mathrm{U}(2^n)$ of $U \in \mathrm{U}(2)$. -/
def qubitTensorPow {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨qubitTensorProd fun _ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      qubitTensorProd_conjTranspose, qubitTensorProd_mul]
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    simp [hU, qubitTensorProd_one]⟩

@[simp]
lemma coe_qubitTensorPow {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (qubitTensorPow (n := n) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      qubitTensorProd fun _ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

private lemma qubitTensorProd_conj_pow {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix.unitaryGroup (Fin 2) ℂ) :
    (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * qubitTensorProd M *
        (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      qubitTensorProd fun j ↦
        (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M j * (Q : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [coe_qubitTensorPow, qubitTensorProd_conjTranspose, qubitTensorProd_mul, qubitTensorProd_mul]

/-- Single-qubit operator $P_i = I^{\otimes (i-1)} \otimes P \otimes I^{\otimes (n-i)}$ on site
`i : Fin n`. -/
def qubitSiteOp {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  qubitTensorProd (Function.update (fun _ ↦ 1) i P)

lemma qubitSiteOp_def {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    qubitSiteOp P i = qubitTensorProd (Function.update (fun _ ↦ 1) i P) := by rfl

lemma qubitSiteOp_isHermitian {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (i : Fin n) : (qubitSiteOp P i).IsHermitian := by
  classical
  exact qubitTensorProd_isHermitian fun j ↦ by
    by_cases hj : j = i <;> simp [hj, hP, Matrix.isHermitian_one]

lemma qubitSiteOp_mul_comm {n : ℕ} (P Q : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : i ≠ j) :
    qubitSiteOp P i * qubitSiteOp Q j = qubitSiteOp Q j * qubitSiteOp P i := by
  classical
  rw [qubitSiteOp_def, qubitSiteOp_def, qubitTensorProd_mul, qubitTensorProd_mul]
  congr 1; funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact absurd (hki.symm.trans hkj) hij
  · subst hki; simp [hij]
  · subst hkj; simp [hij.symm]
  · simp [hki, hkj]

lemma qubitSiteOp_hadamard_conj {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin n) :
    (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * qubitSiteOp P i *
      (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      qubitSiteOp ((Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * P * (Q : Matrix (Fin 2) (Fin 2) ℂ)) i := by
  classical
  rw [qubitSiteOp_def, qubitTensorProd_conj_pow, qubitSiteOp_def]
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  congr 1; funext j; by_cases hj : j = i <;> simp [hj, hQ]

private lemma qubitSiteOp_pauliBitMat_eq {n : ℕ} (xb zb : Bool) (i : Fin n) :
    qubitSiteOp (pauliBitMat xb zb) i =
      pauliNMat 0 (if xb then Function.update (fun _ ↦ false) i true else fun _ ↦ false)
        (if zb then Function.update (fun _ ↦ false) i true else fun _ ↦ false) := by
  classical
  ext a b; rw [qubitSiteOp_def, qubitTensorProd_def, pauliNMat_def, pauliPhase_zero, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i <;> cases xb <;> cases zb <;> simp [hj]

lemma qubitSiteOp_pauliX_eq_pauliSiteX {n : ℕ} (i : Fin n) :
    qubitSiteOp pauliXMatC i = (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simpa [pauliSiteX_def] using qubitSiteOp_pauliBitMat_eq true false i

lemma qubitSiteOp_pauliY_eq_pauliSiteY {n : ℕ} (i : Fin n) :
    qubitSiteOp pauliYMat i = (pauliSiteY i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simpa [pauliSiteY_def] using qubitSiteOp_pauliBitMat_eq true true i

lemma qubitSiteOp_pauliZ_eq_pauliSiteZ {n : ℕ} (i : Fin n) :
    qubitSiteOp pauliZMatC i = (pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simpa [pauliSiteZ_def] using qubitSiteOp_pauliBitMat_eq false true i

/-- Single-qubit Hadamard matrix $\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$.
-/
def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1

lemma hadamardMat_def :
    hadamardMat =
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1 := by
  rfl

private lemma sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardMat_def]

lemma hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
      Matrix.one_apply]
    ring_nf; norm_num [inv_sqrt2_sq, sqrt2_sq_c]

/-- Packaged single-qubit Hadamard unitary in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩

@[simp]
lemma coe_hadamardUnitary :
    (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ) = hadamardMat := by rfl

lemma hadamardMat_conj_pauliX : hadamardMatᴴ * pauliXMatC * hadamardMat = pauliZMatC := by
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
      pauliXMatC_apply, pauliZMatC_apply, pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one,
      pauliXMat_apply_one_zero, pauliXMat_apply_one_one]
    ring_nf; norm_num [inv_sqrt2_sq, sqrt2_sq_c]

lemma hadamardMat_conj_pauliZ : hadamardMatᴴ * pauliZMatC * hadamardMat = pauliXMatC := by
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
      pauliXMatC_apply, pauliZMatC_apply, pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one,
      pauliZMat_apply_one_zero, pauliZMat_apply_one_one]
    ring_nf; norm_num [inv_sqrt2_sq, sqrt2_sq_c]

/-- Subset product $\prod_{i \in S} P_i$ of site operators over `S : Finset (Fin n)`. -/
def qubitSiteProd {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  qubitTensorProd fun i ↦ if i ∈ S then P else 1

lemma qubitSiteProd_def {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin n)) :
    qubitSiteProd P S = qubitTensorProd fun i ↦ if i ∈ S then P else 1 := by rfl

lemma qubitSiteProd_eq_noncommProd {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin n))
    (comm : (S : Set (Fin n)).Pairwise (Function.onFun Commute fun i ↦ qubitSiteOp P i)) :
    qubitSiteProd P S = S.noncommProd (fun i ↦ qubitSiteOp P i) comm := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, qubitSiteProd_def]; simp [qubitTensorProd_one]
  | insert i S hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      ← ih (comm.mono fun _ ↦ Finset.mem_insert_of_mem)]
    simp only [qubitSiteProd_def, qubitSiteOp_def]
    rw [qubitTensorProd_mul]
    congr 1; funext j; by_cases hji : j = i <;> simp [hji, hi]

lemma qubitSiteProd_isHermitian {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (S : Finset (Fin n)) : (qubitSiteProd P S).IsHermitian :=
  qubitTensorProd_isHermitian fun j ↦ by
    by_cases hj : j ∈ S <;> simp [hj, hP, Matrix.isHermitian_one]

lemma qubitSiteProd_hadamard_conj {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix.unitaryGroup (Fin 2) ℂ) (S : Finset (Fin n)) :
    (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * qubitSiteProd P S *
      (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      qubitSiteProd ((Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * P * (Q : Matrix (Fin 2) (Fin 2) ℂ)) S := by
  rw [qubitSiteProd_def, qubitTensorProd_conj_pow, qubitSiteProd_def]
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  congr 1; funext j; by_cases hj : j ∈ S <;> simp [hj, hQ]

private lemma pauliZMatC_eq_diagonal :
    pauliZMatC = Matrix.diagonal fun k : Fin 2 ↦ (bitSpin (finTwoEquiv k) : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoEquiv]

lemma qubitSiteProd_pauliZ_eq_diagonal {n : ℕ} (S : Finset (Fin n)) :
    qubitSiteProd pauliZMatC S =
      Matrix.diagonal fun z : Fin n → Bool ↦ ((∏ i ∈ S, bitSpin (z i) : ℝ) : ℂ) := by
  classical
  have hf : (fun j : Fin n ↦ if j ∈ S then pauliZMatC else (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun j ↦ Matrix.diagonal fun k : Fin 2 ↦
        if j ∈ S then (bitSpin (finTwoEquiv k) : ℂ) else 1 := funext fun j ↦ by
    by_cases hj : j ∈ S <;> simp [hj, pauliZMatC_eq_diagonal, Matrix.diagonal_one]
  rw [qubitSiteProd_def, hf, qubitTensorProd_diagonal]
  congr 1; funext z; simp [Finset.prod_ite_mem, Complex.ofReal_prod]

/-- Edge operator $P_u P_v$ on an unordered pair `e : Sym2 (Fin n)`. -/
def qubitEdgeOp {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (e : Sym2 (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun u v ↦ qubitSiteOp P u * qubitSiteOp P v, fun u v ↦ by
    by_cases h : u = v <;> [subst h; exact qubitSiteOp_mul_comm P P h]; rfl⟩ e

@[simp]
lemma qubitEdgeOp_mk {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin n) :
    qubitEdgeOp P s(u, v) = qubitSiteOp P u * qubitSiteOp P v := by rfl

lemma qubitEdgeOp_pauliX_mk {n : ℕ} (u v : Fin n) :
    qubitEdgeOp pauliXMatC s(u, v) =
      (pauliSiteX u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (pauliSiteX v : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simp [qubitSiteOp_pauliX_eq_pauliSiteX]

lemma qubitEdgeOp_pauliZ_mk {n : ℕ} (u v : Fin n) :
    qubitEdgeOp pauliZMatC s(u, v) =
      (pauliSiteZ u : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (pauliSiteZ v : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simp [qubitSiteOp_pauliZ_eq_pauliSiteZ]

lemma qubitEdgeOp_isHermitian {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (e : Sym2 (Fin n)) : (qubitEdgeOp P e).IsHermitian := by
  induction e using Sym2.ind with | _ u v =>
    rw [qubitEdgeOp_mk, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (qubitSiteOp_isHermitian hP u).eq, (qubitSiteOp_isHermitian hP v).eq]
    by_cases huv : u = v <;> [subst huv; exact qubitSiteOp_mul_comm P P (Ne.symm huv)]; rfl

lemma qubitEdgeOp_hadamard_conj {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix.unitaryGroup (Fin 2) ℂ) (e : Sym2 (Fin n)) :
    (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * qubitEdgeOp P e *
      (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      qubitEdgeOp ((Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * P * (Q : Matrix (Fin 2) (Fin 2) ℂ)) e := by
  induction e using Sym2.ind with | _ u v =>
    rw [qubitEdgeOp_mk, qubitEdgeOp_mk, ← qubitSiteOp_hadamard_conj P Q u,
      ← qubitSiteOp_hadamard_conj P Q v]
    have hUU : (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (qubitTensorPow (n := n) Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (qubitTensorPow (n := n) Q).2
    calc
      _ = (qubitTensorPow (n := n) Q : Matrix _ _ ℂ)ᴴ * qubitSiteOp P u *
            ((qubitTensorPow (n := n) Q : Matrix _ _ ℂ) *
              (qubitTensorPow (n := n) Q : Matrix _ _ ℂ)ᴴ) *
            (qubitSiteOp P v * (qubitTensorPow (n := n) Q : Matrix _ _ ℂ)) := by
        rw [hUU]; simp only [Matrix.mul_assoc, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma qubitEdgeOp_pauliZ_eq_diagonal {n : ℕ} (e : Sym2 (Fin n)) :
    qubitEdgeOp pauliZMatC e = Matrix.diagonal fun z : Fin n → Bool ↦
      (Sym2.lift ⟨fun u v ↦ bitSpin (z u) * bitSpin (z v), fun _ _ ↦ mul_comm _ _⟩ e : ℂ) := by
  induction e using Sym2.ind with | _ u v =>
    rw [qubitEdgeOp_mk]
    simp_rw [Sym2.lift_mk]
    have hdiag : ∀ i : Fin n, qubitSiteOp pauliZMatC i =
        Matrix.diagonal fun z : Fin n → Bool ↦ (bitSpin (z i) : ℂ) := fun i ↦ by
      have hsq : qubitSiteOp pauliZMatC i = qubitSiteProd pauliZMatC ({i} : Finset (Fin n)) := by
        rw [qubitSiteOp_def, qubitSiteProd_def]
        congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      simpa [hsq] using qubitSiteProd_pauliZ_eq_diagonal ({i} : Finset (Fin n))
    rw [hdiag u, hdiag v, Matrix.diagonal_mul_diagonal]

/-- External-field Hamiltonian $\sum_{i=0}^{n-1} h_i P_i$. -/
def qubitFieldSum (n : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ) (h : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, (h i : ℂ) • qubitSiteOp P i

lemma qubitFieldSum_def (n : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ) (h : Fin n → ℝ) :
    qubitFieldSum n P h = ∑ i : Fin n, (h i : ℂ) • qubitSiteOp P i := by rfl

lemma qubitFieldSum_isHermitian {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (h : Fin n → ℝ) : (qubitFieldSum n P h).IsHermitian :=
  isHermitian_sum fun i _ ↦ isHermitian_smul_real (qubitSiteOp_isHermitian hP i) (h i)

/-- Multi-qubit Pauli-$X$ interaction Hamiltonian
$\sum_{S \in \mathcal{F}} A_S \prod_{i \in S} X_i$. -/
def pauliXProdSum {n : ℕ} (S_set : Finset (Finset (Fin n))) (A : S_set → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ S : S_set, (A S : ℂ) • qubitSiteProd pauliXMatC S.1

lemma pauliXProdSum_def {n : ℕ} (S_set : Finset (Finset (Fin n))) (A : S_set → ℝ) :
    pauliXProdSum S_set A = ∑ S : S_set, (A S : ℂ) • qubitSiteProd pauliXMatC S.1 := by rfl

lemma pauliXProdSum_isHermitian {n : ℕ} (S_set : Finset (Finset (Fin n))) (A : S_set → ℝ) :
    (pauliXProdSum S_set A).IsHermitian :=
  isHermitian_sum fun S _ ↦
    isHermitian_smul_real (qubitSiteProd_isHermitian (pauliBitMat_isHermitian true false) S.1) (A S)

/-- If a Hermitian matrix `H` is unitarily diagonalized by `U` with real eigenvalues `d`, then
`specMultiset H = Finset.univ.val.map d`. -/
lemma specMultiset_eq_map_of_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {U : Matrix.unitaryGroup ι ℂ} {d : ι → ℝ}
    (hdiag : IsEigenbasisOf H U d) : specMultiset H = Finset.univ.val.map d := by
  have hU_mul : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hchar : H.charpoly = (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly := by
    rw [← (isEigenbasisOf_iff H U d).mp hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hU_mul, Matrix.one_mul]
  have hroots : H.charpoly.roots = (Finset.univ.val.map d).map Complex.ofReal := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod_X_sub_C_map, Multiset.map_map]; rfl
  have hroots' : H.charpoly.roots = (Finset.univ.val.map hH.eigenvalues).map Complex.ofReal := by
    simpa [RCLike.ofReal_eq_complex_ofReal, Multiset.map_map] using hH.roots_charpoly_eq_eigenvalues
  rw [specMultiset_eq_map hH]
  exact Multiset.map_injective Complex.ofReal_injective (hroots.symm.trans hroots').symm

lemma mem_specFinset_of_isEigenbasisOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {U : Matrix.unitaryGroup ι ℂ} {d : ι → ℝ}
    (hdiag : IsEigenbasisOf H U d) (z : ι) : d z ∈ specFinset H := by
  have hm : d z ∈ specMultiset H := by
    rw [specMultiset_eq_map_of_conj_diagonal hH hdiag, Multiset.mem_map]
    exact ⟨z, Finset.mem_univ z, rfl⟩
  rw [specMultiset_eq_map hH, Multiset.mem_map] at hm
  obtain ⟨i, _, hi⟩ := hm; exact (mem_specFinset_iff hH _).mpr ⟨i, hi⟩

lemma specMultiset_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) (h : (U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ) = K) :
    specMultiset H = specMultiset K := by
  have hdiag : IsEigenbasisOf H (U * hK.eigenvectorUnitary) hK.eigenvalues := by
    rw [isEigenbasisOf_iff]
    have hU' : (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * K *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ) =
        Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hK.conjStarAlgAut_star_eigenvectorUnitary
    calc
      ((U * hK.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ * H *
          ((U * hK.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
          (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
            ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) *
            (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal fun i ↦ (hK.eigenvalues i : ℂ) := by
        rw [h, hU']; rfl
  exact (specMultiset_eq_map_of_conj_diagonal hH hdiag).trans (specMultiset_eq_map hK).symm

/-- Scaling a Hermitian matrix by a real scalar scales every eigenvalue by that scalar. -/
lemma specMultiset_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    specMultiset ((r : ℂ) • H) = (specMultiset H).map (r * ·) := by
  have hdiag : IsEigenbasisOf ((r : ℂ) • H) hH.eigenvectorUnitary
      (fun i ↦ r * hH.eigenvalues i) := by
    rw [isEigenbasisOf_iff, Matrix.mul_smul, Matrix.smul_mul]
    have hU' : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * H *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [hU']; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [specMultiset_eq_map_of_conj_diagonal (isHermitian_smul_real hH r) hdiag,
    specMultiset_eq_map hH, Multiset.map_map]; rfl

/-- Exact eigenvalue multiset of `qubitFieldSum n P h` for a Hermitian $2 \times 2$ matrix `P`. -/
lemma specMultiset_qubitFieldSum {n : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (h : Fin n → ℝ) :
    specMultiset (qubitFieldSum n P h) =
      Finset.univ.val.map fun z : Fin n → Bool ↦
        (hP.eigenvalues 0 - hP.eigenvalues 1) / 2 * (∑ i : Fin n, bitSpin (z i) * h i) +
          (hP.eigenvalues 0 + hP.eigenvalues 1) / 2 * (∑ i : Fin n, h i) := by
  classical
  let U := qubitTensorPow (n := n) hP.eigenvectorUnitary
  let d := hP.eigenvalues
  have hPdiag : (hP.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * P *
      (hP.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, d] using
      hP.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag : IsEigenbasisOf (qubitFieldSum n P h) U fun z : Fin n → Bool ↦
      (d 0 - d 1) / 2 * (∑ i : Fin n, bitSpin (z i) * h i) +
        (d 0 + d 1) / 2 * (∑ i : Fin n, h i) := by
    rw [isEigenbasisOf_iff, qubitFieldSum_def, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ i : Fin n, (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        ((h i : ℂ) • qubitSiteOp P i) * (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (h i : ℂ) • Matrix.diagonal fun z : Fin n → Bool ↦
          ((d (finTwoEquiv.symm (z i)) : ℝ) : ℂ) := fun i ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, qubitSiteOp_hadamard_conj, hPdiag, qubitSiteOp_def]
      have hf : Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i
            (Matrix.diagonal (RCLike.ofReal ∘ d)) = fun j ↦ Matrix.diagonal fun k : Fin 2 ↦
              if j = i then (d k : ℂ) else 1 := funext fun j ↦ by
        by_cases hj : j = i <;> simp [hj, Matrix.diagonal_one]
      rw [hf, qubitTensorProd_diagonal]; congr 2; funext z; simp
    simp_rw [hterm]
    ext a b; rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; rw [Matrix.diagonal_apply_eq]
      have hcoord : ∀ i : Fin n, d (finTwoEquiv.symm (a i)) =
          (d 0 - d 1) / 2 * bitSpin (a i) + (d 0 + d 1) / 2 := fun i ↦ by
        cases a i <;> simp [finTwoEquiv] <;> ring
      simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, hcoord]; push_cast
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.diagonal_apply_ne _ hab]
  exact specMultiset_eq_map_of_conj_diagonal (qubitFieldSum_isHermitian hP h) hdiag

/-- Exact eigenvalue multiset of `pauliXProdSum S_set A`. -/
lemma specMultiset_pauliXProdSum {n : ℕ} (S_set : Finset (Finset (Fin n))) (A : S_set → ℝ) :
    specMultiset (pauliXProdSum S_set A) =
      Finset.univ.val.map fun z : Fin n → Bool ↦
        ∑ S : S_set, A S * ∏ i ∈ S.1, bitSpin (z i) := by
  let U := qubitTensorPow (n := n) hadamardUnitary
  have hdiag : IsEigenbasisOf (pauliXProdSum S_set A) U fun z : Fin n → Bool ↦
      ∑ S : S_set, A S * ∏ i ∈ S.1, bitSpin (z i) := by
    rw [isEigenbasisOf_iff, pauliXProdSum_def, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ S : S_set, (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        ((A S : ℂ) • qubitSiteProd pauliXMatC S.1) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (A S : ℂ) • Matrix.diagonal fun z : Fin n → Bool ↦
          ((∏ i ∈ S.1, bitSpin (z i) : ℝ) : ℂ) := fun S ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, qubitSiteProd_hadamard_conj, hadamardUnitary,
        hadamardMat_conj_pauliX, qubitSiteProd_pauliZ_eq_diagonal]
    simp_rw [hterm]; ext a b; by_cases hab : a = b <;> simp [Matrix.sum_apply, hab]
  exact specMultiset_eq_map_of_conj_diagonal (pauliXProdSum_isHermitian S_set A) hdiag

end QubitSiteAndHadamard

section SymmetricPolyAndAnalyticity

private lemma exists_list_map_eq_of_le_map {α β : Type*} (f : α → β) :
    ∀ (l : List β) (s : Multiset α), (l : Multiset β) ≤ s.map f →
      ∃ u : List α, (u : Multiset α) ≤ s ∧ u.map f = l
  | [], _, _ => ⟨[], Multiset.zero_le _, rfl⟩
  | b :: l, s, h => by
    classical
    have hb : b ∈ s.map f := Multiset.mem_of_le h (by simp)
    obtain ⟨a, has, rfl⟩ := Multiset.mem_map.mp hb
    have hcons : ({f a} + (l : Multiset β)) ≤ {f a} + (s.erase a).map f := by
      simpa [← Multiset.map_cons, Multiset.cons_erase has] using h
    obtain ⟨u, hus, hu⟩ := exists_list_map_eq_of_le_map f l (s.erase a)
      (Multiset.le_of_add_le_add_left hcons)
    exact ⟨a :: u, by simpa [Multiset.cons_erase has] using Multiset.cons_le_cons a hus,
      by simp [hu]⟩

lemma exists_triple_of_hasMultisetAP_map {α : Type*} [Fintype α]
    {eig : α → ℝ} (h : HasMultisetAP (Finset.univ.val.map eig) 3) :
    ∃ v w z : α, v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ eig v + eig w - 2 * eig z = 0 := by
  classical
  rw [hasMultisetAP_iff] at h
  obtain ⟨a, b, hle⟩ := h
  obtain ⟨u, hu_le, hu_map⟩ := exists_list_map_eq_of_le_map eig
    (List.ofFn fun k : Fin 3 ↦ a + (k : ℝ) * b) Finset.univ.val hle
  have hu_len : u.length = 3 := by simpa using congrArg List.length hu_map
  match u, hu_len, hu_le, hu_map with
  | [v, z, w], _, hvzw_le, hvzw_map =>
    have hnodup : ([v, z, w] : List α).Nodup := Multiset.nodup_of_le hvzw_le Finset.univ.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnodup
    simp only [List.map_cons, List.map_nil, List.ofFn_succ, Fin.isValue, Fin.val_zero,
      CharP.cast_eq_zero, zero_mul, add_zero, Fin.val_succ, zero_add, Nat.cast_one, one_mul,
      Nat.reduceAdd, Nat.cast_ofNat, List.ofFn_zero, List.cons.injEq, and_true] at hvzw_map
    exact ⟨v, w, z, hnodup.1.2, hnodup.1.1, Ne.symm hnodup.2,
      by linarith [hvzw_map.1, hvzw_map.2.1, hvzw_map.2.2]⟩

/-- Any proper `D`-term arithmetic progression in `specFinset H` embeds into `specMultiset H`. -/
lemma hasMultisetAP_specMultiset_of_hasProperAP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {D : ℕ} (h : HasProperAP (specFinset H : Set ℝ) D) :
    HasMultisetAP (specMultiset H) D := by
  rw [hasProperAP_iff] at h; obtain ⟨a, b, hb, hmem⟩ := h; rw [hasMultisetAP_iff]
  by_cases hH : H.IsHermitian
  · refine ⟨a, b, ?_⟩
    let L : List ℝ := List.ofFn fun k : Fin D ↦ a + (k : ℝ) * b
    have hnodup : L.Nodup := List.nodup_ofFn.mpr fun i j hij ↦
      Fin.ext (Nat.cast_injective (mul_right_cancel₀ hb (add_left_cancel hij)))
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x ∈ (L : Multiset ℝ)
    · obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      obtain ⟨i, hi⟩ := (mem_specFinset_iff hH _).mp (hmem k)
      have him : a + (k : ℝ) * b ∈ specMultiset H := by
        rw [specMultiset_eq_map hH, Multiset.mem_map]; exact ⟨i, Finset.mem_univ i, hi⟩
      exact (Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr hnodup) _).trans
        (Nat.succ_le_of_lt (Multiset.count_pos.mpr him))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  · cases D with
    | zero => exact ⟨a, b, by simp⟩
    | succ d => exfalso; simpa [specFinset_def, hH] using hmem ⟨0, Nat.zero_lt_succ d⟩

lemma hasMultisetAP_map_mul {M : Multiset ℝ} {r : ℝ} (hr : r ≠ 0) {D : ℕ}
    (h : HasMultisetAP (M.map (r * ·)) D) : HasMultisetAP M D := by
  rw [hasMultisetAP_iff] at h ⊢; obtain ⟨a, b, hab⟩ := h; refine ⟨r⁻¹ * a, r⁻¹ * b, ?_⟩
  have hmap := Multiset.map_le_map (f := fun x : ℝ ↦ r⁻¹ * x) hab
  rw [Multiset.map_map,
    show ((fun x : ℝ ↦ r⁻¹ * x) ∘ (fun x : ℝ ↦ r * x)) = id from
      funext fun x ↦ by simp [hr],
    Multiset.map_id] at hmap
  rw [Multiset.map_coe, List.map_ofFn] at hmap
  rw [show (fun k : Fin D ↦ r⁻¹ * a + (k : ℝ) * (r⁻¹ * b)) =
      ((fun x : ℝ ↦ r⁻¹ * x) ∘ fun k : Fin D ↦ a + (k : ℝ) * b) from
    funext fun k ↦ by simp only [Function.comp_apply]; ring]
  exact hmap

lemma hasSimpleSpectrum_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {r : ℝ} (hr : r ≠ 0) (hs : HasSimpleSpectrum H) :
    HasSimpleSpectrum ((r : ℂ) • H) := by
  rw [hasSimpleSpectrum_iff, specMultiset_smul_real hH r,
    Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hr)]
  exact (hasSimpleSpectrum_iff H).mp hs

/-- Product of all `(eig i + eig j - 2 * eig k)` over ordered triples of distinct indices. -/
def noThreeAPProd {ι : Type*} [Fintype ι] [DecidableEq ι] (eig : ι → ℝ) : ℝ :=
  ∏ p ∈ Finset.univ.filter
      (fun p : ι × ι × ι ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
    (eig p.1 + eig p.2.1 - 2 * eig p.2.2)

lemma noThreeAPProd_def {ι : Type*} [Fintype ι] [DecidableEq ι] (eig : ι → ℝ) :
    noThreeAPProd eig = ∏ p ∈ Finset.univ.filter
        (fun p : ι × ι × ι ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
      (eig p.1 + eig p.2.1 - 2 * eig p.2.2) := by rfl

/-- Product of all `(eig i - eig j)` over ordered pairs of distinct indices. -/
def noRepeatedEigProd {ι : Type*} [Fintype ι] [DecidableEq ι] (eig : ι → ℝ) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), (eig p.1 - eig p.2)

lemma noRepeatedEigProd_def {ι : Type*} [Fintype ι] [DecidableEq ι] (eig : ι → ℝ) :
    noRepeatedEigProd eig =
      ∏ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), (eig p.1 - eig p.2) := by rfl

lemma noThreeAPProd_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    noThreeAPProd hH.eigenvalues ≠ 0 ↔ ¬ HasMultisetAP (specMultiset H) 3 := by
  rw [noThreeAPProd_def, Finset.prod_ne_zero_iff]; constructor
  · intro hne hap; rw [specMultiset_eq_map hH] at hap
    obtain ⟨v, w, z, hvw, hvz, hwz, heq⟩ := exists_triple_of_hasMultisetAP_map hap
    exact hne (v, w, z) (by simp [hvw, hvz, hwz]) heq
  · intro hno ⟨i, j, k⟩ hp hzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; apply hno
    rw [hasMultisetAP_iff, specMultiset_eq_map hH]
    refine ⟨hH.eigenvalues i, hH.eigenvalues k - hH.eigenvalues i, ?_⟩
    have hnodup : ([i, k, j] : List ι).Nodup := by simp [hp.1, hp.2.1, hp.2.2.symm]
    have hle : ([i, k, j] : Multiset ι) ≤ Finset.univ.val := Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ ([i, k, j] : Multiset ι)
      · exact (Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr hnodup) x).trans
          (Nat.succ_le_of_lt (Multiset.count_pos.mpr (Finset.mem_univ x)))
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    have heq : (List.ofFn fun m : Fin 3 ↦ hH.eigenvalues i + (m : ℝ) *
        (hH.eigenvalues k - hH.eigenvalues i)) =
        [hH.eigenvalues i, hH.eigenvalues k, hH.eigenvalues j] := by
      simp only [List.ofFn_succ, Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, zero_mul, add_zero,
        Fin.val_succ, zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, List.ofFn_zero]
      refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨by ring,
        List.cons_eq_cons.mpr ⟨by norm_num; linarith, rfl⟩⟩⟩
    have hle' : ([hH.eigenvalues i, hH.eigenvalues k, hH.eigenvalues j] : Multiset ℝ) ≤
        Finset.univ.val.map hH.eigenvalues := by
      simpa using Multiset.map_le_map (f := hH.eigenvalues) hle
    rwa [heq]

lemma not_hasMultisetAP_of_noThreeAPProd_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hne : noThreeAPProd hH.eigenvalues ≠ 0) :
    ¬ HasMultisetAP (specMultiset H) 3 := (noThreeAPProd_ne_zero_iff hH).mp hne

lemma not_hasProperAP_of_noThreeAPProd_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hne : noThreeAPProd hH.eigenvalues ≠ 0) :
    ¬ HasProperAP (specFinset H : Set ℝ) 3 :=
  fun h ↦ not_hasMultisetAP_of_noThreeAPProd_ne_zero hH hne
    (hasMultisetAP_specMultiset_of_hasProperAP h)

lemma noRepeatedEigProd_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    noRepeatedEigProd hH.eigenvalues ≠ 0 ↔ HasSimpleSpectrum H := by
  rw [noRepeatedEigProd_def, Finset.prod_ne_zero_iff, hasSimpleSpectrum_iff, specMultiset_eq_map hH]
  have hinj : (∀ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2),
      hH.eigenvalues p.1 - hH.eigenvalues p.2 ≠ 0) ↔ Function.Injective hH.eigenvalues :=
    ⟨fun h i j hij ↦ by_contra fun hne ↦ h (i, j) (by simp [hne]) (sub_eq_zero.mpr hij),
      fun hinj ⟨i, j⟩ hp ↦ sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hp).2)⟩
  rw [hinj]
  refine ⟨fun h ↦ (Multiset.nodup_map_iff_of_injective h).mpr Finset.univ.nodup,
    fun hn i j hij ↦ ?_⟩
  by_contra hne
  have hle : ([i, j] : Multiset ι) ≤ Finset.univ.val := Multiset.le_iff_count.mpr fun x ↦ by
    by_cases hx : x ∈ ([i, j] : Multiset ι)
    · exact (Multiset.nodup_iff_count_le_one.mp
        (Multiset.coe_nodup.mpr (by simp [hne] : ([i, j] : List ι).Nodup)) x).trans
        (Nat.succ_le_of_lt (Multiset.count_pos.mpr (Finset.mem_univ x)))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hmap := Multiset.nodup_of_le (Multiset.map_le_map (f := hH.eigenvalues) hle) hn
  simp [hij] at hmap

private def ap3SymmPoly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∏ p ∈ Finset.univ.filter
      (fun p : Fin N × Fin N × Fin N ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
    (MvPolynomial.X p.1 + MvPolynomial.X p.2.1 - 2 * MvPolynomial.X p.2.2)

private lemma isSymmetric_ap3SymmPoly (N : ℕ) : (ap3SymmPoly N).IsSymmetric := fun σ ↦ by
  rw [ap3SymmPoly, map_prod]
  refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2.1, σ p.2.2)) ?_ ?_ ?_
    (fun _ _ ↦ by simp [map_ofNat])
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨σ.injective.ne hp.1, σ.injective.ne hp.2.1, σ.injective.ne hp.2.2⟩
  · intro p _ q _ hpq; simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (σ.injective hpq.1) (Prod.ext (σ.injective hpq.2.1) (σ.injective hpq.2.2))
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(σ.symm q.1, σ.symm q.2.1, σ.symm q.2.2),
      by simp [σ.symm.injective.ne hq.1, σ.symm.injective.ne hq.2.1, σ.symm.injective.ne hq.2.2],
      by simp⟩

private def simpleSymmPoly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
    (MvPolynomial.X p.1 - MvPolynomial.X p.2)

private lemma isSymmetric_simpleSymmPoly (N : ℕ) : (simpleSymmPoly N).IsSymmetric := fun σ ↦ by
  rw [simpleSymmPoly, map_prod]
  refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ by simpa using σ.injective.ne (Finset.mem_filter.mp hp).2)
    (fun p _ q _ hpq ↦ Prod.ext (σ.injective (Prod.mk.inj hpq).1)
      (σ.injective (Prod.mk.inj hpq).2))
    (fun q hq ↦ ⟨(σ.symm q.1, σ.symm q.2),
      by simpa using σ.symm.injective.ne (Finset.mem_filter.mp hq).2, by simp⟩)
    (fun _ _ ↦ by simp)

private def esymmInPsum (N : ℕ) : ℕ → MvPolynomial (Fin N) ℝ
  | 0 => 1
  | k + 1 => MvPolynomial.C ((k + 1 : ℝ)⁻¹) * ((-1 : MvPolynomial (Fin N) ℝ) ^ (k + 2) *
      ∑ m : Fin (k + 1), (-1 : MvPolynomial (Fin N) ℝ) ^ m.1 * esymmInPsum N m.1 *
        if h : k - m.1 < N then MvPolynomial.X ⟨k - m.1, h⟩ else 0)

private lemma aeval_esymmInPsum (N : ℕ) :
    ∀ k ≤ N, MvPolynomial.aeval (fun j : Fin N ↦ MvPolynomial.psum (Fin N) ℝ (j.1 + 1))
      (esymmInPsum N k) = MvPolynomial.esymm (Fin N) ℝ k := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro hkN; cases k with
    | zero => simp [esymmInPsum]
    | succ k =>
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul := MvPolynomial.mul_esymm_eq_sum (Fin N) ℝ (k + 1)
      have hsum_eq :
          (∑ m : Fin (k + 1), (-1 : MvPolynomial (Fin N) ℝ) ^ m.1 *
              MvPolynomial.aeval (fun j : Fin N ↦ MvPolynomial.psum (Fin N) ℝ (j.1 + 1))
                (esymmInPsum N m.1) *
              (if h : k - m.1 < N then MvPolynomial.psum (Fin N) ℝ (k - m.1 + 1) else 0)) =
            ∑ a ∈ (Finset.antidiagonal (k + 1)).filter (·.1 < k + 1),
              (-1 : MvPolynomial (Fin N) ℝ) ^ a.1 * MvPolynomial.esymm (Fin N) ℝ a.1 *
                MvPolynomial.psum (Fin N) ℝ a.2 := by
        refine Finset.sum_bij (fun m _ ↦ (m.1, k + 1 - m.1))
          (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), m.2⟩)
          (fun m₁ _ m₂ _ h12 ↦ Fin.ext (Prod.mk.inj h12).1)
          (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, by
            have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
            ext <;> simp; omega⟩)
          (fun m _ ↦ by
            rw [ih m.1 m.2 (by omega), dite_eq_left (by omega : k - m.1 < N),
              show k - m.1 + 1 = k + 1 - m.1 by omega])
      rw [esymmInPsum, map_mul, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap, map_mul,
        map_pow, map_neg, map_one, map_sum]
      have hmap : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))),
          MvPolynomial.aeval (fun j : Fin N ↦ MvPolynomial.psum (Fin N) ℝ (j.1 + 1))
            ((-1 : MvPolynomial (Fin N) ℝ) ^ m.1 * esymmInPsum N m.1 *
              (if h : k - m.1 < N then MvPolynomial.X ⟨k - m.1, h⟩ else 0)) =
          (-1 : MvPolynomial (Fin N) ℝ) ^ m.1 *
            MvPolynomial.aeval (fun j : Fin N ↦ MvPolynomial.psum (Fin N) ℝ (j.1 + 1))
              (esymmInPsum N m.1) *
            (if h : k - m.1 < N then MvPolynomial.psum (Fin N) ℝ (k - m.1 + 1) else 0) :=
        fun m _ ↦ by simp only [map_mul, map_pow, map_neg, map_one]; congr 1; split_ifs <;> simp
      rw [Finset.sum_congr rfl hmap, hsum_eq, show k + 2 = k + 1 + 1 by omega, ← hmul,
        ← map_natCast (MvPolynomial.C) (k + 1), ← mul_assoc, ← map_mul, Nat.cast_add, Nat.cast_one]
      have hk_ne' : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) = 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
        exact inv_mul_cancel₀ hk_ne
      rw [hk_ne', map_one, one_mul]

private def symmToPsumPoly (N : ℕ) (P : MvPolynomial (Fin N) ℝ) (hP : P.IsSymmetric) :
    MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval (fun j : Fin N ↦ esymmInPsum N (j.1 + 1))
    ((MvPolynomial.esymmAlgEquiv (Fin N) ℝ (Fintype.card_fin N)).symm ⟨P, hP⟩)

private lemma eval_symmToPsumPoly_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (Fin (Fintype.card ι)) ℝ) (hP : P.IsSymmetric)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦ ((H ^ (k.1 + 1)).trace).re)
        (symmToPsumPoly (Fintype.card ι) P hP) =
      MvPolynomial.eval (hH.eigenvalues ∘ (Fintype.equivFin ι).symm) P := by
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let Q := (MvPolynomial.esymmAlgEquiv (Fin N) ℝ (Fintype.card_fin N)).symm ⟨P, hP⟩
  have hQ : MvPolynomial.aeval (fun j : Fin N ↦ MvPolynomial.esymm (Fin N) ℝ (j.1 + 1)) Q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin N) ℝ (Fintype.card_fin N)).apply_symm_apply ⟨P, hP⟩)
  let ev := MvPolynomial.aeval (R := ℝ) (hH.eigenvalues ∘ e.symm)
  have htrace : ∀ k : Fin N, ((H ^ (k.1 + 1)).trace).re =
      ev (MvPolynomial.psum (Fin N) ℝ (k.1 + 1)) := fun k ↦ by
    rw [hH.trace_pow_eq_sum_eigenvalues_pow (k.1 + 1), Complex.re_sum]
    simp_rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    dsimp only [ev]; rw [MvPolynomial.psum, map_sum]
    simp_rw [map_pow, MvPolynomial.aeval_X, Function.comp_apply]
    exact (e.symm.sum_comp fun i ↦ hH.eigenvalues i ^ (k.1 + 1)).symm
  change MvPolynomial.aeval (fun k : Fin N ↦ ((H ^ (k.1 + 1)).trace).re)
      (symmToPsumPoly N P hP) = ev P
  simp_rw [htrace]
  have hleft : (MvPolynomial.aeval fun k : Fin N ↦ ev (MvPolynomial.psum (Fin N) ℝ (k.1 + 1))).comp
      (MvPolynomial.aeval fun j : Fin N ↦ esymmInPsum N (j.1 + 1)) =
      ev.comp (MvPolynomial.aeval fun j : Fin N ↦ MvPolynomial.esymm (Fin N) ℝ (j.1 + 1)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [← aeval_esymmInPsum N (j.1 + 1) j.2]
    have hcomp : (MvPolynomial.aeval fun k : Fin N ↦ ev (MvPolynomial.psum (Fin N) ℝ (k.1 + 1))) =
        ev.comp (MvPolynomial.aeval fun k : Fin N ↦ MvPolynomial.psum (Fin N) ℝ (k.1 + 1)) :=
      MvPolynomial.algHom_ext fun _ ↦ by simp
    rw [hcomp, AlgHom.comp_apply]
  rw [symmToPsumPoly, ← AlgHom.comp_apply, hleft, AlgHom.comp_apply, hQ]

private def ap3Poly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  symmToPsumPoly N (ap3SymmPoly N) (isSymmetric_ap3SymmPoly N)

private def simplePoly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  symmToPsumPoly N (simpleSymmPoly N) (isSymmetric_simpleSymmPoly N)

private lemma noThreeAPProd_eq_eval_ap3Poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    noThreeAPProd hH.eigenvalues = MvPolynomial.eval
      (fun k : Fin (Fintype.card ι) ↦ ((H ^ (k.1 + 1)).trace).re) (ap3Poly (Fintype.card ι)) := by
  rw [ap3Poly, eval_symmToPsumPoly_trace _ _ hH, ap3SymmPoly, MvPolynomial.eval_prod,
    noThreeAPProd_def]
  let e := Fintype.equivFin ι; symm
  refine Finset.prod_bij (fun p _ ↦ (e.symm p.1, e.symm p.2.1, e.symm p.2.2)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨e.symm.injective.ne hp.1, e.symm.injective.ne hp.2.1, e.symm.injective.ne hp.2.2⟩
  · intro p _ q _ hpq; simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (e.symm.injective hpq.1) (Prod.ext (e.symm.injective hpq.2.1)
      (e.symm.injective hpq.2.2))
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(e q.1, e q.2.1, e q.2.2),
      by simp [e.injective.ne hq.1, e.injective.ne hq.2.1, e.injective.ne hq.2.2], by simp⟩
  · intro p _; simp [e]

private lemma noRepeatedEigProd_eq_eval_simplePoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    noRepeatedEigProd hH.eigenvalues = MvPolynomial.eval
      (fun k : Fin (Fintype.card ι) ↦ ((H ^ (k.1 + 1)).trace).re)
      (simplePoly (Fintype.card ι)) := by
  rw [simplePoly, eval_symmToPsumPoly_trace _ _ hH, simpleSymmPoly, MvPolynomial.eval_prod,
    noRepeatedEigProd_def]
  let e := Fintype.equivFin ι; symm
  refine Finset.prod_bij (fun p _ ↦ (e.symm p.1, e.symm p.2))
    (fun p hp ↦ by simpa using e.symm.injective.ne (Finset.mem_filter.mp hp).2)
    (fun p _ q _ hpq ↦ Prod.ext (e.symm.injective (Prod.mk.inj hpq).1)
      (e.symm.injective (Prod.mk.inj hpq).2))
    (fun q hq ↦ ⟨(e q.1, e q.2),
      by simpa using e.injective.ne (Finset.mem_filter.mp hq).2, by simp⟩)
    (fun p _ ↦ by simp [e])

private lemma analyticOnNhd_matrix_pow_entry {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H₀ : Matrix ι ι ℂ) (M : κ → Matrix ι ι ℂ) :
    ∀ (m : ℕ) (a b : ι), AnalyticOnNhd ℝ
      (fun t : κ → ℝ ↦ (((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ m) a b)) Set.univ
  | 0, a, b => by simp only [pow_zero]; exact analyticOnNhd_const
  | m + 1, a, b => by
    have hpow : ∀ t : κ → ℝ, ((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ (m + 1)) a b =
        ∑ c : ι, ((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ m) a c *
          (H₀ c b + ∑ r : κ, (t r : ℂ) * M r c b) := fun t ↦ by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Matrix.add_apply, Matrix.sum_apply]
    simp_rw [hpow]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun c _ ↦
      (analyticOnNhd_matrix_pow_entry H₀ M m a c).mul
        (analyticOnNhd_const.add
          (Finset.analyticOnNhd_fun_sum (Finset.univ : Finset κ) fun r _ ↦ ?_))
    exact AnalyticOnNhd.mul
      (fun t _ ↦ (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) r)).analyticAt t)
      analyticOnNhd_const

private lemma analyticOnNhd_eval_trace_poly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H₀ : Matrix ι ι ℂ) (M : κ → Matrix ι ι ℂ) (P : MvPolynomial (Fin (Fintype.card ι)) ℝ) :
    AnalyticOnNhd ℝ (fun t : κ → ℝ ↦ MvPolynomial.eval
      (fun k : Fin (Fintype.card ι) ↦ (((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ (k.1 + 1)).trace).re) P)
      Set.univ := by
  have htr : ∀ m : ℕ, AnalyticOnNhd ℝ
      (fun t : κ → ℝ ↦ (((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ m).trace).re) Set.univ := fun m ↦ by
    have hc : AnalyticOnNhd ℝ
        (fun t : κ → ℝ ↦ ((H₀ + ∑ r : κ, (t r : ℂ) • M r) ^ m).trace) Set.univ := by
      simp_rw [Matrix.trace, Matrix.diag]
      exact Finset.analyticOnNhd_fun_sum Finset.univ fun a _ ↦
        analyticOnNhd_matrix_pow_entry H₀ M m a a
    exact fun t ht ↦ (Complex.reCLM.analyticAt _).comp (hc t ht)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact fun x hx ↦ (hp x hx).add (hq x hx)
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact fun x hx ↦ (hp x hx).mul (htr (k.1 + 1) x hx)

/-- For any affine family $H(t) = H_0 + \sum_r t_r M_r$ of Hermitian matrices,
`t ↦ noThreeAPProd (hHt t).eigenvalues` is real-analytic on all of `κ → ℝ`. -/
lemma analyticOnNhd_noThreeAPProd_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H₀ : Matrix ι ι ℂ) (M : κ → Matrix ι ι ℂ)
    (hHt : ∀ t : κ → ℝ, (H₀ + ∑ r : κ, (t r : ℂ) • M r).IsHermitian) :
    AnalyticOnNhd ℝ (fun t : κ → ℝ ↦ noThreeAPProd (hHt t).eigenvalues) Set.univ := by
  rw [show (fun t : κ → ℝ ↦ noThreeAPProd (hHt t).eigenvalues) = _ from
    funext fun t ↦ noThreeAPProd_eq_eval_ap3Poly (hHt t)]
  exact analyticOnNhd_eval_trace_poly H₀ M (ap3Poly (Fintype.card ι))

/-- For any affine family $H(t) = H_0 + \sum_r t_r M_r$ of Hermitian matrices,
`t ↦ noRepeatedEigProd (hHt t).eigenvalues` is real-analytic on all of `κ → ℝ`. -/
lemma analyticOnNhd_noRepeatedEigProd_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H₀ : Matrix ι ι ℂ) (M : κ → Matrix ι ι ℂ)
    (hHt : ∀ t : κ → ℝ, (H₀ + ∑ r : κ, (t r : ℂ) • M r).IsHermitian) :
    AnalyticOnNhd ℝ (fun t : κ → ℝ ↦ noRepeatedEigProd (hHt t).eigenvalues) Set.univ := by
  rw [show (fun t : κ → ℝ ↦ noRepeatedEigProd (hHt t).eigenvalues) = _ from
    funext fun t ↦ noRepeatedEigProd_eq_eval_simplePoly (hHt t)]
  exact analyticOnNhd_eval_trace_poly H₀ M (simplePoly (Fintype.card ι))

lemma isHermitian_affine {ι κ : Type*} [Fintype κ] {H₀ : Matrix ι ι ℂ}
    (hH₀ : H₀.IsHermitian) {M : κ → Matrix ι ι ℂ} (hM : ∀ r, (M r).IsHermitian) (t : κ → ℝ) :
    (H₀ + ∑ r : κ, (t r : ℂ) • M r).IsHermitian :=
  hH₀.add (isHermitian_sum fun r _ ↦ isHermitian_smul_real (hM r) (t r))

private lemma scale_affine_eq {ι κ : Type*} [Fintype κ] (H₀ : Matrix ι ι ℂ) (M : κ → Matrix ι ι ℂ)
    (t₀ : κ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    H₀ + ∑ r : κ, (((s⁻¹ • t₀) r : ℝ) : ℂ) • M r =
      ((s⁻¹ : ℝ) : ℂ) • ((∑ r : κ, (t₀ r : ℂ) • M r) + ∑ _ : Unit, (s : ℂ) • H₀) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, smul_add,
    Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  rw [add_comm H₀]
  congr 1; simp [inv_mul_cancel₀ hs0]

private lemma eventually_scale_eval_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ H₀ : Matrix ι ι ℂ) (P : MvPolynomial (Fin (Fintype.card ι)) ℝ)
    (h0 : MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦ ((M₀ ^ (k.1 + 1)).trace).re) P ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦
      (((M₀ + ∑ _ : Unit, (s : ℂ) • H₀) ^ (k.1 + 1)).trace).re) P ≠ 0 := by
  have hcont : Continuous (fun s : ℝ ↦ MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦
      (((M₀ + ∑ _ : Unit, (s : ℂ) • H₀) ^ (k.1 + 1)).trace).re) P) :=
    (analyticOnNhd_eval_trace_poly M₀ (fun _ : Unit ↦ H₀) P).continuousOn.comp_continuous
      (continuous_pi fun _ ↦ continuous_id) (fun _ ↦ Set.mem_univ _)
  exact hcont.continuousAt.eventually_ne (by simpa using h0)

/-- Zero-eigenvalue-limit trick (3-AP only): if `M t₀` has no multiset 3-AP, then some positive
rescaling `s⁻¹ • t₀` gives `noThreeAPProd ≠ 0` for `H₀ + ∑ (t r) • M r`. -/
lemma exists_pos_scale_ap3_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) {M : κ → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).IsHermitian)
    (hHt : ∀ t : κ → ℝ, (H₀ + ∑ r : κ, (t r : ℂ) • M r).IsHermitian)
    {t₀ : κ → ℝ} (ht₀ : ¬ HasMultisetAP (specMultiset (∑ r : κ, (t₀ r : ℂ) • M r)) 3) :
    ∃ s : ℝ, 0 < s ∧ noThreeAPProd (hHt (s⁻¹ • t₀)).eigenvalues ≠ 0 := by
  let M₀ := ∑ r : κ, (t₀ r : ℂ) • M r
  have hM₀ : M₀.IsHermitian := isHermitian_sum fun r _ ↦ isHermitian_smul_real (hM r) (t₀ r)
  have h0 := (noThreeAPProd_ne_zero_iff hM₀).mpr ht₀
  rw [noThreeAPProd_eq_eval_ap3Poly hM₀] at h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_scale_eval_ne_zero M₀ H₀ _ h0)
  refine ⟨ε / 2, by positivity, ?_⟩
  have hs_ev : MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦
      (((M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀) ^ (k.1 + 1)).trace).re)
      (ap3Poly (Fintype.card ι)) ≠ 0 := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hKs : (M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀).IsHermitian :=
    isHermitian_affine hM₀ (fun _ ↦ hH₀) (fun _ ↦ ε / 2)
  rw [← noThreeAPProd_eq_eval_ap3Poly hKs, noThreeAPProd_ne_zero_iff hKs] at hs_ev
  have hscale : H₀ + ∑ r : κ, ((((ε / 2)⁻¹ • t₀) r : ℝ) : ℂ) • M r =
      (((ε / 2)⁻¹ : ℝ) : ℂ) • (M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀) :=
    scale_affine_eq H₀ M t₀ (half_pos hε).ne'
  rw [noThreeAPProd_ne_zero_iff (hHt ((ε / 2)⁻¹ • t₀)), hscale, specMultiset_smul_real hKs]
  exact fun hmap ↦ hs_ev (hasMultisetAP_map_mul (inv_ne_zero (half_pos hε).ne') hmap)

/-- Zero-eigenvalue-limit trick (3-AP and simple spectrum): if `M t₀` has neither a multiset
3-AP nor repeated eigenvalues, then some positive rescaling `s⁻¹ • t₀` witnesses both for
`H₀ + ∑ (t r) • M r`. -/
lemma exists_pos_scale_ap3_and_simple_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) {M : κ → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).IsHermitian)
    (hHt : ∀ t : κ → ℝ, (H₀ + ∑ r : κ, (t r : ℂ) • M r).IsHermitian)
    {t₀ : κ → ℝ} (ht₀_ap : ¬ HasMultisetAP (specMultiset (∑ r : κ, (t₀ r : ℂ) • M r)) 3)
    (ht₀_sim : HasSimpleSpectrum (∑ r : κ, (t₀ r : ℂ) • M r)) :
    ∃ s : ℝ, 0 < s ∧ noThreeAPProd (hHt (s⁻¹ • t₀)).eigenvalues ≠ 0 ∧
      noRepeatedEigProd (hHt (s⁻¹ • t₀)).eigenvalues ≠ 0 := by
  let M₀ := ∑ r : κ, (t₀ r : ℂ) • M r
  have hM₀ : M₀.IsHermitian := isHermitian_sum fun r _ ↦ isHermitian_smul_real (hM r) (t₀ r)
  have h01 := (noThreeAPProd_ne_zero_iff hM₀).mpr ht₀_ap
  have h02 := (noRepeatedEigProd_ne_zero_iff hM₀).mpr ht₀_sim
  rw [noThreeAPProd_eq_eval_ap3Poly hM₀] at h01
  rw [noRepeatedEigProd_eq_eval_simplePoly hM₀] at h02
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((eventually_scale_eval_ne_zero M₀ H₀ _ h01).and (eventually_scale_eval_ne_zero M₀ H₀ _ h02))
  refine ⟨ε / 2, by positivity, ?_⟩
  have hmem_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨hs1, hs2⟩ := show MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦
      (((M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀) ^ (k.1 + 1)).trace).re)
      (ap3Poly (Fintype.card ι)) ≠ 0 ∧
    MvPolynomial.eval (fun k : Fin (Fintype.card ι) ↦
      (((M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀) ^ (k.1 + 1)).trace).re)
      (simplePoly (Fintype.card ι)) ≠ 0 from hball hmem_ball
  have hKs : (M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀).IsHermitian :=
    isHermitian_affine hM₀ (fun _ ↦ hH₀) (fun _ ↦ ε / 2)
  rw [← noThreeAPProd_eq_eval_ap3Poly hKs, noThreeAPProd_ne_zero_iff hKs] at hs1
  rw [← noRepeatedEigProd_eq_eval_simplePoly hKs, noRepeatedEigProd_ne_zero_iff hKs] at hs2
  have hscale : H₀ + ∑ r : κ, ((((ε / 2)⁻¹ • t₀) r : ℝ) : ℂ) • M r =
      (((ε / 2)⁻¹ : ℝ) : ℂ) • (M₀ + ∑ _ : Unit, ((ε / 2 : ℝ) : ℂ) • H₀) :=
    scale_affine_eq H₀ M t₀ (half_pos hε).ne'
  refine ⟨?_, ?_⟩
  · rw [noThreeAPProd_ne_zero_iff (hHt ((ε / 2)⁻¹ • t₀)), hscale, specMultiset_smul_real hKs]
    exact fun hmap ↦ hs1 (hasMultisetAP_map_mul (inv_ne_zero (half_pos hε).ne') hmap)
  · rw [noRepeatedEigProd_ne_zero_iff (hHt ((ε / 2)⁻¹ • t₀)), hscale]
    exact hasSimpleSpectrum_smul_real hKs (inv_ne_zero (half_pos hε).ne') hs2

/-- If an affine Hermitian family `H(t)` avoids multiset 3-APs at one pure perturbation `M(t₀)`,
then the set of `t : κ → ℝ` where `H(t)` has a multiset 3-AP has Lebesgue measure 0. -/
lemma measure_zero_hasMultisetAP_of_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) {M : κ → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).IsHermitian)
    {t₀ : κ → ℝ} (ht₀ : ¬ HasMultisetAP (specMultiset (∑ r : κ, (t₀ r : ℂ) • M r)) 3) :
    (volume : Measure (κ → ℝ))
      {t : κ → ℝ | HasMultisetAP (specMultiset (H₀ + ∑ r : κ, (t r : ℂ) • M r)) 3} = 0 := by
  have hHt := isHermitian_affine hH₀ hM
  obtain ⟨s, _, hs⟩ := exists_pos_scale_ap3_ne_zero hH₀ hM hHt ht₀
  have : Measure.IsAddHaarMeasure (volume : Measure (κ → ℝ)) := isAddHaarMeasure_volume_pi κ
  have hzero := (analyticOnNhd_noThreeAPProd_affine H₀ M hHt).measure_setOf_eq_zero
    (μ := (volume : Measure (κ → ℝ))) isPreconnected_univ ⟨s⁻¹ • t₀, Set.mem_univ _, hs⟩
  have hset : {t : κ → ℝ | HasMultisetAP (specMultiset (H₀ + ∑ r : κ, (t r : ℂ) • M r)) 3} =
      {t ∈ Set.univ | noThreeAPProd (hHt t).eigenvalues = 0} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    simpa [not_not] using (noThreeAPProd_ne_zero_iff (hHt t)).not.symm
  rw [hset]; exact hzero

/-- If an affine Hermitian family `H(t)` avoids both multiset 3-APs and repeated eigenvalues at
one pure perturbation `M(t₀)`, then the set of `t : κ → ℝ` where `H(t)` has a multiset 3-AP or
repeated eigenvalues has Lebesgue measure 0. -/
lemma measure_zero_hasMultisetAP_or_not_simple_of_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) {M : κ → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).IsHermitian)
    {t₀ : κ → ℝ} (ht₀_ap : ¬ HasMultisetAP (specMultiset (∑ r : κ, (t₀ r : ℂ) • M r)) 3)
    (ht₀_sim : HasSimpleSpectrum (∑ r : κ, (t₀ r : ℂ) • M r)) :
    (volume : Measure (κ → ℝ))
      {t : κ → ℝ | HasMultisetAP (specMultiset (H₀ + ∑ r : κ, (t r : ℂ) • M r)) 3 ∨
        ¬ HasSimpleSpectrum (H₀ + ∑ r : κ, (t r : ℂ) • M r)} = 0 := by
  have hHt := isHermitian_affine hH₀ hM
  obtain ⟨s, _, hs1, hs2⟩ := exists_pos_scale_ap3_and_simple_ne_zero hH₀ hM hHt ht₀_ap ht₀_sim
  have : Measure.IsAddHaarMeasure (volume : Measure (κ → ℝ)) := isAddHaarMeasure_volume_pi κ
  have hz1 := (analyticOnNhd_noThreeAPProd_affine H₀ M hHt).measure_setOf_eq_zero
    (μ := (volume : Measure (κ → ℝ))) isPreconnected_univ ⟨s⁻¹ • t₀, Set.mem_univ _, hs1⟩
  have hz2 := (analyticOnNhd_noRepeatedEigProd_affine H₀ M hHt).measure_setOf_eq_zero
    (μ := (volume : Measure (κ → ℝ))) isPreconnected_univ ⟨s⁻¹ • t₀, Set.mem_univ _, hs2⟩
  have hset : {t : κ → ℝ | HasMultisetAP (specMultiset (H₀ + ∑ r : κ, (t r : ℂ) • M r)) 3 ∨
        ¬ HasSimpleSpectrum (H₀ + ∑ r : κ, (t r : ℂ) • M r)} =
      {t ∈ Set.univ | noThreeAPProd (hHt t).eigenvalues = 0} ∪
        {t ∈ Set.univ | noRepeatedEigProd (hHt t).eigenvalues = 0} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, true_and]
    have h1 := (noThreeAPProd_ne_zero_iff (hHt t)).not
    have h2 := (noRepeatedEigProd_ne_zero_iff (hHt t)).not; tauto
  rw [hset]; exact measure_union_null hz1 hz2

end SymmetricPolyAndAnalyticity

section ZLinearIndependence

/-- For any `m : ℕ`, there exists a tuple `v : Fin m → ℝ` linearly independent over `ℤ`. -/
lemma exists_zLinearIndependent_real (m : ℕ) : ∃ v : Fin m → ℝ, LinearIndependent ℤ v := by
  induction m with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih
    let S : Set ℝ := Set.range fun q : Fin m → ℚ ↦ ∑ i : Fin m, (q i : ℝ) * v i
    have hne : S ≠ Set.univ := fun h ↦ by
      have h0 : (volume : Measure ℝ) Set.univ = 0 := h ▸ (Set.countable_range _).measure_zero volume
      simp at h0
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
    refine ⟨Fin.cons x v, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
    rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul] at hc
    by_cases hc0 : c 0 = 0
    · have hsum : (∑ i : Fin m, (c i.succ : ℤ) • v i) = 0 := by simpa [hc0, zsmul_eq_mul] using hc
      exact fun j ↦ Fin.cases hc0 (Fintype.linearIndependent_iff.mp hv (fun i ↦ c i.succ) hsum) j
    · exfalso; apply hx; refine ⟨fun i ↦ -(c i.succ : ℚ) / (c 0 : ℚ), ?_⟩
      have h1 : (c 0 : ℝ) * x = -∑ i : Fin m, (c i.succ : ℝ) * v i := eq_neg_of_add_eq_zero_left hc
      rw [show x = (c 0 : ℝ)⁻¹ * (-∑ i : Fin m, (c i.succ : ℝ) * v i) from by
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc0), one_mul],
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- For any finite index type `κ`, there exists a family `v : κ → ℝ` linearly independent over `ℤ`.
-/
lemma exists_zLinearIndependent_real_of_finite (κ : Type*) [Finite κ] :
    ∃ v : κ → ℝ, LinearIndependent ℤ v := by
  have := Fintype.ofFinite κ
  obtain ⟨v, hv⟩ := exists_zLinearIndependent_real (Fintype.card κ)
  exact ⟨v ∘ Fintype.equivFin κ, hv.comp _ (Fintype.equivFin κ).injective⟩

end ZLinearIndependence

end Papers.arxiv_2510_07267
