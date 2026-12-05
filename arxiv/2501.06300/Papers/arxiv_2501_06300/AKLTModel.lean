module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# The AKLT Model: MPS Cores, Spin-2 Projector, and Projective Symmetry

This module formalizes the AKLT matrix product state (MPS) / tensor-train (TT) model, its
left- and right-canonical Pauli-basis representation, its spin-basis ladder representation and
unitary basis change, exact annihilation by the nearest-neighbor spin-$2$ AKLT Hamiltonian
projectors, and its global on-site $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry with nontrivial
projective virtual action in $H^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C}^\times)$, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06300».pauliMat`, `Papers.«arxiv-2501.06300».pauliMat_isHermitian`,
  `Papers.«arxiv-2501.06300».pauliMat_mul_self`,
  `Papers.«arxiv-2501.06300».pauliMat_mem_unitaryGroup`,
  `Papers.«arxiv-2501.06300».pauliMat_trace`, `Papers.«arxiv-2501.06300».pauliMat_mul_anticomm`,
  `Papers.«arxiv-2501.06300».pauliMat_conj`: complex Pauli triple $(\sigma_1, \sigma_2, \sigma_3)$
  on `Fin 3`.
* `Papers.«arxiv-2501.06300».akltPauliCore`,
  `Papers.«arxiv-2501.06300».sum_akltPauliCore_conjTranspose_mul`,
  `Papers.«arxiv-2501.06300».sum_akltPauliCore_mul_conjTranspose`,
  `Papers.«arxiv-2501.06300».sum_frobeniusNorm_sq_akltPauliCore`: Pauli-basis AKLT cores
  $G^x = \frac{1}{\sqrt{3}}\sigma_x$ in simultaneous left- and right-canonical form.
* `Papers.«arxiv-2501.06300».mpsChain`, `Papers.«arxiv-2501.06300».mpsChain_append`,
  `Papers.«arxiv-2501.06300».akltPbcAmp`, `Papers.«arxiv-2501.06300».akltObcAmp`,
  `Papers.«arxiv-2501.06300».akltObcRank`, `Papers.«arxiv-2501.06300».akltObcTT`,
  `Papers.«arxiv-2501.06300».eval_akltObcTT`: periodic (PBC) and open (OBC) AKLT amplitudes and
  explicit bond-dimension-$2$ `TensorTrain.TTDecomposition` realizing the OBC state.
* `Papers.«arxiv-2501.06300».sigmaMinus`, `Papers.«arxiv-2501.06300».sigmaZero`,
  `Papers.«arxiv-2501.06300».sigmaPlus`, `Papers.«arxiv-2501.06300».akltSpinCore`,
  `Papers.«arxiv-2501.06300».akltBasisChange`,
  `Papers.«arxiv-2501.06300».akltBasisChange_smul_akltSpinCore`,
  `Papers.«arxiv-2501.06300».sum_akltSpinCore_conjTranspose_mul`: spin-$1$ ladder cores and
  unitary basis change to `akltPauliCore`.
* `Papers.«arxiv-2501.06300».spin2Projector`,
  `Papers.«arxiv-2501.06300».spin2Projector_isHermitian`,
  `Papers.«arxiv-2501.06300».spin2Projector_mul_self`,
  `Papers.«arxiv-2501.06300».spin2Projector_trace`,
  `Papers.«arxiv-2501.06300».spin2Projector_annihilates_akltPair`,
  `Papers.«arxiv-2501.06300».spin2Projector_annihilates_akltPbcAmp`,
  `Papers.«arxiv-2501.06300».spin2Projector_annihilates_akltObcAmp`: exact rank-$5$ spin-$2$
  projector on $\mathbb{C}^3 \otimes \mathbb{C}^3$ and $H|\Psi\rangle = 0$ on every adjacent bond.
* `Papers.«arxiv-2501.06300».akltSpinCorePaper`,
  `Papers.«arxiv-2501.06300».erratum4_unscaled_ladder_cores`: refutation of the unscaled
  ladder-operator normalization $\sigma_\pm = \sigma_1 \pm i\sigma_2$.
* `Papers.«arxiv-2501.06300».akltPhysDiag`, `Papers.«arxiv-2501.06300».akltPhysRep`,
  `Papers.«arxiv-2501.06300».akltVirtRep`, `Papers.«arxiv-2501.06300».aklt_local_symmetry`,
  `Papers.«arxiv-2501.06300».akltPbcAmp_symm`, `Papers.«arxiv-2501.06300».akltVirtProjRep`,
  `Papers.«arxiv-2501.06300».akltCocycle`,
  `Papers.«arxiv-2501.06300».isProjectiveRep_akltVirtProjRep`,
  `Papers.«arxiv-2501.06300».areProjectivelyEquiv_akltVirtProjRep_kleinPauliRep`,
  `Papers.«arxiv-2501.06300».two_nsmul_cohomologyClass_akltVirtProjRep`,
  `Papers.«arxiv-2501.06300».cohomologyClass_akltVirtProjRep_ne_zero`: global
  $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry, local intertwining, anticommutation, and nontrivial
  $2$-torsion Schur-multiplier cohomology class.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)):
* Section 4.2.1: `pauliMat`, `akltPauliCore`, `mpsChain`, `akltPbcAmp` (eq. (4.3)),
  `akltSpinCore` (eq. (4.5)), `akltBasisChange` (eq. (4.6)), `spin2Projector`,
  `spin2Projector_annihilates_akltPbcAmp`, and `erratum4_unscaled_ladder_cores`.
* Section 4.2.2: `akltObcAmp`, `akltObcTT`, `eval_akltObcTT`,
  `sum_akltPauliCore_conjTranspose_mul`, `sum_akltPauliCore_mul_conjTranspose`.
* Section 4.2.3 (Table 4.1 and eqs. (4.13)–(4.14)):
  `akltPhysDiag`, `akltPhysRep`, `akltVirtRep`, `aklt_local_symmetry`, `akltPbcAmp_symm`,
  `akltVirtProjRep`, `isProjectiveRep_akltVirtProjRep`,
  `cohomologyClass_akltVirtProjRep_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open QuantumInformation TensorTrain
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Complex Pauli Matrices $\sigma_1, \sigma_2, \sigma_3$ -/

section PauliMatrices

/-- Complex $2 \times 2$ Pauli matrices indexed by `Fin 3`: `0 ↦ σ₁`, `1 ↦ σ₂`, `2 ↦ σ₃`,
constructed directly from `pauliXMat`, `pauliYMat`, and `pauliZMat`. -/
noncomputable def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliXMat.map Complex.ofReal
  | 1 => pauliYMat
  | 2 => pauliZMat.map Complex.ofReal

/-- Definitional case split of `pauliMat`. -/
lemma pauliMat_def (i : Fin 3) :
    pauliMat i = match i with
      | 0 => pauliXMat.map Complex.ofReal
      | 1 => pauliYMat
      | 2 => pauliZMat.map Complex.ofReal := by fin_cases i <;> rfl

/-- Evaluation of `pauliMat` at `0`: $\sigma_1 = X_{\mathbb{C}}$. -/
lemma pauliMat_zero : pauliMat 0 = pauliXMat.map Complex.ofReal := rfl

/-- Evaluation of `pauliMat` at `1`: $\sigma_2 = Y$. -/
lemma pauliMat_one : pauliMat 1 = pauliYMat := rfl

/-- Evaluation of `pauliMat` at `2`: $\sigma_3 = Z_{\mathbb{C}}$. -/
lemma pauliMat_two : pauliMat 2 = pauliZMat.map Complex.ofReal := rfl

/-- Entrywise evaluation of `pauliMat`. -/
@[simp, grind =] lemma pauliMat_apply (i : Fin 3) (a b : Fin 2) :
    pauliMat i a b = match i with
      | 0 => Complex.ofReal (pauliXMat a b)
      | 1 => pauliYMat a b
      | 2 => Complex.ofReal (pauliZMat a b) := by fin_cases i <;> rfl

/-- Every complex Pauli matrix $\sigma_i$ is Hermitian: $\sigma_i^\dagger = \sigma_i$. -/
lemma pauliMat_isHermitian (i : Fin 3) : (pauliMat i).IsHermitian := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp
  · exact pauliYMat_isHermitian
  · ext a b; fin_cases a <;> fin_cases b <;> simp

@[simp, grind =] lemma pauliMat_conjTranspose (i : Fin 3) : (pauliMat i)ᴴ = pauliMat i :=
  pauliMat_isHermitian i

/-- Every complex Pauli matrix is an involution: $\sigma_i \sigma_i = I_2$. -/
@[simp, grind =] lemma pauliMat_mul_self (i : Fin 3) : pauliMat i * pauliMat i = 1 := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact pauliYMat_mul_self
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every complex Pauli matrix is unitary: $\sigma_i \in U(2)$. -/
lemma pauliMat_mem_unitaryGroup (i : Fin 3) : pauliMat i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliMat_conjTranspose,
    pauliMat_mul_self]

/-- Every complex Pauli matrix is traceless: $\mathrm{tr}(\sigma_i) = 0$. -/
@[simp, grind =] lemma pauliMat_trace (i : Fin 3) : (pauliMat i).trace = 0 := by
  fin_cases i <;> simp [Matrix.trace, Fin.sum_univ_two]

/-- Cyclic Pauli product $\sigma_1 \sigma_2 = i \sigma_3$. -/
@[simp] lemma pauliMat_zero_mul_one : pauliMat 0 * pauliMat 1 = Complex.I • pauliMat 2 :=
  pauliXMat_map_mul_pauliYMat

/-- Cyclic Pauli product $\sigma_2 \sigma_3 = i \sigma_1$. -/
@[simp] lemma pauliMat_one_mul_two : pauliMat 1 * pauliMat 2 = Complex.I • pauliMat 0 :=
  pauliYMat_mul_pauliZMat_map

/-- Cyclic Pauli product $\sigma_3 \sigma_1 = i \sigma_2$. -/
@[simp] lemma pauliMat_two_mul_zero : pauliMat 2 * pauliMat 0 = Complex.I • pauliMat 1 :=
  pauliZMat_map_mul_pauliXMat_map

/-- Distinct complex Pauli matrices anticommute: $\sigma_i \sigma_j = -\sigma_j \sigma_i$ for
$i \ne j$. -/
lemma pauliMat_mul_anticomm {i j : Fin 3} (hij : i ≠ j) :
    pauliMat i * pauliMat j = -(pauliMat j * pauliMat i) := by
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact eq_neg_of_add_eq_zero_left pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact eq_neg_of_add_eq_zero_right pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map
  · exact eq_neg_of_add_eq_zero_left pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact eq_neg_of_add_eq_zero_right pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat

/-- Reverse cyclic Pauli product $\sigma_2 \sigma_1 = -i \sigma_3$. -/
@[simp] lemma pauliMat_one_mul_zero : pauliMat 1 * pauliMat 0 = -(Complex.I • pauliMat 2) := by
  rw [pauliMat_mul_anticomm (by decide), pauliMat_zero_mul_one]

/-- Reverse cyclic Pauli product $\sigma_3 \sigma_2 = -i \sigma_1$. -/
@[simp] lemma pauliMat_two_mul_one : pauliMat 2 * pauliMat 1 = -(Complex.I • pauliMat 0) := by
  rw [pauliMat_mul_anticomm (by decide), pauliMat_one_mul_two]

/-- Reverse cyclic Pauli product $\sigma_1 \sigma_3 = -i \sigma_2$. -/
@[simp] lemma pauliMat_zero_mul_two : pauliMat 0 * pauliMat 2 = -(Complex.I • pauliMat 1) := by
  rw [pauliMat_mul_anticomm (by decide), pauliMat_two_mul_zero]

/-- Conjugation law for complex Pauli matrices:
$\sigma_i \sigma_j \sigma_i = \sigma_j$ if $i = j$ and $-\sigma_j$ otherwise. -/
@[simp, grind =] lemma pauliMat_conj (i j : Fin 3) :
    pauliMat i * pauliMat j * pauliMat i = if i = j then pauliMat j else -pauliMat j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    rw [pauliMat_mul_anticomm hij, neg_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]

/-- Squared Frobenius norm of every complex Pauli matrix equals $2$. -/
@[simp] lemma frobeniusNorm_sq_pauliMat (i : Fin 3) : ‖pauliMat i‖ ^ 2 = 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  fin_cases i <;> norm_num [Fin.sum_univ_two, Complex.normSq_apply]

end PauliMatrices

/-! ### 2. AKLT Pauli-Basis MPS Cores, PBC/OBC Amplitudes, and Canonical Form -/

section AKLTPauliMPS

/-- Pauli-basis AKLT matrix product state core $G^x = \frac{1}{\sqrt{3}}\sigma_x$. -/
noncomputable def akltPauliCore (x : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) • pauliMat x

/-- Definitional expansion of `akltPauliCore`. -/
lemma akltPauliCore_def (x : Fin 3) :
    akltPauliCore x = ((1 / Real.sqrt 3 : ℝ) : ℂ) • pauliMat x := rfl

@[simp, grind =] lemma akltPauliCore_apply (x : Fin 3) (a b : Fin 2) :
    akltPauliCore x a b = ((1 / Real.sqrt 3 : ℝ) : ℂ) * pauliMat x a b := rfl

/-- Every Pauli-basis AKLT core is Hermitian: $(G^x)^\dagger = G^x$. -/
lemma akltPauliCore_isHermitian (x : Fin 3) : (akltPauliCore x).IsHermitian := by
  rw [Matrix.IsHermitian, akltPauliCore_def, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, pauliMat_conjTranspose]

@[simp, grind =] lemma akltPauliCore_conjTranspose (x : Fin 3) :
    (akltPauliCore x)ᴴ = akltPauliCore x := akltPauliCore_isHermitian x

@[simp, grind =] lemma akltPauliCore_mul_self (x : Fin 3) :
    akltPauliCore x * akltPauliCore x = ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [akltPauliCore_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMat_mul_self,
    ← Complex.ofReal_mul]
  congr 1; norm_cast; field_simp; norm_num

/-- Left-canonical normalization of the Pauli-basis AKLT cores:
$\sum_{x=0}^2 (G^x)^\dagger G^x = I_2$. -/
theorem sum_akltPauliCore_conjTranspose_mul :
    ∑ x : Fin 3, (akltPauliCore x)ᴴ * akltPauliCore x = 1 := by
  simp only [akltPauliCore_conjTranspose, akltPauliCore_mul_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← smul_assoc]; norm_num

/-- Right-canonical normalization of the Pauli-basis AKLT cores:
$\sum_{x=0}^2 G^x (G^x)^\dagger = I_2$. -/
theorem sum_akltPauliCore_mul_conjTranspose :
    ∑ x : Fin 3, akltPauliCore x * (akltPauliCore x)ᴴ = 1 := by
  simpa only [akltPauliCore_conjTranspose] using sum_akltPauliCore_conjTranspose_mul

/-- Total squared Frobenius norm of the Pauli-basis AKLT cores equals $2$:
$\sum_{x=0}^2 \|G^x\|_F^2 = 2$. -/
theorem sum_frobeniusNorm_sq_akltPauliCore : ∑ x : Fin 3, ‖akltPauliCore x‖ ^ 2 = 2 := by
  have h1 (x : Fin 3) : ‖akltPauliCore x‖ ^ 2 = 2 / 3 := by
    rw [akltPauliCore_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow, frobeniusNorm_sq_pauliMat, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]; ring
  simp [h1]; norm_num

/-- Matrix chain product $A(x_0) A(x_1) \cdots A(x_{n-1})$ of a site-independent $2 \times 2$
MPS core family $A : \mathrm{Fin}\,3 \to \mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def mpsChain (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (n : ℕ) → (Fin n → Fin 3) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, x => mpsChain A n (Fin.init x) * A (x (Fin.last n))

@[simp, grind =] lemma mpsChain_zero (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin 0 → Fin 3) : mpsChain A 0 x = 1 := rfl

@[simp, grind =] lemma mpsChain_succ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (x : Fin (n + 1) → Fin 3) :
    mpsChain A (n + 1) x = mpsChain A n (Fin.init x) * A (x (Fin.last n)) := rfl

@[grind =] lemma mpsChain_one (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin 1 → Fin 3) : mpsChain A 1 x = A (x 0) := by simp [mpsChain_succ]

@[grind =] lemma mpsChain_two (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin 2 → Fin 3) : mpsChain A 2 x = A (x 0) * A (x 1) := by simp [mpsChain_succ, Fin.init]

private lemma mpsChain_cast (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {m n : ℕ} (h : m = n)
    (x : Fin m → Fin 3) : mpsChain A n (x ∘ Fin.cast h.symm) = mpsChain A m x := by subst h; rfl

/-- Splitting `mpsChain` on a concatenation `Fin.append x y` yields the matrix product of the
left and right chains. -/
theorem mpsChain_append (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {m n : ℕ}
    (x : Fin m → Fin 3) (y : Fin n → Fin 3) :
    mpsChain A (m + n) (Fin.append x y) = mpsChain A m x * mpsChain A n y := by
  induction n with
  | zero =>
    have happ : Fin.append x y = x ∘ Fin.cast (Nat.add_zero m) := by
      funext k
      have hk : k = Fin.castAdd 0 (Fin.cast (Nat.add_zero m) k) := by ext; rfl
      conv_lhs => rw [hk]
      rw [Fin.append_left]; rfl
    rw [happ, mpsChain_cast A (Nat.add_zero m).symm, mpsChain_zero, Matrix.mul_one]
  | succ n ih =>
    have hlen : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    let z : Fin ((m + n) + 1) → Fin 3 := Fin.append x y ∘ Fin.cast hlen.symm
    have hchain : mpsChain A (m + (n + 1)) (Fin.append x y) = mpsChain A ((m + n) + 1) z :=
      (mpsChain_cast A hlen (Fin.append x y)).symm
    have hinit : Fin.init z = Fin.append x (Fin.init y) := by
      funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hc : Fin.cast hlen.symm (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i := by
          ext; simp
        dsimp only [Fin.init, z, Function.comp_apply]; rw [hc, Fin.append_left, Fin.append_left]
      · have hc : Fin.cast hlen.symm (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := by
          ext; simp [Fin.natAdd]
        dsimp only [Fin.init, z, Function.comp_apply]
        rw [hc, Fin.append_right, Fin.append_right]; rfl
    have hlast : z (Fin.last (m + n)) = y (Fin.last n) := by
      have hc : Fin.cast hlen.symm (Fin.last (m + n)) = Fin.natAdd m (Fin.last n) := by
        ext; simp [Fin.natAdd]
      dsimp only [z, Function.comp_apply]; rw [hc, Fin.append_right]
    rw [hchain, mpsChain_succ, hinit, hlast, ih, mpsChain_succ, Matrix.mul_assoc]

private lemma mpsChain_succ_left (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (x : Fin (n + 1) → Fin 3) : mpsChain A (n + 1) x = A (x 0) * mpsChain A n (Fin.tail x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hinit_tail : Fin.tail (Fin.init x) = Fin.init (Fin.tail x) := by funext k; rfl
    have hlast : Fin.tail x (Fin.last n) = x (Fin.last (n + 1)) := by simp [Fin.tail, Fin.succ_last]
    rw [mpsChain_succ, ih (Fin.init x), show Fin.init x 0 = x 0 from rfl, hinit_tail,
      Matrix.mul_assoc, mpsChain_succ, hlast]

/-- Periodic boundary condition (PBC) AKLT state amplitude on $n$ spin-$1$ sites:
$\Psi_{\mathrm{PBC}}(x) = \mathrm{tr}(G^{x_0} \cdots G^{x_{n-1}})$. -/
noncomputable def akltPbcAmp (n : ℕ) (x : Fin n → Fin 3) : ℂ :=
  (mpsChain akltPauliCore n x).trace

/-- Definitional expansion of `akltPbcAmp`. -/
lemma akltPbcAmp_def (n : ℕ) (x : Fin n → Fin 3) :
    akltPbcAmp n x = (mpsChain akltPauliCore n x).trace := rfl

@[simp, grind =] lemma akltPbcAmp_apply (n : ℕ) (x : Fin n → Fin 3) :
    akltPbcAmp n x = (mpsChain akltPauliCore n x).trace := rfl

/-- Open boundary condition (OBC) AKLT state amplitude on $n$ spin-$1$ sites:
$\Psi_{\mathrm{OBC}}(x) = \langle 0 | G^{x_0} \cdots G^{x_{n-1}} | 0 \rangle$. -/
noncomputable def akltObcAmp (n : ℕ) (x : Fin n → Fin 3) : ℂ :=
  mpsChain akltPauliCore n x 0 0

/-- Definitional expansion of `akltObcAmp`. -/
lemma akltObcAmp_def (n : ℕ) (x : Fin n → Fin 3) :
    akltObcAmp n x = mpsChain akltPauliCore n x 0 0 := rfl

@[simp, grind =] lemma akltObcAmp_apply (n : ℕ) (x : Fin n → Fin 3) :
    akltObcAmp n x = mpsChain akltPauliCore n x 0 0 := rfl

/-- Bond-rank profile for the $n$-site open-boundary AKLT tensor train: boundary ranks
$r_0 = r_n = 1$ and interior bond ranks $r_k = 2$ for $0 < k < n$. -/
def akltObcRank (n : ℕ) (k : Fin (n + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = n then 1 else 2

/-- Definitional expansion of `akltObcRank`. -/
lemma akltObcRank_def (n : ℕ) (k : Fin (n + 1)) :
    akltObcRank n k = if k.1 = 0 ∨ k.1 = n then 1 else 2 := rfl

@[simp, grind =] lemma akltObcRank_zero (n : ℕ) : akltObcRank n 0 = 1 := by simp [akltObcRank_def]

@[simp, grind =] lemma akltObcRank_last (n : ℕ) : akltObcRank n (Fin.last n) = 1 := by
  simp [akltObcRank_def]

/-- Interior bond rank of `akltObcRank` equals $2$ for $0 < k < n$. -/
lemma akltObcRank_interior {n : ℕ} {k : Fin (n + 1)} (hk0 : 0 < k.1) (hkn : k.1 < n) :
    akltObcRank n k = 2 := by simp [akltObcRank_def, hk0.ne', hkn.ne]

/-- Every bond rank of `akltObcRank` is at most $2$. -/
lemma akltObcRank_le_two (n : ℕ) (k : Fin (n + 1)) : akltObcRank n k ≤ 2 := by
  rw [akltObcRank_def]; split_ifs <;> omega

/-- The left boundary bond rank of `akltObcRank` is nonzero. -/
instance instNeZeroAkltObcRankZero (n : ℕ) : NeZero (akltObcRank n 0) := by
  rw [akltObcRank_zero]; infer_instance

/-- The right boundary bond rank of `akltObcRank` is nonzero. -/
instance instNeZeroAkltObcRankLast (n : ℕ) : NeZero (akltObcRank n (Fin.last n)) := by
  rw [akltObcRank_last]; infer_instance

/-- Explicit open-boundary AKLT tensor-train decomposition of bond dimension $2$, with boundary
vectors $G_1^{x_1} = \langle 0 | G^{x_1}$ and $G_n^{x_n} = G^{x_n} | 0 \rangle$ and interior cores
$G_k^{x_k} = G^{x_k}$. -/
noncomputable def akltObcTT (n : ℕ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 3) (akltObcRank n) ℂ where
  cores p α s β :=
    akltPauliCore s
      ⟨α.1, lt_of_lt_of_le α.2 (akltObcRank_le_two n p.castSucc)⟩
      ⟨β.1, lt_of_lt_of_le β.2 (akltObcRank_le_two n p.succ)⟩

@[simp, grind =] lemma cores_akltObcTT (n : ℕ) (p : Fin n)
    (α : Fin (akltObcRank n p.castSucc)) (s : Fin 3) (β : Fin (akltObcRank n p.succ)) :
    (akltObcTT n).cores p α s β =
      akltPauliCore s
        ⟨α.1, lt_of_lt_of_le α.2 (akltObcRank_le_two n p.castSucc)⟩
        ⟨β.1, lt_of_lt_of_le β.2 (akltObcRank_le_two n p.succ)⟩ := rfl

private lemma akltObcTT_prefixMat_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 3)
    (α : Fin (akltObcRank n ⟨0, Nat.zero_lt_succ n⟩))
    (β : Fin (akltObcRank n ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (akltObcTT n).prefixMat k hk x α β =
      mpsChain akltPauliCore k (fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
        0 ⟨β.1, lt_of_lt_of_le β.2 (akltObcRank_le_two n _)⟩ := by
  induction k with
  | zero =>
    have hr0 : akltObcRank n ⟨0, Nat.zero_lt_succ n⟩ = 1 := akltObcRank_zero n
    have hα : α.1 = 0 := by have := α.2; omega
    have hβ : β.1 = 0 := by have := β.2; omega
    have hαβ : α = β := Fin.ext (hα.trans hβ.symm)
    subst hαβ
    have hzero : (⟨α.1, lt_of_lt_of_le α.2 (akltObcRank_le_two n _)⟩ : Fin 2) = 0 := by
      ext; exact hα
    rw [TensorTrain.TTDecomposition.prefixMat_zero, mpsChain_zero, hzero,
      Matrix.one_apply_eq, Matrix.one_apply_eq]
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, mpsChain_succ,
      Matrix.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      have hr0 : akltObcRank n ⟨0, Nat.zero_lt_succ n⟩ = 1 := akltObcRank_zero n
      let γ0 : Fin (akltObcRank n ⟨0, Nat.zero_lt_succ n⟩) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single γ0]
      · rw [ih (Nat.le_of_succ_le hk) γ0, mpsChain_zero, TensorTrain.TTDecomposition.slice_apply,
          cores_akltObcTT, Fin.sum_univ_two]; simp [γ0, Matrix.one_apply]
      · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.2; omega
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hrk : akltObcRank n ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = 2 :=
        akltObcRank_interior (Nat.pos_of_ne_zero hk0) hk
      have hsum :
          ∑ γ : Fin (akltObcRank n ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            (akltObcTT n).prefixMat k (Nat.le_of_succ_le hk) x α γ *
              (akltObcTT n).slice ⟨k, hk⟩ (x ⟨k, hk⟩) γ β =
          ∑ γ : Fin 2,
            mpsChain akltPauliCore k
              (fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩) 0 γ *
              akltPauliCore (x ⟨k, hk⟩) γ
                ⟨β.1, lt_of_lt_of_le β.2 (akltObcRank_le_two n _)⟩ := by
        refine Fintype.sum_equiv (finCongr hrk) _ _ fun γ ↦ ?_
        rw [ih (Nat.le_of_succ_le hk) γ, TensorTrain.TTDecomposition.slice_apply, cores_akltObcTT]
        rfl
      rw [hsum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rfl

/-- Evaluating the explicit bond-dimension-$2$ tensor train `akltObcTT n` recovers the open
boundary AKLT amplitude `akltObcAmp n` for every chain length $n$ (in particular $n \ge 2$). -/
theorem eval_akltObcTT (n : ℕ) : (akltObcTT n).eval = akltObcAmp n := by
  funext x
  rw [TensorTrain.TTDecomposition.eval_def, akltObcAmp_apply]
  exact akltObcTT_prefixMat_eq n le_rfl x _ _

end AKLTPauliMPS

/-! ### 3. Spin-Basis Ladder Cores, Unitary Basis Change, Spin-2 Projector, and Erratum 4 -/

section AKLTSpinBasisAndProjector

/-- Spin-$1/2$ lowering matrix $\sigma_- = \frac{1}{2}(\sigma_1 - i\sigma_2)$. -/
noncomputable def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliMat 0 - Complex.I • pauliMat 1)

/-- Spin-$1/2$ diagonal matrix $\sigma_0 = \sigma_3$. -/
noncomputable def sigmaZero : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 2

/-- Spin-$1/2$ raising matrix $\sigma_+ = \frac{1}{2}(\sigma_1 + i\sigma_2)$. -/
noncomputable def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliMat 0 + Complex.I • pauliMat 1)

/-- Definitional expansion of `sigmaMinus`. -/
lemma sigmaMinus_def : sigmaMinus = (1 / 2 : ℂ) • (pauliMat 0 - Complex.I • pauliMat 1) := rfl

/-- Definitional expansion of `sigmaZero`. -/
lemma sigmaZero_def : sigmaZero = pauliMat 2 := rfl

/-- Definitional expansion of `sigmaPlus`. -/
lemma sigmaPlus_def : sigmaPlus = (1 / 2 : ℂ) • (pauliMat 0 + Complex.I • pauliMat 1) := rfl

@[simp, grind =] lemma sigmaMinus_apply (a b : Fin 2) :
    sigmaMinus a b = if a = 1 ∧ b = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [sigmaMinus_def, Matrix.sub_apply]; ring

@[simp, grind =] lemma sigmaPlus_apply (a b : Fin 2) :
    sigmaPlus a b = if a = 0 ∧ b = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [sigmaPlus_def, Matrix.add_apply]; ring

@[simp, grind =] lemma sigmaZero_apply (a b : Fin 2) : sigmaZero a b = pauliMat 2 a b := rfl

/-- Corrected AKLT spin-basis MPS cores ($0 \mapsto G^- = -\sqrt{2/3}\,\sigma_-$,
$1 \mapsto G^0 = -\sqrt{1/3}\,\sigma_0$, $2 \mapsto G^+ = \sqrt{2/3}\,\sigma_+$). -/
noncomputable def akltSpinCore : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (-Real.sqrt (2 / 3) : ℝ) • sigmaMinus
  | 1 => (-Real.sqrt (1 / 3) : ℝ) • sigmaZero
  | 2 => (Real.sqrt (2 / 3) : ℝ) • sigmaPlus

/-- Definitional case split of `akltSpinCore`. -/
lemma akltSpinCore_def (y : Fin 3) :
    akltSpinCore y = match y with
      | 0 => (-Real.sqrt (2 / 3) : ℝ) • sigmaMinus
      | 1 => (-Real.sqrt (1 / 3) : ℝ) • sigmaZero
      | 2 => (Real.sqrt (2 / 3) : ℝ) • sigmaPlus := by fin_cases y <;> rfl

@[simp, grind =] lemma akltSpinCore_zero :
    akltSpinCore 0 = (-Real.sqrt (2 / 3) : ℝ) • sigmaMinus := rfl

@[simp, grind =] lemma akltSpinCore_one :
    akltSpinCore 1 = (-Real.sqrt (1 / 3) : ℝ) • sigmaZero := rfl

@[simp, grind =] lemma akltSpinCore_two :
    akltSpinCore 2 = (Real.sqrt (2 / 3) : ℝ) • sigmaPlus := rfl

/-- Explicit $3 \times 3$ unitary physical change-of-basis matrix $U \in U(3)$ sending the
spin-$1$ ladder cores `akltSpinCore` to the Pauli-basis cores `akltPauliCore`. -/
noncomputable def akltBasisChange : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of fun
    | 0, 0 => -((1 / Real.sqrt 2 : ℝ) : ℂ) | 0, 1 => 0 | 0, 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | 1, 0 => -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) | 1, 1 => 0
    | 1, 2 => -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
    | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
    · field_simp [hs2]; rw [hsq]; norm_num
    · field_simp [hs2]; rw [Complex.I_sq, hsq]; norm_num⟩

/-- Entrywise expansion of the underlying matrix of `akltBasisChange`. -/
lemma akltBasisChange_def :
    (akltBasisChange : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of fun
      | 0, 0 => -((1 / Real.sqrt 2 : ℝ) : ℂ) | 0, 1 => 0 | 0, 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ)
      | 1, 0 => -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) | 1, 1 => 0
      | 1, 2 => -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 0 := rfl

/-- The unitary basis change `akltBasisChange` maps the spin-basis AKLT cores `akltSpinCore`
exactly onto the Pauli-basis cores `akltPauliCore`. -/
theorem akltBasisChange_smul_akltSpinCore (x : Fin 3) :
    ∑ y : Fin 3, (akltBasisChange : Matrix (Fin 3) (Fin 3) ℂ) x y • akltSpinCore y =
      akltPauliCore x := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  ext a b; fin_cases x <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, akltBasisChange_def, Matrix.sum_apply, Complex.real_smul] <;>
    field_simp [hs2, hs3]

/-- The corrected spin-basis AKLT cores satisfy the left-canonical condition
$\sum_{y=0}^2 (G^y)^\dagger G^y = I_2$. -/
theorem sum_akltSpinCore_conjTranspose_mul :
    ∑ y : Fin 3, (akltSpinCore y)ᴴ * akltSpinCore y = 1 := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.real_smul] <;>
    field_simp [hs3] <;> rw [hsq2, hsq3] <;> norm_num

/-- Two-site spin-$2$ projector $P^{(2)}$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$ in the
Cartesian/Pauli spin-$1$ basis:
$P^{(2)}_{(a,b),(x,y)} = \frac{1}{2}(\delta_{a,x}\delta_{b,y} + \delta_{a,y}\delta_{b,x}) -
\frac{1}{3}\delta_{a,b}\delta_{x,y}$. -/
noncomputable def spin2Projector : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
      (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)) -
    (1 / 3 : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0)

/-- Definitional expansion of `spin2Projector`. -/
lemma spin2Projector_def :
    spin2Projector = Matrix.of fun p q ↦
      (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)) -
      (1 / 3 : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) := rfl

@[simp, grind =] lemma spin2Projector_apply (a b x y : Fin 3) :
    spin2Projector (a, b) (x, y) =
      (1 / 2 : ℂ) * ((if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0)) -
      (1 / 3 : ℂ) * (if a = b ∧ x = y then 1 else 0) := rfl

/-- The spin-$2$ projector $P^{(2)}$ is Hermitian: $(P^{(2)})^\dagger = P^{(2)}$. -/
theorem spin2Projector_isHermitian : spin2Projector.IsHermitian := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp only [Matrix.conjTranspose_apply, spin2Projector_apply, star_sub, star_mul', star_add,
    star_div₀, star_one, star_ofNat]
  have h1 : (x = a ∧ y = b) ↔ (a = x ∧ b = y) := by tauto
  have h2 : (x = b ∧ y = a) ↔ (a = y ∧ b = x) := by tauto
  have h3 : (x = y ∧ a = b) ↔ (a = b ∧ x = y) := by tauto
  simp only [h1, h2, h3]; split_ifs <;> simp

/-- The spin-$2$ projector $P^{(2)}$ is idempotent: $P^{(2)} P^{(2)} = P^{(2)}$. -/
theorem spin2Projector_mul_self : spin2Projector * spin2Projector = spin2Projector := by
  ext ⟨a, b⟩ ⟨x, y⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_three] <;> norm_num

/-- The rank (trace) of the spin-$2$ projector on $\mathbb{C}^3 \otimes \mathbb{C}^3$ equals $5$. -/
theorem spin2Projector_trace : spin2Projector.trace = 5 := by
  rw [Matrix.trace, Fintype.sum_prod_type]; simp [Fin.sum_univ_three]; norm_num

/-- Exact local AKLT annihilation: the spin-$2$ projector annihilates every two-site Pauli-basis
AKLT core product $G^x G^y$:
$\sum_{x,y} P^{(2)}_{(a,b),(x,y)} G^x G^y = 0$. -/
theorem spin2Projector_annihilates_akltPair (a b : Fin 3) :
    ∑ p : Fin 3 × Fin 3, spin2Projector (a, b) p • (akltPauliCore p.1 * akltPauliCore p.2) = 0 := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  ext r s; rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
    simp [Fin.sum_univ_three, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs3]
  all_goals rw [hsq3]; norm_num

/-- Two-site operator action on sites `(i, j)` of an $n$-site spin-$1$ state amplitude $\psi$. -/
def applyTwoSiteOp {n : ℕ} (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (i j : Fin n) (ψ : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) : ℂ :=
  ∑ p : Fin 3 × Fin 3, O (x i, x j) p * ψ (Function.update (Function.update x i p.1) j p.2)

/-- Definitional expansion of `applyTwoSiteOp`. -/
lemma applyTwoSiteOp_def {n : ℕ} (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (i j : Fin n) (ψ : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) :
    applyTwoSiteOp O i j ψ x =
      ∑ p : Fin 3 × Fin 3, O (x i, x j) p *
        ψ (Function.update (Function.update x i p.1) j p.2) := rfl

@[simp, grind =] lemma applyTwoSiteOp_apply {n : ℕ} (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (i j : Fin n) (ψ : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) :
    applyTwoSiteOp O i j ψ x =
      ∑ p : Fin 3 × Fin 3, O (x i, x j) p *
        ψ (Function.update (Function.update x i p.1) j p.2) := rfl

private lemma mpsChain_split_adj (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    {i : ℕ} (hi : i + 1 < n) (x : Fin n → Fin 3) :
    mpsChain A n x =
      mpsChain A i (fun k ↦ x ⟨k.1, by omega⟩) *
        (A (x ⟨i, by omega⟩) * A (x ⟨i + 1, hi⟩)) *
        mpsChain A (n - (i + 2)) (fun k ↦ x ⟨i + 2 + k.1, by omega⟩) := by
  have hlen : n = (i + 2) + (n - (i + 2)) := by omega
  let xL : Fin i → Fin 3 := fun k ↦ x ⟨k.1, by omega⟩
  let xM : Fin 2 → Fin 3 := fun k ↦ x ⟨i + k.1, by omega⟩
  let xR : Fin (n - (i + 2)) → Fin 3 := fun k ↦ x ⟨i + 2 + k.1, by omega⟩
  have hx : x = (Fin.append (Fin.append xL xM) xR) ∘ Fin.cast hlen := by
    funext k; simp only [Function.comp_apply]
    by_cases hk1 : k.1 < i
    · have hk2 : k.1 < i + 2 := by omega
      have hcast1 : Fin.cast hlen k = Fin.castAdd (n - (i + 2)) ⟨k.1, hk2⟩ := by ext; simp
      rw [hcast1, Fin.append_left, show (⟨k.1, hk2⟩ : Fin (i + 2)) = Fin.castAdd 2 ⟨k.1, hk1⟩
        from rfl, Fin.append_left]
    · by_cases hk2 : k.1 < i + 2
      · have hcast1 : Fin.cast hlen k = Fin.castAdd (n - (i + 2)) ⟨k.1, hk2⟩ := by ext; simp
        have hcast2 : (⟨k.1, hk2⟩ : Fin (i + 2)) = Fin.natAdd i ⟨k.1 - i, by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hcast1, Fin.append_left, hcast2, Fin.append_right]
        dsimp only [xM]; congr 1; ext; dsimp; omega
      · have hcast1 : Fin.cast hlen k = Fin.natAdd (i + 2) ⟨k.1 - (i + 2), by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hcast1, Fin.append_right]; dsimp only [xR]; congr 1; ext; dsimp; omega
  have hchain : mpsChain A n x = mpsChain A ((i + 2) + (n - (i + 2)))
      (Fin.append (Fin.append xL xM) xR) := by rw [hx]; exact mpsChain_cast A hlen.symm _
  rw [hchain, mpsChain_append, mpsChain_append, mpsChain_two]; rfl

private lemma mpsChain_sum_spin2_adj {n : ℕ} {i : ℕ} (hi : i + 1 < n) (x : Fin n → Fin 3) :
    ∑ p : Fin 3 × Fin 3,
      spin2Projector (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩) p •
        mpsChain akltPauliCore n
          (Function.update (Function.update x ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2) = 0 := by
  let L := mpsChain akltPauliCore i (fun k ↦ x ⟨k.1, by omega⟩)
  let R := mpsChain akltPauliCore (n - (i + 2)) (fun k ↦ x ⟨i + 2 + k.1, by omega⟩)
  have hterm (p : Fin 3 × Fin 3) :
      mpsChain akltPauliCore n
        (Function.update (Function.update x ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2) =
      L * (akltPauliCore p.1 * akltPauliCore p.2) * R := by
    rw [mpsChain_split_adj akltPauliCore hi]
    have hL : (fun k : Fin i ↦
        Function.update (Function.update x ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2
          ⟨k.1, by omega⟩) = fun k : Fin i ↦ x ⟨k.1, by omega⟩ := by
      funext k
      have hne1 : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Function.update, hne1, hne2]
    have hR : (fun k : Fin (n - (i + 2)) ↦
        Function.update (Function.update x ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2
          ⟨i + 2 + k.1, by omega⟩) = fun k : Fin (n - (i + 2)) ↦ x ⟨i + 2 + k.1, by omega⟩ := by
      funext k
      have hne1 : (⟨i + 2 + k.1, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨i + 2 + k.1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Function.update, hne1, hne2]
    have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hL, hR, Function.update_self, Function.update_of_ne hne]; rfl
  simp_rw [hterm]
  calc ∑ p : Fin 3 × Fin 3,
        spin2Projector (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩) p •
          (L * (akltPauliCore p.1 * akltPauliCore p.2) * R)
      = L * (∑ p : Fin 3 × Fin 3,
          spin2Projector (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩) p •
            (akltPauliCore p.1 * akltPauliCore p.2)) * R := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = 0 := by rw [spin2Projector_annihilates_akltPair, Matrix.mul_zero, Matrix.zero_mul]

/-- The open-boundary AKLT state is annihilated by the spin-$2$ projector on every interior
adjacent bond $(i, i + 1)$. -/
theorem spin2Projector_annihilates_akltObcAmp {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    applyTwoSiteOp spin2Projector ⟨i, by omega⟩ ⟨i + 1, hi⟩ (akltObcAmp n) = 0 := by
  funext x
  have h := congrFun (congrFun (mpsChain_sum_spin2_adj hi x) 0) 0
  simpa only [applyTwoSiteOp_apply, akltObcAmp_apply, Pi.zero_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using h

/-- The periodic-boundary AKLT state is annihilated by the spin-$2$ projector on every interior
adjacent bond $(i, i + 1)$. -/
theorem spin2Projector_annihilates_akltPbcAmp_adj {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    applyTwoSiteOp spin2Projector ⟨i, by omega⟩ ⟨i + 1, hi⟩ (akltPbcAmp n) = 0 := by
  funext x
  have h := congrArg Matrix.trace (mpsChain_sum_spin2_adj hi x)
  simpa only [applyTwoSiteOp_apply, akltPbcAmp_apply, Pi.zero_apply, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_zero] using h

/-- The periodic-boundary AKLT state is annihilated by the spin-$2$ projector on the periodic
wrap-around bond $(n - 1, 0)$ for every $n \ge 2$. -/
theorem spin2Projector_annihilates_akltPbcAmp_wrap {n : ℕ} (hn : 2 ≤ n) :
    applyTwoSiteOp spin2Projector ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (akltPbcAmp n) = 0 := by
  funext x
  let xM : Fin (n - 2) → Fin 3 := fun k ↦ x ⟨k.1 + 1, by omega⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := mpsChain akltPauliCore (n - 2) xM
  have hsplit (y : Fin n → Fin 3) (hmid : ∀ k : Fin (n - 2), y ⟨k.1 + 1, by omega⟩ = xM k) :
      (mpsChain akltPauliCore n y).trace =
        ((akltPauliCore (y ⟨n - 1, by omega⟩) * akltPauliCore (y ⟨0, by omega⟩)) * M).trace := by
    have hlen : n = (n - 1) + 1 := by omega
    have h1 : mpsChain akltPauliCore n y =
        mpsChain akltPauliCore (n - 1) (fun k ↦ y ⟨k.1, by omega⟩) *
          akltPauliCore (y ⟨n - 1, by omega⟩) := by
      have hy : y = (fun k : Fin ((n - 1) + 1) ↦ y ⟨k.1, by omega⟩) ∘ Fin.cast hlen := by
        funext k; rfl
      rw [hy, mpsChain_cast akltPauliCore hlen.symm, mpsChain_succ]; rfl
    have h2 : mpsChain akltPauliCore (n - 1) (fun k ↦ y ⟨k.1, by omega⟩) =
        akltPauliCore (y ⟨0, by omega⟩) * M := by
      have hy2 : (fun k : Fin (n - 1) ↦ y ⟨k.1, by omega⟩) =
          (fun k : Fin ((n - 2) + 1) ↦ y ⟨k.1, by omega⟩) ∘
            Fin.cast (by omega : n - 1 = (n - 2) + 1) := by funext k; rfl
      rw [hy2, mpsChain_cast akltPauliCore (by omega : (n - 2) + 1 = n - 1), mpsChain_succ_left]
      congr 1; congr 1; funext k; exact hmid k
    rw [h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hupd (p : Fin 3 × Fin 3) :
      akltPbcAmp n (Function.update (Function.update x ⟨n - 1, by omega⟩ p.1) ⟨0, by omega⟩ p.2) =
        ((akltPauliCore p.1 * akltPauliCore p.2) * M).trace := by
    rw [akltPbcAmp_apply, hsplit]
    · simp only [Function.update_self, Function.update_of_ne hne]
    · intro k
      have hk1 : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hk2 : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Function.update, hk1, hk2, xM]
  simp only [applyTwoSiteOp_apply, Pi.zero_apply, hupd]
  calc ∑ p : Fin 3 × Fin 3,
        spin2Projector (x ⟨n - 1, by omega⟩, x ⟨0, by omega⟩) p *
          ((akltPauliCore p.1 * akltPauliCore p.2) * M).trace
      = ((∑ p : Fin 3 × Fin 3,
          spin2Projector (x ⟨n - 1, by omega⟩, x ⟨0, by omega⟩) p •
            (akltPauliCore p.1 * akltPauliCore p.2)) * M).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = 0 := by rw [spin2Projector_annihilates_akltPair, Matrix.zero_mul, Matrix.trace_zero]

/-- **Exact AKLT ground-state theorem ($H|\Psi_{\mathrm{PBC}}\rangle = 0$):** for every chain length
$n \ge 2$ and every site $i \in \mathrm{Fin}\,n$, the nearest-neighbor spin-$2$ projector
$P^{(2)}_{i, i+1 \bmod n}$ annihilates the periodic AKLT state `akltPbcAmp n`. -/
theorem spin2Projector_annihilates_akltPbcAmp {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    applyTwoSiteOp spin2Projector i ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      (akltPbcAmp n) = 0 := by
  rcases i with ⟨iv, hiv⟩
  by_cases hlast : iv + 1 < n
  · have hmod : (⟨(iv + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨iv + 1, hlast⟩ := by
      ext; exact Nat.mod_eq_of_lt hlast
    rw [hmod]; exact spin2Projector_annihilates_akltPbcAmp_adj hlast
  · have hiv_eq : iv = n - 1 := by omega
    subst hiv_eq
    have hmod : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; simp [show n - 1 + 1 = n by omega]
    rw [hmod]; exact spin2Projector_annihilates_akltPbcAmp_wrap hn

/-- The literal unscaled spin-basis AKLT cores written with $\sigma_\pm^{\mathrm{paper}} =
\sigma_1 \pm i\sigma_2$ (missing the factor $1/2$ in the spin-$1/2$ ladder operators). -/
noncomputable def akltSpinCorePaper : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (-Real.sqrt (2 / 3) : ℝ) • (pauliMat 0 - Complex.I • pauliMat 1)
  | 1 => (-Real.sqrt (1 / 3) : ℝ) • pauliMat 2
  | 2 => (Real.sqrt (2 / 3) : ℝ) • (pauliMat 0 + Complex.I • pauliMat 1)

/-- Definitional case split of `akltSpinCorePaper`. -/
lemma akltSpinCorePaper_def (x : Fin 3) :
    akltSpinCorePaper x = match x with
      | 0 => (-Real.sqrt (2 / 3) : ℝ) • (pauliMat 0 - Complex.I • pauliMat 1)
      | 1 => (-Real.sqrt (1 / 3) : ℝ) • pauliMat 2
      | 2 => (Real.sqrt (2 / 3) : ℝ) • (pauliMat 0 + Complex.I • pauliMat 1) := by
  fin_cases x <;> rfl

/-- Entrywise relation between the unscaled paper cores and the corrected spin-basis cores. -/
@[simp, grind =] lemma akltSpinCorePaper_eq_smul (x : Fin 3) :
    akltSpinCorePaper x = if x = 1 then akltSpinCore 1 else (2 : ℂ) • akltSpinCore x := by
  fin_cases x
  · ext a b; simp [akltSpinCorePaper, akltSpinCore, sigmaMinus_def, Complex.real_smul]; ring
  · simp [akltSpinCorePaper, akltSpinCore, sigmaZero_def]
  · ext a b; simp [akltSpinCorePaper, akltSpinCore, sigmaPlus_def, Complex.real_smul]; ring

/-- **Spin-$2$, $m = 0$ state vector** $|S = 2, m = 0\rangle$ (unnormalized) in the two-site
spin-$1$ basis `Fin 3 × Fin 3` (`0 ↦ -`, `1 ↦ 0`, `2 ↦ +`):
$v(-, +) = v(+, -) = 1$, $v(0, 0) = 2$, and $0$ elsewhere. -/
def spin2M0Vec (p : Fin 3 × Fin 3) : ℂ :=
  if p = (0, 2) ∨ p = (2, 0) then 1 else if p = (1, 1) then 2 else 0

/-- Definitional expansion of `spin2M0Vec`. -/
lemma spin2M0Vec_def (p : Fin 3 × Fin 3) :
    spin2M0Vec p = if p = (0, 2) ∨ p = (2, 0) then 1 else if p = (1, 1) then 2 else 0 := rfl

@[simp, grind =] lemma spin2M0Vec_apply (a b : Fin 3) :
    spin2M0Vec (a, b) =
      if (a, b) = (0, 2) ∨ (a, b) = (2, 0) then 1 else if (a, b) = (1, 1) then 2 else 0 := rfl

private lemma frobeniusNorm_sq_to_complex (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private lemma sum_frobeniusNorm_sq_unitary_transform (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x : Fin 3,
        ‖(W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (∑ y : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℂ) x y • A y) *
          (W : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 =
      ∑ y : Fin 3, ‖A y‖ ^ 2 := by
  have hW (B : Matrix (Fin 2) (Fin 2) ℂ) :
      ‖(W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B * (W : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = ‖B‖ ^ 2 :=
    Matrix.frobenius_norm_sq_conj_unitary W.1 B W.2
  simp_rw [hW]; apply Complex.ofReal_injective; rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have h1 :
      ∑ x : Fin 3, ((‖∑ y : Fin 3, U.1 x y • A y‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3,
        (star (U.1 x y) * U.1 x z) * ((A y)ᴴ * A z).trace := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [frobeniusNorm_sq_to_complex, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h1, Finset.sum_comm]
  trans ∑ y : Fin 3, ∑ z : Fin 3,
      ((∑ x : Fin 3, star (U.1 x y) * U.1 x z) * ((A y)ᴴ * A z).trace)
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
  · have hU : U.1ᴴ * U.1 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · have hdiag := congrFun (congrFun hU y) y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
      rw [hdiag, one_mul, frobeniusNorm_sq_to_complex]
    · intro z _ hzy
      have hoff := congrFun (congrFun hU y) z
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_ne (Ne.symm hzy)] at hoff
      rw [hoff, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Unscaled ladder-operator counterexample: the unscaled spin-basis cores `akltSpinCorePaper`
fail all three defining properties of the AKLT representation:
1. $\sum_x (G_{\mathrm{paper}}^x)^\dagger G_{\mathrm{paper}}^x = 3 I_2 \ne I_2$ (violating
   canonical normalization);
2. $\sum_x \|G_{\mathrm{paper}}^x\|_F^2 = 6 \ne 2 = \sum_x \|G^x\|_F^2$, so no physical unitary
   $U \in U(3)$ and virtual unitary $W \in U(2)$ can transform `akltSpinCorePaper` to
   `akltPauliCore`;
3. the $2$-site PBC state built from `akltSpinCorePaper` has nonzero overlap $-4 \ne 0$ with
   $|S = 2, m = 0\rangle$, whereas the corrected `akltSpinCore` state has exact overlap $0$. -/
theorem erratum4_unscaled_ladder_cores :
    (∑ x : Fin 3, (akltSpinCorePaper x)ᴴ * akltSpinCorePaper x = (3 : ℂ) • 1 ∧
      ∑ x : Fin 3, (akltSpinCorePaper x)ᴴ * akltSpinCorePaper x ≠ 1) ∧
    (∑ x : Fin 3, ‖akltSpinCorePaper x‖ ^ 2 = 6 ∧
      ∀ (U : Matrix.unitaryGroup (Fin 3) ℂ) (W : Matrix.unitaryGroup (Fin 2) ℂ),
        ∃ x : Fin 3,
          (W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (∑ y : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℂ) x y • akltSpinCorePaper y) *
            (W : Matrix (Fin 2) (Fin 2) ℂ) ≠ akltPauliCore x) ∧
    ((∑ x : Fin 3, ∑ y : Fin 3,
        star (spin2M0Vec (x, y)) * (akltSpinCorePaper x * akltSpinCorePaper y).trace = (-4 : ℂ) ∧
      ∑ x : Fin 3, ∑ y : Fin 3,
        star (spin2M0Vec (x, y)) * (akltSpinCorePaper x * akltSpinCorePaper y).trace ≠ 0) ∧
      ∑ x : Fin 3, ∑ y : Fin 3,
        star (spin2M0Vec (x, y)) * (akltSpinCore x * akltSpinCore y).trace = 0) := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsum3 : ∑ x : Fin 3, (akltSpinCorePaper x)ᴴ * akltSpinCorePaper x = (3 : ℂ) • 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_three, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.real_smul] <;>
      field_simp [hs3] <;> rw [hsq2, hsq3] <;> norm_num
  have hne1 : ∑ x : Fin 3, (akltSpinCorePaper x)ᴴ * akltSpinCorePaper x ≠ 1 := by
    rw [hsum3]; intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  have hfrob : ∑ x : Fin 3, ‖akltSpinCorePaper x‖ ^ 2 = 6 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
    have htr : ∑ x : Fin 3, ((‖akltSpinCorePaper x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : Fin 3, ((akltSpinCorePaper x)ᴴ * akltSpinCorePaper x).trace :=
      Finset.sum_congr rfl fun x _ ↦ frobeniusNorm_sq_to_complex (akltSpinCorePaper x)
    rw [htr, ← Matrix.trace_sum, hsum3, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hnouni : ∀ (U : Matrix.unitaryGroup (Fin 3) ℂ) (W : Matrix.unitaryGroup (Fin 2) ℂ),
      ∃ x : Fin 3,
        (W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (∑ y : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℂ) x y • akltSpinCorePaper y) *
          (W : Matrix (Fin 2) (Fin 2) ℂ) ≠ akltPauliCore x := by
    intro U W; by_contra h; push Not at h
    have heq :
        ∑ x : Fin 3,
          ‖(W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (∑ y : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℂ) x y • akltSpinCorePaper y) *
            (W : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 =
        ∑ x : Fin 3, ‖akltPauliCore x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [h x]
    rw [sum_frobeniusNorm_sq_unitary_transform, hfrob, sum_frobeniusNorm_sq_akltPauliCore] at heq
    norm_num at heq
  have hconj2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  have hoverlap_paper :
      ∑ x : Fin 3, ∑ y : Fin 3,
        star (spin2M0Vec (x, y)) *
          (akltSpinCorePaper x * akltSpinCorePaper y).trace = (-4 : ℂ) := by
    simp [Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    field_simp [hs3]; rw [hsq2, hsq3, hconj2]; norm_num
  have hoverlap_true :
      ∑ x : Fin 3, ∑ y : Fin 3,
        star (spin2M0Vec (x, y)) * (akltSpinCore x * akltSpinCore y).trace = 0 := by
    simp [Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    field_simp [hs3]; rw [hsq2, hsq3, hconj2]; norm_num
  exact ⟨⟨hsum3, hne1⟩, ⟨hfrob, hnouni⟩,
    ⟨⟨hoverlap_paper, by rw [hoverlap_paper]; norm_num⟩, hoverlap_true⟩⟩

end AKLTSpinBasisAndProjector

/-! ### 4. Global $\mathbb{Z}_2 \times \mathbb{Z}_2$ Symmetry and Projective Virtual Action -/

section AKLTSymmetry

/-- Diagonal entries of the physical $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry representation
on $\mathbb{C}^3$ in the Pauli basis:
$1 = (0, 0) \mapsto (1, 1, 1)$, $g_3 = (1, 0) \mapsto (-1, -1, 1)$,
$g_2 = (0, 1) \mapsto (-1, 1, -1)$, $g_1 = (1, 1) \mapsto (1, -1, -1)$. -/
def akltPhysDiag (g : TauCeti.KleinFour) (x : Fin 3) : ℂ :=
  match x with
  | 0 => if (g.toAdd.1 + g.toAdd.2 = 1 ∧ g.toAdd.2 = 0) ∨ (g.toAdd.1 = 0 ∧ g.toAdd.2 = 1)
          then -1 else 1
  | 1 => if g.toAdd.1 = 1 then -1 else 1
  | 2 => if g.toAdd.2 = 1 then -1 else 1

/-- Definitional case split of `akltPhysDiag`. -/
lemma akltPhysDiag_def (g : TauCeti.KleinFour) (x : Fin 3) :
    akltPhysDiag g x = match x with
      | 0 => if (g.toAdd.1 + g.toAdd.2 = 1 ∧ g.toAdd.2 = 0) ∨ (g.toAdd.1 = 0 ∧ g.toAdd.2 = 1)
              then -1 else 1
      | 1 => if g.toAdd.1 = 1 then -1 else 1
      | 2 => if g.toAdd.2 = 1 then -1 else 1 := rfl

@[simp, grind =] lemma akltPhysDiag_one (x : Fin 3) : akltPhysDiag 1 x = 1 := by
  fin_cases x <;> simp [akltPhysDiag]

@[simp, grind =] lemma akltPhysDiag_ofAdd_one_zero (x : Fin 3) :
    akltPhysDiag (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) x =
      if x = 2 then 1 else -1 := by fin_cases x <;> simp +decide [akltPhysDiag]

@[simp, grind =] lemma akltPhysDiag_ofAdd_zero_one (x : Fin 3) :
    akltPhysDiag (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) x =
      if x = 1 then 1 else -1 := by fin_cases x <;> simp +decide [akltPhysDiag]

@[simp, grind =] lemma akltPhysDiag_ofAdd_one_one (x : Fin 3) :
    akltPhysDiag (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) x =
      if x = 0 then 1 else -1 := by fin_cases x <;> simp +decide [akltPhysDiag]

private lemma kleinFour_cases (g : TauCeti.KleinFour) :
    g = 1 ∨ g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∨
      g = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∨
      g = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> tauto

@[simp, grind =] lemma akltPhysDiag_mul (g h : TauCeti.KleinFour) (x : Fin 3) :
    akltPhysDiag (g * h) x = akltPhysDiag g x * akltPhysDiag h x := by
  rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;>
    rcases kleinFour_cases h with rfl | rfl | rfl | rfl <;>
    fin_cases x <;> simp +decide [akltPhysDiag]

/-- Every entry of `akltPhysDiag` is real and squares to $1$, hence lies in $U(1)$. -/
lemma akltPhysDiag_star_mul_self (g : TauCeti.KleinFour) (x : Fin 3) :
    star (akltPhysDiag g x) * akltPhysDiag g x = 1 := by
  rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;> fin_cases x <;> simp

/-- Physical unitary representation $u : \mathbb{Z}_2 \times \mathbb{Z}_2 \to U(3)$ acting
diagonally in the Pauli basis via `akltPhysDiag`. -/
def akltPhysRep : TauCeti.KleinFour →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun g :=
    ⟨Matrix.diagonal (akltPhysDiag g), by
      rw [Matrix.mem_unitaryGroup_iff']; ext i j
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply,
        akltPhysDiag_star_mul_self]⟩
  map_one' := by apply Subtype.ext; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext; ext i j; simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]

/-- Definitional expansion of the underlying matrix of `akltPhysRep g`. -/
lemma akltPhysRep_def (g : TauCeti.KleinFour) :
    (akltPhysRep g : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal (akltPhysDiag g) := rfl

@[simp, grind =] lemma akltPhysRep_apply (g : TauCeti.KleinFour) (x y : Fin 3) :
    (akltPhysRep g : Matrix (Fin 3) (Fin 3) ℂ) x y = if x = y then akltPhysDiag g x else 0 := rfl

/-- Virtual unitary Pauli operators $V_g \in U(2)$ associated with $g \in \mathbb{Z}_2 \times
\mathbb{Z}_2$: $(0,0) \mapsto I_2$, $(1,0) \mapsto \sigma_3$, $(0,1) \mapsto \sigma_2$,
$(1,1) \mapsto \sigma_1$. -/
noncomputable def akltVirtRep (g : TauCeti.KleinFour) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if g.toAdd.1 = 0 ∧ g.toAdd.2 = 0 then 1
  else if g.toAdd.1 = 1 ∧ g.toAdd.2 = 0 then ⟨pauliMat 2, pauliMat_mem_unitaryGroup 2⟩
  else if g.toAdd.1 = 0 ∧ g.toAdd.2 = 1 then ⟨pauliMat 1, pauliMat_mem_unitaryGroup 1⟩
  else ⟨pauliMat 0, pauliMat_mem_unitaryGroup 0⟩

/-- Definitional expansion of `akltVirtRep`. -/
lemma akltVirtRep_def (g : TauCeti.KleinFour) :
    akltVirtRep g =
      if g.toAdd.1 = 0 ∧ g.toAdd.2 = 0 then 1
      else if g.toAdd.1 = 1 ∧ g.toAdd.2 = 0 then ⟨pauliMat 2, pauliMat_mem_unitaryGroup 2⟩
      else if g.toAdd.1 = 0 ∧ g.toAdd.2 = 1 then ⟨pauliMat 1, pauliMat_mem_unitaryGroup 1⟩
      else ⟨pauliMat 0, pauliMat_mem_unitaryGroup 0⟩ := rfl

@[simp, grind =] lemma akltVirtRep_one :
    (akltVirtRep 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp [akltVirtRep]

@[simp, grind =] lemma akltVirtRep_ofAdd_one_zero :
    (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) =
      pauliMat 2 := by simp +decide [akltVirtRep]

@[simp, grind =] lemma akltVirtRep_ofAdd_zero_one :
    (akltVirtRep (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) =
      pauliMat 1 := by simp +decide [akltVirtRep]

@[simp, grind =] lemma akltVirtRep_ofAdd_one_one :
    (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) =
      pauliMat 0 := by simp +decide [akltVirtRep]

@[simp, grind =] lemma akltVirtRep_conjTranspose (g : TauCeti.KleinFour) :
    (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;> simp

@[simp, grind =] lemma akltVirtRep_mul_self (g : TauCeti.KleinFour) :
    (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) *
      (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;> simp

/-- **Local MPS symmetry intertwining (diagonal form):** for every $g \in \mathbb{Z}_2 \times
\mathbb{Z}_2$ and physical index $x \in \mathrm{Fin}\,3$,
$u_g(x, x)\, G^x = V_g^\dagger G^x V_g$. -/
theorem aklt_local_symmetry (g : TauCeti.KleinFour) (x : Fin 3) :
    akltPhysDiag g x • akltPauliCore x =
      (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * akltPauliCore x *
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [akltVirtRep_conjTranspose, akltPauliCore_def, Matrix.mul_smul, Matrix.smul_mul]
  rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;> fin_cases x <;>
    simp only [akltPhysDiag_one, akltPhysDiag_ofAdd_one_zero, akltPhysDiag_ofAdd_zero_one,
      akltPhysDiag_ofAdd_one_one, akltVirtRep_one, akltVirtRep_ofAdd_one_zero,
      akltVirtRep_ofAdd_zero_one, akltVirtRep_ofAdd_one_one, Matrix.one_mul, Matrix.mul_one,
      pauliMat_conj] <;> simp

/-- **Local MPS symmetry intertwining (matrix-sum form):**
$\sum_y (u_g)_{x, y} G^y = V_g^\dagger G^x V_g$. -/
theorem aklt_local_symmetry_sum (g : TauCeti.KleinFour) (x : Fin 3) :
    ∑ y : Fin 3, (akltPhysRep g : Matrix (Fin 3) (Fin 3) ℂ) x y • akltPauliCore y =
      (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * akltPauliCore x *
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Finset.sum_eq_single x]
  · simp [aklt_local_symmetry]
  · intro y _ hyx; simp [hyx.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Chain-level intertwining for `mpsChain akltPauliCore`:
$(\prod_{k} u_g(x_k, x_k)) \cdot (G^{x_0} \cdots G^{x_{n-1}}) =
V_g^\dagger (G^{x_0} \cdots G^{x_{n-1}}) V_g$. -/
theorem mpsChain_akltPauliCore_symm (n : ℕ) (g : TauCeti.KleinFour) (x : Fin n → Fin 3) :
    (∏ k : Fin n, akltPhysDiag g (x k)) • mpsChain akltPauliCore n x =
      (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * mpsChain akltPauliCore n x *
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ k : Fin (n + 1), akltPhysDiag g (x k) =
        (∏ k : Fin n, akltPhysDiag g (Fin.init x k)) * akltPhysDiag g (x (Fin.last n)) :=
      Fin.prod_univ_castSucc (fun k ↦ akltPhysDiag g (x k))
    rw [hprod, mpsChain_succ, mul_comm, mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ih (Fin.init x), aklt_local_symmetry g (x (Fin.last n))]
    simp only [akltVirtRep_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)
      (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ), akltVirtRep_mul_self, Matrix.one_mul]

/-- **Global on-site $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry of the PBC AKLT state:**
$u_g^{\otimes n} |\Psi_{\mathrm{PBC}}\rangle = |\Psi_{\mathrm{PBC}}\rangle$ for every chain length
$n$ and every $g \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem akltPbcAmp_symm (n : ℕ) (g : TauCeti.KleinFour) (x : Fin n → Fin 3) :
    (∏ k : Fin n, akltPhysDiag g (x k)) * akltPbcAmp n x = akltPbcAmp n x := by
  calc (∏ k : Fin n, akltPhysDiag g (x k)) * akltPbcAmp n x
      = ((∏ k : Fin n, akltPhysDiag g (x k)) • mpsChain akltPauliCore n x).trace := by
        rw [Matrix.trace_smul, smul_eq_mul, akltPbcAmp_apply]
    _ = ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * mpsChain akltPauliCore n x *
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)).trace := by rw [mpsChain_akltPauliCore_symm]
    _ = ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) *
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          mpsChain akltPauliCore n x).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = akltPbcAmp n x := by
        rw [akltVirtRep_conjTranspose, akltVirtRep_mul_self, Matrix.one_mul, akltPbcAmp_apply]

/-- Anticommutation of the virtual symmetry generators $V_3 = \sigma_3$ and $V_1 = \sigma_1$:
$V_3 V_1 = -V_1 V_3$. -/
theorem akltVirtRep_ofAdd_one_zero_mul_one_one :
    (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) *
      (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) =
    -((akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ) *
      (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) :
        Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp only [akltVirtRep_ofAdd_one_zero, akltVirtRep_ofAdd_one_one]
  exact pauliMat_mul_anticomm (by decide)

/-- Projective representation of `TauCeti.KleinFour` on `ℂ × ℂ` induced by the virtual AKLT
operators `akltVirtRep g`. -/
noncomputable def akltVirtProjRep (g : TauCeti.KleinFour) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun p :=
    ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * p.1 +
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * p.2,
     (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * p.1 +
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring
  invFun p :=
    ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * p.1 +
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * p.2,
     (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * p.1 +
        (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * p.2)
  left_inv p := by
    have hmul := akltVirtRep_mul_self g
    have h00 := congrFun (congrFun hmul 0) 0; have h01 := congrFun (congrFun hmul 0) 1
    have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    ext <;> dsimp
    · linear_combination p.1 * h00 + p.2 * h01
    · linear_combination p.1 * h10 + p.2 * h11
  right_inv p := by
    have hmul := akltVirtRep_mul_self g
    have h00 := congrFun (congrFun hmul 0) 0; have h01 := congrFun (congrFun hmul 0) 1
    have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    ext <;> dsimp
    · linear_combination p.1 * h00 + p.2 * h01
    · linear_combination p.1 * h10 + p.2 * h11

/-- Coordinate formula for `akltVirtProjRep g` on `p : ℂ × ℂ`. -/
lemma akltVirtProjRep_def (g : TauCeti.KleinFour) (p : ℂ × ℂ) :
    akltVirtProjRep g p =
      ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * p.1 +
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * p.2,
       (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * p.1 +
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * p.2) := rfl

@[simp, grind =] lemma akltVirtProjRep_apply (g : TauCeti.KleinFour) (u v : ℂ) :
    akltVirtProjRep g (u, v) =
      ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * u +
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * v,
       (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * u +
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * v) := rfl

@[simp, grind =] lemma akltVirtProjRep_one : akltVirtProjRep 1 = 1 := by ext ⟨u, v⟩ <;> simp

/-- Explicit $2$-cocycle $\alpha_{\mathrm{AKLT}} : V_4 \times V_4 \to \mathbb{C}^\times$ of the
virtual Pauli representation `akltVirtProjRep`:
$V_g V_h = \alpha_{\mathrm{AKLT}}(g, h) V_{gh}$. -/
noncomputable def akltCocycle (g h : TauCeti.KleinFour) : ℂˣ :=
  if g = 1 ∨ h = 1 ∨ g = h then 1
  else if (g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∧
      h = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) ∨
    (g = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) ∧
      h = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) ∨
    (g = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∧
      h = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
  then Units.mk0 Complex.I Complex.I_ne_zero
  else -Units.mk0 Complex.I Complex.I_ne_zero

/-- Definitional expansion of `akltCocycle`. -/
lemma akltCocycle_def (g h : TauCeti.KleinFour) :
    akltCocycle g h =
      if g = 1 ∨ h = 1 ∨ g = h then 1
      else if (g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∧
          h = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) ∨
        (g = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) ∧
          h = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) ∨
        (g = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∧
          h = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      then Units.mk0 Complex.I Complex.I_ne_zero
      else -Units.mk0 Complex.I Complex.I_ne_zero := rfl

private lemma akltVirtRep_mul_eq (g h : TauCeti.KleinFour) :
    (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) * (akltVirtRep h : Matrix (Fin 2) (Fin 2) ℂ) =
      (akltCocycle g h : ℂ) • (akltVirtRep (g * h) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
    rcases h2 a₂ with rfl | rfl <;> rcases h2 b₂ with rfl | rfl <;>
    simp +decide [akltCocycle, akltVirtRep]

/-- The virtual AKLT action `akltVirtProjRep` is a projective representation of `TauCeti.KleinFour`
on `ℂ × ℂ` with factor set `akltCocycle`. -/
theorem isProjectiveRep_akltVirtProjRep :
    TauCeti.IsProjectiveRep akltVirtProjRep akltCocycle := by
  have : FaithfulSMul ℂˣ (ℂ × ℂ) :=
    ⟨fun {u₁ u₂} h ↦ Units.ext <| by simpa [Units.smul_def] using congrArg Prod.fst (h (1, 0))⟩
  refine TauCeti.IsProjectiveRep.of_map_one_mul_apply akltVirtProjRep_one fun g₁ g₂ ⟨u, v⟩ ↦ ?_
  have hmul := akltVirtRep_mul_eq g₁ g₂
  have h00 := congrFun (congrFun hmul 0) 0; have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h00 h01 h10 h11
  simp only [akltVirtProjRep_apply, Prod.smul_mk, smul_eq_mul]; ext
  · linear_combination u * h00 + v * h01
  · linear_combination u * h10 + v * h11

/-- The antisymmetric skew-pairing of `akltCocycle` evaluates to $-1$ on the generators
$(g_3, g_1) = ((1, 0), (1, 1))$. -/
lemma skewPairing_akltCocycle_one_zero_one_one :
    TauCeti.skewPairing akltCocycle
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) = -1 := by
  apply Units.ext
  have h1 : akltCocycle (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) =
      Units.mk0 Complex.I Complex.I_ne_zero := by simp +decide [akltCocycle]
  have h2 : akltCocycle (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)))
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) =
      -Units.mk0 Complex.I Complex.I_ne_zero := by simp +decide [akltCocycle]
  rw [TauCeti.skewPairing_def, h1, h2]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, Units.val_mk0]
  field_simp [Complex.I_ne_zero]

/-- Explicit group automorphism of `TauCeti.KleinFour` permuting the nontrivial elements via
`(1,0) ↦ (0,1)`, `(0,1) ↦ (1,1)`, `(1,1) ↦ (1,0)`. -/
def akltKleinFourAut : TauCeti.KleinFour ≃* TauCeti.KleinFour where
  toFun g := Multiplicative.ofAdd (g.toAdd.2, g.toAdd.1 + g.toAdd.2)
  invFun g := Multiplicative.ofAdd (g.toAdd.2 + g.toAdd.1, g.toAdd.1)
  left_inv g := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> decide
  right_inv g := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> decide
  map_mul' g h := by
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
      rcases h2 a₂ with rfl | rfl <;> rcases h2 b₂ with rfl | rfl <;> decide

@[simp, grind =] lemma akltKleinFourAut_apply (g : TauCeti.KleinFour) :
    akltKleinFourAut g = Multiplicative.ofAdd (g.toAdd.2, g.toAdd.1 + g.toAdd.2) := rfl

private noncomputable def akltKleinBridgeScale (g : TauCeti.KleinFour) : ℂˣ :=
  if g = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  then Units.mk0 Complex.I Complex.I_ne_zero else 1

private lemma akltVirtProjRep_eq_smul_kleinPauliRep (g : TauCeti.KleinFour) :
    akltVirtProjRep g =
      (TauCeti.kleinPauliRep ℂ (akltKleinFourAut g)).trans
        (LinearEquiv.smulOfUnit (akltKleinBridgeScale g)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  ext ⟨u, v⟩ <;>
    (rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
      simp +decide [akltKleinBridgeScale, TauCeti.kleinPauliRep_def, akltVirtRep,
        LinearEquiv.smulOfUnit_apply])

/-- `akltVirtProjRep` is projectively equivalent to `TauCeti.kleinPauliRep ℂ` composed with the
Klein four-group automorphism `akltKleinFourAut`. -/
theorem areProjectivelyEquiv_akltVirtProjRep_kleinPauliRep :
    TauCeti.AreProjectivelyEquiv akltVirtProjRep
      (fun g ↦ TauCeti.kleinPauliRep ℂ (akltKleinFourAut g)) := by
  rw [funext akltVirtProjRep_eq_smul_kleinPauliRep]
  exact TauCeti.IsProjectiveRep.areProjectivelyEquiv_rescale akltKleinBridgeScale
    (by simp +decide [akltKleinBridgeScale])

section AKLTCohomology

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- The virtual AKLT projective representation has the same Schur-multiplier cohomology class in
$H^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C}^\times)$ as `TauCeti.kleinPauliRep ℂ`. -/
theorem cohomologyClass_akltVirtProjRep_eq_kleinPauliRep :
    isProjectiveRep_akltVirtProjRep.cohomologyClass =
      (TauCeti.isProjectiveRep_kleinPauliRep ℂ).cohomologyClass := by
  have : FaithfulSMul ℂˣ (ℂ × ℂ) :=
    ⟨fun {u₁ u₂} h ↦ Units.ext <| by simpa [Units.smul_def] using congrArg Prod.fst (h (1, 0))⟩
  let hcomp := (TauCeti.isProjectiveRep_kleinPauliRep ℂ).comp akltKleinFourAut.toMonoidHom
  have heq1 : isProjectiveRep_akltVirtProjRep.cohomologyClass = hcomp.cohomologyClass :=
    TauCeti.IsProjectiveRep.cohomologyClass_eq_of_eq_smul hcomp isProjectiveRep_akltVirtProjRep
      akltKleinBridgeScale akltVirtProjRep_eq_smul_kleinPauliRep
  rw [heq1, TauCeti.IsProjectiveRep.cohomologyClass_def,
    TauCeti.IsProjectiveRep.cohomologyClass_def]
  let d : TauCeti.KleinFour → ℂˣ := fun g ↦
    if g = 1 then 1
    else if g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) then -1
    else Units.mk0 Complex.I Complex.I_ne_zero
  refine (TauCeti.FactorSet.cohomologyClass_eq_iff _ _).2 ⟨d, fun g h ↦ ?_⟩
  simp only [TauCeti.IsProjectiveRep.factorSet_apply, TauCeti.trivialMulDistribMulAction_smul]
  apply Units.ext
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
  have h1_eq : (1 : TauCeti.KleinFour) = Multiplicative.ofAdd (0, 0) := rfl
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
    rcases h2 a₂ with rfl | rfl <;> rcases h2 b₂ with rfl | rfl <;>
    simp +decide only [d, h1_eq, akltKleinFourAut_apply, ← ofAdd_add, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, toAdd_ofAdd, TauCeti.kleinFourCocycle_ofAdd, Units.val_mul,
      Units.val_div_eq_div_val, Units.val_neg, Units.val_one, Units.val_mk0, ↓reduceIte]
  all_goals
    first | (field_simp [Complex.I_ne_zero]; done) |
      (field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; done) |
      (field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num)

/-- The Schur-multiplier cohomology class of the AKLT virtual projective representation in
$H^2(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{C}^\times)$ is $2$-torsion. -/
theorem two_nsmul_cohomologyClass_akltVirtProjRep :
    2 • isProjectiveRep_akltVirtProjRep.cohomologyClass = 0 := by
  rw [cohomologyClass_akltVirtProjRep_eq_kleinPauliRep]
  exact TauCeti.two_nsmul_cohomologyClass_kleinPauliRep ℂ

/-- **Nontrivial SPT cohomology class of the AKLT model:** the class of `akltVirtProjRep` in
`TauCeti.schurMultiplier ℂ TauCeti.KleinFour` ($H^2(\mathbb{Z}_2 \times \mathbb{Z}_2,
\mathbb{C}^\times)$) is nonzero, so the virtual projective representation cannot be lifted to a
linear representation by phase rescaling. -/
theorem cohomologyClass_akltVirtProjRep_ne_zero :
    isProjectiveRep_akltVirtProjRep.cohomologyClass ≠ 0 := by
  rw [cohomologyClass_akltVirtProjRep_eq_kleinPauliRep]
  exact TauCeti.cohomologyClass_kleinPauliRep_ne_zero (by simp)

end AKLTCohomology

end AKLTSymmetry

end Papers.arxiv_2501_06300
