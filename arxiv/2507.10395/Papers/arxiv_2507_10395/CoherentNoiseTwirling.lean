module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Complex.Exponential

/-!
# Collective Coherent Noise, Pauli Twirling, and Composed Noise Channels

Formalization of collective coherent (CC) $Z$-rotation operators and channels, immunity of
constant-excitation (CE) subspaces to CC errors, Pauli twirling of CC and depolarizing noise
channels, the composed coherent-depolarizing noise channel
$\mathcal{M}(\rho) = \mathcal{D}_p^{\otimes n}(U\rho U^\dagger)$ with
$U = \exp(i\theta \sum_j Z_j)$, tensor-product factorization
$\tilde{\mathcal{M}} = (\mathcal{D}_p \circ \mathcal{P}_{\mathrm{coh}})^{\otimes n}$, and the
effective Pauli error probabilities $(q_I, q_X, q_Y, q_Z)$ showing an increased effective $Z$-error
rate when $p < 3/4$.

## Main declarations

- `ccErrorOp`, `ccErrorOp_ket`, `ccErrorOp_eq_smul_of_mem_fixedWeightSubspace`,
  `ccErrorOp_conj_eq_of_mem_fixedWeightSubspace`: collective coherent $Z$-rotation unitary and CE
  subspace immunity.
- `unitaryChannel`, `pauliConj`, `ccErrorChannel`, `singleQubitPauliChannel`,
  `nQubitPauliChannel`, `depolarizingChannel`, `dephasingChannel`, `composedNoiseChannel`,
  `pauliTwirl`: matrix quantum channels and the Pauli twirl superoperator.
- `pauliTwirl_ccErrorChannel`, `pauliTwirl_ccErrorChannel_neg`, `pauliTwirl_depolarizingChannel`,
  `pauliTwirl_nQubitPauliChannel`, `pauliTwirl_nQubitPauliChannel_comp`,
  `pauliTwirl_depolarizingChannel_comp`: exact Pauli twirl formulas and commutation with Pauli
  channels.
- `tensorPowerChannel_comp`, `depolarizing_comp_dephasing_singleQubit`,
  `pauliTwirl_composedNoiseChannel_eq`, `pauliTwirl_composedNoiseChannel_eq_nQubitPauliChannel`,
  `pauliTwirl_depolarizing_comp_ccErrorChannel`, `composedPauliRates_sum_eq_one`,
  `effectiveZRate_gt_depolarizing_iff`: composed-channel factorization, effective Pauli error
  probabilities, normalization, and the $p < 3/4$ rate increase characterization.

## Source correspondence

- `arXiv:2507.10395v2`, Section II (`\label{sec:potential}`, Eq. (1)
  `\label{eq:FT-noise-model2}`) and Appendix B.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

section CoherentNoiseAndTwirling

/-- Collective coherent (CC) $Z$-rotation operator $U(\theta) = \exp\big(-i\theta \sum_j Z_j\big)$.
-/
@[expose] noncomputable def ccErrorOp (n : ℕ) (θ : ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.diagPhaseUnitary θ
    (fun x ↦ ∑ j : Fin n, QuantumInformation.bitSpin (x j))

lemma ccErrorOp_def (n : ℕ) (θ : ℝ) :
    ccErrorOp n θ = QuantumInformation.diagPhaseUnitary θ
      (fun x ↦ ∑ j : Fin n, QuantumInformation.bitSpin (x j)) := rfl

lemma sum_bitSpin_eq {n : ℕ} (x : Fin n → Bool) :
    (∑ j : Fin n, QuantumInformation.bitSpin (x j)) =
      ((n : ℤ) - 2 * (QuantumInformation.qubitBitWeight x : ℤ) : ℝ) := by
  simp_rw [QuantumInformation.bitSpin_eq_one_sub_two_ite, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, QuantumInformation.qubitBitWeight_def, Finset.card_filter]
  push_cast; ring

theorem ccErrorOp_ket (n : ℕ) (θ : ℝ) (x : Fin n → Bool) :
    ccErrorOp n θ (QuantumInformation.ket x) =
      Complex.exp (-Complex.I * θ * ((n : ℤ) - 2 * (QuantumInformation.qubitBitWeight x : ℤ))) •
        QuantumInformation.ket x := by
  rw [ccErrorOp_def, QuantumInformation.diagPhaseUnitary_ket, sum_bitSpin_eq]; push_cast; rfl

theorem ccErrorOp_eq_smul_of_mem_fixedWeightSubspace {n w : ℕ} (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n}
    (hψ : ψ ∈ QuantumInformation.fixedWeightSubspace n w) :
    ccErrorOp n θ ψ =
      Complex.exp (-Complex.I * θ * ((n : ℤ) - 2 * (w : ℤ))) • ψ := by
  ext x
  rw [ccErrorOp_def, QuantumInformation.diagPhaseUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hwt : QuantumInformation.qubitBitWeight x = w
  · rw [sum_bitSpin_eq, hwt]; push_cast; rfl
  · rw [(QuantumInformation.mem_fixedWeightSubspace_iff n w ψ).mp hψ x hwt, mul_zero, mul_zero]

theorem ccErrorOp_conj_eq_of_mem_fixedWeightSubspace {n w : ℕ} (θ : ℝ)
    {ρ : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n}
    (hρ : ∀ φ ∈ QuantumInformation.fixedWeightSubspace n w,
      ρ φ ∈ QuantumInformation.fixedWeightSubspace n w)
    {ψ : QuantumInformation.QubitSpace n}
    (hψ : ψ ∈ QuantumInformation.fixedWeightSubspace n w) :
    (ccErrorOp n θ ∘ₗ ρ ∘ₗ ccErrorOp n (-θ)) ψ = ρ ψ := by
  have h1 := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ (hρ ψ hψ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ccErrorOp_eq_smul_of_mem_fixedWeightSubspace (-θ) hψ,
    LinearMap.map_smul ρ, LinearMap.map_smul (ccErrorOp n θ), h1, smul_smul]
  have hexp :
      Complex.exp (-Complex.I * (θ : ℂ) * ((n : ℤ) - 2 * (w : ℤ) : ℂ)) *
        Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ) * ((n : ℤ) - 2 * (w : ℤ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  rw [mul_comm, hexp, one_smul]

/-- Unsigned $n$-qubit Pauli operator
$\bigotimes_{j=0}^{n-1} P_j(x_j, z_j) \in \bar{\mathcal{G}}_n$. -/
@[expose] def unsignedPauli {n : ℕ} (x z : Fin n → Bool) : PauliOp n where
  phase := ((Finset.univ.filter fun j : Fin n ↦ x j && z j).card : ZMod 4)
  xVec := x; zVec := z

@[simp] lemma unsignedPauli_inv {n : ℕ} (x z : Fin n → Bool) :
    (unsignedPauli x z)⁻¹ = unsignedPauli x z := by
  ext
  · simp only [inv_phase, unsignedPauli]
    have hc : (Finset.univ.filter fun j : Fin n ↦ z j && x j).card =
        (Finset.univ.filter fun j : Fin n ↦ x j && z j).card := by
      congr 1; exact Finset.filter_congr fun j _ ↦ by rw [Bool.and_comm]
    rw [hc]; ring
  · rfl
  · rfl

lemma unsignedPauli_mul_self {n : ℕ} (x z : Fin n → Bool) :
    unsignedPauli x z * unsignedPauli x z = 1 := by
  nth_rw 1 [← unsignedPauli_inv x z]; exact inv_mul_cancel _

lemma unsignedPauli_toMatrix_conjTranspose {n : ℕ} (x z : Fin n → Bool) :
    (unsignedPauli x z).toMatrix.conjTranspose = (unsignedPauli x z).toMatrix := by
  rw [PauliOp.toMatrix_conjTranspose, unsignedPauli_inv]

/-- Unitary conjugation superoperator $\rho \mapsto U \rho U^\dagger$. -/
@[expose] noncomputable def unitaryChannel {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun ρ := U * ρ * U.conjTranspose
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

@[simp, grind =] lemma unitaryChannel_apply {n : ℕ}
    (U ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    unitaryChannel U ρ = U * ρ * U.conjTranspose := rfl

/-- Pauli conjugation superoperator $\rho \mapsto P \rho P^\dagger$. -/
@[expose] noncomputable def pauliConj {n : ℕ} (g : PauliOp n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  unitaryChannel g.toMatrix

lemma pauliConj_def {n : ℕ} (g : PauliOp n) : pauliConj g = unitaryChannel g.toMatrix := rfl

/-- Diagonal matrix of collective coherent rotation $U(\theta) = \exp(-i\theta \sum_j Z_j)$. -/
noncomputable def ccErrorMatrix (n : ℕ) (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦
    Complex.exp (-Complex.I * θ * ∑ j : Fin n, (QuantumInformation.bitSpin (x j) : ℂ))

/-- Collective coherent unitary noise channel $\mathcal{U}(\rho) = U(\theta)\rho U(\theta)^\dagger$.
-/
noncomputable def ccErrorChannel (n : ℕ) (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  unitaryChannel (ccErrorMatrix n θ)

/-- Single-qubit Pauli matrix $P(x, z) \in \{I, X, Z, Y\}$. -/
noncomputable def singlePauliMat (x z : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    if a = xor b x then (if x && z then Complex.I else 1) * (if z && b then -1 else 1) else 0

@[simp] lemma singlePauliMat_conjTranspose (x z : Bool) :
    (singlePauliMat x z).conjTranspose = singlePauliMat x z := by
  ext a b; cases x <;> cases z <;> cases a <;> cases b <;> simp [singlePauliMat]

/-- Single-qubit Pauli weight $(I, X, Y, Z) \mapsto (q_0, q_1, q_2, q_3)$. -/
@[expose] def pauliWeight (q₀ q₁ q₂ q₃ : ℝ) (x z : Bool) : ℝ :=
  match x, z with
  | false, false => q₀ | true, false => q₁ | true, true => q₂ | false, true => q₃

/-- Single-qubit Pauli channel $\mathcal{P}_{\mathbf{q}}$. -/
noncomputable def singleQubitPauliChannel (q₀ q₁ q₂ q₃ : ℝ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  ∑ x : Bool, ∑ z : Bool,
    (pauliWeight q₀ q₁ q₂ q₃ x z : ℂ) •
      { toFun := fun ρ ↦ singlePauliMat x z * ρ * (singlePauliMat x z).conjTranspose
        map_add' := fun ρ σ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c ρ ↦ by simp }

/-- $n$-fold tensor power $\Phi^{\otimes n}$ of a single-qubit matrix superoperator $\Phi$. -/
@[expose] noncomputable def tensorPowerChannel
    (Φ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun ρ := Matrix.of fun a' b' ↦
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (∏ j : Fin n, Φ (Matrix.single (a j) (b j) 1) (a' j) (b' j)) * ρ a b
  map_add' ρ σ := by
    ext a' b'; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext a' b'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring

@[simp, grind =] lemma tensorPowerChannel_apply
    (Φ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) (n : ℕ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a' b' : Fin n → Bool) :
    tensorPowerChannel Φ n ρ a' b' =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (∏ j : Fin n, Φ (Matrix.single (a j) (b j) 1) (a' j) (b' j)) * ρ a b := rfl

/-- $n$-qubit tensor-product Pauli channel $\mathcal{P}_{\mathbf{q}}^{\otimes n}$. -/
noncomputable def nQubitPauliChannel (q₀ q₁ q₂ q₃ : ℝ) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorPowerChannel (singleQubitPauliChannel q₀ q₁ q₂ q₃) n

/-- $n$-qubit depolarizing channel $\mathcal{D}_p^{\otimes n}$. -/
noncomputable def depolarizingChannel {n : ℕ} (p : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  nQubitPauliChannel (1 - p) (p / 3) (p / 3) (p / 3) n

/-- $n$-qubit dephasing channel $\mathcal{E}_{\mathrm{deph}}(\theta)^{\otimes n}$. -/
noncomputable def dephasingChannel {n : ℕ} (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  nQubitPauliChannel (1 - Real.sin θ ^ 2) 0 0 (Real.sin θ ^ 2) n

/-- Composed coherent and depolarizing noise channel
$\mathcal{M}(\rho) = \mathcal{D}_p^{\otimes n}(U \rho U^\dagger)$ with
$U = \exp(i\theta \sum_j Z_j)$. -/
@[expose] noncomputable def composedNoiseChannel (n : ℕ) (p θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  depolarizingChannel p ∘ₗ ccErrorChannel n (-θ)

lemma composedNoiseChannel_def (n : ℕ) (p θ : ℝ) :
    composedNoiseChannel n p θ = depolarizingChannel p ∘ₗ ccErrorChannel n (-θ) := rfl

/-- Pauli twirl $\mathrm{Twirl}(\Phi, \bar{\mathcal{G}}_n)(\rho) =
\frac{1}{4^n} \sum_{P \in \bar{\mathcal{G}}_n} P^\dagger \Phi(P \rho P^\dagger) P$. -/
noncomputable def pauliTwirl {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((4 : ℝ) ^ n : ℂ)⁻¹) •
    ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
      pauliConj (unsignedPauli x z) ∘ₗ Φ ∘ₗ pauliConj (unsignedPauli x z)

private lemma pauliTwirl_add {n : ℕ}
    (Φ Ψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (Φ + Ψ) = pauliTwirl Φ + pauliTwirl Ψ := by
  ext ρ a b; simp [pauliTwirl, Finset.sum_add_distrib, mul_add]

private lemma pauliTwirl_smul {n : ℕ} (c : ℂ)
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (c • Φ) = c • pauliTwirl Φ := by
  ext ρ a b; simp only [pauliTwirl, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, map_smul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.mul_sum]; ring

private lemma pauliTwirl_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (∑ i ∈ s, F i) = ∑ i ∈ s, pauliTwirl (F i) := by
  induction s using Finset.cons_induction with
  | empty => ext ρ a b; simp [pauliTwirl]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, pauliTwirl_add, ih]

private lemma unsignedPauli_toMatrix_apply {n : ℕ} (x z y u : Fin n → Bool) :
    (unsignedPauli x z).toMatrix y u =
      if y = (fun j ↦ xor (u j) (x j)) then
        phaseFactor ((Finset.univ.filter fun j : Fin n ↦ x j && z j).card : ZMod 4) *
          ∏ j : Fin n, if z j && u j then (-1 : ℂ) else 1
      else 0 := by
  rw [PauliOp.toMatrix_apply, negOne_pow_card_filter_eq_prod]; rfl

private lemma pauliConj_unsignedPauli_entry {n : ℕ} (x z : Fin n → Bool)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (r s : Fin n → Bool) :
    pauliConj (unsignedPauli x z) M r s =
      phaseFactor (unsignedPauli x z).phase ^ 2 *
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
          z j && xor (xor (r j) (x j)) (s j)).card *
        M (fun j ↦ xor (r j) (x j)) (fun j ↦ xor (s j) (x j)) := by
  rw [pauliConj_def, unitaryChannel_apply, unsignedPauli_toMatrix_conjTranspose]
  simp only [Matrix.mul_apply, unsignedPauli_toMatrix_apply]
  let c₀ : Fin n → Bool := fun j ↦ xor (r j) (x j)
  let d₀ : Fin n → Bool := fun j ↦ xor (s j) (x j)
  have hr : r = fun j ↦ xor (c₀ j) (x j) := by ext j; simp [c₀]
  have hs : d₀ = fun j ↦ xor (s j) (x j) := rfl
  rw [Finset.sum_eq_single d₀]
  · rw [Finset.sum_eq_single c₀]
    · rw [ite_eq_left hr, ite_eq_left hs, negOne_pow_card_filter_eq_prod, sq]
      have hprod :
          (∏ j : Fin n, if (z j && c₀ j) = true then (-1 : ℂ) else 1) *
            (∏ j : Fin n, if (z j && s j) = true then (-1 : ℂ) else 1) =
          (∏ j : Fin n,
            if (z j && xor (xor (r j) (x j)) (s j)) = true then (-1 : ℂ) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hbool : ∀ a b c d : Bool,
            (if (a && xor b c) = true then (-1 : ℂ) else 1) *
              (if (a && d) = true then (-1 : ℂ) else 1) =
            if (a && xor (xor b c) d) = true then (-1 : ℂ) else 1 := by
          intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp
        exact hbool (z j) (r j) (x j) (s j)
      let P : ℂ :=
        phaseFactor ((Finset.univ.filter fun j : Fin n ↦ x j && z j).card : ZMod 4)
      have hP : (unsignedPauli x z).phase =
          ((Finset.univ.filter fun j : Fin n ↦ x j && z j).card : ZMod 4) := rfl
      rw [hP, ← hprod]
      change (P * ∏ j : Fin n, if (z j && c₀ j) = true then (-1 : ℂ) else 1) * M c₀ d₀ *
          (P * ∏ j : Fin n, if (z j && s j) = true then (-1 : ℂ) else 1) =
        (P * P * ((∏ j : Fin n, if (z j && c₀ j) = true then (-1 : ℂ) else 1) *
          ∏ j : Fin n, if (z j && s j) = true then (-1 : ℂ) else 1)) * M c₀ d₀
      ring
    · intro c _ hc
      have hne : r ≠ fun j ↦ xor (c j) (x j) := fun heq ↦ hc <| by
        ext j; have hj := congrFun heq j; cases r j <;> cases c j <;> cases x j <;> simp_all [c₀]
      rw [ite_eq_right hne, zero_mul]
    · intro hbad; exact absurd (Finset.mem_univ c₀) hbad
  · intro d _ hd; rw [ite_eq_right hd, mul_zero]
  · intro hbad; exact absurd (Finset.mem_univ d₀) hbad

private lemma pauliConj_unsignedPauli_diagonal {n : ℕ} (x z : Fin n → Bool)
    (d : (Fin n → Bool) → ℂ) :
    pauliConj (unsignedPauli x z) (Matrix.diagonal d) =
      Matrix.diagonal fun a ↦ d (fun j ↦ xor (a j) (x j)) := by
  ext r s
  rw [pauliConj_unsignedPauli_entry, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hcard : (Finset.univ.filter fun j : Fin n ↦
        z j && xor (xor (r j) (x j)) (r j)).card =
        (Finset.univ.filter fun j : Fin n ↦ x j && z j).card :=
      congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
        cases z j <;> cases r j <;> cases x j <;> rfl)
    rw [hcard, ← phaseFactor_two_mul_nat, sq, ← phaseFactor_add, ← phaseFactor_add]
    have hp4 : (unsignedPauli x z).phase + (unsignedPauli x z).phase +
        2 * ((Finset.univ.filter fun j : Fin n ↦ x j && z j).card : ZMod 4) = 0 := by
      simp only [unsignedPauli]
      generalize (Finset.univ.filter fun j : Fin n ↦ x j && z j).card = k
      rw [show (k : ZMod 4) + k + 2 * k = (4 : ZMod 4) * k by ring,
        show (4 : ZMod 4) = 0 by decide, zero_mul]
    rw [hp4, phaseFactor_zero, one_mul]
  · have hne : (fun j : Fin n ↦ xor (r j) (x j)) ≠ fun j : Fin n ↦ xor (s j) (x j) := by
      intro heq; apply hrs; ext j
      have hj := congrFun heq j
      cases hrj : r j <;> cases hsj : s j <;> cases hxj : x j <;> simp_all
    rw [ite_eq_right hne, ite_eq_right hrs, mul_zero]

private lemma pauliConj_comp_pauliConj {n : ℕ} (g h : PauliOp n) :
    pauliConj g ∘ₗ pauliConj h = pauliConj (g * h) := by
  ext ρ a b
  simp only [LinearMap.comp_apply, pauliConj_def, unitaryChannel_apply, map_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma negOne_toMatrix_eq {n : ℕ} :
    (negOne (n := n)).toMatrix = -(1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y u
  rw [PauliOp.toMatrix_apply, Matrix.neg_apply, Matrix.one_apply, negOne_phase, phaseFactor_two]
  have h0 : (Finset.univ.filter fun j : Fin n ↦ (negOne (n := n)).zVec j && u j).card = 0 := by
    simp
  rw [h0, pow_zero, mul_one]
  by_cases hyu : y = u
  · subst hyu
    have hy1 : y = fun j ↦ xor (y j) ((negOne (n := n)).xVec j) := by ext j; simp
    rw [ite_eq_left hy1, ite_eq_left rfl]
  · have hne : y ≠ fun j ↦ xor (u j) ((negOne (n := n)).xVec j) := fun h ↦ hyu <| by
      ext j; simpa using congrFun h j
    rw [ite_eq_right hne, ite_eq_right hyu, neg_zero]

private lemma pauliConj_negOne_mul {n : ℕ} (k : PauliOp n) :
    pauliConj (negOne * k) = pauliConj k := by
  ext ρ a b
  simp only [pauliConj_def, unitaryChannel_apply, map_mul, negOne_toMatrix_eq]
  simp

private lemma pauliConj_comp_comm {n : ℕ} (g h : PauliOp n) :
    pauliConj g ∘ₗ pauliConj h = pauliConj h ∘ₗ pauliConj g := by
  rw [pauliConj_comp_pauliConj, pauliConj_comp_pauliConj]
  rcases PauliOp.commute_or_anticommute g h with hcomm | hanti
  · rw [hcomm]
  · rw [hanti, pauliConj_negOne_mul]

private lemma pauliConj_unsignedPauli_conj_pauliConj {n : ℕ} (x z : Fin n → Bool) (g : PauliOp n) :
    pauliConj (unsignedPauli x z) ∘ₗ pauliConj g ∘ₗ pauliConj (unsignedPauli x z) =
      pauliConj g := by
  rw [pauliConj_comp_pauliConj, pauliConj_comp_pauliConj, ← mul_assoc (unsignedPauli x z) g]
  rcases PauliOp.commute_or_anticommute (unsignedPauli x z) g with hcomm | hanti
  · rw [hcomm, mul_assoc, unsignedPauli_mul_self, mul_one]
  · rw [hanti, mul_assoc, mul_assoc g, unsignedPauli_mul_self, mul_one, pauliConj_negOne_mul]

private lemma singleQubitDephasing_single_eq (θ : ℝ) (u v a b : Bool) :
    singleQubitPauliChannel (1 - Real.sin θ ^ 2) 0 0 (Real.sin θ ^ 2)
      (Matrix.single u v 1) a b =
    if u = a ∧ v = b then (if a = b then (1 : ℂ) else 1 - 2 * (Real.sin θ : ℂ) ^ 2) else 0 := by
  simp only [singleQubitPauliChannel, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    singlePauliMat_conjTranspose, Matrix.mul_apply, Matrix.single_apply]
  cases u <;> cases v <;> cases a <;> cases b <;> simp [singlePauliMat, pauliWeight] <;> ring

private lemma dephasingChannel_apply {n : ℕ} (θ : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a b : Fin n → Bool) :
    dephasingChannel θ ρ a b =
      (∏ j : Fin n, if a j = b j then (1 : ℂ) else 1 - 2 * (Real.sin θ : ℂ) ^ 2) * ρ a b := by
  rw [dephasingChannel, nQubitPauliChannel, tensorPowerChannel_apply]
  simp_rw [singleQubitDephasing_single_eq]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · congr 1
      exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left ⟨rfl, rfl⟩
    · intro v _ hv
      have hex : ∃ j : Fin n, v j ≠ b j := by
        by_contra hno; apply hv; ext j; by_contra hne; exact hno ⟨j, hne⟩
      obtain ⟨j₀, hj₀⟩ := hex
      have h0 : (if a j₀ = a j₀ ∧ v j₀ = b j₀ then
          (if a j₀ = b j₀ then (1 : ℂ) else 1 - 2 * (Real.sin θ : ℂ) ^ 2) else 0) = 0 :=
        ite_eq_right fun h ↦ hj₀ h.2
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, zero_mul]
    · intro hbad; exact absurd (Finset.mem_univ b) hbad
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hex : ∃ j : Fin n, u j ≠ a j := by
      by_contra hno; apply hu; ext j; by_contra hne; exact hno ⟨j, hne⟩
    obtain ⟨j₀, hj₀⟩ := hex
    have h0 : (if u j₀ = a j₀ ∧ v j₀ = b j₀ then
        (if a j₀ = b j₀ then (1 : ℂ) else 1 - 2 * (Real.sin θ : ℂ) ^ 2) else 0) = 0 :=
      ite_eq_right fun h ↦ hj₀ h.1
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, zero_mul]
  · intro hbad; exact absurd (Finset.mem_univ a) hbad

theorem pauliTwirl_ccErrorChannel (n : ℕ) (θ : ℝ) :
    pauliTwirl (ccErrorChannel n θ) = dephasingChannel θ := by
  ext ρ a b
  have hterm : ∀ x z : Fin n → Bool,
      pauliConj (unsignedPauli x z)
        (ccErrorChannel n θ (pauliConj (unsignedPauli x z) ρ)) a b =
      (∏ j : Fin n,
        Complex.exp (-Complex.I * θ *
          (QuantumInformation.bitSpin (xor (a j) (x j)) -
            QuantumInformation.bitSpin (xor (b j) (x j))))) * ρ a b := by
    intro x z
    have hconj :
        pauliConj (unsignedPauli x z)
          (ccErrorChannel n θ (pauliConj (unsignedPauli x z) ρ)) =
        unitaryChannel (pauliConj (unsignedPauli x z) (ccErrorMatrix n θ)) ρ := by
      ext r s
      simp only [pauliConj_def, ccErrorChannel, unitaryChannel_apply,
        unsignedPauli_toMatrix_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj, ccErrorMatrix, pauliConj_unsignedPauli_diagonal, unitaryChannel_apply,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Pi.star_apply, RCLike.star_def]
    have hprod :
        Complex.exp (-Complex.I * (θ : ℂ) *
          ∑ j : Fin n, (QuantumInformation.bitSpin (xor (a j) (x j)) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (θ : ℂ) *
          ∑ j : Fin n, (QuantumInformation.bitSpin (xor (b j) (x j)) : ℂ))) =
        ∏ j : Fin n,
          Complex.exp (-Complex.I * θ *
            (QuantumInformation.bitSpin (xor (a j) (x j)) -
              QuantumInformation.bitSpin (xor (b j) (x j)))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    calc
      Complex.exp (-Complex.I * ↑θ * ∑ x_1, ↑(QuantumInformation.bitSpin (a x_1 ^^ x x_1))) *
          (ρ a b * starRingEnd ℂ
            (Complex.exp (-Complex.I * ↑θ * ∑ x_1, ↑(QuantumInformation.bitSpin (b x_1 ^^ x x_1)))))
        = (Complex.exp (-Complex.I * ↑θ * ∑ x_1, ↑(QuantumInformation.bitSpin (a x_1 ^^ x x_1))) *
            starRingEnd ℂ (Complex.exp
              (-Complex.I * ↑θ * ∑ x_1, ↑(QuantumInformation.bitSpin (b x_1 ^^ x x_1))))) *
            ρ a b := by ring
      _ = (∏ j : Fin n, Complex.exp (-Complex.I * θ *
            (QuantumInformation.bitSpin (xor (a j) (x j)) -
              QuantumInformation.bitSpin (xor (b j) (x j))))) * ρ a b := by rw [hprod]
  rw [pauliTwirl]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    ← Fintype.prod_sum fun j x ↦ Complex.exp (-Complex.I * θ *
      (QuantumInformation.bitSpin (xor (a j) x) - QuantumInformation.bitSpin (xor (b j) x)))]
  rw [dephasingChannel_apply]
  have h4 : (((4 : ℝ) ^ n : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ)) = ((2 : ℂ) ^ n)⁻¹ := by
    have h42 : ((4 : ℝ) ^ n : ℂ) = ((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
      push_cast; rw [← mul_pow]; norm_num
    have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
    rw [h42, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]; simp
  rw [← mul_assoc _ _ (ρ a b), ← mul_assoc (((4 : ℝ) ^ n : ℂ)⁻¹), h4]
  congr 1
  have h2n : ((2 : ℂ) ^ n)⁻¹ = ∏ _j : Fin n, ((2 : ℂ)⁻¹) := by simp
  rw [h2n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases ha : a j <;> cases hb : b j
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, Bool.false_bne, Bool.true_bne,
      Bool.not_true, Bool.not_false, QuantumInformation.bitSpin_false,
      QuantumInformation.bitSpin_true]
    push_cast
    have h1 : (-Complex.I * (θ : ℂ) * (-1 - 1)) = ((2 * (θ : ℂ)) * Complex.I) := by ring
    have h2 : (-Complex.I * (θ : ℂ) * (1 - -1)) = ((-(2 * (θ : ℂ))) * Complex.I) := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hsc := Complex.sin_sq_add_cos_sq (θ : ℂ)
    rw [Complex.cos_two_mul]
    linear_combination 2 * hsc
  · simp only [Bool.true_eq_false, ↓reduceIte, Fintype.sum_bool, Bool.true_bne, Bool.false_bne,
      Bool.not_true, Bool.not_false, QuantumInformation.bitSpin_true,
      QuantumInformation.bitSpin_false]
    push_cast
    have h1 : (-Complex.I * (θ : ℂ) * (1 - -1)) = ((-(2 * (θ : ℂ))) * Complex.I) := by ring
    have h2 : (-Complex.I * (θ : ℂ) * (-1 - 1)) = ((2 * (θ : ℂ)) * Complex.I) := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hsc := Complex.sin_sq_add_cos_sq (θ : ℂ)
    rw [Complex.cos_two_mul]
    linear_combination 2 * hsc
  · simp

lemma pauliTwirl_pauliConj {n : ℕ} (g : PauliOp n) :
    pauliTwirl (pauliConj g) = pauliConj g := by
  rw [pauliTwirl]
  simp_rw [pauliConj_unsignedPauli_conj_pauliConj, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h1 : (((4 : ℝ) ^ n : ℂ)⁻¹) * (((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ)) = 1 := by
    have h42 : ((4 : ℝ) ^ n : ℂ) = ((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
      push_cast; rw [← mul_pow]; norm_num
    have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
    rw [h42, inv_mul_cancel₀ (mul_ne_zero hne hne)]
  rw [h1, one_smul]

private lemma unsignedPauli_toMatrix_eq_prod {n : ℕ} (x z y u : Fin n → Bool) :
    (unsignedPauli x z).toMatrix y u = ∏ j : Fin n, singlePauliMat (x j) (z j) (y j) (u j) := by
  rw [unsignedPauli_toMatrix_apply]
  simp only [singlePauliMat, Matrix.of_apply]
  by_cases hy : y = fun j ↦ xor (u j) (x j)
  · have hj : ∀ j : Fin n, y j = xor (u j) (x j) := congrFun hy
    simp only [ite_eq_left hy, hj, ↓reduceIte, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.prod_const, phaseFactor_natCast]
  · have hex : ∃ j : Fin n, y j ≠ xor (u j) (x j) := by
      by_contra hno; apply hy; ext j; by_contra hne; exact hno ⟨j, hne⟩
    obtain ⟨j₀, hj₀⟩ := hex
    rw [ite_eq_right hy, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]

lemma nQubitPauliChannel_eq_sum (q₀ q₁ q₂ q₃ : ℝ) (n : ℕ) :
    nQubitPauliChannel q₀ q₁ q₂ q₃ n =
      ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (x j) (z j) : ℝ) : ℂ) •
          pauliConj (unsignedPauli x z) := by
  ext ρ a' b'
  simp only [nQubitPauliChannel, tensorPowerChannel_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliConj_def,
    unitaryChannel_apply, unsignedPauli_toMatrix_conjTranspose]
  have hsingle : ∀ a b a' b' : Bool,
      singleQubitPauliChannel q₀ q₁ q₂ q₃ (Matrix.single a b 1) a' b' =
        ∑ x : Bool, ∑ z : Bool,
          (pauliWeight q₀ q₁ q₂ q₃ x z : ℂ) *
            (singlePauliMat x z a' a * singlePauliMat x z b b') := by
    intro a b a' b'
    simp only [singleQubitPauliChannel, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      singlePauliMat_conjTranspose, Matrix.mul_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hra; simp [hra.symm]
      · intro hbad; exact absurd (Finset.mem_univ a) hbad
    · intro s _ hsb; simp [hsb.symm]
    · intro hbad; exact absurd (Finset.mem_univ b) hbad
  simp_rw [hsingle, ← Fintype.sum_prod_type' (fun x z ↦ _)]
  have hprod : ∀ a b : Fin n → Bool,
      (∏ j : Fin n, ∑ xz : Bool × Bool,
        (pauliWeight q₀ q₁ q₂ q₃ xz.1 xz.2 : ℂ) *
          (singlePauliMat xz.1 xz.2 (a' j) (a j) * singlePauliMat xz.1 xz.2 (b j) (b' j))) =
      ∑ xz : Fin n → Bool × Bool,
        ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (xz j).1 (xz j).2 : ℝ) : ℂ) *
          ((∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (a' j) (a j)) *
            (∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (b j) (b' j))) := by
    intro a b; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun xz _ ↦ ?_
    push_cast; simp only [Finset.prod_mul_distrib]
  simp_rw [hprod]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun p j ↦ (p.1 j, p.2 j), invFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h1 : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (∑ xz : Fin n → Bool × Bool,
        ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (xz j).1 (xz j).2 : ℝ) : ℂ) *
          ((∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (a' j) (a j)) *
            (∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (b j) (b' j)))) * ρ a b) =
      ∑ xz : Fin n → Bool × Bool,
        ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (xz j).1 (xz j).2 : ℝ) : ℂ) *
          (((unsignedPauli (fun j ↦ (xz j).1) (fun j ↦ (xz j).2)).toMatrix * ρ *
            (unsignedPauli (fun j ↦ (xz j).1) (fun j ↦ (xz j).2)).toMatrix) a' b') := by
    simp_rw [Finset.sum_mul]
    have hswap1 : ∀ a : Fin n → Bool,
        (∑ b : Fin n → Bool, ∑ xz : Fin n → Bool × Bool,
          ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (xz j).1 (xz j).2 : ℝ) : ℂ) *
            ((∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (a' j) (a j)) *
              (∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (b j) (b' j))) * ρ a b) =
        ∑ xz : Fin n → Bool × Bool, ∑ b : Fin n → Bool,
          ((∏ j : Fin n, pauliWeight q₀ q₁ q₂ q₃ (xz j).1 (xz j).2 : ℝ) : ℂ) *
            ((∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (a' j) (a j)) *
              (∏ j : Fin n, singlePauliMat (xz j).1 (xz j).2 (b j) (b' j))) * ρ a b :=
      fun a ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xz _ ↦ ?_
    simp_rw [← unsignedPauli_toMatrix_eq_prod, mul_assoc, ← Finset.mul_sum]
    congr 1; simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [← Fintype.sum_prod_type' (fun a b ↦ _)] at h1
  rw [h1, ← Equiv.sum_comp e]
  rfl

theorem pauliTwirl_nQubitPauliChannel (q₀ q₁ q₂ q₃ : ℝ) (n : ℕ) :
    pauliTwirl (nQubitPauliChannel q₀ q₁ q₂ q₃ n) = nQubitPauliChannel q₀ q₁ q₂ q₃ n := by
  rw [nQubitPauliChannel_eq_sum, pauliTwirl_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pauliTwirl_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pauliTwirl_smul, pauliTwirl_pauliConj]

theorem pauliTwirl_depolarizingChannel (n : ℕ) (p : ℝ) :
    pauliTwirl (depolarizingChannel (n := n) p) = depolarizingChannel p :=
  pauliTwirl_nQubitPauliChannel _ _ _ _ n

/-- Pauli twirling the positively-signed collective coherent rotation channel
$U = \exp(i\theta \sum_j Z_j)$ produces the same tensor-product dephasing channel
$\mathcal{E}_{\mathrm{deph}}(\theta)^{\otimes n}$. -/
theorem pauliTwirl_ccErrorChannel_neg (n : ℕ) (θ : ℝ) :
    pauliTwirl (ccErrorChannel n (-θ)) = dephasingChannel θ := by
  rw [pauliTwirl_ccErrorChannel, dephasingChannel, dephasingChannel, Real.sin_neg, neg_sq]

private lemma linearMap_comp_sum {α : Type*} {n : ℕ}
    (f : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : Finset α)
    (g : α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext m a b
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Matrix.sum_apply]

private lemma pauliTwirl_pauliConj_comp {n : ℕ} (g : PauliOp n)
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (pauliConj g ∘ₗ Φ) = pauliConj g ∘ₗ pauliTwirl Φ := by
  rw [pauliTwirl, pauliTwirl, LinearMap.comp_smul, linearMap_comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [linearMap_comp_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hc := congrArg (· ∘ₗ (Φ ∘ₗ pauliConj (unsignedPauli x z)))
    (pauliConj_comp_comm (unsignedPauli x z) g)
  simpa only [LinearMap.comp_assoc] using hc

private lemma sum_pauliWeight_comp {n : ℕ} (a₀ a₁ a₂ a₃ : ℝ)
    (Ψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
      ((∏ j : Fin n, pauliWeight a₀ a₁ a₂ a₃ (x j) (z j) : ℝ) : ℂ) •
        pauliConj (unsignedPauli x z)) ∘ₗ Ψ =
      ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        ((∏ j : Fin n, pauliWeight a₀ a₁ a₂ a₃ (x j) (z j) : ℝ) : ℂ) •
          (pauliConj (unsignedPauli x z) ∘ₗ Ψ) := by
  apply LinearMap.ext; intro ρ
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Pauli twirling commutes with left-composition by any $n$-qubit Pauli channel. -/
theorem pauliTwirl_nQubitPauliChannel_comp (a₀ a₁ a₂ a₃ : ℝ) {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (nQubitPauliChannel a₀ a₁ a₂ a₃ n ∘ₗ Φ) =
      nQubitPauliChannel a₀ a₁ a₂ a₃ n ∘ₗ pauliTwirl Φ := by
  rw [nQubitPauliChannel_eq_sum, sum_pauliWeight_comp, sum_pauliWeight_comp, pauliTwirl_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pauliTwirl_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pauliTwirl_smul, pauliTwirl_pauliConj_comp]

/-- Pauli twirling commutes with left-composition by the $n$-qubit depolarizing channel. -/
theorem pauliTwirl_depolarizingChannel_comp {n : ℕ} (p : ℝ)
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliTwirl (depolarizingChannel p ∘ₗ Φ) = depolarizingChannel p ∘ₗ pauliTwirl Φ :=
  pauliTwirl_nQubitPauliChannel_comp _ _ _ _ Φ

private lemma matrix_bool_eq_sum_single (M : Matrix Bool Bool ℂ) :
    M = ∑ x : Bool, ∑ y : Bool, M x y • Matrix.single x y (1 : ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  cases r <;> cases s <;> simp

private lemma map_matrix_bool_apply (Φ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ)
    (M : Matrix Bool Bool ℂ) (r s : Bool) :
    Φ M r s = ∑ x : Bool, ∑ y : Bool, M x y * Φ (Matrix.single x y 1) r s := by
  conv_lhs => rw [matrix_bool_eq_sum_single M]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma sum_swap_four {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → β → β → ℂ) :
    (∑ a', ∑ b', ∑ a, ∑ b, f a' b' a b) = ∑ a, ∑ b, ∑ a', ∑ b', f a' b' a b := by
  calc
    (∑ a', ∑ b', ∑ a, ∑ b, f a' b' a b)
      = ∑ a', ∑ a, ∑ b', ∑ b, f a' b' a b := by
          refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ b, ∑ b', f a' b' a b := by
          refine Finset.sum_congr rfl fun a' _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b, ∑ b', f a' b' a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ a', ∑ b', f a' b' a b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- Tensor-power channels compose functorially:
$\Phi_1^{\otimes n} \circ \Phi_2^{\otimes n} = (\Phi_1 \circ \Phi_2)^{\otimes n}$. -/
theorem tensorPowerChannel_comp (Φ₁ Φ₂ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ) (n : ℕ) :
    tensorPowerChannel Φ₁ n ∘ₗ tensorPowerChannel Φ₂ n = tensorPowerChannel (Φ₁ ∘ₗ Φ₂) n := by
  ext ρ a'' b''
  simp only [LinearMap.comp_apply, tensorPowerChannel_apply]
  have hswap :
      (∑ a' : Fin n → Bool, ∑ b' : Fin n → Bool,
        (∏ j : Fin n, Φ₁ (Matrix.single (a' j) (b' j) 1) (a'' j) (b'' j)) *
          ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
            (∏ j : Fin n, Φ₂ (Matrix.single (a j) (b j) 1) (a' j) (b' j)) * ρ a b) =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (∑ a' : Fin n → Bool, ∑ b' : Fin n → Bool,
          (∏ j : Fin n, Φ₁ (Matrix.single (a' j) (b' j) 1) (a'' j) (b'' j)) *
            (∏ j : Fin n, Φ₂ (Matrix.single (a j) (b j) 1) (a' j) (b' j))) * ρ a b := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [sum_swap_four (fun (a' b' a b : Fin n → Bool) ↦
      (∏ j : Fin n, Φ₁ (Matrix.single (a' j) (b' j) 1) (a'' j) (b'' j)) *
        (∏ j : Fin n, Φ₂ (Matrix.single (a j) (b j) 1) (a' j) (b' j)) * ρ a b)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun p j ↦ (p.1 j, p.2 j)
      invFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfactor :
      (∑ a' : Fin n → Bool, ∑ b' : Fin n → Bool,
        (∏ j : Fin n, Φ₁ (Matrix.single (a' j) (b' j) 1) (a'' j) (b'' j)) *
          (∏ j : Fin n, Φ₂ (Matrix.single (a j) (b j) 1) (a' j) (b' j))) =
      ∑ ab' : Fin n → Bool × Bool,
        ∏ j : Fin n,
          Φ₂ (Matrix.single (a j) (b j) 1) (ab' j).1 (ab' j).2 *
            Φ₁ (Matrix.single (ab' j).1 (ab' j).2 1) (a'' j) (b'' j) := by
    rw [← Fintype.sum_prod_type' (fun a' b' ↦ _), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ab' _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact mul_comm _ _
  rw [hfactor, ← Fintype.prod_sum (fun j (xy : Bool × Bool) ↦
    Φ₂ (Matrix.single (a j) (b j) 1) xy.1 xy.2 *
      Φ₁ (Matrix.single xy.1 xy.2 1) (a'' j) (b'' j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type' (fun x y ↦
    Φ₂ (Matrix.single (a j) (b j) 1) x y * Φ₁ (Matrix.single x y 1) (a'' j) (b'' j)),
    ← map_matrix_bool_apply]

private lemma singleQubitPauliChannel_apply (q₀ q₁ q₂ q₃ : ℝ) (ρ : Matrix Bool Bool ℂ)
    (a b : Bool) :
    singleQubitPauliChannel q₀ q₁ q₂ q₃ ρ a b =
      (if a = b then
        ((q₀ + q₃ : ℝ) : ℂ) * ρ a b + ((q₁ + q₂ : ℝ) : ℂ) * ρ (!a) (!b)
      else
        ((q₀ - q₃ : ℝ) : ℂ) * ρ a b + ((q₁ - q₂ : ℝ) : ℂ) * ρ (!a) (!b)) := by
  simp only [singleQubitPauliChannel, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    singlePauliMat_conjTranspose, Matrix.mul_apply]
  cases a <;> cases b <;>
    (simp [singlePauliMat, pauliWeight]; ring_nf; simp)

/-- Single-qubit composition of the depolarizing channel with the twirled coherent dephasing
channel yields a single-qubit Pauli channel with effective rates
$(q_I, q_X, q_Y, q_Z) =
(1 - p - \sin^2\theta + \frac{4}{3}p\sin^2\theta, \frac{p}{3}, \frac{p}{3},
\sin^2\theta + \frac{p}{3} - \frac{4}{3}p\sin^2\theta)$. -/
theorem depolarizing_comp_dephasing_singleQubit (p θ : ℝ) :
    singleQubitPauliChannel (1 - p) (p / 3) (p / 3) (p / 3) ∘ₗ
      singleQubitPauliChannel (1 - Real.sin θ ^ 2) 0 0 (Real.sin θ ^ 2) =
    singleQubitPauliChannel
      (1 - p - Real.sin θ ^ 2 + 4 / 3 * p * Real.sin θ ^ 2)
      (p / 3)
      (p / 3)
      (Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2) := by
  ext ρ a b
  rw [LinearMap.comp_apply]
  simp_rw [singleQubitPauliChannel_apply]
  cases a <;> cases b <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] <;>
    push_cast <;> ring

/-- Pauli twirling the composed coherent-depolarizing noise channel yields the composition of
the depolarizing channel and the twirled coherent dephasing channel. -/
theorem pauliTwirl_composedNoiseChannel_eq (n : ℕ) (p θ : ℝ) :
    pauliTwirl (composedNoiseChannel n p θ) = depolarizingChannel p ∘ₗ dephasingChannel θ := by
  rw [composedNoiseChannel_def, pauliTwirl_depolarizingChannel_comp,
    pauliTwirl_ccErrorChannel_neg]

/-- Pauli twirling the composed noise channel produces the tensor-product $n$-qubit Pauli
channel with effective single-qubit error probabilities
$(q_I, q_X, q_Y, q_Z) =
(1 - p - \sin^2\theta + \frac{4}{3}p\sin^2\theta, \frac{p}{3}, \frac{p}{3},
\sin^2\theta + \frac{p}{3} - \frac{4}{3}p\sin^2\theta)$. -/
theorem pauliTwirl_composedNoiseChannel_eq_nQubitPauliChannel (n : ℕ) (p θ : ℝ) :
    pauliTwirl (composedNoiseChannel n p θ) =
      nQubitPauliChannel
        (1 - p - Real.sin θ ^ 2 + 4 / 3 * p * Real.sin θ ^ 2)
        (p / 3)
        (p / 3)
        (Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2) n := by
  rw [pauliTwirl_composedNoiseChannel_eq, depolarizingChannel, dephasingChannel,
    nQubitPauliChannel, nQubitPauliChannel, tensorPowerChannel_comp,
    depolarizing_comp_dephasing_singleQubit, nQubitPauliChannel]

/-- Sign-invariant variant of `pauliTwirl_composedNoiseChannel_eq_nQubitPauliChannel` for the
negatively-signed rotation `ccErrorChannel n θ`. -/
theorem pauliTwirl_depolarizing_comp_ccErrorChannel (n : ℕ) (p θ : ℝ) :
    pauliTwirl (depolarizingChannel p ∘ₗ ccErrorChannel n θ) =
      nQubitPauliChannel
        (1 - p - Real.sin θ ^ 2 + 4 / 3 * p * Real.sin θ ^ 2)
        (p / 3)
        (p / 3)
        (Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2) n := by
  rw [pauliTwirl_depolarizingChannel_comp, pauliTwirl_ccErrorChannel, depolarizingChannel,
    dephasingChannel, nQubitPauliChannel, nQubitPauliChannel, tensorPowerChannel_comp,
    depolarizing_comp_dephasing_singleQubit, nQubitPauliChannel]

/-- The effective single-qubit Pauli rates $(q_I, q_X, q_Y, q_Z)$ of the twirled composed
channel sum identically to $1$. -/
theorem composedPauliRates_sum_eq_one (p θ : ℝ) :
    (1 - p - Real.sin θ ^ 2 + 4 / 3 * p * Real.sin θ ^ 2) + (p / 3) + (p / 3) +
      (Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2) = 1 := by
  ring

/-- Whenever $\sin\theta \ne 0$, the effective $Z$-error rate
$q_Z = \sin^2\theta + p/3 - \frac{4}{3} p \sin^2\theta$ strictly exceeds the depolarizing
$Z$-error rate $p/3$ if and only if $p < 3/4$. -/
theorem effectiveZRate_gt_depolarizing_iff (p θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    p / 3 < Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2 ↔ p < 3 / 4 := by
  have hpos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  have hsub :
      Real.sin θ ^ 2 + p / 3 - 4 / 3 * p * Real.sin θ ^ 2 - p / 3 =
        Real.sin θ ^ 2 * (1 - 4 / 3 * p) := by ring
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_left hpos]
  constructor <;> intro h <;> linarith

end CoherentNoiseAndTwirling

end Papers.arxiv_2507_10395
