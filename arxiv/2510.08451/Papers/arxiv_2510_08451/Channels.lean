module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2510_08451.PauliClifford

import CslibFrontier.Foundations.Quantum.POVM.Mixture
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Channels, Adjoints, Reset Channels, and Depolarizing Noise

This file formalizes Sections 2.2–2.4 of Nelson–Rajakumar–Gullans, *Non-Clifford Gates are Required
for Long-Term Memory* (`arXiv:2510.08451`), building on `Cslib.Quantum.IsDensityMatrix`,
`Cslib.Quantum.densityConj`, `Matrix.traceNorm`, and `Cslib.Probability.PMF.{coin, pi}`.

## Main definitions

* `Papers.arxiv_2510_08451.hsInner` and `IsChannelAdjoint`: Hilbert–Schmidt inner product
  $\langle X, Y \rangle = \mathrm{Tr}(X^\dagger Y)$ and channel adjoint $\mathcal{N}^\dagger$.
* `Papers.arxiv_2510_08451.pauliTransferMatrix`: Pauli transfer matrix $T(\mathcal{N})$.
* `Papers.arxiv_2510_08451.resetChannel1`, `resetAdjoint1`, `resetChannel`, `resetAdjoint`:
  single-qubit and $n$-qubit reset channels $\mathcal{R}_\rho$ and their adjoints.
* `Papers.arxiv_2510_08451.depolError1`, `depolError`, `depolErrorMask`, `depolChannel1`,
  `depolChannelQubit`, `depolLayer`: complete depolarization $\mathcal{D}$ and single-qubit
  depolarizing noise $\mathcal{N}_\gamma$ applied across all $n$ qubits.
* `Papers.arxiv_2510_08451.layerNoisePMF`: i.i.d. $\mathrm{Bernoulli}(\gamma)$ error-bit PMF
  on `Fin n → Bool`.

## Main results

* `isChannelAdjoint_kraus` and `pauliTransferMatrix_adjoint`: Kraus adjoint formula and transpose
  identity $T(\mathcal{N}^\dagger) = T(\mathcal{N})^\top$ (`main.tex:360`).
* `depolError1_pauli1`, `depolError_adjoint_eq_self`, `resetChannel1_pauli1`,
  `resetAdjoint1_bloch`: explicit Pauli actions of $\mathcal{D}$ and $\mathcal{R}_\rho$ and their
  adjoints (`main.tex:365-389`).
* `resetAdjoint_pauliMatrix` and `depolErrorMask_pauliMatrix`: action of multi-qubit reset adjoints
  and depolarization masks on phaseless Pauli matrices.
* `isDensityMatrix_resetChannel`, `traceNorm_resetChannel_le`, and
  `depolLayer_eq_sum_depolErrorMask`.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Hilbert–Schmidt inner product, adjoint maps, and Pauli transfer matrix -/

/-- Hilbert–Schmidt inner product $\langle X, Y \rangle = \mathrm{Tr}(X^\dagger Y)$
(`main.tex:360`). -/
def hsInner {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) : ℂ :=
  (Xᴴ * Y).trace

/-- Predicate asserting that `E_adj` is the Hilbert–Schmidt adjoint $\mathcal{N}^\dagger$ of `E`:
$\langle X, \mathcal{N}(Y) \rangle = \langle \mathcal{N}^\dagger(X), Y \rangle$ (`main.tex:358`). -/
def IsChannelAdjoint {ι : Type*} [Fintype ι]
    (E E_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ X Y : Matrix ι ι ℂ, hsInner X (E Y) = hsInner (E_adj X) Y

section AdjointLaws

variable {ι : Type*} [Fintype ι]

/-- Apply `IsChannelAdjoint E E_adj` to obtain `Tr(Xᴴ E(Y)) = Tr((E_adj X)ᴴ Y)`. -/
theorem IsChannelAdjoint.trace_eq {E E_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h : IsChannelAdjoint E E_adj) (X Y : Matrix ι ι ℂ) :
    (Xᴴ * E Y).trace = ((E_adj X)ᴴ * Y).trace :=
  h X Y

/-- The identity map is self-adjoint. -/
theorem isChannelAdjoint_id :
    IsChannelAdjoint (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) LinearMap.id :=
  fun _ _ ↦ rfl

/-- Composition reverses adjoints: `(E₁ ∘ E₂)† = E₂† ∘ E₁†`. -/
theorem IsChannelAdjoint.comp {E₁ E₁_adj E₂ E₂_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h₁ : IsChannelAdjoint E₁ E₁_adj) (h₂ : IsChannelAdjoint E₂ E₂_adj) :
    IsChannelAdjoint (E₁.comp E₂) (E₂_adj.comp E₁_adj) := fun X Y ↦ by
  simp only [LinearMap.comp_apply]
  exact (h₁ X (E₂ Y)).trans (h₂ (E₁_adj X) Y)

/-- Sum of channel adjoints. -/
theorem IsChannelAdjoint.add {E₁ E₁_adj E₂ E₂_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h₁ : IsChannelAdjoint E₁ E₁_adj) (h₂ : IsChannelAdjoint E₂ E₂_adj) :
    IsChannelAdjoint (E₁ + E₂) (E₁_adj + E₂_adj) := fun X Y ↦ by
  have hL : hsInner X ((E₁ + E₂) Y) = hsInner X (E₁ Y) + hsInner X (E₂ Y) := by
    simp only [LinearMap.add_apply, hsInner, Matrix.mul_add, trace_add]
  have hR : hsInner ((E₁_adj + E₂_adj) X) Y = hsInner (E₁_adj X) Y + hsInner (E₂_adj X) Y := by
    simp only [LinearMap.add_apply, hsInner, conjTranspose_add, Matrix.add_mul, trace_add]
  rw [hL, hR, h₁ X Y, h₂ X Y]

/-- Scalar multiple by a complex scalar `c` conjugates on the adjoint. -/
theorem IsChannelAdjoint.smul {E E_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (c : ℂ) (h : IsChannelAdjoint E E_adj) :
    IsChannelAdjoint (c • E) (star c • E_adj) := fun X Y ↦ by
  have hL : hsInner X ((c • E) Y) = c * hsInner X (E Y) := by
    simp only [LinearMap.smul_apply, hsInner, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hR : hsInner ((star c • E_adj) X) Y = c * hsInner (E_adj X) Y := by
    simp only [LinearMap.smul_apply, hsInner, conjTranspose_smul, star_star, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
  rw [hL, hR, h X Y]

/-- Real scalar multiple commutes with taking adjoints. -/
theorem IsChannelAdjoint.real_smul {E E_adj : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (r : ℝ) (h : IsChannelAdjoint E E_adj) :
    IsChannelAdjoint ((r : ℂ) • E) ((r : ℂ) • E_adj) := by
  simpa [Complex.star_def, Complex.conj_ofReal] using h.smul (r : ℂ)

/-- Kraus conjugation `Y ↦ K Y Kᴴ` has adjoint `X ↦ Kᴴ X K`. -/
theorem isChannelAdjoint_densityConj (K : Matrix ι ι ℂ) :
    IsChannelAdjoint (densityConj K) (densityConj Kᴴ) := fun X Y ↦ by
  simp only [hsInner, densityConj_apply, conjTranspose_conjTranspose]
  have h1 : (Kᴴ * X * K)ᴴ = Kᴴ * Xᴴ * K := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1]
  calc (Xᴴ * (K * Y * Kᴴ)).trace
      = (Kᴴ * (Xᴴ * (K * Y))).trace := by
        rw [← Matrix.mul_assoc Xᴴ (K * Y) Kᴴ, trace_mul_comm]
    _ = (Kᴴ * Xᴴ * K * Y).trace := by
        simp only [Matrix.mul_assoc]

/-- Kraus channel `Y ↦ ∑ j ∈ s, K j * Y * (K j)ᴴ` has adjoint `X ↦ ∑ j ∈ s, (K j)ᴴ * X * K j`
(`main.tex:360`). -/
theorem isChannelAdjoint_kraus {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    IsChannelAdjoint (∑ j ∈ s, densityConj (K j)) (∑ j ∈ s, densityConj (K j)ᴴ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro X Y
    simp [hsInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (isChannelAdjoint_densityConj (K a)).add ih

end AdjointLaws

/-- Pauli transfer matrix $T(\mathcal{N})_{s, t} = 2^{-n} \mathrm{Tr}(P_s \mathcal{N}(P_t))$
(`main.tex:360`). -/
noncomputable def pauliTransferMatrix {n : ℕ}
    (E : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ] Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (PhaselessPauli n) (PhaselessPauli n) ℂ :=
  Matrix.of fun s t ↦ ((2 ^ n : ℂ)⁻¹) * (s.toMatrix * E t.toMatrix).trace

/-- Conjugate-transpose law for the Pauli transfer matrix of an adjoint map. -/
theorem pauliTransferMatrix_adjoint_conj {n : ℕ}
    {E E_adj : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (h : IsChannelAdjoint E E_adj) (s t : PhaselessPauli n) :
    pauliTransferMatrix E_adj s t = star (pauliTransferMatrix E t s) := by
  simp only [pauliTransferMatrix, Matrix.of_apply, star_mul', star_inv₀, star_pow]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  congr 1
  have hadj := h t.toMatrix s.toMatrix
  simp only [hsInner, t.isHermitian_toMatrix.eq] at hadj
  have htr : star (t.toMatrix * E s.toMatrix).trace = (s.toMatrix * E_adj t.toMatrix).trace := by
    rw [hadj, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      s.isHermitian_toMatrix.eq]
  exact htr.symm

/-- For Hermiticity-preserving channels, the Pauli transfer matrix of the adjoint is the transpose:
$T(\mathcal{N}^\dagger) = T(\mathcal{N})^\top$ (`main.tex:360`). -/
theorem pauliTransferMatrix_adjoint {n : ℕ}
    {E E_adj : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (h : IsChannelAdjoint E E_adj)
    (hHerm : ∀ X : Matrix (QubitBasis n) (QubitBasis n) ℂ, X.IsHermitian → (E X).IsHermitian) :
    pauliTransferMatrix E_adj = (pauliTransferMatrix E)ᵀ := by
  ext s t
  rw [pauliTransferMatrix_adjoint_conj h s t, Matrix.transpose_apply,
    pauliTransferMatrix, Matrix.of_apply, star_mul', star_inv₀, star_pow]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  congr 1
  have hE : (E s.toMatrix).IsHermitian := hHerm s.toMatrix s.isHermitian_toMatrix
  rw [← trace_conjTranspose, conjTranspose_mul, hE.eq, t.isHermitian_toMatrix.eq, trace_mul_comm]

/-! ### Single-qubit reset and complete depolarization channels -/

/-- The single-qubit maximally mixed state $\frac{I}{2}$. -/
noncomputable def maxMixed1 : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ)

/-- The single-qubit maximally mixed state is a density matrix. -/
theorem isDensityMatrix_maxMixed1 : IsDensityMatrix maxMixed1 := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
    have h1 : maxMixed1 = ((2 : ℝ)⁻¹ : ℝ) • (1 : Matrix Bool Bool ℂ) := by
      ext u v
      simp [maxMixed1, Complex.real_smul]
    rw [h1]
    exact PosSemidef.one.smul hpos
  · simp [maxMixed1, Matrix.trace_one]

/-- Single-qubit reset channel $\mathcal{R}_\rho(\sigma) = \rho\,\mathrm{Tr}(\sigma)$
(`main.tex:351`). -/
def resetChannel1 (ρ : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ where
  toFun σ := σ.trace • ρ
  map_add' σ₁ σ₂ := by rw [trace_add, add_smul]
  map_smul' c σ := by rw [trace_smul, smul_assoc]; rfl

/-- Adjoint of the single-qubit reset channel:
$\mathcal{R}_\rho^\dagger(X) = \mathrm{Tr}(\rho^\dagger X)\,I$. -/
def resetAdjoint1 (ρ : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ where
  toFun X := (ρᴴ * X).trace • (1 : Matrix Bool Bool ℂ)
  map_add' X₁ X₂ := by rw [Matrix.mul_add, trace_add, add_smul]
  map_smul' c X := by rw [Matrix.mul_smul, trace_smul, smul_assoc]; rfl

/-- `resetAdjoint1 ρ` is the Hilbert–Schmidt adjoint of `resetChannel1 ρ`. -/
theorem isChannelAdjoint_resetChannel1 (ρ : Matrix Bool Bool ℂ) :
    IsChannelAdjoint (resetChannel1 ρ) (resetAdjoint1 ρ) := fun X Y ↦ by
  simp only [hsInner, resetChannel1, resetAdjoint1, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_smul, Matrix.smul_mul, conjTranspose_smul, conjTranspose_one, Matrix.one_mul,
    trace_smul, smul_eq_mul]
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, mul_comm]

/-- Single-qubit complete depolarization error
$\mathcal{D}(\sigma) = \frac{I}{2}\mathrm{Tr}(\sigma)$ (`main.tex:342`). -/
noncomputable def depolError1 : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  resetChannel1 maxMixed1

/-- Single-qubit depolarizing noise channel
$\mathcal{N}_\gamma(\sigma) = (1 - \gamma)\sigma + \gamma \mathcal{D}(\sigma)$
(`main.tex:340`). -/
noncomputable def depolChannel1 (γ : ℝ) : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
  ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • depolError1

/-- $\mathcal{D}^\dagger = \mathcal{D}$ on a single qubit (`main.tex:371`). -/
theorem depolError1_adjoint_eq_self : resetAdjoint1 maxMixed1 = depolError1 := by
  ext X u v
  simp only [resetAdjoint1, depolError1, resetChannel1, maxMixed1, LinearMap.coe_mk, AddHom.coe_mk,
    conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    Matrix.smul_apply, smul_eq_mul, star_inv₀]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  ring

/-- Explicit Pauli action of $\mathcal{D}$ on $I, X, Y, Z$ (`main.tex:365-368`). -/
theorem depolError1_pauli1 (a b : Bool) :
    depolError1 (pauli1 a b) = if a = false ∧ b = false then 1 else 0 := by
  simp only [depolError1, resetChannel1, LinearMap.coe_mk, AddHom.coe_mk, trace_pauli1, maxMixed1]
  split_ifs
  · rw [smul_smul]; norm_num
  · simp

/-- Explicit Pauli action of $\mathcal{R}_\rho$ on $I, X, Y, Z$ (`main.tex:377-380`). -/
theorem resetChannel1_pauli1 (ρ : Matrix Bool Bool ℂ) (a b : Bool) :
    resetChannel1 ρ (pauli1 a b) = if a = false ∧ b = false then (2 : ℂ) • ρ else 0 := by
  simp only [resetChannel1, LinearMap.coe_mk, AddHom.coe_mk, trace_pauli1]
  split_ifs <;> simp

/-- Explicit Pauli action of $\mathcal{R}_\rho^\dagger$ for a Bloch-vector state
$\rho = \frac{I + \alpha X + \beta Y + \delta Z}{2}$ (`main.tex:385-388`). -/
theorem resetAdjoint1_bloch (α β δ : ℝ) :
    let ρ : Matrix Bool Bool ℂ :=
      ((2 : ℂ)⁻¹) • (1 + (α : ℂ) • pauliX + (β : ℂ) • pauliY + (δ : ℂ) • pauliZ)
    resetAdjoint1 ρ 1 = 1 ∧
      resetAdjoint1 ρ pauliX = (α : ℂ) • 1 ∧
      resetAdjoint1 ρ pauliY = (β : ℂ) • 1 ∧
      resetAdjoint1 ρ pauliZ = (δ : ℂ) • 1 := by
  intro ρ
  have hρH : ρᴴ = ρ := by
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp only [ρ, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq, Complex.star_def,
      Complex.conj_ofReal, star_inv₀, h2]
  have htr : ∀ a b : Bool, (ρᴴ * pauli1 a b).trace =
      match a, b with
      | false, false => 1
      | true, false => (α : ℂ)
      | true, true => (β : ℂ)
      | false, true => (δ : ℂ) := by
    intro a b
    rw [hρH]
    simp only [ρ, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, Matrix.one_mul,
      smul_eq_mul]
    have hX := trace_pauli1_mul true false a b
    have hY := trace_pauli1_mul true true a b
    have hZ := trace_pauli1_mul false true a b
    have hI := trace_pauli1 a b
    simp only [pauli1_true_false, pauli1_true_true, pauli1_false_true] at hX hY hZ
    cases a <;> cases b <;> simp_all
    all_goals ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := htr false false
    rw [pauli1_false_false] at h
    change (ρᴴ * 1).trace • (1 : Matrix Bool Bool ℂ) = 1
    rw [h, one_smul]
  · have h := htr true false
    rw [pauli1_true_false] at h
    change (ρᴴ * pauliX).trace • (1 : Matrix Bool Bool ℂ) = (α : ℂ) • 1
    rw [h]
  · have h := htr true true
    rw [pauli1_true_true] at h
    change (ρᴴ * pauliY).trace • (1 : Matrix Bool Bool ℂ) = (β : ℂ) • 1
    rw [h]
  · have h := htr false true
    rw [pauli1_false_true] at h
    change (ρᴴ * pauliZ).trace • (1 : Matrix Bool Bool ℂ) = (δ : ℂ) • 1
    rw [h]

/-! ### Multi-qubit reset channel on qubit `q` -/

/-- Apply the single-qubit reset channel $\mathcal{R}_\rho$ to qubit `q` of an $n$-qubit system
and the identity to all other qubits. -/
def resetChannel {n : ℕ} (q : Fin n) (ρ : Matrix Bool Bool ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ where
  toFun σ := Matrix.of fun x y ↦
    ρ (x q) (y q) * ∑ b : Bool, σ (Function.update x q b) (Function.update y q b)
  map_add' σ₁ σ₂ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c σ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Adjoint of `resetChannel q ρ` on an $n$-qubit system. -/
def resetAdjoint {n : ℕ} (q : Fin n) (ρ : Matrix Bool Bool ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ where
  toFun X := Matrix.of fun x y ↦
    if x q = y q then
      ∑ a : Bool, ∑ c : Bool,
        ρᴴ c a * X (Function.update x q a) (Function.update y q c)
    else 0
  map_add' X₁ X₂ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · simp only [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    · simp

/-- `resetAdjoint q ρ` is the Hilbert–Schmidt adjoint of `resetChannel q ρ`. -/
theorem isChannelAdjoint_resetChannel {n : ℕ} (q : Fin n) (ρ : Matrix Bool Bool ℂ) :
    IsChannelAdjoint (resetChannel q ρ) (resetAdjoint q ρ) := by
  intro X Y
  let split : QubitBasis n ≃ Bool × ({ j : Fin n // j ≠ q } → Bool) :=
    { toFun := fun x ↦ (x q, fun j ↦ x j.1)
      invFun := fun p j ↦ if h : j = q then p.1 else p.2 ⟨j, h⟩
      left_inv := fun x ↦ by
        funext j; by_cases h : j = q <;> simp [h]
      right_inv := fun p ↦ by
        ext
        · simp
        · rename_i j
          simp [j.2] }
  have hupd : ∀ (b a : Bool) (r : { j : Fin n // j ≠ q } → Bool),
      Function.update (split.symm (b, r)) q a = split.symm (a, r) := by
    intro b a r
    funext j
    by_cases h : j = q
    · subst h; simp [split]
    · simp [split, h]
  have hq : ∀ (b : Bool) (r : { j : Fin n // j ≠ q } → Bool), split.symm (b, r) q = b := by
    intro b r; simp [split]
  have hlhs : hsInner X (resetChannel q ρ Y) =
      ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ r₂ : { j : Fin n // j ≠ q } → Bool,
        ∑ a : Bool, ∑ c : Bool, ∑ b : Bool,
          star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
            Y (split.symm (b, r₁)) (split.symm (b, r₂)) := by
    unfold hsInner
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_equiv split
      (fun x ↦ ∑ y, star (X y x) * resetChannel q ρ Y y x)
      (fun p ↦ ∑ y, star (X y (split.symm p)) * resetChannel q ρ Y y (split.symm p))
      (fun x ↦ by simp)]
    have hinner_eq : ∀ p : Bool × ({ j : Fin n // j ≠ q } → Bool),
        (∑ y, star (X y (split.symm p)) * resetChannel q ρ Y y (split.symm p)) =
        ∑ p₁, star (X (split.symm p₁) (split.symm p)) *
          resetChannel q ρ Y (split.symm p₁) (split.symm p) := fun p ↦
      Fintype.sum_equiv split
        (fun y ↦ star (X y (split.symm p)) * resetChannel q ρ Y y (split.symm p))
        (fun p₁ ↦ star (X (split.symm p₁) (split.symm p)) *
          resetChannel q ρ Y (split.symm p₁) (split.symm p))
        (fun y ↦ by simp)
    simp_rw [hinner_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [resetChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hq, hupd]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hs1 : ∀ r₂ : { j : Fin n // j ≠ q } → Bool,
        (∑ c : Bool, ∑ a : Bool, ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ b : Bool,
          star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
            Y (split.symm (b, r₁)) (split.symm (b, r₂))) =
        ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ a : Bool, ∑ c : Bool, ∑ b : Bool,
          star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
            Y (split.symm (b, r₁)) (split.symm (b, r₂)) := by
      intro r₂
      rw [Finset.sum_comm]
      have hs2 : ∀ a : Bool,
          (∑ c : Bool, ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ b : Bool,
            star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
              Y (split.symm (b, r₁)) (split.symm (b, r₂))) =
          ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ c : Bool, ∑ b : Bool,
            star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
              Y (split.symm (b, r₁)) (split.symm (b, r₂)) := fun _ ↦ Finset.sum_comm
      simp_rw [hs2]
      exact Finset.sum_comm
    simp_rw [hs1]
    exact Finset.sum_comm
  have hrhs : hsInner (resetAdjoint q ρ X) Y =
      ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ r₂ : { j : Fin n // j ≠ q } → Bool,
        ∑ a : Bool, ∑ c : Bool, ∑ b : Bool,
          star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
            Y (split.symm (b, r₁)) (split.symm (b, r₂)) := by
    unfold hsInner
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_equiv split
      (fun x ↦ ∑ y, star (resetAdjoint q ρ X y x) * Y y x)
      (fun p ↦ ∑ y, star (resetAdjoint q ρ X y (split.symm p)) * Y y (split.symm p))
      (fun x ↦ by simp)]
    have hinner_eq : ∀ p : Bool × ({ j : Fin n // j ≠ q } → Bool),
        (∑ y, star (resetAdjoint q ρ X y (split.symm p)) * Y y (split.symm p)) =
        ∑ p₁, star (resetAdjoint q ρ X (split.symm p₁) (split.symm p)) *
          Y (split.symm p₁) (split.symm p) := fun p ↦
      Fintype.sum_equiv split
        (fun y ↦ star (resetAdjoint q ρ X y (split.symm p)) * Y y (split.symm p))
        (fun p₁ ↦ star (resetAdjoint q ρ X (split.symm p₁) (split.symm p)) *
          Y (split.symm p₁) (split.symm p))
        (fun y ↦ by simp)
    simp_rw [hinner_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [resetAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hq, hupd]
    have hcollapse : ∀ (r₂ r₁ : { j : Fin n // j ≠ q } → Bool),
        (∑ b : Bool, ∑ b' : Bool,
          star (if b' = b then
            ∑ a : Bool, ∑ c : Bool,
              ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
            Y (split.symm (b', r₁)) (split.symm (b, r₂))) =
        ∑ a : Bool, ∑ c : Bool, ∑ b : Bool,
          star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
            Y (split.symm (b, r₁)) (split.symm (b, r₂)) := by
      intro r₂ r₁
      have hinner : ∀ b : Bool,
          (∑ b' : Bool,
            star (if b' = b then
              ∑ a : Bool, ∑ c : Bool,
                ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
              Y (split.symm (b', r₁)) (split.symm (b, r₂))) =
          ∑ a : Bool, ∑ c : Bool,
            star (X (split.symm (a, r₁)) (split.symm (c, r₂))) * ρ a c *
              Y (split.symm (b, r₁)) (split.symm (b, r₂)) := by
        intro b
        rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (fun h ↦ absurd (mem_univ _) h)]
        simp only [ite_true, star_sum, star_mul', Matrix.conjTranspose_apply, star_star,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    have hs1 : ∀ r₂ : { j : Fin n // j ≠ q } → Bool,
        (∑ b : Bool, ∑ b' : Bool, ∑ r₁ : { j : Fin n // j ≠ q } → Bool,
          star (if b' = b then
            ∑ a : Bool, ∑ c : Bool,
              ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
            Y (split.symm (b', r₁)) (split.symm (b, r₂))) =
        ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ b : Bool, ∑ b' : Bool,
          star (if b' = b then
            ∑ a : Bool, ∑ c : Bool,
              ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
            Y (split.symm (b', r₁)) (split.symm (b, r₂)) := by
      intro r₂
      have hs2 : ∀ b : Bool,
          (∑ b' : Bool, ∑ r₁ : { j : Fin n // j ≠ q } → Bool,
            star (if b' = b then
              ∑ a : Bool, ∑ c : Bool,
                ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
              Y (split.symm (b', r₁)) (split.symm (b, r₂))) =
          ∑ r₁ : { j : Fin n // j ≠ q } → Bool, ∑ b' : Bool,
            star (if b' = b then
              ∑ a : Bool, ∑ c : Bool,
                ρᴴ c a * X (split.symm (a, r₁)) (split.symm (c, r₂)) else 0) *
              Y (split.symm (b', r₁)) (split.symm (b, r₂)) := fun _ ↦ Finset.sum_comm
      simp_rw [hs2]
      exact Finset.sum_comm
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hcollapse r₂ r₁
  exact hlhs.trans hrhs.symm

/-- Action of `resetAdjoint q ρ` on any phaseless Pauli matrix `s.toMatrix`:
it multiplies by `Tr(ρᴴ P_{s_q})` and clears qubit `q` to the identity (`main.tex:385-389`). -/
theorem resetAdjoint_pauliMatrix {n : ℕ} (q : Fin n) (ρ : Matrix Bool Bool ℂ)
    (s : PhaselessPauli n) :
    resetAdjoint q ρ s.toMatrix =
      (ρᴴ * pauli1 (s.x q) (s.z q)).trace • (s.clearQubit q).toMatrix := by
  ext x y
  simp only [resetAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [PhaselessPauli.toMatrix_apply_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have hclear_q : pauli1 ((s.clearQubit q).x q) ((s.clearQubit q).z q) (x q) (y q) =
      if x q = y q then 1 else 0 := by
    simp only [PhaselessPauli.clearQubit_x, PhaselessPauli.clearQubit_z, ite_true,
      pauli1_false_false, Matrix.one_apply]
  have hclear_rest :
      ∏ j ∈ Finset.univ.erase q,
          pauli1 ((s.clearQubit q).x j) ((s.clearQubit q).z j) (x j) (y j) =
        ∏ j ∈ Finset.univ.erase q, pauli1 (s.x j) (s.z j) (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ q := Finset.ne_of_mem_erase hj
    simp [hne]
  rw [hclear_q, hclear_rest]
  by_cases hxy : x q = y q
  · simp only [hxy, ite_true, one_mul]
    have hterm : ∀ a c : Bool,
        s.toMatrix (Function.update x q a) (Function.update y q c) =
          pauli1 (s.x q) (s.z q) a c *
            ∏ j ∈ Finset.univ.erase q, pauli1 (s.x j) (s.z j) (x j) (y j) := by
      intro a c
      rw [PhaselessPauli.toMatrix_apply_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ q := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hne]
    simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
  · simp only [hxy, ite_false, zero_mul, mul_zero]

/-- `resetAdjoint q ρ` is unital when `ρ` is a density matrix. -/
theorem resetAdjoint_one {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) : resetAdjoint q ρ 1 = 1 := by
  have h := resetAdjoint_pauliMatrix q ρ (1 : PhaselessPauli n)
  simp only [PhaselessPauli.toMatrix_one, PhaselessPauli.one_x, PhaselessPauli.one_z,
    Pi.zero_apply, PhaselessPauli.clearQubit_one] at h
  have h0 : (0 : Bool) = false := rfl
  rw [h, h0, pauli1_false_false, Matrix.mul_one, hρ.posSemidef.isHermitian.eq, hρ.trace_eq_one,
    one_smul]

/-- Explicit Kraus decomposition of `resetChannel q ρ` for any single-qubit density matrix `ρ`. -/
theorem exists_kraus_resetChannel {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ K : Bool × Bool → Matrix (QubitBasis n) (QubitBasis n) ℂ,
      (∑ p : Bool × Bool, (K p)ᴴ * K p = 1) ∧
      ∀ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
        resetChannel q ρ σ = ∑ p : Bool × Bool, K p * σ * (K p)ᴴ := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let U : Matrix Bool Bool ℂ := (hH.eigenvectorUnitary : Matrix Bool Bool ℂ)
  let ev : Bool → ℝ := hH.eigenvalues
  have hev_nonneg : ∀ i : Bool, 0 ≤ ev i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have hU_mem : U ∈ Matrix.unitaryGroup Bool ℂ := hH.eigenvectorUnitary.2
  have hU_left : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hspec : ρ = U * diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    have hspec' : ρ = U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc] using hs
    simpa [Function.comp_def] using hspec'
  have hsum_ev : (∑ i : Bool, (ev i : ℂ)) = 1 := by
    have htr : ρ.trace = ∑ i : Bool, (ev i : ℂ) := by
      rw [hspec, trace_mul_cycle, hU_left, Matrix.one_mul, trace_diagonal]
    rw [← htr, hρ.trace_eq_one]
  let K : Bool × Bool → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun ⟨i, b⟩ ↦
    Matrix.of fun x y ↦
      if (∀ j : Fin n, j ≠ q → x j = y j) ∧ y q = b then
        (Real.sqrt (ev i) : ℂ) * U (x q) i
      else 0
  refine ⟨K, ?_, ?_⟩
  · ext y y'
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    have hterm : ∀ i b : Bool,
        ((K (i, b))ᴴ * K (i, b)) y y' =
          if (∀ j, j ≠ q → y j = y' j) ∧ y q = b ∧ y' q = b then (ev i : ℂ) else 0 := by
      intro i b
      rw [Matrix.mul_apply]
      by_cases hcond : (∀ j, j ≠ q → y j = y' j) ∧ y q = b ∧ y' q = b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have honly : ∀ x : QubitBasis n,
            (K (i, b))ᴴ y x * K (i, b) x y' =
              if ∀ j, j ≠ q → x j = y j then
                (ev i : ℂ) * (star (U (x q) i) * U (x q) i)
              else 0 := by
          intro x
          simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply]
          by_cases hx : ∀ j, j ≠ q → x j = y j
          · have hx' : ∀ j, j ≠ q → x j = y' j := fun j hj ↦ (hx j hj).trans (hcond.1 j hj)
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hx, hcond.2.1⟩),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hx', hcond.2.2⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hx),
              star_mul', Complex.star_def, Complex.conj_ofReal]
            have hsq : (Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ) = (ev i : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg i)]
            calc (Real.sqrt (ev i) : ℂ) * (starRingEnd ℂ) (U (x q) i) *
                  ((Real.sqrt (ev i) : ℂ) * U (x q) i)
                = ((Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ)) *
                  ((starRingEnd ℂ) (U (x q) i) * U (x q) i) := by ring
              _ = (ev i : ℂ) * ((starRingEnd ℂ) (U (x q) i) * U (x q) i) := by rw [hsq]
          · simp only [hx, false_and, ite_false, star_zero, zero_mul]
        simp_rw [honly]
        have hsum_x : (∑ x : QubitBasis n,
            if ∀ j, j ≠ q → x j = y j then
              (ev i : ℂ) * (star (U (x q) i) * U (x q) i) else 0) =
            ∑ a : Bool, (ev i : ℂ) * (star (U a i) * U a i) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun x _ ↦ x q) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ hq
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            funext j
            by_cases hj : j = q
            · subst hj; exact hq
            · exact (h1 j hj).trans (h2 j hj).symm
          · intro a _
            refine ⟨Function.update y q a, ?_, by simp⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun j hj ↦ Function.update_of_ne hj a y⟩
          · intro _ _; rfl
        rw [hsum_x, ← Finset.mul_sum]
        have hcol : (∑ a : Bool, star (U a i) * U a i) = 1 := by
          have := congrFun (congrFun hU_left i) i
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        rw [hcol, mul_one]
      · rw [ite_eq_right (fun hc ↦ absurd hc hcond)]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply]
        by_cases h1 : (∀ j, j ≠ q → x j = y j) ∧ y q = b
        · have h2 : ¬ ((∀ j, j ≠ q → x j = y' j) ∧ y' q = b) := by
            intro h2
            apply hcond
            exact ⟨fun j hj ↦ (h1.1 j hj).symm.trans (h2.1 j hj), h1.2, h2.2⟩
          rw [ite_eq_right (fun hc ↦ absurd hc h2), mul_zero]
        · rw [ite_eq_right (fun hc ↦ absurd hc h1), star_zero, zero_mul]
    simp_rw [hterm]
    by_cases heq : y = y'
    · subst heq
      simp only [Matrix.one_apply_eq]
      have hinner : ∀ i : Bool,
          (∑ b : Bool, if (∀ j : Fin n, j ≠ q → True) ∧ y q = b ∧ y q = b then (ev i : ℂ) else 0) =
            (ev i : ℂ) := by
        intro i
        rw [Finset.sum_eq_single (y q) (fun b _ hb ↦ by simp [Ne.symm hb])
          (fun h ↦ absurd (mem_univ _) h)]
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨fun _ _ ↦ trivial, rfl, rfl⟩)
      exact (Finset.sum_congr rfl fun i _ ↦ hinner i).trans hsum_ev
    · simp only [Matrix.one_apply_ne heq]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ite_eq_right]
      intro h
      exfalso
      apply heq
      funext j
      by_cases hj : j = q
      · subst hj; exact h.2.1.trans h.2.2.symm
      · exact h.1 j hj
  · intro σ
    ext x x'
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [resetChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have hterm : ∀ i b : Bool,
        (K (i, b) * σ * (K (i, b))ᴴ) x x' =
          (ev i : ℂ) * U (x q) i * star (U (x' q) i) *
            σ (Function.update x q b) (Function.update x' q b) := by
      intro i b
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (Function.update x' q b)]
      · rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (Function.update x q b)]
        · have h1 : (∀ j, j ≠ q → x j = Function.update x q b j) ∧
              Function.update x q b q = b :=
            ⟨fun j hj ↦ (Function.update_of_ne hj b x).symm, Function.update_self q b x⟩
          have h2 : (∀ j, j ≠ q → x' j = Function.update x' q b j) ∧
              Function.update x' q b q = b :=
            ⟨fun j hj ↦ (Function.update_of_ne hj b x').symm, Function.update_self q b x'⟩
          simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply]
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2),
            star_mul', Complex.star_def, Complex.conj_ofReal]
          have hsq : (Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ) = (ev i : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg i)]
          calc (Real.sqrt (ev i) : ℂ) * U (x q) i *
                σ (Function.update x q b) (Function.update x' q b) *
                ((Real.sqrt (ev i) : ℂ) * (starRingEnd ℂ) (U (x' q) i))
              = ((Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ)) * U (x q) i *
                (starRingEnd ℂ) (U (x' q) i) *
                σ (Function.update x q b) (Function.update x' q b) := by ring
            _ = (ev i : ℂ) * U (x q) i * (starRingEnd ℂ) (U (x' q) i) *
                σ (Function.update x q b) (Function.update x' q b) := by rw [hsq]
        · intro y _ hy
          simp only [K, Matrix.of_apply]
          have hne : ¬ ((∀ j, j ≠ q → x j = y j) ∧ y q = b) := by
            intro h
            apply hy
            funext j
            by_cases hj : j = q
            · subst hj; simp [h.2]
            · simp [hj, (h.1 j hj).symm]
          rw [ite_eq_right (fun hc ↦ absurd hc hne), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · intro y' _ hy'
        simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply]
        have hne : ¬ ((∀ j, j ≠ q → x' j = y' j) ∧ y' q = b) := by
          intro h
          apply hy'
          funext j
          by_cases hj : j = q
          · subst hj; simp [h.2]
          · simp [hj, (h.1 j hj).symm]
        rw [ite_eq_right (fun hc ↦ absurd hc hne), star_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    have hρ_entry : ρ (x q) (x' q) = ∑ i : Bool, (ev i : ℂ) * U (x q) i * star (U (x' q) i) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      have hmid : ∀ i : Bool,
          (∑ k : Bool, U (x q) k * (if k = i then (ev k : ℂ) else 0)) * star (U (x' q) i) =
            (ev i : ℂ) * U (x q) i * star (U (x' q) i) := by
        intro i
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_univ _) h)]
        simp only [ite_true]
        ring
      simp_rw [hmid]
    exact hρ_entry

/-- `resetChannel q ρ` preserves density matrices. -/
theorem isDensityMatrix_resetChannel {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hσ : IsDensityMatrix σ) : IsDensityMatrix (resetChannel q ρ σ) := by
  obtain ⟨K, hK, hrep⟩ := exists_kraus_resetChannel q hρ
  rw [hrep σ]
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum Finset.univ fun p _ ↦ ?_
    exact hσ.posSemidef.mul_mul_conjTranspose_same (K p)
  · rw [trace_sum]
    have hcyc : ∀ p : Bool × Bool, (K p * σ * (K p)ᴴ).trace = ((K p)ᴴ * K p * σ).trace := by
      intro p
      rw [trace_mul_cycle, Matrix.mul_assoc]
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul, hσ.trace_eq_one]

/-- `resetChannel q ρ` contracts the trace norm (data processing). -/
theorem traceNorm_resetChannel_le {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (resetChannel q ρ Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨K, hK, hrep⟩ := exists_kraus_resetChannel q hρ
  rw [hrep Δ]
  exact traceNorm_kraus_le Finset.univ K hK Δ

/-- `resetChannel q ρ` preserves trace. -/
theorem trace_resetChannel {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (resetChannel q ρ Δ).trace = Δ.trace := by
  obtain ⟨K, hK, hrep⟩ := exists_kraus_resetChannel q hρ
  rw [hrep Δ, trace_sum]
  have hcyc : ∀ p : Bool × Bool, (K p * Δ * (K p)ᴴ).trace = ((K p)ᴴ * K p * Δ).trace := by
    intro p
    rw [trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- `resetChannel q ρ` preserves Hermiticity. -/
theorem isHermitian_resetChannel {n : ℕ} (q : Fin n) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) {Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hΔ : Δ.IsHermitian) : (resetChannel q ρ Δ).IsHermitian := by
  obtain ⟨K, _, hrep⟩ := exists_kraus_resetChannel q hρ
  rw [hrep Δ, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hΔ.eq, Matrix.mul_assoc]

/-! ### Complete depolarization errors and the $n$-qubit depolarizing layer -/

/-- Complete depolarization error $\mathcal{D}$ on qubit `q` of an $n$-qubit system. -/
noncomputable def depolError {n : ℕ} (q : Fin n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  resetChannel q maxMixed1

/-- Entrywise formula for `depolError q`. -/
theorem depolError_apply {n : ℕ} (q : Fin n) (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (x y : QubitBasis n) :
    depolError q σ x y =
      if x q = y q then
        ((2 : ℂ)⁻¹) * ∑ b : Bool, σ (Function.update x q b) (Function.update y q b)
      else 0 := by
  simp only [depolError, resetChannel, maxMixed1, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Complete depolarization on qubit `q` is self-adjoint (`main.tex:371`). -/
theorem depolError_adjoint_eq_self {n : ℕ} (q : Fin n) :
    resetAdjoint q maxMixed1 = depolError q := by
  ext X x y
  simp only [resetAdjoint, depolError, resetChannel, maxMixed1, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, conjTranspose_smul, conjTranspose_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, star_inv₀]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  by_cases hxy : x q = y q
  · simp only [hxy, ite_true, mul_one]
    have hinner : ∀ a : Bool,
        (∑ c : Bool, (2 : ℂ)⁻¹ * (if c = a then 1 else 0) *
          X (Function.update x q a) (Function.update y q c)) =
        (2 : ℂ)⁻¹ * X (Function.update x q a) (Function.update y q a) := by
      intro a
      rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (mem_univ _) h)]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
  · simp only [hxy, ite_false, mul_zero, zero_mul]

/-- `depolError q` is self-adjoint in the Hilbert–Schmidt inner product. -/
theorem isChannelAdjoint_depolError {n : ℕ} (q : Fin n) :
    IsChannelAdjoint (depolError q) (depolError q) := by
  conv_rhs => rw [← depolError_adjoint_eq_self q]
  exact isChannelAdjoint_resetChannel q maxMixed1

/-- Action of `depolError q` on a phaseless Pauli matrix: kills `s` iff `q ∈ s.support`. -/
theorem depolError_pauliMatrix {n : ℕ} (q : Fin n) (s : PhaselessPauli n) :
    depolError q s.toMatrix = if q ∈ s.support then 0 else s.toMatrix := by
  rw [← depolError_adjoint_eq_self q, resetAdjoint_pauliMatrix q maxMixed1 s]
  have hmaxH : maxMixed1ᴴ = maxMixed1 := isDensityMatrix_maxMixed1.posSemidef.isHermitian.eq
  rw [hmaxH, maxMixed1, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_pauli1, smul_eq_mul]
  by_cases hq : q ∈ s.support
  · simp only [hq, ite_true]
    rw [PhaselessPauli.mem_support_iff] at hq
    have hnot : ¬ (s.x q = false ∧ s.z q = false) := by
      rintro ⟨hx, hz⟩
      rcases hq with hx' | hz' <;> simp_all
    simp [hnot]
  · simp only [hq, ite_false]
    have hnot := hq
    rw [PhaselessPauli.mem_support_iff, not_or] at hnot
    have hboth : s.x q = false ∧ s.z q = false :=
      ⟨Bool.eq_false_iff.mpr hnot.1, Bool.eq_false_iff.mpr hnot.2⟩
    simp only [hboth, and_self, ite_true]
    rw [inv_mul_cancel₀ (by norm_num), one_smul, PhaselessPauli.clearQubit_of_notMem_support hq]

/-- `depolError` operators on different qubits commute. -/
theorem depolError_comm {n : ℕ} (q₁ q₂ : Fin n) :
    (depolError q₁).comp (depolError q₂) = (depolError q₂).comp (depolError q₁) := by
  apply LinearMap.ext
  intro M
  rw [pauli_expansion M, map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_smul, LinearMap.comp_apply, depolError_pauliMatrix]
  split_ifs <;> simp [depolError_pauliMatrix, *]

/-- Single-qubit depolarizing channel $\mathcal{N}_\gamma$ on qubit `q`. -/
noncomputable def depolChannelQubit {n : ℕ} (γ : ℝ) (q : Fin n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • depolError q

/-- Apply `depolError q` on each qubit `q` where `e q = true` (composing over `List.finRange n`). -/
noncomputable def depolErrorMask {n : ℕ} (e : Fin n → Bool) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (List.finRange n).foldr
    (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc)
    LinearMap.id

/-- Full layer of single-qubit depolarizing noise $\mathcal{N}_\gamma^{\otimes n}$ across all `n`
qubits. -/
noncomputable def depolLayer {n : ℕ} (γ : ℝ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (List.finRange n).foldr (fun q acc ↦ (depolChannelQubit γ q).comp acc) LinearMap.id

/-- Action of a list fold of conditional `depolError`s on a phaseless Pauli matrix. -/
private theorem foldr_depolErrorMask_pauliMatrix {n : ℕ} (e : Fin n → Bool)
    (l : List (Fin n)) (s : PhaselessPauli n) :
    (l.foldr (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc) LinearMap.id)
      s.toMatrix =
      if ∃ q ∈ l, q ∈ s.support ∧ e q = true then 0 else s.toMatrix := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons, LinearMap.comp_apply, ih]
    by_cases hqs : ∃ r ∈ qs, r ∈ s.support ∧ e r = true
    · have hex : ∃ r ∈ q :: qs, r ∈ s.support ∧ e r = true := by
        rcases hqs with ⟨r, hr, hsup, her⟩
        exact ⟨r, List.mem_cons_of_mem q hr, hsup, her⟩
      simp only [hqs, hex, ite_true]
      split_ifs <;> simp
    · simp only [hqs, ite_false]
      by_cases heq : e q = true
      · simp only [heq, ite_true, depolError_pauliMatrix]
        by_cases hsup : q ∈ s.support
        · have hex : ∃ r ∈ q :: qs, r ∈ s.support ∧ e r = true :=
            ⟨q, List.mem_cons_self, hsup, heq⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsup),
            ite_eq_left_of_eq_true _ _ (eq_true hex)]
        · have hnot : ¬ ∃ r ∈ q :: qs, r ∈ s.support ∧ e r = true := by
            rintro ⟨r, hr, hrsup, hre⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hsup hrsup
            · exact hqs ⟨r, hr', hrsup, hre⟩
          rw [ite_eq_right (fun hc ↦ absurd hc hsup),
            ite_eq_right (fun hc ↦ absurd hc hnot)]
      · rw [ite_eq_right (fun hc ↦ absurd hc heq), LinearMap.id_apply]
        have hnot : ¬ ∃ r ∈ q :: qs, r ∈ s.support ∧ e r = true := by
          rintro ⟨r, hr, hrsup, hre⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact heq hre
          · exact hqs ⟨r, hr', hrsup, hre⟩
        rw [ite_eq_right (fun hc ↦ absurd hc hnot)]

/-- Action of `depolErrorMask e` on a phaseless Pauli matrix: kills `s` iff some qubit in
`s.support` suffers a depolarization error `e q = true`. -/
theorem depolErrorMask_pauliMatrix {n : ℕ} (e : Fin n → Bool) (s : PhaselessPauli n) :
    depolErrorMask e s.toMatrix = if ∃ q ∈ s.support, e q = true then 0 else s.toMatrix := by
  simpa [depolErrorMask, List.mem_finRange] using
    foldr_depolErrorMask_pauliMatrix e (List.finRange n) s

/-- `depolErrorMask e` is self-adjoint. -/
theorem isChannelAdjoint_depolErrorMask {n : ℕ} (e : Fin n → Bool) :
    IsChannelAdjoint (depolErrorMask e) (depolErrorMask e) := by
  have haux : ∀ l : List (Fin n),
      IsChannelAdjoint
        (l.foldr (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc) LinearMap.id)
        (l.foldr (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc)
          LinearMap.id) := by
    intro l
    induction l with
    | nil => exact isChannelAdjoint_id
    | cons q qs ih =>
      simp only [List.foldr_cons]
      have hq_adj : IsChannelAdjoint (if e q then depolError q else LinearMap.id)
          (if e q then depolError q else LinearMap.id) := by
        split_ifs
        · exact isChannelAdjoint_depolError q
        · exact isChannelAdjoint_id
      have hcomm :
          ((if e q then depolError q else LinearMap.id).comp
            (qs.foldr (fun r acc ↦ (if e r then depolError r else LinearMap.id).comp acc)
              LinearMap.id)) =
          ((qs.foldr (fun r acc ↦ (if e r then depolError r else LinearMap.id).comp acc)
            LinearMap.id).comp (if e q then depolError q else LinearMap.id)) := by
        apply LinearMap.ext
        intro M
        rw [pauli_expansion M, map_smul, map_smul, map_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [map_smul, LinearMap.comp_apply]
        rw [foldr_depolErrorMask_pauliMatrix]
        by_cases heq : e q = true
        · simp only [heq, ite_true, depolError_pauliMatrix]
          by_cases hqs : ∃ r ∈ qs, r ∈ s.support ∧ e r = true
          · by_cases hsup : q ∈ s.support <;>
              simp [hqs, hsup, foldr_depolErrorMask_pauliMatrix]
          · by_cases hsup : q ∈ s.support <;>
              simp [hqs, hsup, depolError_pauliMatrix, foldr_depolErrorMask_pauliMatrix]
        · simp [heq, foldr_depolErrorMask_pauliMatrix]
      have hcomp := hq_adj.comp ih
      rwa [← hcomm] at hcomp
  exact haux (List.finRange n)

/-- `depolErrorMask e` preserves density matrices. -/
theorem isDensityMatrix_depolErrorMask {n : ℕ} (e : Fin n → Bool)
    {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (depolErrorMask e σ) := by
  have haux : ∀ l : List (Fin n),
      IsDensityMatrix
        ((l.foldr (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc)
          LinearMap.id) σ) := by
    intro l
    induction l with
    | nil => simpa using hσ
    | cons q qs ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      split_ifs
      · exact isDensityMatrix_resetChannel q isDensityMatrix_maxMixed1 ih
      · exact ih
  exact haux (List.finRange n)

/-- `depolErrorMask e` is unital. -/
theorem depolErrorMask_one {n : ℕ} (e : Fin n → Bool) :
    depolErrorMask e 1 = 1 := by
  simpa [PhaselessPauli.toMatrix_one] using depolErrorMask_pauliMatrix e (1 : PhaselessPauli n)

/-- I.i.d. `Bernoulli(γ)` error-bit distribution on `n` qubits for one layer. -/
noncomputable def layerNoisePMF (n : ℕ) (γ : Set.Icc (0 : ℝ) 1) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.coin γ)

/-- Pointwise real probability of a single-layer error pattern `e`. -/
theorem layerNoisePMF_apply_toReal {n : ℕ} (γ : Set.Icc (0 : ℝ) 1) (e : Fin n → Bool) :
    (layerNoisePMF n γ e).toReal = ∏ q : Fin n, if e q then (γ : ℝ) else 1 - (γ : ℝ) := by
  rw [layerNoisePMF, pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [coin_apply_toReal]

private theorem foldr_depolLayer_pauliMatrix {n : ℕ} (γ : ℝ) (l : List (Fin n))
    (hnd : l.Nodup) (s : PhaselessPauli n) :
    (l.foldr (fun q acc ↦ (depolChannelQubit γ q).comp acc) LinearMap.id) s.toMatrix =
      ((1 - γ : ℝ) : ℂ) ^ (l.countP fun q ↦ q ∈ s.support) • s.toMatrix := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldr_cons, LinearMap.comp_apply, ih hnd.2, map_smul, depolChannelQubit,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      depolError_pauliMatrix, List.countP_cons]
    by_cases hq : q ∈ s.support
    · simp only [hq, ite_true, decide_true, smul_zero, add_zero, smul_smul, pow_succ]
    · simp only [hq, ite_false, decide_false, Bool.false_eq_true, Nat.add_zero]
      rw [← add_smul, smul_smul]
      have h1 : ((1 - γ : ℝ) : ℂ) + (γ : ℂ) = 1 := by push_cast; ring
      rw [h1, mul_one]

/-- Action of `depolLayer γ` on a phaseless Pauli matrix: scales by `(1 - γ) ^ |s|`. -/
theorem depolLayer_pauliMatrix {n : ℕ} (γ : ℝ) (s : PhaselessPauli n) :
    depolLayer γ s.toMatrix = ((1 - γ : ℝ) : ℂ) ^ s.weight • s.toMatrix := by
  rw [depolLayer, foldr_depolLayer_pauliMatrix γ (List.finRange n) (List.nodup_finRange n) s]
  congr 2
  rw [List.countP_eq_length_filter]
  have hcard : ((List.finRange n).filter (fun q ↦ decide (q ∈ s.support))).length =
      (Finset.univ.filter fun q : Fin n ↦ q ∈ s.support).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext q
    simp
  rw [hcard]
  have hf : (Finset.univ.filter fun q : Fin n ↦ q ∈ s.support) = s.support := by
    ext q; simp
  rw [hf, s.weight_eq_card_support]

/-- **Stochastic decomposition of a depolarizing noise layer**:
$\mathcal{N}_\gamma^{\otimes n}(\sigma) = \mathbf{E}_{e \sim \mathrm{Bern}(\gamma)^n}
\mathcal{D}_e(\sigma)$ (`main.tex:345`). -/
theorem depolLayer_eq_sum_depolErrorMask {n : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    depolLayer (γ : ℝ) σ =
      ∑ e : Fin n → Bool, ((layerNoisePMF n γ e).toReal : ℂ) • depolErrorMask e σ := by
  have hL : depolLayer (γ : ℝ) σ =
      ((2 ^ n : ℂ)⁻¹) • ∑ s : PhaselessPauli n,
        (σ * s.toMatrix).trace • depolLayer (γ : ℝ) s.toMatrix := by
    conv_lhs => rw [pauli_expansion σ]
    simp only [map_smul, map_sum]
  have hR : (∑ e : Fin n → Bool, ((layerNoisePMF n γ e).toReal : ℂ) • depolErrorMask e σ) =
      ((2 ^ n : ℂ)⁻¹) • ∑ s : PhaselessPauli n,
        (σ * s.toMatrix).trace •
          (∑ e : Fin n → Bool,
            ((layerNoisePMF n γ e).toReal : ℂ) • depolErrorMask e s.toMatrix) := by
    have hstep : ∀ e : Fin n → Bool,
        ((layerNoisePMF n γ e).toReal : ℂ) • depolErrorMask e σ =
          ((2 ^ n : ℂ)⁻¹) • ∑ s : PhaselessPauli n,
            (σ * s.toMatrix).trace •
              (((layerNoisePMF n γ e).toReal : ℂ) • depolErrorMask e s.toMatrix) := by
      intro e
      conv_lhs => rw [pauli_expansion σ]
      simp only [map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [smul_smul]
      congr 1
      ring
    simp_rw [hstep]
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [depolLayer_pauliMatrix]
  simp_rw [depolErrorMask_pauliMatrix, smul_ite, smul_zero]
  have hsum :
      (∑ e : Fin n → Bool,
          if ∃ q ∈ s.support, e q = true then (0 : Matrix (QubitBasis n) (QubitBasis n) ℂ)
          else ((layerNoisePMF n γ e).toReal : ℂ) • s.toMatrix) =
      (∑ e : Fin n → Bool,
          if ∃ q ∈ s.support, e q = true then (0 : ℂ)
          else ((layerNoisePMF n γ e).toReal : ℂ)) • s.toMatrix := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  congr 1
  have hprod :
      (∑ e : Fin n → Bool,
          if ∃ q ∈ s.support, e q = true then (0 : ℂ)
          else ((layerNoisePMF n γ e).toReal : ℂ)) =
      ∏ q : Fin n, if q ∈ s.support then ((1 - (γ : ℝ) : ℝ) : ℂ) else 1 := by
    have hterm : ∀ e : Fin n → Bool,
        (if ∃ q ∈ s.support, e q = true then (0 : ℂ)
          else ((layerNoisePMF n γ e).toReal : ℂ)) =
        ∏ q : Fin n,
          (if q ∈ s.support ∧ e q = true then (0 : ℂ)
           else if e q = true then ((γ : ℝ) : ℂ) else ((1 - (γ : ℝ) : ℝ) : ℂ)) := by
      intro e
      by_cases hex : ∃ q ∈ s.support, e q = true
      · simp only [hex, ite_true]
        rcases hex with ⟨q₀, hq₀, heq₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
        simp [hq₀, heq₀]
      · simp only [hex, ite_false, layerNoisePMF_apply_toReal, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hnot : ¬ (q ∈ s.support ∧ e q = true) := fun h ↦ hex ⟨q, h.1, h.2⟩
        simp only [hnot, ite_false]
        split_ifs <;> simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun q b ↦
      if q ∈ s.support ∧ b = true then (0 : ℂ)
      else if b = true then ((γ : ℝ) : ℂ) else ((1 - (γ : ℝ) : ℝ) : ℂ))]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Fintype.sum_bool]
    by_cases hq : q ∈ s.support
    · simp [hq]
    · simp only [hq, false_and, ite_false, ite_true]
      push_cast
      ring
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hf : (Finset.univ.filter fun q : Fin n ↦ q ∈ s.support) = s.support := by
    ext q; simp
  rw [hf, s.weight_eq_card_support]

/-- `depolLayer γ` preserves density matrices for `γ ∈ [0, 1]`. -/
theorem isDensityMatrix_depolLayer {n : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (depolLayer (γ : ℝ) σ) := by
  rw [depolLayer_eq_sum_depolErrorMask γ σ]
  have h := isDensityMatrix_pmf_sum (layerNoisePMF n γ) (fun e ↦ depolErrorMask e σ)
    (fun e ↦ isDensityMatrix_depolErrorMask e hσ)
  convert h using 2

/-- `depolLayer γ` preserves trace. -/
theorem trace_depolLayer {n : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (depolLayer (γ : ℝ) Δ).trace = Δ.trace := by
  conv_lhs => rw [pauli_expansion Δ]
  rw [map_smul, map_sum, trace_smul, trace_sum]
  have h1 : ∀ s : PhaselessPauli n,
      (depolLayer (γ : ℝ) ((Δ * s.toMatrix).trace • s.toMatrix)).trace =
        if s = 1 then (2 ^ n : ℂ) * Δ.trace else 0 := by
    intro s
    rw [map_smul, depolLayer_pauliMatrix, smul_smul, trace_smul, PhaselessPauli.trace_toMatrix]
    by_cases hs : s = 1
    · subst hs
      simp only [ite_true, PhaselessPauli.weight_one, pow_zero, mul_one,
        PhaselessPauli.toMatrix_one, smul_eq_mul, one_mul, mul_comm]
    · simp [hs]
  simp_rw [h1]
  rw [Finset.sum_eq_single (1 : PhaselessPauli n) (fun s _ hs ↦ by simp [hs])
    (fun h ↦ absurd (mem_univ _) h)]
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  simp only [ite_true, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- `depolLayer γ` preserves Hermiticity. -/
theorem isHermitian_depolLayer {n : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    {Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hΔ : Δ.IsHermitian) :
    (depolLayer (γ : ℝ) Δ).IsHermitian := by
  rw [depolLayer_eq_sum_depolErrorMask γ Δ, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  have haux : ∀ l : List (Fin n),
      ((l.foldr (fun q acc ↦ (if e q then depolError q else LinearMap.id).comp acc)
        LinearMap.id) Δ).IsHermitian := by
    intro l
    induction l with
    | nil => exact hΔ
    | cons q qs ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      split_ifs
      · exact isHermitian_resetChannel q isDensityMatrix_maxMixed1 ih
      · exact ih
  exact (haux (List.finRange n)).eq

end Papers.arxiv_2510_08451
