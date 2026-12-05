module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Mohammad Soleymani,
   Eduard Jorswieck, Jesus Gutierrez, "Interference Minimization in Beyond-Diagonal RIS-assisted
   MIMO Interference Channels", arXiv:2503.19547 (v1), https://arxiv.org/abs/2503.19547.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions for BD-RIS-Assisted MIMO Interference Channels

This module defines the canonical mathematical objects of Sections II–V of Santamaria et al.
(`arXiv:2503.19547v1`):
- `BDRISChannel`: the $K$-user MIMO interference channel $(N_{T_k} \times N_{R_k}, d_k)^K$
  assisted by an $M$-element beyond-diagonal reconfigurable intelligent surface (BD-RIS).
- `BDRISChannel.effChannel`: the equivalent channel
  $\widetilde{\mathbf{H}}_{lk}(\boldsymbol{\Theta}) =
    \mathbf{H}_{lk} + \mathbf{F}_k \boldsymbol{\Theta} \mathbf{G}_l^H$
  from transmitter $l$ to receiver $k$ (Equation (1)).
- `BDRISChannel.postChannel`: the equivalent channel after precoding and decoding
  $\overline{\mathbf{H}}_{lk} +
    \overline{\mathbf{F}}_k \boldsymbol{\Theta} \overline{\mathbf{G}}_l^H$
  (Equation (3)).
- `sqFrobeniusNorm`, `BDRISChannel.ilCost`, and `BDRISChannel.precodedIlCost`: the interference
  leakage (IL) objective functions (Equations (4a), (19), and (25)).
- `IsPassiveLosslessBDRIS`: the reciprocal passive lossless scattering matrix constraint
  $\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$ and
  $\boldsymbol{\Theta}^H \boldsymbol{\Theta} = \mathbf{I}_M$ (Equation (4b)).
- `IsSemiUnitary` and `BDRISChannel.deltaINR`: semi-unitary decoder constraint and
  $\Delta\mathrm{INR}$ figure of merit (Equation (26)).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2503_19547

/-! ### 1. Squared Frobenius Norm -/

/-- The squared Frobenius norm `‖A‖_F^2 = Re tr(Aᴴ * A)` of a complex matrix `A`. -/
def sqFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Complex.re (Aᴴ * A).trace

theorem sqFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    sqFrobeniusNorm A = Complex.re (Aᴴ * A).trace := by
  unfold sqFrobeniusNorm; rfl

/-- Entrywise sum-of-squares formula for `sqFrobeniusNorm`. -/
theorem sqFrobeniusNorm_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    sqFrobeniusNorm A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [sqFrobeniusNorm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem sqFrobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ sqFrobeniusNorm A := by
  rw [sqFrobeniusNorm_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem sqFrobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    sqFrobeniusNorm (0 : Matrix m n ℂ) = 0 := by
  simp [sqFrobeniusNorm_def]

@[simp]
theorem sqFrobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    sqFrobeniusNorm A = 0 ↔ A = 0 := by
  rw [sqFrobeniusNorm_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h
        i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

@[simp]
theorem sqFrobeniusNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : sqFrobeniusNorm Aᴴ = sqFrobeniusNorm A := by
  rw [sqFrobeniusNorm_def, sqFrobeniusNorm_def, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

@[simp]
theorem sqFrobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    sqFrobeniusNorm Aᵀ = sqFrobeniusNorm A := by
  rw [sqFrobeniusNorm_eq_sum, sqFrobeniusNorm_eq_sum, Finset.sum_comm]
  rfl

/-- Left multiplication by a unitary matrix preserves `sqFrobeniusNorm`. -/
@[simp]
theorem sqFrobeniusNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    sqFrobeniusNorm ((U : Matrix m m ℂ) * A) = sqFrobeniusNorm A := by
  have hU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := U.2.1
  rw [sqFrobeniusNorm_def, sqFrobeniusNorm_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, hU, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves `sqFrobeniusNorm`. -/
@[simp]
theorem sqFrobeniusNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    sqFrobeniusNorm (A * (U : Matrix n n ℂ)) = sqFrobeniusNorm A := by
  rw [← sqFrobeniusNorm_conjTranspose, Matrix.conjTranspose_mul,
    ← sqFrobeniusNorm_conjTranspose A]
  exact sqFrobeniusNorm_unitary_mul (star U) Aᴴ

/-- Polarization / expansion of `‖A + B‖_F^2`. -/
theorem sqFrobeniusNorm_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    sqFrobeniusNorm (A + B) =
      sqFrobeniusNorm A + sqFrobeniusNorm B + 2 * Complex.re (Aᴴ * B).trace := by
  rw [sqFrobeniusNorm_def, sqFrobeniusNorm_def, sqFrobeniusNorm_def, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
  have hba : Complex.re (Bᴴ * A).trace = Complex.re (Aᴴ * B).trace := by
    have hconj : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [hconj, RCLike.star_def, Complex.conj_re]
  linarith

/-! ### 2. BD-RIS Scattering Matrix & Semi-Unitary Constraints -/

/-- Reciprocal passive lossless BD-RIS constraint (Equation (4b)):
`Θ ∈ U(M)` and `Θᵀ = Θ`. -/
def IsPassiveLosslessBDRIS {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Θ ∈ Matrix.unitaryGroup (Fin M) ℂ ∧ Θ.IsSymm

theorem isPassiveLosslessBDRIS_def {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) :
    IsPassiveLosslessBDRIS Θ ↔ Θ ∈ Matrix.unitaryGroup (Fin M) ℂ ∧ Θ.IsSymm := by
  unfold IsPassiveLosslessBDRIS; rfl

@[simp]
theorem isPassiveLosslessBDRIS_one {M : ℕ} :
    IsPassiveLosslessBDRIS (1 : Matrix (Fin M) (Fin M) ℂ) :=
  ⟨one_mem _, Matrix.isSymm_one⟩

/-- Any unitary matrix `Q ∈ U(M)` produces a passive lossless reciprocal BD-RIS `Q * Qᵀ`. -/
theorem isPassiveLosslessBDRIS_mul_transpose {M : ℕ} (Q : Matrix.unitaryGroup (Fin M) ℂ) :
    IsPassiveLosslessBDRIS
      ((Q : Matrix (Fin M) (Fin M) ℂ) * (Q : Matrix (Fin M) (Fin M) ℂ)ᵀ) := by
  refine ⟨?_, ?_⟩
  · exact mul_mem Q.2 (Matrix.UnitaryGroup.transpose Q).2
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Semi-unitary (isometric) precoder/decoder constraint `Uᴴ * U = 1`. -/
def IsSemiUnitary {N d : ℕ} (U : Matrix (Fin N) (Fin d) ℂ) : Prop :=
  Uᴴ * U = 1

theorem isSemiUnitary_def {N d : ℕ} (U : Matrix (Fin N) (Fin d) ℂ) :
    IsSemiUnitary U ↔ Uᴴ * U = 1 := by
  unfold IsSemiUnitary; rfl

/-! ### 3. BD-RIS-Assisted K-User MIMO Interference Channel -/

/-- A $K$-user MIMO interference channel $(N_{T_k} \times N_{R_k}, d_k)^K$ assisted by an
$M$-element BD-RIS:
- `H l k`: direct link from transmitter `l` to receiver `k` ($N_{R_k} \times N_{T_l}$);
- `G l`: channel from transmitter `l` to the BD-RIS ($N_{T_l} \times M$);
- `F k`: channel from the BD-RIS to receiver `k` ($N_{R_k} \times M$). -/
structure BDRISChannel (K M : ℕ) (N_T N_R : Fin K → ℕ) where
  /-- Direct MIMO link `H l k` from transmitter `l` to receiver `k` ($N_{R_k} \times N_{T_l}$). -/
  H : ∀ l k : Fin K, Matrix (Fin (N_R k)) (Fin (N_T l)) ℂ
  /-- Channel `G l` from transmitter `l` to the BD-RIS ($N_{T_l} \times M$). -/
  G : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin M) ℂ
  /-- Channel `F k` from the BD-RIS to receiver `k` ($N_{R_k} \times M$). -/
  F : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin M) ℂ

namespace BDRISChannel

variable {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)

/-- Equivalent MIMO channel from transmitter `l` to receiver `k` assisted by BD-RIS `Θ`
(Equation (1)): `H̃_{lk}(Θ) = H_{lk} + F_k * Θ * G_lᴴ`. -/
def effChannel (Θ : Matrix (Fin M) (Fin M) ℂ) (l k : Fin K) :
    Matrix (Fin (N_R k)) (Fin (N_T l)) ℂ :=
  ch.H l k + ch.F k * Θ * (ch.G l)ᴴ

theorem effChannel_def (Θ : Matrix (Fin M) (Fin M) ℂ) (l k : Fin K) :
    ch.effChannel Θ l k = ch.H l k + ch.F k * Θ * (ch.G l)ᴴ := by
  unfold effChannel; rfl

@[simp]
theorem effChannel_zero (l k : Fin K) :
    ch.effChannel 0 l k = ch.H l k := by
  simp [effChannel]

/-- Post-precoding and post-decoding equivalent channel `U_kᴴ * H̃_{lk}(Θ) * V_l`
(Equation (3)). -/
def postChannel {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (l k : Fin K) :
    Matrix (Fin (d k)) (Fin (d l)) ℂ :=
  (U k)ᴴ * ch.effChannel Θ l k * V l

theorem postChannel_def {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (l k : Fin K) :
    ch.postChannel U V Θ l k = (U k)ᴴ * ch.effChannel Θ l k * V l := by
  unfold postChannel; rfl

/-- Projected BD-RIS channel after absorbing precoders `V` and decoders `U`:
`H̄_{lk} = U_kᴴ H_{lk} V_l`, `F̄_k = U_kᴴ F_k`, `Ḡ_l = V_lᴴ G_l` (Equation (3)). -/
def projectedChannel {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ) :
    BDRISChannel K M d d where
  H l k := (U k)ᴴ * ch.H l k * V l
  G l := (V l)ᴴ * ch.G l
  F k := (U k)ᴴ * ch.F k

/-- Equation (3): absorbing `U_k` and `V_l` yields the effective channel of `projectedChannel`. -/
theorem postChannel_eq_projected_effChannel {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (l k : Fin K) :
    ch.postChannel U V Θ l k = (ch.projectedChannel U V).effChannel Θ l k := by
  simp only [postChannel, effChannel, projectedChannel, Matrix.mul_add, Matrix.add_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Stage I interference leakage (IL) objective function (Equation (4a)):
`IL(Θ) = ∑_{k} ∑_{l ≠ k} ‖H_{lk} + F_k * Θ * G_lᴴ‖_F^2`. -/
def ilCost (Θ : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.effChannel Θ l k)

theorem ilCost_def (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.ilCost Θ =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.effChannel Θ l k) := by
  unfold ilCost; rfl

@[simp]
theorem ilCost_nonneg (Θ : Matrix (Fin M) (Fin M) ℂ) : 0 ≤ ch.ilCost Θ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqFrobeniusNorm_nonneg _

/-- Zero interference leakage characterizes exact interference cancellation on every cross-link. -/
theorem ilCost_eq_zero_iff (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.ilCost Θ = 0 ↔ ∀ k l : Fin K, l ≠ k → ch.effChannel Θ l k = 0 := by
  rw [ilCost_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqFrobeniusNorm_nonneg _)]
  constructor
  · intro h k l hlk
    have hk := h k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sqFrobeniusNorm_nonneg _)] at hk
    exact (sqFrobeniusNorm_eq_zero_iff _).mp (hk l (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩))
  · intro h k _
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [sqFrobeniusNorm_eq_zero_iff]
    exact h k l (Finset.ne_of_mem_erase hl)

/-- Stage II precoded/decoded interference leakage objective (Equations (19) and (25)):
`IL({V_k}, {U_k}, Θ) = ∑_{k} ∑_{l ≠ k} ‖U_kᴴ * H̃_{lk}(Θ) * V_l‖_F^2`. -/
def precodedIlCost {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.postChannel U V Θ l k)

theorem precodedIlCost_def {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.precodedIlCost U V Θ =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, sqFrobeniusNorm (ch.postChannel U V Θ l k) := by
  unfold precodedIlCost; rfl

@[simp]
theorem precodedIlCost_nonneg {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    0 ≤ ch.precodedIlCost U V Θ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqFrobeniusNorm_nonneg _

theorem precodedIlCost_eq_projected_ilCost {d : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.precodedIlCost U V Θ = (ch.projectedChannel U V).ilCost Θ := by
  simp only [precodedIlCost, ilCost, postChannel_eq_projected_effChannel]

/-- Relative INR change in dB achieved by BD-RIS `Θ` compared to no RIS `Θ = 0`
(Equation (26)): `ΔINR = 10 * log₁₀(IL(Θ) / IL(0))`. -/
def deltaINR (Θ : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  10 * Real.logb 10 (ch.ilCost Θ / ch.ilCost 0)

theorem deltaINR_def (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.deltaINR Θ = 10 * Real.logb 10 (ch.ilCost Θ / ch.ilCost 0) := by
  unfold deltaINR; rfl

end BDRISChannel

end Papers.arxiv_2503_19547
