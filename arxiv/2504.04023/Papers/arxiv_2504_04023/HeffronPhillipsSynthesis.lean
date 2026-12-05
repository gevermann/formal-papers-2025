module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_04023.HeffronPhillips
public import Papers.arxiv_2504_04023.ObservabilityBlocking

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Machine, Nine-Bus Heffron–Phillips Controller Synthesis and Witness

Constructs and verifies the non-degenerate 12-state, 3-input, 3-tie-line-output Heffron–Phillips
witness plant (`heffronPhillipsWitnessPlant`) from `arXiv:2504.04023v1` under standard Lean axioms,
covering open-loop modal structure, Algorithm 1 participation blocking with spillover and
left-eigenvector alteration, and Algorithm 2 tie-line observability blocking.

## Main declarations

- `Papers.«arxiv-2504.04023».heffronPhillipsWitnessQ`, `heffronPhillipsWitnessK₁`,
  `heffronPhillipsWitnessK₃`, `heffronPhillipsWitnessTAInv`, `heffronPhillipsWitnessKA`,
  `heffronPhillipsWitnessPlant`, `heffronPhillipsWitnessModes`,
  `heffronPhillipsWitnessRightModal`, `heffronPhillipsWitnessN₁`, `heffronPhillipsWitnessN₂`,
  `heffronPhillipsWitness_jointly_valid`.

## Source correspondence

Subsection V.A (`Case 1: 3 machine, 9 bus power system`, `main.tex` lines 485–509, and line 498) of
`main.tex` (`arXiv:2504.04023v1`).
-/

public section

namespace Papers.arxiv_2504_04023

open scoped Matrix

/-! ### 1. Concrete Three-Machine, Nine-Bus Plant, Modes, and Pencil Kernel -/

section WitnessDefinitions

/-- Rational orthogonal $3 \times 3$ modal matrix $Q$ satisfying $Q^{\mathsf{T}} Q = I_3$. -/
noncomputable def heffronPhillipsWitnessQ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of ![![2, -2, 1], ![2, 1, -2], ![1, 2, 2]]

/-- Synchronizing torque matrix $K_1 = Q \mathrm{diag}(2, 5, 10) Q^{\mathsf{T}}$. -/
noncomputable def heffronPhillipsWitnessK₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  heffronPhillipsWitnessQ * Matrix.diagonal ![2, 5, 10] * heffronPhillipsWitnessQᵀ

/-- Field-circuit gain matrix $K_3 = Q \mathrm{diag}(3, 4, 5) Q^{\mathsf{T}}$. -/
noncomputable def heffronPhillipsWitnessK₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  heffronPhillipsWitnessQ * Matrix.diagonal ![3, 4, 5] * heffronPhillipsWitnessQᵀ

/-- Inverse exciter time-constant matrix $T_A^{-1} = Q \mathrm{diag}(6, 7, 8) Q^{\mathsf{T}}$. -/
noncomputable def heffronPhillipsWitnessTAInv : Matrix (Fin 3) (Fin 3) ℝ :=
  heffronPhillipsWitnessQ * Matrix.diagonal ![6, 7, 8] * heffronPhillipsWitnessQᵀ

/-- Exciter gain matrix $K_A = (T_A^{-1})^{-1}$ for the three-machine witness plant. -/
noncomputable def heffronPhillipsWitnessKA : Matrix (Fin 3) (Fin 3) ℝ :=
  heffronPhillipsWitnessTAInv⁻¹

/-- Concrete non-degenerate three-machine, nine-bus Heffron–Phillips plant. -/
noncomputable def heffronPhillipsWitnessPlant : SmallSignalPlant (Fin 12) (Fin 3) (Fin 3) :=
  heffronPhillipsPlant 1 1 heffronPhillipsWitnessK₁ ((2 : ℝ) • 1) 1 1 0
    heffronPhillipsWitnessK₃ heffronPhillipsWitnessTAInv 0 heffronPhillipsWitnessKA

/-- Twelve distinct eigenvalues of `heffronPhillipsWitnessPlant`. -/
def heffronPhillipsWitnessModes : Fin 12 → ℂ :=
  ![-1 + Complex.I, -1 - Complex.I, -1 + 2 * Complex.I, -1 - 2 * Complex.I,
    -1 + 3 * Complex.I, -1 - 3 * Complex.I, -3, -4, -5, -6, -7, -8]

private noncomputable def witnessQC : Matrix (Fin 3) (Fin 3) ℂ :=
  heffronPhillipsWitnessQ.map Complex.ofReal

private noncomputable def witnessChannelVec (m : Fin 3) (α : Fin 4 → ℂ) : Fin 12 → ℂ :=
  fun r ↦ let br := heffronPhillipsStateEquiv.symm r; α br.1 * witnessQC br.2 m

private def witnessColChannel : Fin 12 → Fin 3 := ![0, 0, 1, 1, 2, 2, 0, 1, 2, 0, 1, 2]

private noncomputable def witnessColProfile : Fin 12 → Fin 4 → ℂ
  | 0 => ![1, -1 + Complex.I, 0, 0] | 1 => ![1, -1 - Complex.I, 0, 0]
  | 2 => ![1, -1 + 2 * Complex.I, 0, 0] | 3 => ![1, -1 - 2 * Complex.I, 0, 0]
  | 4 => ![1, -1 + 3 * Complex.I, 0, 0] | 5 => ![1, -1 - 3 * Complex.I, 0, 0]
  | 6 => ![-1 / 5, 3 / 5, 1, 0] | 7 => ![-1 / 13, 4 / 13, 1, 0]
  | 8 => ![-1 / 25, 1 / 5, 1, 0] | 9 => ![1 / 78, -1 / 13, -1 / 3, 1]
  | 10 => ![1 / 120, -7 / 120, -1 / 3, 1] | 11 => ![1 / 174, -4 / 87, -1 / 3, 1]

/-- Open-loop right modal matrix $V_{\mathrm{open}} \in M_{12}(\mathbb{C})$. -/
noncomputable def heffronPhillipsWitnessRightModal : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.of fun r c ↦ witnessChannelVec (witnessColChannel c) (witnessColProfile c) r

/-- Right-eigenvector kernel basis matrix $N_1(\lambda_0) \in M_{12 \times 3}(\mathbb{C})$. -/
noncomputable def heffronPhillipsWitnessN₁ : Matrix (Fin 12) (Fin 3) ℂ :=
  let lam₀ : ℂ := -1 + Complex.I
  let M₂ : Matrix (Fin 3) (Fin 3) ℂ := -(heffronPhillipsWitnessK₁.map Complex.ofReal - (2 : ℂ) • 1)
  let M₃ : Matrix (Fin 3) (Fin 3) ℂ := (heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂
  Matrix.of fun r c ↦ match (heffronPhillipsStateEquiv.symm r).1 with
    | 0 => (1 : Matrix (Fin 3) (Fin 3) ℂ) (heffronPhillipsStateEquiv.symm r).2 c
    | 1 => (lam₀ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (heffronPhillipsStateEquiv.symm r).2 c
    | 2 => M₂ (heffronPhillipsStateEquiv.symm r).2 c
    | 3 => M₃ (heffronPhillipsStateEquiv.symm r).2 c

/-- Input-direction kernel basis matrix $N_2(\lambda_0) \in M_{3 \times 3}(\mathbb{C})$. -/
noncomputable def heffronPhillipsWitnessN₂ : Matrix (Fin 3) (Fin 3) ℂ :=
  let lam₀ : ℂ := -1 + Complex.I
  let M₂ : Matrix (Fin 3) (Fin 3) ℂ := -(heffronPhillipsWitnessK₁.map Complex.ofReal - (2 : ℂ) • 1)
  (heffronPhillipsWitnessTAInv.map Complex.ofReal + lam₀ • 1) *
    ((heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂)

end WitnessDefinitions

/-! ### 2. Channel Decoupling, Orthogonality, and Open-Loop Eigenstructure -/

section PrivateChannelMachinery

private theorem sum_fin12_eq_sum_block {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i = ∑ b : Fin 4, ∑ g : Fin 3, f (heffronPhillipsStateEquiv (b, g)) := by
  rw [Fintype.sum_equiv heffronPhillipsStateEquiv.symm _ (fun p ↦ f (heffronPhillipsStateEquiv p))
    (fun _ ↦ by simp)]; exact Fintype.sum_prod_type _

private theorem sum_fin12_expand {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) : ∑ k : Fin 12,
    f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.reduceSucc,
    ← add_assoc]

private theorem witnessQ_transpose_mul_self :
    heffronPhillipsWitnessQᵀ * heffronPhillipsWitnessQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heffronPhillipsWitnessQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem witnessTAInv_mul_KA :
    heffronPhillipsWitnessTAInv * heffronPhillipsWitnessKA = 1 := by
  let invTA := heffronPhillipsWitnessQ * Matrix.diagonal ![1 / 6, 1 / 7, 1 / 8] *
    heffronPhillipsWitnessQᵀ
  have hd : (Matrix.diagonal ![6, 7, 8] * Matrix.diagonal ![1 / 6, 1 / 7, 1 / 8] :
      Matrix (Fin 3) (Fin 3) ℝ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmul : heffronPhillipsWitnessTAInv * invTA = 1 := by
    simp only [heffronPhillipsWitnessTAInv, invTA, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc heffronPhillipsWitnessQᵀ, witnessQ_transpose_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), hd, Matrix.one_mul,
      mul_eq_one_comm.mp witnessQ_transpose_mul_self]
  rw [heffronPhillipsWitnessKA, Matrix.inv_eq_right_inv hmul]; exact hmul

private theorem witnessQC_transpose_mul_self : witnessQCᵀ * witnessQC = 1 := by
  rw [show witnessQCᵀ * witnessQC = (heffronPhillipsWitnessQᵀ * heffronPhillipsWitnessQ).map
      Complex.ofReal from by ext i j; simp [witnessQC, Matrix.mul_apply],
    witnessQ_transpose_mul_self]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl

private theorem witnessConjDiag_mulVec_col (d : Fin 3 → ℝ) (m : Fin 3) :
    (heffronPhillipsWitnessQ * Matrix.diagonal d * heffronPhillipsWitnessQᵀ).map
        Complex.ofReal *ᵥ witnessQC.col m = (d m : ℂ) • witnessQC.col m := by
  have hmap : (heffronPhillipsWitnessQ * Matrix.diagonal d * heffronPhillipsWitnessQᵀ).map
      Complex.ofReal = witnessQC * Matrix.diagonal (fun i ↦ (d i : ℂ)) * witnessQCᵀ := by
    ext i j; simp [witnessQC, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite]
  have hcol : witnessQCᵀ *ᵥ witnessQC.col m = Pi.single m 1 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Matrix.col_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun witnessQC_transpose_mul_self i) m
  rw [hmap, ← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec]; ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.col, Pi.single_apply, mul_comm]

@[simp] private theorem witnessChannelVec_block (m : Fin 3) (α : Fin 4 → ℂ) (b : Fin 4)
    (g : Fin 3) : witnessChannelVec m α (heffronPhillipsStateEquiv (b, g)) = α b * witnessQC g m :=
  by simp [witnessChannelVec]

private theorem witnessChannelVec_smul (m : Fin 3) (c : ℂ) (α : Fin 4 → ℂ) :
    witnessChannelVec m (c • α) = c • witnessChannelVec m α := by
  ext r; simp [witnessChannelVec, mul_assoc]

private theorem witnessChannelVec_star (m : Fin 3) (α : Fin 4 → ℂ) :
    star (witnessChannelVec m α) = witnessChannelVec m (star α) := by
  ext r; simp [witnessChannelVec, witnessQC]

private theorem witnessChannelVec_dotProduct (m₁ m₂ : Fin 3) (α β : Fin 4 → ℂ) :
    witnessChannelVec m₁ α ⬝ᵥ witnessChannelVec m₂ β = if m₁ = m₂ then α ⬝ᵥ β else 0 := by
  rw [dotProduct, sum_fin12_eq_sum_block]
  have hq := congrFun (congrFun witnessQC_transpose_mul_self m₁) m₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hq
  have ht (b : Fin 4) : (∑ g : Fin 3, witnessChannelVec m₁ α (heffronPhillipsStateEquiv (b, g)) *
      witnessChannelVec m₂ β (heffronPhillipsStateEquiv (b, g))) =
      α b * β b * (if m₁ = m₂ then (1 : ℂ) else 0) := by
    trans α b * β b * ∑ g : Fin 3, witnessQC g m₁ * witnessQC g m₂
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by simp; ring
    · rw [hq]
  simp_rw [ht, ← Finset.sum_mul]; split_ifs <;> simp [dotProduct]

@[simp] private theorem witnessRightModal_col (c : Fin 12) : heffronPhillipsWitnessRightModal.col
    c = witnessChannelVec (witnessColChannel c) (witnessColProfile c) := by rfl

private def witnessConjPerm : Equiv.Perm (Fin 12) :=
  Equiv.swap (0 : Fin 12) 1 * Equiv.swap (2 : Fin 12) 3 * Equiv.swap (4 : Fin 12) 5

private theorem witnessConjPerm_apply (k : Fin 12) :
    witnessConjPerm k = ![1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11] k := by fin_cases k <;> decide

private theorem witnessColProfile_conj (k : Fin 12) :
    witnessColProfile (witnessConjPerm k) = star (witnessColProfile k) := by
  rw [witnessConjPerm_apply]
  fin_cases k <;> (ext i; fin_cases i <;> (apply Complex.ext <;> simp [witnessColProfile]))

private theorem witness_V_conj_all (k : Fin 12) :
    heffronPhillipsWitnessRightModal.col (witnessConjPerm k) =
      star (heffronPhillipsWitnessRightModal.col k) := by
  rw [witnessRightModal_col, witnessRightModal_col, witnessChannelVec_star, (by fin_cases k <;>
    decide : witnessColChannel (witnessConjPerm k) = witnessColChannel k), witnessColProfile_conj]

private noncomputable def witnessChannelMat (m : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 1, 0, 0], ![-((![2, 5, 10] : Fin 3 → ℂ) m), -2, -1, 0],
    ![0, 0, -((![3, 4, 5] : Fin 3 → ℂ) m), 1], ![0, 0, 0, -((![6, 7, 8] : Fin 3 → ℂ) m)]]

private theorem witnessBlockA_mulVec_col (b₁ b₂ : Fin 4) (m : Fin 3) :
    (heffronPhillipsBlockA 1 1 heffronPhillipsWitnessK₁ ((2 : ℝ) • 1) 1 1 0
      heffronPhillipsWitnessK₃ heffronPhillipsWitnessTAInv 0 heffronPhillipsWitnessKA b₁ b₂).map
        Complex.ofReal *ᵥ witnessQC.col m = witnessChannelMat m b₁ b₂ • witnessQC.col m := by
  have hdiag (d : Fin 3 → ℝ) (dC : Fin 3 → ℂ) (hd : ∀ i, (d i : ℂ) = dC i) :
      (-(heffronPhillipsWitnessQ * Matrix.diagonal d * heffronPhillipsWitnessQᵀ)).map
          Complex.ofReal *ᵥ witnessQC.col m = (-dC m) • witnessQC.col m := by
    rw [Matrix.map_neg Complex.ofReal Complex.ofReal_neg, Matrix.neg_mulVec,
      witnessConjDiag_mulVec_col, hd m, neg_smul]
  have hsmul (a : ℝ) : ((a • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal) *ᵥ
      witnessQC.col m = (a : ℂ) • witnessQC.col m := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite Complex.ofReal]
  rw [heffronPhillipsBlockA_def]; fin_cases b₁ <;> fin_cases b₂ <;> simp [witnessChannelMat]
  · simpa [heffronPhillipsWitnessK₁] using hdiag _ ![2, 5, 10] fun i ↦ by fin_cases i <;> simp
  · simpa [witnessChannelMat] using hsmul (-2)
  · simpa [witnessChannelMat] using hsmul (-1)
  · simpa [heffronPhillipsWitnessK₃] using hdiag _ ![3, 4, 5] fun i ↦ by fin_cases i <;> simp
  · simpa [heffronPhillipsWitnessTAInv] using hdiag _ ![6, 7, 8] fun i ↦ by fin_cases i <;> simp

private theorem witnessStateMat_mulVec_block (v : Fin 12 → ℂ) (b₁ : Fin 4) (g₁ : Fin 3) :
    (heffronPhillipsWitnessPlant.complexStateMat *ᵥ v) (heffronPhillipsStateEquiv (b₁, g₁)) =
      ∑ b₂ : Fin 4, ((heffronPhillipsBlockA 1 1 heffronPhillipsWitnessK₁ ((2 : ℝ) • 1) 1 1 0
        heffronPhillipsWitnessK₃ heffronPhillipsWitnessTAInv 0 heffronPhillipsWitnessKA
        b₁ b₂).map Complex.ofReal *ᵥ fun g₂ ↦ v (heffronPhillipsStateEquiv (b₂, g₂))) g₁ := by
  rw [Matrix.mulVec, dotProduct, sum_fin12_eq_sum_block]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  simp [heffronPhillipsWitnessPlant, complexStateMat_apply, Matrix.mulVec, dotProduct]

private theorem witness_eigen_eq :
    heffronPhillipsWitnessPlant.complexStateMat * heffronPhillipsWitnessRightModal =
      heffronPhillipsWitnessRightModal * Matrix.diagonal heffronPhillipsWitnessModes := by
  have hstate (m : Fin 3) (α : Fin 4 → ℂ) : heffronPhillipsWitnessPlant.complexStateMat *ᵥ
      witnessChannelVec m α = witnessChannelVec m (witnessChannelMat m *ᵥ α) := by
    ext r; obtain ⟨⟨b₁, g₁⟩, rfl⟩ := heffronPhillipsStateEquiv.surjective r
    rw [witnessStateMat_mulVec_block]
    have hinner (b₂ : Fin 4) : ((heffronPhillipsBlockA 1 1 heffronPhillipsWitnessK₁ ((2 : ℝ) • 1)
        1 1 0 heffronPhillipsWitnessK₃ heffronPhillipsWitnessTAInv 0 heffronPhillipsWitnessKA
        b₁ b₂).map Complex.ofReal *ᵥ fun g₂ ↦ witnessChannelVec m α (heffronPhillipsStateEquiv
          (b₂, g₂))) g₁ = (witnessChannelMat m b₁ b₂ * α b₂) * witnessQC g₁ m := by
      rw [show (fun g₂ ↦ witnessChannelVec m α (heffronPhillipsStateEquiv (b₂, g₂))) =
          α b₂ • witnessQC.col m from by ext g₂; simp [Matrix.col_apply], Matrix.mulVec_smul,
        witnessBlockA_mulVec_col, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.col_apply]; ring
    simp_rw [hinner, ← Finset.sum_mul, witnessChannelVec_block]; rfl
  ext r c
  have hcol : heffronPhillipsWitnessPlant.complexStateMat *ᵥ heffronPhillipsWitnessRightModal.col
      c = heffronPhillipsWitnessModes c • heffronPhillipsWitnessRightModal.col c := by
    rw [witnessRightModal_col, hstate, ← witnessChannelVec_smul]; congr 1
    fin_cases c <;> (ext i; fin_cases i <;> (apply Complex.ext <;> simp [witnessColChannel,
      witnessColProfile, heffronPhillipsWitnessModes, witnessChannelMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four])) <;> norm_num
  rw [Matrix.mul_apply, Matrix.mul_diagonal]; simpa only [Matrix.mulVec, dotProduct,
    Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hcol r

private theorem witness_channel_elim (c : Fin 12 → ℂ) (i₀ i₁ i₂ i₃ : Fin 12) (s₀ s₁ d : ℂ)
    (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hd : d ≠ 0) (hp₂ : witnessColProfile i₂ 2 = 1 ∧
      witnessColProfile i₂ 3 = 0) (hp₃ : witnessColProfile i₃ 3 = 1)
    (hp : ∀ b : Fin 4, s₀ * (![1, -1 + d * Complex.I, 0, 0] : Fin 4 → ℂ) b * c i₀ +
      s₁ * (![1, -1 - d * Complex.I, 0, 0] : Fin 4 → ℂ) b * c i₁ +
      witnessColProfile i₂ b * c i₂ + witnessColProfile i₃ b * c i₃ = 0) :
    c i₀ = 0 ∧ c i₁ = 0 ∧ c i₂ = 0 ∧ c i₃ = 0 := by
  have hi₃ : c i₃ = 0 := by simpa [hp₂.2, hp₃] using hp 3
  have hi₂ : c i₂ = 0 := by simpa [hp₂.1, hi₃] using hp 2
  have h0 : s₀ * c i₀ + s₁ * c i₁ = 0 := by simpa [hi₂, hi₃] using hp 0
  have h1 : s₀ * (-1 + d * Complex.I) * c i₀ + s₁ * (-1 - d * Complex.I) * c i₁ = 0 := by
    simpa [hi₂, hi₃] using hp 1
  have hi₀ : c i₀ = 0 := (mul_eq_zero.mp (by linear_combination (1 + d * Complex.I) * h0 + h1 :
      (2 * d * Complex.I * s₀) * c i₀ = 0)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd) Complex.I_ne_zero) hs₀)
  exact ⟨hi₀, (mul_eq_zero.mp (by simpa [hi₀] using h0)).resolve_left hs₁, hi₂, hi₃⟩

private theorem witnessSurgicalRightModal_isUnit_det (a₀ : ℂ) (ha₀ : a₀ ≠ 0) (β₁ β₂ : Fin 4 → ℂ) :
    let v_hat := a₀ • heffronPhillipsWitnessRightModal.col 0 +
      witnessChannelVec 1 β₁ + witnessChannelVec 2 β₂
    IsUnit (surgicalRightModal heffronPhillipsWitnessRightModal 0 1 v_hat).det := by
  intro v_hat; let V_hat := surgicalRightModal heffronPhillipsWitnessRightModal 0 1 v_hat
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit,
    Fintype.linearIndependent_iff]; intro c hc
  have hstar_v : star v_hat = star a₀ • heffronPhillipsWitnessRightModal.col 1 +
      witnessChannelVec 1 (star β₁) + witnessChannelVec 2 (star β₂) := by
    simp only [v_hat, star_add, star_smul, witnessChannelVec_star, ← witness_V_conj_all 0,
      witnessConjPerm]; rfl
  have hsingle (b : Fin 4) (α : Fin 4 → ℂ) : (Pi.single b (1 : ℂ)) ⬝ᵥ α = α b := by
    simp [dotProduct, Pi.single_apply]
  have hdot0 (b : Fin 4) (k : Fin 12) : witnessChannelVec 0 (Pi.single b 1) ⬝ᵥ V_hat.col k =
      if k = 0 then a₀ * witnessColProfile 0 b else if k = 1 then star a₀ * witnessColProfile 1 b
      else if witnessColChannel k = 0 then witnessColProfile k b else 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp [V_hat, v_hat, dotProduct_add, dotProduct_smul, witnessChannelVec_dotProduct,
        witnessColChannel, hsingle]
    · by_cases hk1 : k = 1
      · subst hk1; rw [surgicalRightModal_col_right _ (by decide), hstar_v]
        simp [dotProduct_add, dotProduct_smul, witnessChannelVec_dotProduct, witnessColChannel,
          hsingle]
      · simp [V_hat, hk0, hk1, witnessChannelVec_dotProduct, eq_comm, hsingle]
  have hproj (m : Fin 3) (b : Fin 4) :
      ∑ k : Fin 12, c k * (witnessChannelVec m (Pi.single b 1) ⬝ᵥ V_hat.col k) = 0 := by
    have hd := congrArg (witnessChannelVec m (Pi.single b 1) ⬝ᵥ ·) hc
    simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hd
    convert hd using 2 with k _
  have hch0 : c 0 = 0 ∧ c 1 = 0 ∧ c 6 = 0 ∧ c 9 = 0 :=
    witness_channel_elim c 0 1 6 9 a₀ (star a₀) 1 ha₀ (star_ne_zero.mpr ha₀) one_ne_zero
      (by simp [witnessColProfile]) (by simp [witnessColProfile]) fun b ↦ by
        have hs := hproj 0 b; simp_rw [hdot0 b] at hs; rw [sum_fin12_expand] at hs
        simp only [witnessColChannel] at hs; convert hs using 1; simp [witnessColProfile]; ring
  have hterm (m : Fin 3) (b : Fin 4) (k : Fin 12) :
      c k * (witnessChannelVec m (Pi.single b 1) ⬝ᵥ V_hat.col k) = if k = 0 ∨ k = 1 then 0 else
        c k * (if m = witnessColChannel k then witnessColProfile k b else 0) := by
    by_cases hk0 : k = 0; · simp [hk0, hch0.1]
    by_cases hk1 : k = 1; · simp [hk1, hch0.2.1]
    simp [V_hat, hk0, hk1, witnessChannelVec_dotProduct, hsingle]
  have hch1 : c 2 = 0 ∧ c 3 = 0 ∧ c 7 = 0 ∧ c 10 = 0 :=
    witness_channel_elim c 2 3 7 10 1 1 2 one_ne_zero one_ne_zero (by norm_num)
      (by simp [witnessColProfile]) (by simp [witnessColProfile]) fun b ↦ by
        have hs := hproj 1 b; simp_rw [hterm 1 b] at hs; rw [sum_fin12_expand] at hs
        simp only [witnessColChannel] at hs; convert hs using 1; simp [witnessColProfile]; ring
  have hch2 : c 4 = 0 ∧ c 5 = 0 ∧ c 8 = 0 ∧ c 11 = 0 :=
    witness_channel_elim c 4 5 8 11 1 1 3 one_ne_zero one_ne_zero (by norm_num)
      (by simp [witnessColProfile]) (by simp [witnessColProfile]) fun b ↦ by
        have hs := hproj 2 b; simp_rw [hterm 2 b] at hs; rw [sum_fin12_expand] at hs
        simp only [witnessColChannel] at hs; convert hs using 1; simp [witnessColProfile]; ring
  intro k; fin_cases k <;> tauto

private theorem witnessRightModal_isUnit_det : IsUnit heffronPhillipsWitnessRightModal.det := by
  have h := witnessSurgicalRightModal_isUnit_det 1 one_ne_zero 0 0
  have hz (m : Fin 3) : witnessChannelVec m 0 = 0 := by ext r; simp [witnessChannelVec]
  have heq : surgicalRightModal heffronPhillipsWitnessRightModal 0 1 ((1 : ℂ) •
      heffronPhillipsWitnessRightModal.col 0 + witnessChannelVec 1 0 + witnessChannelVec 2 0) =
      heffronPhillipsWitnessRightModal := by
    rw [one_smul, hz 1, hz 2, add_zero, add_zero]; ext r c; rw [surgicalRightModal_apply]
    split_ifs with hc0 hc1
    · subst hc0; rfl
    · subst hc1; exact congrFun (witness_V_conj_all 0).symm r
    · rfl
  dsimp only at h; rwa [heq] at h

end PrivateChannelMachinery

/-! ### 3. Assignability Pencil Kernel, Spillover, and Joint Verification -/

section PencilAndSynthesis

private noncomputable abbrev witnessVHat (h : Fin 3 → ℂ) : Matrix (Fin 12) (Fin 12) ℂ :=
  surgicalRightModal heffronPhillipsWitnessRightModal 0 1
    (alg1AssignedEigenvector heffronPhillipsWitnessN₁ h)

private noncomputable abbrev witnessGain (h : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 12) ℝ :=
  surgicalRealGain (witnessVHat h)
    (surgicalInputMatrix (Fin 3) 0 1 (alg1AssignedInput heffronPhillipsWitnessN₂ h))

private noncomputable abbrev witnessCL (h : Fin 3 → ℂ) :=
  heffronPhillipsWitnessPlant.closedLoop (witnessGain h)

private theorem witness_complexMat_eq : heffronPhillipsWitnessPlant.stateMat.map Complex.ofReal =
      heffronPhillipsWitnessPlant.complexStateMat ∧ heffronPhillipsWitnessPlant.inputMat.map
      Complex.ofReal = heffronPhillipsWitnessPlant.complexInputMat ∧
    heffronPhillipsWitnessPlant.outputMat.map Complex.ofReal =
      heffronPhillipsWitnessPlant.complexOutputMat := ⟨by ext; simp, by ext; simp, by ext; simp⟩

private theorem witnessN₁_mulVec_block (h : Fin 3 → ℂ) : let lam₀ : ℂ := -1 + Complex.I
    let M₂ := -(heffronPhillipsWitnessK₁.map Complex.ofReal - (2 : ℂ) • 1)
    let M₃ := (heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂
    (∀ g, (heffronPhillipsWitnessN₁ *ᵥ h) (heffronPhillipsStateEquiv (0, g)) = h g) ∧
    (∀ g, (heffronPhillipsWitnessN₁ *ᵥ h) (heffronPhillipsStateEquiv (1, g)) = lam₀ * h g) ∧
    (∀ g, (heffronPhillipsWitnessN₁ *ᵥ h) (heffronPhillipsStateEquiv (2, g)) = (M₂ *ᵥ h) g) ∧
    (∀ g, (heffronPhillipsWitnessN₁ *ᵥ h) (heffronPhillipsStateEquiv (3, g)) = (M₃ *ᵥ h) g) := by
  intro lam₀ M₂ M₃; have hs := heffronPhillipsStateEquiv_symm_pair; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    intro g
  · simp [heffronPhillipsWitnessN₁, hs, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [heffronPhillipsWitnessN₁, hs, lam₀, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp only [heffronPhillipsWitnessN₁, hs, Matrix.mulVec, dotProduct, Matrix.of_apply]; rfl
  · simp only [heffronPhillipsWitnessN₁, hs, Matrix.mulVec, dotProduct, Matrix.of_apply]; rfl

private theorem witness_pencil_ker_eq : (heffronPhillipsWitnessPlant.complexStateMat -
      heffronPhillipsWitnessModes 0 • 1) * heffronPhillipsWitnessN₁ +
    heffronPhillipsWitnessPlant.complexInputMat * heffronPhillipsWitnessN₂ = 0 := by
  let lam₀ : ℂ := -1 + Complex.I
  let M₂ := -(heffronPhillipsWitnessK₁.map Complex.ofReal - (2 : ℂ) • 1)
  let M₃ := (heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂
  have hBK : (heffronPhillipsWitnessTAInv * heffronPhillipsWitnessKA).map Complex.ofReal = 1 := by
    rw [witnessTAInv_mul_KA]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl
  have hneg (X : Matrix (Fin 3) (Fin 3) ℝ) : (-X).map Complex.ofReal = -(X.map Complex.ofReal) :=
    by ext i j; simp
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl
  have h2I : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal = (2 : ℂ) • 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl
  have hcol : ∀ h : Fin 3 → ℂ, (heffronPhillipsWitnessPlant.complexStateMat - lam₀ • 1) *ᵥ
      (heffronPhillipsWitnessN₁ *ᵥ h) + heffronPhillipsWitnessPlant.complexInputMat *ᵥ
      (heffronPhillipsWitnessN₂ *ᵥ h) = 0 := by
    intro h; obtain ⟨hb0, hb1, (hb2 : ∀ g, _ = (M₂ *ᵥ h) g), (hb3 : ∀ g, _ = (M₃ *ᵥ h) g)⟩ :=
      witnessN₁_mulVec_block h
    ext r; obtain ⟨⟨b₁, g₁⟩, rfl⟩ := heffronPhillipsStateEquiv.surjective r
    have hBv : (heffronPhillipsWitnessPlant.complexInputMat *ᵥ (heffronPhillipsWitnessN₂ *ᵥ h))
        (heffronPhillipsStateEquiv (b₁, g₁)) = if b₁ = 3 then (heffronPhillipsWitnessN₂ *ᵥ h) g₁
        else 0 := by
      rw [Matrix.mulVec, dotProduct]; split_ifs with hb
      · subst hb; rw [show (∑ c, heffronPhillipsWitnessPlant.complexInputMat
          (heffronPhillipsStateEquiv (3, g₁)) c * (heffronPhillipsWitnessN₂ *ᵥ h) c) =
          ((heffronPhillipsWitnessTAInv * heffronPhillipsWitnessKA).map Complex.ofReal *ᵥ
            (heffronPhillipsWitnessN₂ *ᵥ h)) g₁ from by simp [heffronPhillipsWitnessPlant,
          complexInputMat_apply, Matrix.mulVec, dotProduct], hBK, Matrix.one_mulVec]
      · exact Finset.sum_eq_zero fun c _ ↦ by
          simp [heffronPhillipsWitnessPlant, complexInputMat_apply, hb]
    rw [Pi.add_apply, Pi.zero_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, witnessStateMat_mulVec_block, hBv,
      Fin.sum_univ_four, funext hb0, funext hb1, funext hb2, funext hb3]
    simp_rw [heffronPhillipsBlockA_def]; fin_cases b₁
    · simp [hone, hb0, lam₀]
    · have hM₂g : (M₂ *ᵥ h) g₁ = -(heffronPhillipsWitnessK₁.map Complex.ofReal *ᵥ h) g₁ +
          2 * h g₁ := by simp [M₂, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ring
      simp [hneg, h2I, hone, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hb1, hM₂g]
      dsimp [lam₀]; ring_nf; simp [Complex.I_sq]
    · simp [hneg, hone, Matrix.neg_mulVec, hb2, show (M₃ *ᵥ h) g₁ =
        (heffronPhillipsWitnessK₃.map Complex.ofReal *ᵥ (M₂ *ᵥ h)) g₁ + lam₀ * (M₂ *ᵥ h) g₁ from
        by simp [M₃, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]]
    · have hN₂g : (heffronPhillipsWitnessN₂ *ᵥ h) g₁ = (heffronPhillipsWitnessTAInv.map
          Complex.ofReal *ᵥ (M₃ *ᵥ h)) g₁ + lam₀ * (M₃ *ᵥ h) g₁ := by
        change (((heffronPhillipsWitnessTAInv.map Complex.ofReal + lam₀ • 1) * M₃) *ᵥ h) g₁ = _
        simp [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [hneg, Matrix.neg_mulVec, hb3, hN₂g]
  ext r c; simpa [heffronPhillipsWitnessModes, lam₀, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply] using congrFun (hcol (Pi.single c 1)) r

private theorem witnessQC_col_sum (m : Fin 3) :
    (∑ g : Fin 3, witnessQC g m) = ![5 / 3, 1 / 3, 1 / 3] m := by
  fin_cases m <;> simp [witnessQC, heffronPhillipsWitnessQ, Fin.sum_univ_three]; norm_num

private theorem witnessQC_col_tail_sum (m : Fin 3) :
    witnessQC 1 m + witnessQC 2 m = ![1, 1, 0] m := by
  fin_cases m <;> simp [witnessQC, heffronPhillipsWitnessQ] <;> norm_num

private theorem witnessN₁_mulVec_decomp (h : Fin 3 → ℂ) (c₀ c₁ c₂ : ℂ)
    (hc₀ : (∑ g : Fin 3, witnessQC g 0 * h g) = c₀)
    (hc₁ : (∑ g : Fin 3, witnessQC g 1 * h g) = c₁)
    (hc₂ : (∑ g : Fin 3, witnessQC g 2 * h g) = c₂) :
    heffronPhillipsWitnessN₁ *ᵥ h = c₀ • heffronPhillipsWitnessRightModal.col 0 +
      witnessChannelVec 1 ![c₁, (-1 + Complex.I) * c₁, -3 * c₁, (3 + Complex.I) * (-3 * c₁)] +
      witnessChannelVec 2 ![c₂, (-1 + Complex.I) * c₂, -8 * c₂, (4 + Complex.I) * (-8 * c₂)] := by
  let lam₀ : ℂ := -1 + Complex.I
  let M₂ := -(heffronPhillipsWitnessK₁.map Complex.ofReal - (2 : ℂ) • 1)
  let M₃ := (heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂
  have hh : h = c₀ • witnessQC.col 0 + c₁ • witnessQC.col 1 + c₂ • witnessQC.col 2 := by
    have hd : h = ∑ m : Fin 3, (∑ g : Fin 3, witnessQC g m * h g) • witnessQC.col m := by
      ext i; have hi := congrFun (Matrix.mulVec_mulVec h witnessQC witnessQCᵀ) i
      rw [mul_eq_one_comm.mp witnessQC_transpose_mul_self, Matrix.one_mulVec] at hi
      rw [← hi]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    rwa [Fin.sum_univ_three, hc₀, hc₁, hc₂] at hd
  have hM₂_col (m : Fin 3) : M₂ *ᵥ witnessQC.col m =
      (-(![2, 5, 10] : Fin 3 → ℂ) m + 2) • witnessQC.col m := by
    ext i; have h1 := congrFun (witnessConjDiag_mulVec_col ![2, 5, 10] m) i
    simp only [M₂, heffronPhillipsWitnessK₁, Matrix.neg_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply] at h1 ⊢
    rw [h1, (by fin_cases m <;> simp : ((![2, 5, 10] : Fin 3 → ℝ) m : ℂ) =
      (![2, 5, 10] : Fin 3 → ℂ) m)]; ring
  have hM₃_col (m : Fin 3) : M₃ *ᵥ witnessQC.col m = ((![3, 4, 5] : Fin 3 → ℂ) m + lam₀) •
      ((-(![2, 5, 10] : Fin 3 → ℂ) m + 2) • witnessQC.col m) := by
    have h3 : heffronPhillipsWitnessK₃.map Complex.ofReal *ᵥ witnessQC.col m =
        (![3, 4, 5] : Fin 3 → ℂ) m • witnessQC.col m := by
      simpa [heffronPhillipsWitnessK₃, (by fin_cases m <;> simp :
        ((![3, 4, 5] : Fin 3 → ℝ) m : ℂ) = (![3, 4, 5] : Fin 3 → ℂ) m)] using
        witnessConjDiag_mulVec_col ![3, 4, 5] m
    rw [show M₃ = (heffronPhillipsWitnessK₃.map Complex.ofReal + lam₀ • 1) * M₂ from rfl,
      ← Matrix.mulVec_mulVec, hM₂_col m, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, h3, ← add_smul, smul_comm]
  have hM₂_h : M₂ *ᵥ h = (-3 * c₁) • witnessQC.col 1 + (-8 * c₂) • witnessQC.col 2 := by
    rw [hh, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hM₂_col 0, hM₂_col 1, hM₂_col 2]; norm_num; ext i; simp; ring
  have hM₃_h : M₃ *ᵥ h = ((4 + lam₀) * (-3 * c₁)) • witnessQC.col 1 +
      ((5 + lam₀) * (-8 * c₂)) • witnessQC.col 2 := by
    rw [hh, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hM₃_col 0, hM₃_col 1, hM₃_col 2]; norm_num; ext i; simp; ring
  obtain ⟨hb0, hb1, hb2', hb3'⟩ := witnessN₁_mulVec_block h
  ext r; obtain ⟨⟨b, g⟩, rfl⟩ := heffronPhillipsStateEquiv.surjective r
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessRightModal_col,
    witnessChannelVec_block, witnessChannelVec_block, witnessChannelVec_block]
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
  · rw [hb0 g, congrFun hh g]; simp [witnessColChannel, witnessColProfile, Matrix.col_apply]
  · rw [hb1 g, congrFun hh g]; simp [witnessColChannel, witnessColProfile, Matrix.col_apply]; ring
  · rw [(hb2' : ∀ g, _ = (M₂ *ᵥ h) g) g, hM₂_h]; simp [witnessColChannel, witnessColProfile]
  · rw [(hb3' : ∀ g, _ = (M₃ *ᵥ h) g) g, hM₃_h]; simp [witnessColChannel, witnessColProfile]; ring

private noncomputable def witnessLeftVec0 : Fin 12 → ℂ :=
  let a₀ : ℂ := 1 / 2 - (1 / 2) * Complex.I; let a₁ : ℂ := -(1 / 2) * Complex.I
  let a₂ : ℂ := (1 / 5 : ℂ) * a₀ - (3 / 5 : ℂ) * a₁
  witnessChannelVec 0 ![a₀, a₁, a₂, -(1 / 78 : ℂ) * a₀ + (1 / 13 : ℂ) * a₁ + (1 / 3 : ℂ) * a₂]

private noncomputable def witnessLeftVec2 : Fin 12 → ℂ :=
  let b₀ : ℂ := 1 / 2 - (1 / 4) * Complex.I; let b₁ : ℂ := -(1 / 4) * Complex.I
  let b₂ : ℂ := (1 / 13 : ℂ) * b₀ - (4 / 13 : ℂ) * b₁
  witnessChannelVec 1 ![b₀, b₁, b₂, -(1 / 120 : ℂ) * b₀ + (7 / 120 : ℂ) * b₁ + (1 / 3 : ℂ) * b₂]

private theorem witness_openLoop_leftModal_cols {A : Matrix (Fin 12) (Fin 12) ℂ}
    (M_open : Matrix.ModalDecomposition A)
    (hV : M_open.rightModal = heffronPhillipsWitnessRightModal) :
    M_open.leftModal.col 0 = witnessLeftVec0 ∧
      M_open.leftModal.col 1 = star witnessLeftVec0 ∧ M_open.leftModal.col 2 = witnessLeftVec2 := by
  have hcol_eq (k : Fin 12) (w : Fin 12 → ℂ) (hw : M_open.rightModalᵀ *ᵥ w = Pi.single k 1) :
      M_open.leftModal.col k = w := by
    have h1 : M_open.leftModal * M_open.rightModalᵀ = 1 := by
      rw [← Matrix.transpose_transpose M_open.leftModal, ← Matrix.transpose_mul,
        M_open.rightModal_mul_leftModal, Matrix.transpose_one]
    rw [show M_open.leftModal.col k = M_open.leftModal *ᵥ Pi.single k 1 from by ext r; simp
      [Matrix.mulVec, dotProduct, Matrix.col, mul_ite, Pi.single_apply], ← hw,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hmul (w : Fin 12 → ℂ) (c : Fin 12) : (M_open.rightModalᵀ *ᵥ w) c =
      heffronPhillipsWitnessRightModal.col c ⬝ᵥ w := by rw [hV]; rfl
  have h0 : M_open.rightModalᵀ *ᵥ witnessLeftVec0 = Pi.single 0 1 := by
    ext c; rw [hmul, witnessRightModal_col, witnessLeftVec0, witnessChannelVec_dotProduct]
    fin_cases c <;> try (simp [witnessColChannel]; done)
    all_goals (apply Complex.ext <;> simp [witnessColChannel, witnessColProfile, dotProduct,
      Fin.sum_univ_four]) <;> norm_num
  have h1 : M_open.rightModalᵀ *ᵥ star witnessLeftVec0 = Pi.single 1 1 := by
    ext c; by_cases hc : witnessColChannel c = 0
    · have hdot (u v : Fin 12 → ℂ) : u ⬝ᵥ star v = star (star u ⬝ᵥ v) := by simp [dotProduct]
      rw [hmul, hdot, ← witness_V_conj_all, ← hmul, h0, witnessConjPerm_apply]
      fin_cases c <;> simp [witnessColChannel] at hc ⊢
    · rw [hmul, witnessRightModal_col, witnessLeftVec0, witnessChannelVec_star,
        witnessChannelVec_dotProduct]
      simp [hc, show c ≠ 1 by rintro rfl; simp [witnessColChannel] at hc]
  have h2 : M_open.rightModalᵀ *ᵥ witnessLeftVec2 = Pi.single 2 1 := by
    ext c; rw [hmul, witnessRightModal_col, witnessLeftVec2, witnessChannelVec_dotProduct]
    fin_cases c <;> try (simp [witnessColChannel]; done)
    all_goals (apply Complex.ext <;> simp [witnessColChannel, witnessColProfile, dotProduct,
      Fin.sum_univ_four]) <;> norm_num
  exact ⟨hcol_eq 0 _ h0, hcol_eq 1 _ h1, hcol_eq 2 _ h2⟩

private theorem witness_openLoop_part
    (M_open : Matrix.ModalDecomposition heffronPhillipsWitnessPlant.complexStateMat)
    (hV : M_open.rightModal = heffronPhillipsWitnessRightModal) :
    modeParticipation M_open 0 0 ≠ 0 ∧ modeParticipation M_open 0 1 ≠ 0 ∧
      modeParticipation M_open 3 0 ≠ 0 ∧ modeParticipation M_open 3 1 ≠ 0 := by
  obtain ⟨hW0, hW1, _⟩ := witness_openLoop_leftModal_cols M_open hV
  have hchk (s m : Fin 12) (b : Fin 4) (hm : m = 0 ∨ m = 1) (hb : b = 0 ∨ b = 1)
      (hs : s = heffronPhillipsStateEquiv (b, 0)) (hw : M_open.leftModal s m = if m = 0 then
        witnessLeftVec0 s else star (witnessLeftVec0 s)) : modeParticipation M_open s m ≠ 0 := by
    rw [modeParticipation_apply, hV, hw, ← Matrix.col_apply heffronPhillipsWitnessRightModal m s,
      witnessRightModal_col, hs, witnessLeftVec0, witnessChannelVec_block]
    rcases hm with rfl | rfl <;> rcases hb with rfl | rfl <;> {
      intro hz; have hr := congrArg Complex.re hz
      simp [witnessColChannel, witnessColProfile, witnessQC, heffronPhillipsWitnessQ] at hr }
  exact ⟨hchk 0 0 0 (.inl rfl) (.inl rfl) (Fin.ext (by simp)) (by simpa using congrFun hW0 0),
    hchk 0 1 0 (.inr rfl) (.inl rfl) (Fin.ext (by simp)) (by simpa using congrFun hW1 0),
    hchk 3 0 1 (.inl rfl) (.inr rfl) (Fin.ext (by simp)) (by simpa using congrFun hW0 3),
    hchk 3 1 1 (.inr rfl) (.inr rfl) (Fin.ext (by simp)) (by simpa using congrFun hW1 3)⟩

private theorem witness_outputMat_mulVec (v : Fin 12 → ℂ) (dδ dEq : Fin 3 → ℂ)
    (h0 : ∀ g, v (heffronPhillipsStateEquiv (0, g)) = dδ g)
    (h2 : ∀ g, v (heffronPhillipsStateEquiv (2, g)) = dEq g) :
    heffronPhillipsWitnessPlant.outputMat.map Complex.ofReal *ᵥ v = tieLineIncidence3.map
      Complex.ofReal *ᵥ (heffronPhillipsWitnessK₁.map Complex.ofReal *ᵥ dδ + dEq) := by
  rw [show heffronPhillipsWitnessPlant.outputMat.map Complex.ofReal = tieLineIncidence3.map
      Complex.ofReal * (heffronPhillipsPowerMap heffronPhillipsWitnessK₁ 1).map Complex.ofReal from
      by ext r c; simp [heffronPhillipsWitnessPlant, heffronPhillipsPlant_outputMat,
        heffronPhillipsTieLineC_def, Matrix.mul_apply], ← Matrix.mulVec_mulVec]
  congr 1; ext r; rw [Matrix.mulVec, dotProduct, sum_fin12_eq_sum_block, Fin.sum_univ_four]
  simp [h0, h2, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite Complex.ofReal]

private theorem witness_openLoop_obs0 : (heffronPhillipsWitnessPlant.complexOutputMat *ᵥ
    heffronPhillipsWitnessRightModal.col 0) 1 ≠ 0 := by
  rw [← witness_complexMat_eq.2.2, witness_outputMat_mulVec _ (witnessQC.col 0) 0 (fun _ ↦ by
      rw [witnessRightModal_col]; simp [witnessColChannel, witnessColProfile, Matrix.col_apply])
    (fun _ ↦ by rw [witnessRightModal_col]; simp [witnessColChannel, witnessColProfile]), add_zero,
    show heffronPhillipsWitnessK₁.map Complex.ofReal *ᵥ witnessQC.col 0 = (2 : ℂ) •
      witnessQC.col 0 from by simpa [heffronPhillipsWitnessK₁] using
        witnessConjDiag_mulVec_col ![2, 5, 10] 0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simp [witnessQC, heffronPhillipsWitnessQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

private theorem witness_pencil_ker_real : (heffronPhillipsWitnessPlant.stateMat.map Complex.ofReal
    - heffronPhillipsWitnessModes 0 • 1) * heffronPhillipsWitnessN₁ +
    heffronPhillipsWitnessPlant.inputMat.map Complex.ofReal * heffronPhillipsWitnessN₂ = 0 := by
  rw [witness_complexMat_eq.1, witness_complexMat_eq.2.1]; exact witness_pencil_ker_eq

private theorem witness_map_closedLoop (F : Matrix (Fin 3) (Fin 12) ℝ) :
    (heffronPhillipsWitnessPlant.stateMat + heffronPhillipsWitnessPlant.inputMat * F).map
        Complex.ofReal = (heffronPhillipsWitnessPlant.closedLoop F).complexStateMat := by
  rw [SmallSignalPlant.complexStateMat_closedLoop, ← witness_complexMat_eq.1,
    ← witness_complexMat_eq.2.1]; ext r c; simp [Matrix.mul_apply]

private theorem witness_closedLoop_facts (h : Fin 3 → ℂ) (hdet : IsUnit (witnessVHat h).det) :
    (witnessCL h).complexStateMat * witnessVHat h =
      witnessVHat h * Matrix.diagonal heffronPhillipsWitnessModes ∧
    (witnessCL h).complexStateMat.charpoly =
      heffronPhillipsWitnessPlant.complexStateMat.charpoly := by
  obtain ⟨_, _, _, _, hCL, hchar⟩ := alg1_closedLoop_eigenstructure
    heffronPhillipsWitnessPlant.stateMat heffronPhillipsWitnessPlant.inputMat
    heffronPhillipsWitnessRightModal heffronPhillipsWitnessModes
    (witness_complexMat_eq.1 ▸ witness_eigen_eq) witnessRightModal_isUnit_det (by decide)
    (by simp [heffronPhillipsWitnessModes]; ring) heffronPhillipsWitnessN₁
    heffronPhillipsWitnessN₂ witness_pencil_ker_real h hdet witnessConjPerm (by decide)
    (by decide) (by decide) fun k _ _ ↦ witness_V_conj_all k
  exact ⟨witness_map_closedLoop (witnessGain h) ▸ hCL, by
    rw [← witness_map_closedLoop (witnessGain h), ← witness_complexMat_eq.1]; exact hchar⟩

private theorem witnessVHat_decomp_det (h : Fin 3 → ℂ) (c₀ c₁ c₂ : ℂ) (hc₀ : c₀ ≠ 0)
    (hs₀ : (∑ g : Fin 3, witnessQC g 0 * h g) = c₀) (hs₁ : (∑ g : Fin 3, witnessQC g 1 * h g) = c₁)
    (hs₂ : (∑ g : Fin 3, witnessQC g 2 * h g) = c₂) : alg1AssignedEigenvector
      heffronPhillipsWitnessN₁ h = c₀ • heffronPhillipsWitnessRightModal.col 0 +
      witnessChannelVec 1 ![c₁, (-1 + Complex.I) * c₁, -3 * c₁, (3 + Complex.I) * (-3 * c₁)] +
      witnessChannelVec 2 ![c₂, (-1 + Complex.I) * c₂, -8 * c₂, (4 + Complex.I) * (-8 * c₂)] ∧
    IsUnit (witnessVHat h).det := by
  have hv := (alg1AssignedEigenvector_def heffronPhillipsWitnessN₁ h).trans
    (witnessN₁_mulVec_decomp h c₀ c₁ c₂ hs₀ hs₁ hs₂)
  have hd := witnessSurgicalRightModal_isUnit_det c₀ hc₀ ![c₁, (-1 + Complex.I) * c₁, -3 * c₁,
    (3 + Complex.I) * (-3 * c₁)] ![c₂, (-1 + Complex.I) * c₂, -8 * c₂,
      (4 + Complex.I) * (-8 * c₂)]
  dsimp only at hd; exact ⟨hv, by change IsUnit (surgicalRightModal _ 0 1 _).det; rwa [hv]⟩

/-- Joint verification of the three-machine, nine-bus Heffron–Phillips witness plant:
open-loop modal structure (12 distinct eigenvalues, nonzero participation of states `0` and `3`
in modes `0` and `1`, nonzero tie-line observability on mode `0`), Algorithm 1 participation
blocking of states `0` and `3` in `(0, 1)` with spectrum preservation, real gain `F₁`, mode
spillover onto unblocked modes, and alteration of the left eigenvector of unperturbed mode `2`
(`main.tex` line 498), together with Algorithm 2 tie-line observability blocking on `(0, 1)`
with spectrum preservation, real gain `F₂`, and PBH rank drop `< 12`. -/
theorem heffronPhillipsWitness_jointly_valid :
    let plant := heffronPhillipsWitnessPlant; let V_open := heffronPhillipsWitnessRightModal
    let modes_open := heffronPhillipsWitnessModes; let N₁ := heffronPhillipsWitnessN₁
    let N₂ := heffronPhillipsWitnessN₂; let h₁ : Fin 3 → ℂ := ![0, 1, 1]
    let v_hat₁ := alg1AssignedEigenvector N₁ h₁; let z_hat₁ := alg1AssignedInput N₂ h₁
    let V_hat₁ := surgicalRightModal V_open 0 1 v_hat₁
    let F₁ := surgicalRealGain V_hat₁ (surgicalInputMatrix (Fin 3) 0 1 z_hat₁)
    let h₂ : Fin 3 → ℂ := ![1, 1, 1]
    let v_hat₂ := alg1AssignedEigenvector N₁ h₂; let z_hat₂ := alg1AssignedInput N₂ h₂
    let V_hat₂ := surgicalRightModal V_open 0 1 v_hat₂
    let F₂ := surgicalRealGain V_hat₂ (surgicalInputMatrix (Fin 3) 0 1 z_hat₂)
    ∃ (M_open : Matrix.ModalDecomposition plant.complexStateMat)
      (M_cl₁ : Matrix.ModalDecomposition (plant.closedLoop F₁).complexStateMat)
      (M_cl₂ : Matrix.ModalDecomposition (plant.closedLoop F₂).complexStateMat),
      M_open.rightModal = V_open ∧ M_open.modes = modes_open ∧ Function.Injective modes_open ∧
      modeParticipation M_open 0 0 ≠ 0 ∧ modeParticipation M_open 0 1 ≠ 0 ∧
      modeParticipation M_open 3 0 ≠ 0 ∧ modeParticipation M_open 3 1 ≠ 0 ∧
      (plant.complexOutputMat *ᵥ V_open.col 0) 1 ≠ 0 ∧ IsUnit V_hat₁.det ∧
      M_cl₁.rightModal = V_hat₁ ∧ M_cl₁.modes = modes_open ∧
      (plant.closedLoop F₁).complexStateMat.charpoly = plant.complexStateMat.charpoly ∧
      modeParticipation M_cl₁ 0 0 = 0 ∧ modeParticipation M_cl₁ 0 1 = 0 ∧
      modeParticipation M_cl₁ 3 0 = 0 ∧ modeParticipation M_cl₁ 3 1 = 0 ∧
      (∃ m ∉ ({0, 1} : Finset (Fin 12)), modeParticipation M_cl₁ 0 m ≠ 0) ∧
      (∃ m ∉ ({0, 1} : Finset (Fin 12)), modeParticipation M_cl₁ 3 m ≠ 0) ∧
      M_cl₁.leftModal.col 2 ≠ M_open.leftModal.col 2 ∧ IsUnit V_hat₂.det ∧
      M_cl₂.rightModal = V_hat₂ ∧ M_cl₂.modes = modes_open ∧
      (plant.closedLoop F₂).complexStateMat.charpoly = plant.complexStateMat.charpoly ∧
      plant.complexOutputMat *ᵥ V_hat₂.col 0 = 0 ∧ plant.complexOutputMat *ᵥ V_hat₂.col 1 = 0 ∧
      (Matrix.modalObservabilityMatrix plant.complexOutputMat V_hat₂).col 0 = 0 ∧
      (Matrix.modalObservabilityMatrix plant.complexOutputMat V_hat₂).col 1 = 0 ∧
      (Matrix.pbhObsMatrix (plant.closedLoop F₂).complexStateMat
        plant.complexOutputMat (modes_open 0)).rank < 12 ∧
      (Matrix.pbhObsMatrix (plant.closedLoop F₂).complexStateMat
        plant.complexOutputMat (modes_open 1)).rank < 12 := by
  intro plant V_open modes_open N₁ N₂ h₁ v_hat₁ z_hat₁ V_hat₁ F₁ h₂ v_hat₂ z_hat₂ V_hat₂ F₂
  let M_open := Matrix.ModalDecomposition.ofRightModal V_open modes_open witness_eigen_eq
    witnessRightModal_isUnit_det
  have hdist : Function.Injective modes_open := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [modes_open, heffronPhillipsWitnessModes,
      Complex.ext_iff] at hij ⊢; all_goals norm_num at hij
  have hMopen_V : M_open.rightModal = V_open := by simp [M_open]
  have hpart_open := witness_openLoop_part M_open hMopen_V
  have htail (i : Fin 3) : (∑ g : Fin 3, witnessQC g i * h₁ g) = ![1, 1, 0] i := by
    simpa [h₁, Fin.sum_univ_three] using witnessQC_col_tail_sum i
  obtain ⟨hv₁_eq, hdet₁⟩ := witnessVHat_decomp_det h₁ 1 1 0 one_ne_zero (htail 0) (htail 1)
    (htail 2)
  obtain ⟨hCL₁, hchar₁⟩ := witness_closedLoop_facts h₁ hdet₁
  let M_cl₁ := Matrix.ModalDecomposition.ofRightModal V_hat₁ modes_open hCL₁ hdet₁
  let rows₁ : Fin 2 → Fin 12 := ![0, 3]
  have hnull₁ : rowSelectSubmatrix N₁ rows₁ *ᵥ h₁ = 0 := by
    obtain ⟨hb0, hb1, _, _⟩ := witnessN₁_mulVec_block h₁; ext r; fin_cases r
    · simpa [rows₁, rowSelectSubmatrix_mulVec_apply, h₁, show (0 : Fin 12) =
        heffronPhillipsStateEquiv (0, 0) from Fin.ext (by simp)] using hb0 0
    · simpa [rows₁, rowSelectSubmatrix_mulVec_apply, h₁, show (3 : Fin 12) =
        heffronPhillipsStateEquiv (1, 0) from Fin.ext (by simp)] using hb1 0
  obtain ⟨_, hpart₁⟩ := alg1_blocks_participation V_open 0 1 N₁ rows₁ h₁ hnull₁ hdet₁
  have hp : modeParticipation M_cl₁ 0 0 = 0 ∧ modeParticipation M_cl₁ 0 1 = 0 ∧
      modeParticipation M_cl₁ 3 0 = 0 ∧ modeParticipation M_cl₁ 3 1 = 0 := by
    simp only [M_cl₁, modeParticipation_def, Matrix.ModalDecomposition.ofRightModal_rightModal,
      Matrix.ModalDecomposition.ofRightModal_leftModal]; exact ⟨(hpart₁ 0).1, (hpart₁ 0).2,
        (hpart₁ 1).1, (hpart₁ 1).2⟩
  have hspill (s : Fin 12) (hs0 : modeParticipation M_cl₁ s 0 = 0)
      (hs1 : modeParticipation M_cl₁ s 1 = 0) :
      ∃ m ∉ ({0, 1} : Finset (Fin 12)), modeParticipation M_cl₁ s m ≠ 0 :=
    (participation_row_redistribution_of_blocked M_cl₁ s ({0, 1} : Finset (Fin 12)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> first | exact hs0 | exact hs1).2
  let M_open_r := Matrix.ModalDecomposition.ofRightModal V_open modes_open
    (witness_complexMat_eq.1 ▸ witness_eigen_eq) witnessRightModal_isUnit_det
  have hMr_V : M_open_r.rightModal = V_open := by simp [M_open_r]
  have hW2 := (witness_openLoop_leftModal_cols M_open_r hMr_V).2.2
  have hiff := alg1_leftModal_col_eq_iff plant.stateMat M_open_r (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) v_hat₁ (by rwa [hMr_V])
  have hmod_ne : modalVariables M_open_r v_hat₁ 2 ≠ 0 := by
    rw [show modalVariables M_open_r v_hat₁ 2 = witnessLeftVec2 ⬝ᵥ v_hat₁ from by
      rw [modalVariables_apply, ← hW2]; simp [dotProduct, Matrix.col_apply]]
    dsimp only [v_hat₁]; rw [hv₁_eq, dotProduct_add, dotProduct_add, dotProduct_smul,
      witnessRightModal_col, witnessLeftVec2, witnessChannelVec_dotProduct,
      witnessChannelVec_dotProduct, witnessChannelVec_dotProduct]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
    intro hz; have hre := congrArg Complex.re hz
    simp [dotProduct, Fin.sum_univ_four, witnessColChannel] at hre; norm_num at hre
  have hleft2 : M_cl₁.leftModal.col 2 ≠ M_open.leftModal.col 2 := fun heq ↦ hmod_ne (hiff.mp (by
    simpa [M_cl₁, V_hat₁, M_open, M_open_r, hMr_V] using heq)).1
  have hsum (i : Fin 3) : (∑ g : Fin 3, witnessQC g i * h₂ g) = ![5 / 3, 1 / 3, 1 / 3] i := by
    simpa [h₂, Fin.sum_univ_three] using witnessQC_col_sum i
  obtain ⟨_, hdet₂⟩ := witnessVHat_decomp_det h₂ (5 / 3) (1 / 3) (1 / 3) (by norm_num) (hsum 0)
    (hsum 1) (hsum 2)
  obtain ⟨hCL₂, hchar₂⟩ := witness_closedLoop_facts h₂ hdet₂
  let M_cl₂ := Matrix.ModalDecomposition.ofRightModal V_hat₂ modes_open hCL₂ hdet₂
  let M₁ : Matrix (Fin 12) (Fin 1) ℂ := Matrix.of fun r _ ↦ v_hat₂ r
  have hCM₁ : plant.outputMat.map Complex.ofReal * M₁ = 0 := by
    obtain ⟨hb0, _, hb2, _⟩ := witnessN₁_mulVec_block h₂
    have hv2 : v_hat₂ = N₁ *ᵥ h₂ := alg1AssignedEigenvector_def _ _
    have htie : tieLineIncidence3.map Complex.ofReal *ᵥ h₂ = 0 := by
      ext i; fin_cases i <;> simp [h₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ext r c; fin_cases c; simpa [M₁, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun
      (by rw [witness_outputMat_mulVec _ h₂ _ (fun g ↦ hv2 ▸ hb0 g) (fun g ↦ hv2 ▸ hb2 g),
        show heffronPhillipsWitnessK₁.map Complex.ofReal *ᵥ h₂ + (-(heffronPhillipsWitnessK₁.map
          Complex.ofReal - (2 : ℂ) • 1) *ᵥ h₂) = (2 : ℂ) • h₂ from by ext r; simp
          [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec], Matrix.mulVec_smul, htie,
        smul_zero] : plant.outputMat.map Complex.ofReal *ᵥ v_hat₂ = 0) r
  let w₂ : Fin 3 ⊕ Fin 1 → ℂ := Sum.elim h₂ ![-1]
  have hw₂ : obsKernelAugmented N₁ M₁ *ᵥ w₂ = 0 := by
    rw [obsKernelAugmented_mulVec_elim]; ext r
    simp [M₁, v_hat₂, alg1AssignedEigenvector_def, Matrix.mulVec, dotProduct]
  have hw₂_ext : alg2ExtractNullVec w₂ = h₂ := by ext k; simp [w₂]
  obtain ⟨hCv₂, hCstar₂, hoc0, hoc1, hr0, hr1, _, _⟩ :=
    alg2_blocks_observability plant.stateMat plant.inputMat plant.outputMat V_open modes_open
      (witness_complexMat_eq.1 ▸ witness_eigen_eq) witnessRightModal_isUnit_det (by decide)
      (by simp [modes_open, heffronPhillipsWitnessModes]; ring :
        modes_open 1 = star (modes_open 0)) N₁ N₂ witness_pencil_ker_real M₁
      hCM₁ w₂ hw₂ (by simpa [hw₂_ext] using hdet₂) witnessConjPerm (by decide) (by decide)
      (by decide) fun k _ _ ↦ witness_V_conj_all k
  rw [hw₂_ext, witness_complexMat_eq.2.2] at hCv₂ hCstar₂ hoc0 hoc1 hr0 hr1
  exact ⟨M_open, M_cl₁, M_cl₂, hMopen_V, Matrix.ModalDecomposition.ofRightModal_modes _ _ _ _,
    hdist, hpart_open.1, hpart_open.2.1, hpart_open.2.2.1, hpart_open.2.2.2, witness_openLoop_obs0,
    hdet₁, Matrix.ModalDecomposition.ofRightModal_rightModal _ _ _ _,
    Matrix.ModalDecomposition.ofRightModal_modes _ _ _ _, hchar₁, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    hspill 0 hp.1 hp.2.1, hspill 3 hp.2.2.1 hp.2.2.2, hleft2, hdet₂,
    Matrix.ModalDecomposition.ofRightModal_rightModal _ _ _ _,
    Matrix.ModalDecomposition.ofRightModal_modes _ _ _ _, hchar₂,
    by dsimp only [V_hat₂]; rw [surgicalRightModal_col_left]; exact hCv₂,
    by dsimp only [V_hat₂]; rw [surgicalRightModal_col_right _ (by decide)]; exact hCstar₂,
    hoc0, hoc1, Eq.mp (congrArg (fun X ↦ (Matrix.pbhObsMatrix X plant.complexOutputMat
      (modes_open 0)).rank < 12) (witness_map_closedLoop F₂)) hr0,
    Eq.mp (congrArg (fun X ↦ (Matrix.pbhObsMatrix X plant.complexOutputMat
      (modes_open 1)).rank < 12) (witness_map_closedLoop F₂)) hr1⟩

end PencilAndSynthesis

end Papers.arxiv_2504_04023

end
