module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_04023.SmallSignalDAE
public import Papers.arxiv_2504_04023.ParticipationBlocking

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Machine, Nine-Bus Heffron–Phillips Power Network Model

This module formalizes the analytical small-signal state-space model of the three-machine,
nine-bus Heffron–Phillips power system and its structural tie-line observability and kinematic
angle-speed blocking laws from `arXiv:2504.04023v1` under standard Lean axioms:

1. **State-space block structure**: state-block index equivalence `heffronPhillipsStateEquiv`
   (`Fin 4 × Fin 3 ≃ Fin 12`), block-entry constructor `heffronPhillipsBlockA`, state matrix
   `heffronPhillipsA`, input matrix `heffronPhillipsB`, tie-line incidence matrix
   `tieLineIncidence3`, net power deviation `netPowerDeviation`, intermediate power map
   `heffronPhillipsPowerMap`, tie-line output matrix `heffronPhillipsTieLineC`, and bundled
   `SmallSignalPlant` realization `heffronPhillipsPlant`.
2. **Tie-line Kirchhoff and rank laws**: cycle redundancy `tieLineIncidence3_kirchhoff_cycle`,
   common-mode kernel `tieLineIncidence3_mulVec_const_one`, exact rank
   `tieLineIncidence3_rank_eq_two`, and tie-line output rank bound
   `heffronPhillipsTieLineC_rank_le_two`.
3. **Kinematic angle-speed coupling**: `heffronPhillips_coupled_angle_speed_blocking` showing that
   in the Rosenbrock assignability pencil `[A - λ I₁₂  B]`, every assignable vector satisfies
   `ω₀ * v_{ω, g} = λ * v_{δ, g}`, so blocking a rotor angle forces zero rotor-speed
   participation whenever `ω₀ ≠ 0`.

## Main declarations

- `Papers.«arxiv-2504.04023».heffronPhillipsStateEquiv`,
  `Papers.«arxiv-2504.04023».heffronPhillipsBlockA`,
  `Papers.«arxiv-2504.04023».heffronPhillipsA`, `Papers.«arxiv-2504.04023».heffronPhillipsB`.
- `Papers.«arxiv-2504.04023».tieLineIncidence3`, `Papers.«arxiv-2504.04023».netPowerDeviation`,
  `Papers.«arxiv-2504.04023».heffronPhillipsPowerMap`,
  `Papers.«arxiv-2504.04023».heffronPhillipsTieLineC`,
  `Papers.«arxiv-2504.04023».heffronPhillipsPlant`.
- `Papers.«arxiv-2504.04023».tieLineIncidence3_kirchhoff_cycle`,
  `Papers.«arxiv-2504.04023».tieLineIncidence3_mulVec_const_one`,
  `Papers.«arxiv-2504.04023».tieLineIncidence3_rank_eq_two`,
  `Papers.«arxiv-2504.04023».heffronPhillipsTieLineC_rank_le_two`,
  `Papers.«arxiv-2504.04023».heffronPhillips_coupled_angle_speed_blocking`.

## Source correspondence

Formalizes Subsection V.A (`Case 1: 3 machine, 9 bus power system`, `main.tex` lines 425–484)
of `main.tex` (`arXiv:2504.04023v1`):
- State ordering $\Delta x = [\Delta\delta^{\mathsf{T}}, \Delta\omega^{\mathsf{T}},
  (\Delta E'_q)^{\mathsf{T}}, (\Delta E'_{fd})^{\mathsf{T}}]^{\mathsf{T}} \in \mathbb{R}^{12}$:
  `heffronPhillipsStateEquiv`.
- Block state-space matrices $\mathbf{A}, \mathbf{B}$ (`main.tex` lines 428–444):
  `heffronPhillipsBlockA`, `heffronPhillipsA`, `heffronPhillipsB`.
- Net power injection $\Delta P = \mathbf{K}_1 \Delta\delta + \mathbf{K}_2 \Delta E'_q$ and
  tie-line output $\mathbf{C} = \widetilde{\boldsymbol{C}} [\mathbf{K}_1 \;\; \mathbf{0} \;\;
  \mathbf{K}_2 \;\; \mathbf{0}]$ (`main.tex` lines 462–484): `tieLineIncidence3`,
  `netPowerDeviation`, `heffronPhillipsPowerMap`, `heffronPhillipsTieLineC`,
  `heffronPhillipsPlant`, and the Kirchhoff/rank/kinematic-coupling theorems.
-/

public section

namespace Papers.arxiv_2504_04023

open scoped Matrix

/-! ### 1. State Indexing and Block Matrix Constructors -/

section ModelDefinitions

/-- State-block index equivalence `Fin 4 × Fin 3 ≃ Fin 12` grouping the twelve states of the
three-machine Heffron–Phillips model into four three-machine blocks: rotor angles (`0`), rotor
speeds (`1`), $q$-axis transient EMFs (`2`), and field excitation voltages (`3`). -/
def heffronPhillipsStateEquiv : Fin 4 × Fin 3 ≃ Fin 12 where
  toFun p := ⟨p.1.1 * 3 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
  left_inv p := by ext <;> simp; omega
  right_inv k := by ext; simp; omega

/-- Definitional unfolding lemma for `heffronPhillipsStateEquiv`. -/
theorem heffronPhillipsStateEquiv_def :
    heffronPhillipsStateEquiv =
      { toFun := fun p : Fin 4 × Fin 3 ↦ ⟨p.1.1 * 3 + p.2.1, by omega⟩
        invFun := fun k : Fin 12 ↦ (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
        left_inv := fun p ↦ by ext <;> simp; omega
        right_inv := fun k ↦ by ext; simp; omega } := by rfl

/-- Natural-number index evaluation of `heffronPhillipsStateEquiv (b, g)`. -/
@[simp, grind =]
theorem heffronPhillipsStateEquiv_val (b : Fin 4) (g : Fin 3) :
    (heffronPhillipsStateEquiv (b, g) : ℕ) = b.1 * 3 + g.1 := by rfl

/-- Round-trip inverse evaluation of `heffronPhillipsStateEquiv` on a grouped pair `(b, g)`. -/
@[grind =]
theorem heffronPhillipsStateEquiv_symm_pair (b : Fin 4) (g : Fin 3) :
    heffronPhillipsStateEquiv.symm (heffronPhillipsStateEquiv (b, g)) = (b, g) := by
  exact Equiv.symm_apply_apply heffronPhillipsStateEquiv (b, g)

private theorem sum_fin12_eq_sum_block {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i = ∑ b : Fin 4, ∑ g : Fin 3, f (heffronPhillipsStateEquiv (b, g)) := by
  rw [Fintype.sum_equiv heffronPhillipsStateEquiv.symm _
    (fun p ↦ f (heffronPhillipsStateEquiv p)) (fun x ↦ by simp)]
  exact Fintype.sum_prod_type _

/-- Block-entry table `(b₁, b₂) ↦ M_{b₁, b₂} ∈ M_3(ℝ)` for the $4 \times 4$ block structure of
the three-machine Heffron–Phillips state matrix. -/
def heffronPhillipsBlockA (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0, 1 => ω₀ • 1
  | 1, 0 => -M_inv * K₁
  | 1, 1 => -M_inv * D
  | 1, 2 => -M_inv * K₂
  | 2, 0 => -Td0_inv * K₄
  | 2, 2 => -Td0_inv * K₃
  | 2, 3 => Td0_inv
  | 3, 0 => -TA_inv * K₅ * KA
  | 3, 2 => -TA_inv * K₅ * KA
  | 3, 3 => -TA_inv
  | _, _ => 0

/-- Definitional block-table characterization of `heffronPhillipsBlockA`. -/
theorem heffronPhillipsBlockA_def (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ)
    (b₁ b₂ : Fin 4) :
    heffronPhillipsBlockA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA b₁ b₂ =
      if b₁ = 0 ∧ b₂ = 1 then ω₀ • 1
      else if b₁ = 1 ∧ b₂ = 0 then -M_inv * K₁
      else if b₁ = 1 ∧ b₂ = 1 then -M_inv * D
      else if b₁ = 1 ∧ b₂ = 2 then -M_inv * K₂
      else if b₁ = 2 ∧ b₂ = 0 then -Td0_inv * K₄
      else if b₁ = 2 ∧ b₂ = 2 then -Td0_inv * K₃
      else if b₁ = 2 ∧ b₂ = 3 then Td0_inv
      else if b₁ = 3 ∧ b₂ = 0 then -TA_inv * K₅ * KA
      else if b₁ = 3 ∧ b₂ = 2 then -TA_inv * K₅ * KA
      else if b₁ = 3 ∧ b₂ = 3 then -TA_inv
      else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> rfl

/-- State matrix $\mathbf{A} \in \mathbb{R}^{12 \times 12}$ of the three-machine, nine-bus
Heffron–Phillips linearized power system model. -/
def heffronPhillipsA (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun r c ↦
    let br := heffronPhillipsStateEquiv.symm r
    let bc := heffronPhillipsStateEquiv.symm c
    heffronPhillipsBlockA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA br.1 bc.1 br.2 bc.2

/-- Definitional unfolding lemma for `heffronPhillipsA`. -/
theorem heffronPhillipsA_def (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA =
      Matrix.of fun r c ↦
        let br := heffronPhillipsStateEquiv.symm r
        let bc := heffronPhillipsStateEquiv.symm c
        heffronPhillipsBlockA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA br.1 bc.1 br.2 bc.2 := by
  rfl

/-- Blockwise evaluation of `heffronPhillipsA` at grouped state indices `(b₁, g₁)` and `(b₂, g₂)`.
-/
@[simp, grind =]
theorem heffronPhillipsA_block (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ)
    (b₁ b₂ : Fin 4) (g₁ g₂ : Fin 3) :
    heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA
      (heffronPhillipsStateEquiv (b₁, g₁)) (heffronPhillipsStateEquiv (b₂, g₂)) =
      heffronPhillipsBlockA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA b₁ b₂ g₁ g₂ := by
  rw [heffronPhillipsA_def, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Input matrix $\mathbf{B} = [\mathbf{0}; \mathbf{0}; \mathbf{0}; \mathbf{T}_A^{-1}
\mathbf{K}_A] \in \mathbb{R}^{12 \times 3}$ of the three-machine Heffron–Phillips model. -/
def heffronPhillipsB (TA_inv KA : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 12) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    let br := heffronPhillipsStateEquiv.symm r
    if br.1 = 3 then (TA_inv * KA) br.2 c else 0

/-- Definitional unfolding lemma for `heffronPhillipsB`. -/
theorem heffronPhillipsB_def (TA_inv KA : Matrix (Fin 3) (Fin 3) ℝ) :
    heffronPhillipsB TA_inv KA =
      Matrix.of fun r c ↦
        let br := heffronPhillipsStateEquiv.symm r
        if br.1 = 3 then (TA_inv * KA) br.2 c else 0 := by rfl

/-- Blockwise evaluation of `heffronPhillipsB` at grouped state index `(b, g)` and input `c`. -/
@[simp, grind =]
theorem heffronPhillipsB_block (TA_inv KA : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 4) (g c : Fin 3) :
    heffronPhillipsB TA_inv KA (heffronPhillipsStateEquiv (b, g)) c =
      if b = 3 then (TA_inv * KA) g c else 0 := by
  rw [heffronPhillipsB_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Tie-line power flow incidence matrix $\widetilde{\boldsymbol{C}} \in \mathbb{R}^{3 \times 3}$
measuring pairwise differences $(P_{12}, P_{13}, P_{23}) = (\Delta P_1 - \Delta P_2,
\Delta P_1 - \Delta P_3, \Delta P_2 - \Delta P_3)$. -/
def tieLineIncidence3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, 0], ![1, 0, -1], ![0, 1, -1]]

/-- Definitional unfolding lemma for `tieLineIncidence3`. -/
theorem tieLineIncidence3_def :
    tieLineIncidence3 = Matrix.of ![![1, -1, 0], ![1, 0, -1], ![0, 1, -1]] := by rfl

/-- Entrywise evaluation of `tieLineIncidence3`. -/
@[simp, grind =]
theorem tieLineIncidence3_apply (r c : Fin 3) :
    tieLineIncidence3 r c = ![![(1 : ℝ), -1, 0], ![1, 0, -1], ![0, 1, -1]] r c := by rfl

/-- Net electrical power injection deviation $\Delta P = \mathbf{K}_1 \Delta\delta +
\mathbf{K}_2 \Delta E'_q \in \mathbb{R}^3$ across the three generators. -/
def netPowerDeviation (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) (dδ dEq : Fin 3 → ℝ) : Fin 3 → ℝ :=
  K₁ *ᵥ dδ + K₂ *ᵥ dEq

/-- Definitional unfolding lemma for `netPowerDeviation`. -/
theorem netPowerDeviation_def (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) (dδ dEq : Fin 3 → ℝ) :
    netPowerDeviation K₁ K₂ dδ dEq = K₁ *ᵥ dδ + K₂ *ᵥ dEq := by rfl

/-- Coordinatewise evaluation of `netPowerDeviation`. -/
@[simp, grind =]
theorem netPowerDeviation_apply (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (dδ dEq : Fin 3 → ℝ) (g : Fin 3) :
    netPowerDeviation K₁ K₂ dδ dEq g = (K₁ *ᵥ dδ) g + (K₂ *ᵥ dEq) g := by rfl

/-- Intermediate generator power-injection output matrix
$[\mathbf{K}_1 \;\; \mathbf{0} \;\; \mathbf{K}_2 \;\; \mathbf{0}] \in \mathbb{R}^{3 \times 12}$
mapping the twelve-dimensional Heffron–Phillips state vector to $\Delta P \in \mathbb{R}^3$. -/
def heffronPhillipsPowerMap (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 12) ℝ :=
  Matrix.of fun r c ↦
    let bc := heffronPhillipsStateEquiv.symm c
    if bc.1 = 0 then K₁ r bc.2 else if bc.1 = 2 then K₂ r bc.2 else 0

/-- Definitional unfolding lemma for `heffronPhillipsPowerMap`. -/
theorem heffronPhillipsPowerMap_def (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    heffronPhillipsPowerMap K₁ K₂ =
      Matrix.of fun r c ↦
        let bc := heffronPhillipsStateEquiv.symm c
        if bc.1 = 0 then K₁ r bc.2 else if bc.1 = 2 then K₂ r bc.2 else 0 := by rfl

/-- Blockwise evaluation of `heffronPhillipsPowerMap`. -/
@[simp, grind =]
theorem heffronPhillipsPowerMap_block (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin 3) (b : Fin 4) (g : Fin 3) :
    heffronPhillipsPowerMap K₁ K₂ r (heffronPhillipsStateEquiv (b, g)) =
      if b = 0 then K₁ r g else if b = 2 then K₂ r g else 0 := by
  rw [heffronPhillipsPowerMap_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Tie-line power flow output matrix
$\mathbf{C} = \widetilde{\boldsymbol{C}}[\mathbf{K}_1 \;\; \mathbf{0} \;\; \mathbf{K}_2 \;\;
\mathbf{0}] \in \mathbb{R}^{3 \times 12}$ of the three-machine Heffron–Phillips model. -/
def heffronPhillipsTieLineC (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 12) ℝ :=
  tieLineIncidence3 * heffronPhillipsPowerMap K₁ K₂

/-- Definitional unfolding lemma for `heffronPhillipsTieLineC`. -/
theorem heffronPhillipsTieLineC_def (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    heffronPhillipsTieLineC K₁ K₂ = tieLineIncidence3 * heffronPhillipsPowerMap K₁ K₂ := by rfl

/-- Action of `heffronPhillipsPowerMap K₁ K₂` on a state vector `x : Fin 12 → ℝ` equals
`netPowerDeviation` applied to the rotor-angle and $q$-axis transient EMF state blocks. -/
theorem heffronPhillipsPowerMap_mulVec (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 12 → ℝ) :
    heffronPhillipsPowerMap K₁ K₂ *ᵥ x =
      netPowerDeviation K₁ K₂
        (fun g ↦ x (heffronPhillipsStateEquiv (0, g)))
        (fun g ↦ x (heffronPhillipsStateEquiv (2, g))) := by
  ext r
  rw [Matrix.mulVec, dotProduct, sum_fin12_eq_sum_block, Fin.sum_univ_four]
  simp [Matrix.mulVec, dotProduct]

/-- Action of `heffronPhillipsTieLineC K₁ K₂` on a state vector `x : Fin 12 → ℝ` yields the
tie-line power flows `tieLineIncidence3 *ᵥ netPowerDeviation K₁ K₂ dδ dEq`. -/
theorem heffronPhillipsTieLineC_mulVec (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 12 → ℝ) :
    heffronPhillipsTieLineC K₁ K₂ *ᵥ x =
      tieLineIncidence3 *ᵥ netPowerDeviation K₁ K₂
        (fun g ↦ x (heffronPhillipsStateEquiv (0, g)))
        (fun g ↦ x (heffronPhillipsStateEquiv (2, g))) := by
  rw [heffronPhillipsTieLineC_def, ← Matrix.mulVec_mulVec, heffronPhillipsPowerMap_mulVec]

/-- Bundled small-signal state-space plant $(\mathbf{A}, \mathbf{B}, \mathbf{C})$ of the
three-machine, nine-bus Heffron–Phillips power network model. -/
def heffronPhillipsPlant (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    SmallSignalPlant (Fin 12) (Fin 3) (Fin 3) where
  stateMat := heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA
  inputMat := heffronPhillipsB TA_inv KA
  outputMat := heffronPhillipsTieLineC K₁ K₂

/-- Definitional record expression for `heffronPhillipsPlant`. -/
theorem heffronPhillipsPlant_def (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    heffronPhillipsPlant ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA =
      ⟨heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA,
       heffronPhillipsB TA_inv KA, heffronPhillipsTieLineC K₁ K₂⟩ := by rfl

/-- State matrix of `heffronPhillipsPlant` equals `heffronPhillipsA`. -/
@[simp, grind =]
theorem heffronPhillipsPlant_stateMat (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    (heffronPhillipsPlant ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA).stateMat =
      heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA := by rfl

/-- Input matrix of `heffronPhillipsPlant` equals `heffronPhillipsB`. -/
@[simp, grind =]
theorem heffronPhillipsPlant_inputMat (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    (heffronPhillipsPlant ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA).inputMat =
      heffronPhillipsB TA_inv KA := by rfl

/-- Output matrix of `heffronPhillipsPlant` equals `heffronPhillipsTieLineC`. -/
@[simp, grind =]
theorem heffronPhillipsPlant_outputMat (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ) :
    (heffronPhillipsPlant ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA).outputMat =
      heffronPhillipsTieLineC K₁ K₂ := by rfl

end ModelDefinitions

/-! ### 2. Tie-Line Rank Laws and Kinematic Angle-Speed Coupling -/

section StructuralLaws

/-- Kirchhoff cycle identity for the three-machine tie-line incidence matrix: row `1` ($P_{13}$)
equals row `0` ($P_{12}$) plus row `2` ($P_{23}$). -/
theorem tieLineIncidence3_kirchhoff_cycle :
    tieLineIncidence3.row 1 = tieLineIncidence3.row 0 + tieLineIncidence3.row 2 := by
  ext c; fin_cases c <;> simp

/-- Common-mode power shifts lie in the kernel of `tieLineIncidence3`:
$\widetilde{\boldsymbol{C}} [1, 1, 1]^{\mathsf{T}} = \mathbf{0}$. -/
theorem tieLineIncidence3_mulVec_const_one :
    tieLineIncidence3 *ᵥ (fun _ ↦ 1) = 0 := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem rank_map_tieLineIncidence3 {𝕜 : Type*} [Field 𝕜] (f : ℝ →+* 𝕜) :
    (tieLineIncidence3.map f).rank = 2 := by
  let b₀ : Fin 3 → 𝕜 := ![1, 1, 0]
  let b₁ : Fin 3 → 𝕜 := ![0, 1, 1]
  have hrange : LinearMap.range (tieLineIncidence3.map f).mulVecLin =
      Submodule.span 𝕜 (Set.range ![b₀, b₁]) := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have hy : (tieLineIncidence3.map f) *ᵥ v = (v 0 - v 1) • b₀ + (v 1 - v 2) • b₁ := by
        ext r; fin_cases r <;>
          simp [b₀, b₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_neg, map_one,
            map_zero] <;> ring
      rw [Matrix.mulVecLin_apply, hy]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨i, rfl⟩
      fin_cases i
      · refine ⟨![1, 0, 0], ?_⟩
        ext r; fin_cases r <;>
          simp [b₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_neg, map_one, map_zero]
      · refine ⟨![0, 0, -1], ?_⟩
        ext r; fin_cases r <;>
          simp [b₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_neg, map_one, map_zero]
  have hli : LinearIndependent 𝕜 ![b₀, b₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by simpa [b₀, b₁, Fin.sum_univ_two] using congrFun hc 0
    have h2 : c 1 = 0 := by simpa [b₀, b₁, Fin.sum_univ_two] using congrFun hc 2
    intro i; fin_cases i
    · exact h0
    · exact h2
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Both the real tie-line incidence matrix `tieLineIncidence3` and its complexification have
rank `2`. -/
theorem tieLineIncidence3_rank_eq_two :
    (tieLineIncidence3.map Complex.ofReal).rank = 2 ∧ tieLineIncidence3.rank = 2 := by
  have hid : tieLineIncidence3.map (RingHom.id ℝ) = tieLineIncidence3 := by ext i j; rfl
  refine ⟨rank_map_tieLineIncidence3 (algebraMap ℝ ℂ), ?_⟩
  rw [← hid]; exact rank_map_tieLineIncidence3 (RingHom.id ℝ)

/-- Rank bound on the three-machine tie-line output matrix: both `heffronPhillipsTieLineC K₁ K₂`
and its complexification have rank at most `2 < 3 = Fintype.card (Fin 3)`. -/
theorem heffronPhillipsTieLineC_rank_le_two (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    (heffronPhillipsTieLineC K₁ K₂).rank ≤ 2 ∧
      ((heffronPhillipsTieLineC K₁ K₂).map Complex.ofReal).rank ≤ 2 ∧
      ((heffronPhillipsTieLineC K₁ K₂).map Complex.ofReal).rank < Fintype.card (Fin 3) := by
  have hreal : (heffronPhillipsTieLineC K₁ K₂).rank ≤ 2 := by
    rw [heffronPhillipsTieLineC_def]
    exact (Matrix.rank_mul_le_left tieLineIncidence3 (heffronPhillipsPowerMap K₁ K₂)).trans
      tieLineIncidence3_rank_eq_two.2.le
  have hcomplex : ((heffronPhillipsTieLineC K₁ K₂).map Complex.ofReal).rank ≤ 2 := by
    have hmap : (heffronPhillipsTieLineC K₁ K₂).map Complex.ofReal =
        tieLineIncidence3.map Complex.ofReal *
          (heffronPhillipsPowerMap K₁ K₂).map Complex.ofReal := by
      ext r c; simp [heffronPhillipsTieLineC_def, Matrix.mul_apply]
    rw [hmap]
    exact (Matrix.rank_mul_le_left (tieLineIncidence3.map Complex.ofReal)
      ((heffronPhillipsPowerMap K₁ K₂).map Complex.ofReal)).trans
      tieLineIncidence3_rank_eq_two.1.le
  exact ⟨hreal, hcomplex, lt_of_le_of_lt hcomplex (by decide)⟩

/-- Coupled rotor-angle and rotor-speed kinematic constraint in the Heffron–Phillips assignability
pencil: for every $\lambda \in \mathbb{C}$ and assignable pair $(v, z)$ solving
$[\mathbf{A} - \lambda \mathbf{I}_{12} \;\; \mathbf{B}] [v; z] = \mathbf{0}$,
$\omega_0 v_{\omega, g} = \lambda v_{\delta, g}$ for all $g \in \{0, 1, 2\}$; in particular,
whenever $\omega_0 \neq 0$, blocking rotor angle $v_{\delta, g} = 0$ automatically forces
$v_{\omega, g} = 0$. -/
theorem heffronPhillips_coupled_angle_speed_blocking (ω₀ : ℝ)
    (M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : ℂ) (v : Fin 12 → ℂ) (z : Fin 3 → ℂ)
    (hker : assignabilityPencil
      (heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA)
      (heffronPhillipsB TA_inv KA) lam *ᵥ Sum.elim v z = 0) :
    (∀ g : Fin 3,
      (ω₀ : ℂ) * v (heffronPhillipsStateEquiv (1, g)) =
        lam * v (heffronPhillipsStateEquiv (0, g))) ∧
    (ω₀ ≠ 0 → ∀ g : Fin 3,
      v (heffronPhillipsStateEquiv (0, g)) = 0 →
        v (heffronPhillipsStateEquiv (1, g)) = 0) := by
  have heq : ∀ g : Fin 3,
      (ω₀ : ℂ) * v (heffronPhillipsStateEquiv (1, g)) =
        lam * v (heffronPhillipsStateEquiv (0, g)) := by
    intro g
    have hr := congrFun hker (heffronPhillipsStateEquiv (0, g))
    rw [assignabilityPencil_mulVec_elim, Pi.add_apply, Pi.zero_apply] at hr
    have hB : ((heffronPhillipsB TA_inv KA).map Complex.ofReal *ᵥ z)
        (heffronPhillipsStateEquiv (0, g)) = 0 := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp
    have hAv : ((heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA).map
        Complex.ofReal *ᵥ v) (heffronPhillipsStateEquiv (0, g)) =
        (ω₀ : ℂ) * v (heffronPhillipsStateEquiv (1, g)) := by
      rw [Matrix.mulVec, dotProduct, sum_fin12_eq_sum_block, Fin.sum_univ_four]
      fin_cases g <;> simp [heffronPhillipsBlockA_def, Matrix.one_apply, Fin.sum_univ_three]
    have hsub : (((heffronPhillipsA ω₀ M_inv K₁ D K₂ Td0_inv K₄ K₃ TA_inv K₅ KA).map
        Complex.ofReal - lam • 1) *ᵥ v) (heffronPhillipsStateEquiv (0, g)) =
        (ω₀ : ℂ) * v (heffronPhillipsStateEquiv (1, g)) -
          lam * v (heffronPhillipsStateEquiv (0, g)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hAv]
    rw [hsub, hB, add_zero, sub_eq_zero] at hr; exact hr
  refine ⟨heq, fun hω g hv0 ↦ ?_⟩
  have hg := heq g; rw [hv0, mul_zero] at hg
  exact (mul_eq_zero.mp hg).resolve_left (Complex.ofReal_ne_zero.mpr hω)

end StructuralLaws

end Papers.arxiv_2504_04023

end
