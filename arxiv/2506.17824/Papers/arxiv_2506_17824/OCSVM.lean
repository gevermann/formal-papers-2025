module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Cultice, Md. Saif Hassan Onim,
   Annarita Giani, Himanshu Thapliyal, "Quantum-Hybrid Support Vector Machines for Anomaly
   Detection in Industrial Control Systems", arXiv:2506.17824, https://arxiv.org/abs/2506.17824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_17824.QuantumKernel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# One-Class Support Vector Machine Duality and Quantum-Hybrid Bridge

Formalizes the One-Class Support Vector Machine (OCSVM) primal problem, dual problem, decision
function, and outlier-control properties from Section IV-C (Equations (4)–(7), `main.tex:647-671`)
of Cultice, Onim, Giani, and Thapliyal (`arXiv:2506.17824`).

## Main definitions

- `gramMatrix`: real inner-product Gram matrix `K i j = ⟪φ i, φ j⟫_ℝ`.
- `ocsvmPrimalObjective`: OCSVM primal objective
  `(1 / 2) ‖w‖² + (1 / (ν n)) ∑ᵢ ζᵢ - ρ` (Equation (4), `main.tex:654`).
- `OcsvmLiteralPrimalFeasible`: literal constraint from Equation (5) (`main.tex:659`) with
  reversed inequality `⟪w, φ i⟫ ≤ ρ - ζ i` and `0 < ζ i`.
- `OcsvmPrimalFeasible`: standard Schölkopf et al. OCSVM primal constraint
  `ρ - ζ i ≤ ⟪w, φ i⟫` and `0 ≤ ζ i`.
- `ocsvmDecision`: hyperplane decision function `f(z) = ⟪w, z⟫ - ρ` (Equation (6),
  `main.tex:663`).
- `ocsvmDualObjective` and `OcsvmDualFeasible`: dual objective
  `-(1 / 2) ∑ᵢ ∑ⱼ αᵢ αⱼ K i j` and box-simplex constraint `0 ≤ αᵢ ≤ 1 / (ν n)`, `∑ᵢ αᵢ = 1`
  (Equation (7), `main.tex:668-670`).

## Main results

- `ocsvm_literal_primal_unbounded_below` and `ocsvm_literal_primal_no_minimizer`: formal
  disproof showing the literal Equation (5) constraint (`main.tex:659`) makes the primal
  unbounded below for every nonempty dataset and every `ν > 0`.
- `ocsvmDualFeasible_nonempty_iff`: the dual feasible set is nonempty iff `ν ≤ 1`.
- `ocsvm_primal_sub_dual_eq`, `ocsvm_weak_duality`, and `ocsvm_duality_gap_eq_zero_iff`:
  exact Hilbert-space duality gap identity, weak duality, and KKT / Representer characterization.
- `ocsvmDecision_eq_kernel_expansion`: kernelized decision expansion
  `f(z) = ∑ᵢ αᵢ ⟪φ i, z⟫ - ρ`.
- `ocsvm_exists_dual_maximizer` and `ocsvm_strong_duality`: existence of primal and dual optima
  with zero duality gap and Representer formula on any real inner product space.
- `ocsvm_outlier_fraction_le_nu` and `ocsvm_support_vector_fraction_ge_nu`: sharp `ν`-bounds
  controlling outlier and support-vector fractions (`main.tex:665`).
- `ocsvm_strong_duality_of_posSemidef`, `qsvm_fidelity_strong_duality`, and
  `qsvm_expPost_fidelity_strong_duality`: Gram-realization strong duality for any positive
  semidefinite kernel matrix, specialized to the quantum fidelity kernel and exponentiated
  post-processed quantum fidelity kernel (`main.tex:490, 613, 670`).
-/

namespace Papers.arxiv_2506_17824

public section

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real Gram matrix `K i j = ⟪φ i, φ j⟫_ℝ` induced by a feature map `φ : ι → E`
(`main.tex:666`). -/
noncomputable def gramMatrix {ι : Type*} (φ : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ inner ℝ (φ i) (φ j)

@[simp]
theorem gramMatrix_apply {ι : Type*} (φ : ι → E) (i j : ι) :
    gramMatrix φ i j = inner ℝ (φ i) (φ j) := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- OCSVM primal objective `(1 / 2) ‖w‖² + (1 / (ν n)) ∑ᵢ ζᵢ - ρ` (Equation (4),
`main.tex:654`, using the paper's outlier parameter `ν` from `main.tex:665, 670`). -/
noncomputable def ocsvmPrimalObjective (ν : ℝ) (w : E) (ρ : ℝ) (ζ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / (ν * (Fintype.card ι : ℝ))) * ∑ i : ι, ζ i - ρ

omit [InnerProductSpace ℝ E] in
/-- Zero-slack evaluation of the OCSVM primal objective:
`ocsvmPrimalObjective ν w ρ 0 = (1 / 2) ‖w‖² - ρ`. -/
@[simp]
theorem ocsvmPrimalObjective_zero_slack (ν : ℝ) (w : E) (ρ : ℝ) :
    ocsvmPrimalObjective ν w ρ (0 : ι → ℝ) = (1 / 2 : ℝ) * ‖w‖ ^ 2 - ρ := by
  unfold ocsvmPrimalObjective
  simp

/-- Literal OCSVM primal constraint as printed in Equation (5) (`main.tex:659`):
`⟪w, φ i⟫ ≤ ρ - ζ i` with `0 < ζ i`. -/
structure OcsvmLiteralPrimalFeasible (φ : ι → E) (w : E) (ρ : ℝ) (ζ : ι → ℝ) : Prop where
  /-- Literal reversed margin inequality from `main.tex:659`. -/
  margin_le : ∀ i : ι, inner ℝ w (φ i) ≤ ρ - ζ i
  /-- Strict positivity of slack variables from `main.tex:659`. -/
  slack_pos : ∀ i : ι, 0 < ζ i

/-- Repaired standard OCSVM primal constraint (Schölkopf et al. 2001):
`ρ - ζ i ≤ ⟪w, φ i⟫` and `0 ≤ ζ i`. -/
structure OcsvmPrimalFeasible (φ : ι → E) (w : E) (ρ : ℝ) (ζ : ι → ℝ) : Prop where
  /-- Soft-margin hyperplane inequality `⟪w, φ i⟫ ≥ ρ - ζ i`. -/
  margin_ge : ∀ i : ι, ρ - ζ i ≤ inner ℝ w (φ i)
  /-- Nonnegativity of slack variables `ζ i ≥ 0`. -/
  slack_nonneg : ∀ i : ι, 0 ≤ ζ i

/-- OCSVM hyperplane decision function `f(z) = ⟪w, z⟫ - ρ` (Equation (6), `main.tex:663`). -/
noncomputable def ocsvmDecision (w : E) (ρ : ℝ) (z : E) : ℝ :=
  inner ℝ w z - ρ

/-- OCSVM dual objective `-(1 / 2) ∑ᵢ ∑ⱼ αᵢ αⱼ K i j` (Equation (7), `main.tex:668`). -/
noncomputable def ocsvmDualObjective (K : Matrix ι ι ℝ) (α : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, α i * α j * K i j

/-- OCSVM dual feasible box-simplex: `0 ≤ αᵢ ≤ 1 / (ν n)` and `∑ᵢ αᵢ = 1` (`main.tex:670`). -/
structure OcsvmDualFeasible (ν : ℝ) (α : ι → ℝ) : Prop where
  /-- Lower box bound `0 ≤ αᵢ`. -/
  nonneg : ∀ i : ι, 0 ≤ α i
  /-- Upper box bound `αᵢ ≤ 1 / (ν n)`. -/
  le_inv : ∀ i : ι, α i ≤ 1 / (ν * (Fintype.card ι : ℝ))
  /-- Unit simplex constraint `∑ᵢ αᵢ = 1`. -/
  sum_eq_one : ∑ i : ι, α i = 1

end Definitions

section LiteralConstraintDisproof

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Source formalization note disproof (`main.tex:654-659`): with the literal reversed inequality
`⟪w, φ i⟫ ≤ ρ - ζ i` and `ζ i > 0` printed in Equation (5), the OCSVM primal objective is
unbounded below for every nonempty dataset `φ` and every `ν > 0`. -/
theorem ocsvm_literal_primal_unbounded_below (φ : ι → E) {ν : ℝ} (hν : 0 < ν) (M : ℝ) :
    ∃ (w : E) (ρ : ℝ) (ζ : ι → ℝ),
      OcsvmLiteralPrimalFeasible φ w ρ ζ ∧ ocsvmPrimalObjective ν w ρ ζ < M := by
  let ρ₀ : ℝ := max 1 (1 / ν - M + 1)
  refine ⟨0, ρ₀, fun _ ↦ 1, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num⟩
    rw [inner_zero_left]
    have hρ1 : (1 : ℝ) ≤ ρ₀ := le_max_left _ _
    linarith
  · unfold ocsvmPrimalObjective
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hν0 : ν ≠ 0 := ne_of_gt hν
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsimp : 1 / (ν * (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) = 1 / ν := by
      field_simp [hν0, hcard]
    rw [hsimp]
    have hρM : 1 / ν - M + 1 ≤ ρ₀ := le_max_right _ _
    linarith

/-- Consequently, the literal Equation (5) primal problem (`main.tex:659`) admits no global
minimizer for any nonempty dataset `φ` and any `ν > 0`. -/
theorem ocsvm_literal_primal_no_minimizer (φ : ι → E) {ν : ℝ} (hν : 0 < ν) :
    ¬ ∃ (w : E) (ρ : ℝ) (ζ : ι → ℝ),
        OcsvmLiteralPrimalFeasible φ w ρ ζ ∧
        ∀ (w' : E) (ρ' : ℝ) (ζ' : ι → ℝ),
          OcsvmLiteralPrimalFeasible φ w' ρ' ζ' →
          ocsvmPrimalObjective ν w ρ ζ ≤ ocsvmPrimalObjective ν w' ρ' ζ' := by
  rintro ⟨w, ρ, ζ, _, hmin⟩
  obtain ⟨w', ρ', ζ', hfeas', hlt⟩ :=
    ocsvm_literal_primal_unbounded_below φ hν (ocsvmPrimalObjective ν w ρ ζ)
  exact not_lt_of_ge (hmin w' ρ' ζ' hfeas') hlt

end LiteralConstraintDisproof

section DualityTheory

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nonempty finite dataset with `ν > 0`, the OCSVM dual feasible set is nonempty iff
`ν ≤ 1`. -/
theorem ocsvmDualFeasible_nonempty_iff [Nonempty ι] {ν : ℝ} (hν : 0 < ν) :
    (∃ α : ι → ℝ, OcsvmDualFeasible ν α) ↔ ν ≤ 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard0 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hν0 : ν ≠ 0 := ne_of_gt hν
  constructor
  · rintro ⟨α, hα⟩
    have hsum : (1 : ℝ) ≤ ∑ _i : ι, (1 / (ν * (Fintype.card ι : ℝ))) := by
      calc (1 : ℝ) = ∑ i : ι, α i := hα.sum_eq_one.symm
        _ ≤ ∑ _i : ι, (1 / (ν * (Fintype.card ι : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hα.le_inv i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hmul : (Fintype.card ι : ℝ) * (1 / (ν * (Fintype.card ι : ℝ))) = 1 / ν := by
      field_simp [hν0, hcard0]
    rw [hmul, le_div_iff₀ hν, one_mul] at hsum
    exact hsum
  · intro hν1
    refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, ?_, ?_, ?_⟩
    · intro _
      exact inv_nonneg.mpr (le_of_lt hcard_pos)
    · intro _
      rw [one_div, inv_le_inv₀ hcard_pos (mul_pos hν hcard_pos)]
      nlinarith
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard0]

/-- Norm-squared formula for the OCSVM dual objective on a Gram matrix:
`ocsvmDualObjective (gramMatrix φ) α = -(1 / 2) ‖∑ᵢ αᵢ φᵢ‖²`. -/
theorem ocsvmDualObjective_gramMatrix_eq (φ : ι → E) (α : ι → ℝ) :
    ocsvmDualObjective (gramMatrix φ) α = -(1 / 2 : ℝ) * ‖∑ i : ι, α i • φ i‖ ^ 2 := by
  unfold ocsvmDualObjective
  congr 1
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, gramMatrix_apply]
  ring

/-- Exact Hilbert-space primal-dual gap decomposition for OCSVM: for any `α` with `∑ᵢ αᵢ = 1`,
the gap equals `(1 / 2) ‖w - ∑ᵢ αᵢ φᵢ‖² + ∑ᵢ αᵢ (⟪w, φᵢ⟫ - ρ + ζᵢ) + ∑ᵢ (1 / (ν n) - αᵢ) ζᵢ`. -/
theorem ocsvm_primal_sub_dual_eq (φ : ι → E) (ν : ℝ) (w : E) (ρ : ℝ) (ζ : ι → ℝ)
    {α : ι → ℝ} (hsum : ∑ i : ι, α i = 1) :
    ocsvmPrimalObjective ν w ρ ζ - ocsvmDualObjective (gramMatrix φ) α =
      (1 / 2 : ℝ) * ‖w - ∑ i : ι, α i • φ i‖ ^ 2 +
        ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) +
        ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i := by
  rw [ocsvmDualObjective_gramMatrix_eq]
  unfold ocsvmPrimalObjective
  set u : E := ∑ i : ι, α i • φ i
  have hnorm : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w u + ‖u‖ ^ 2 := norm_sub_sq_real w u
  have hinner : inner ℝ w u = ∑ i : ι, α i * inner ℝ w (φ i) := by
    simp only [u, inner_sum, inner_smul_right]
  have hsum1 :
      ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) =
        (∑ i : ι, α i * inner ℝ w (φ i)) - ρ + ∑ i : ι, α i * ζ i := by
    have hpt : ∀ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) =
        α i * inner ℝ w (φ i) - α i * ρ + α i * ζ i := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hsum2 :
      ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i =
        (1 / (ν * (Fintype.card ι : ℝ))) * (∑ i : ι, ζ i) - ∑ i : ι, α i * ζ i := by
    have hpt : ∀ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i =
        (1 / (ν * (Fintype.card ι : ℝ))) * ζ i - α i * ζ i := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hnorm, hinner, hsum1, hsum2]
  ring

/-- Weak duality for OCSVM: every dual-feasible objective value is bounded above by every
primal-feasible objective value (`main.tex:654-670`). -/
theorem ocsvm_weak_duality (φ : ι → E) (ν : ℝ) {w : E} {ρ : ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (hp : OcsvmPrimalFeasible φ w ρ ζ) (hd : OcsvmDualFeasible ν α) :
    ocsvmDualObjective (gramMatrix φ) α ≤ ocsvmPrimalObjective ν w ρ ζ := by
  have hgap := ocsvm_primal_sub_dual_eq φ ν w ρ ζ hd.sum_eq_one
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w - ∑ i : ι, α i • φ i‖ ^ 2 := by positivity
  have h2 : 0 ≤ ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.nonneg i) (by linarith [hp.margin_ge i])
  have h3 : 0 ≤ ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hd.le_inv i)) (hp.slack_nonneg i)
  linarith

/-- KKT / Representer characterization of zero duality gap for OCSVM: a primal-feasible `(w, ρ, ζ)`
and dual-feasible `α` achieve equal primal and dual objectives iff the Representer formula
`w = ∑ᵢ αᵢ φᵢ` and both complementary slackness conditions hold. -/
theorem ocsvm_duality_gap_eq_zero_iff (φ : ι → E) (ν : ℝ) {w : E} {ρ : ℝ} {ζ : ι → ℝ}
    {α : ι → ℝ} (hp : OcsvmPrimalFeasible φ w ρ ζ) (hd : OcsvmDualFeasible ν α) :
    ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (gramMatrix φ) α ↔
      w = ∑ i : ι, α i • φ i ∧
      (∀ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) = 0) ∧
      (∀ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i = 0) := by
  have hgap := ocsvm_primal_sub_dual_eq φ ν w ρ ζ hd.sum_eq_one
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w - ∑ i : ι, α i • φ i‖ ^ 2 := by positivity
  have h2_pt : ∀ i ∈ Finset.univ, 0 ≤ α i * (inner ℝ w (φ i) - ρ + ζ i) := fun i _ ↦
    mul_nonneg (hd.nonneg i) (by linarith [hp.margin_ge i])
  have h3_pt : ∀ i ∈ Finset.univ, 0 ≤ (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hd.le_inv i)) (hp.slack_nonneg i)
  have h2 : 0 ≤ ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) := Finset.sum_nonneg h2_pt
  have h3 : 0 ≤ ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i := Finset.sum_nonneg h3_pt
  constructor
  · intro heq
    have hz1 : (1 / 2 : ℝ) * ‖w - ∑ i : ι, α i • φ i‖ ^ 2 = 0 := by linarith [hgap, heq, h1, h2, h3]
    have hz2 : ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) = 0 := by linarith [hgap, heq, h1, h2, h3]
    have hz3 : ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i = 0 := by
      linarith [hgap, heq, h1, h2, h3]
    have hw : w = ∑ i : ι, α i • φ i := by
      have hsq : ‖w - ∑ i : ι, α i • φ i‖ ^ 2 = 0 := by linarith [hz1]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hcs1 : ∀ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg h2_pt).mp hz2 i (Finset.mem_univ i)
    have hcs2 : ∀ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg h3_pt).mp hz3 i (Finset.mem_univ i)
    exact ⟨hw, hcs1, hcs2⟩
  · rintro ⟨hw, hcs1, hcs2⟩
    have hz1 : ‖w - ∑ i : ι, α i • φ i‖ = 0 := by rw [hw, sub_self, norm_zero]
    have hz2 : ∑ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcs1 i
    have hz3 : ∑ i : ι, (1 / (ν * (Fintype.card ι : ℝ)) - α i) * ζ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcs2 i
    rw [hz1, hz2, hz3] at hgap
    linarith

/-- Kernel trick expansion of the OCSVM decision function (`main.tex:650, 663, 666`): when
`w = ∑ᵢ αᵢ φᵢ`, `f(z) = ∑ᵢ αᵢ ⟪φᵢ, z⟫ - ρ`. -/
theorem ocsvmDecision_eq_kernel_expansion (φ : ι → E) (α : ι → ℝ) (ρ : ℝ) (z : E) :
    ocsvmDecision (∑ i : ι, α i • φ i) ρ z = (∑ i : ι, α i * inner ℝ (φ i) z) - ρ := by
  unfold ocsvmDecision
  rw [sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial]

private theorem continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert b s hb ih =>
    have hb_cont : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have hs_cont : Continuous fun a ↦ ∑ c ∈ s, f c a :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    exact (hb_cont.add hs_cont).congr fun a ↦ (Finset.sum_insert (f := fun c ↦ f c a) hb).symm

/-- Existence of a dual maximizer for Equation (7) (`main.tex:668-670`): for any nonempty finite
index set, `0 < ν ≤ 1`, and any real kernel matrix `K`, `ocsvmDualObjective K` attains its global
maximum on the compact box-simplex `OcsvmDualFeasible ν`. -/
theorem ocsvm_exists_dual_maximizer [Nonempty ι] (K : Matrix ι ι ℝ) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ α : ι → ℝ,
      OcsvmDualFeasible ν α ∧
      ∀ β : ι → ℝ, OcsvmDualFeasible ν β → ocsvmDualObjective K β ≤ ocsvmDualObjective K α := by
  let C : ℝ := 1 / (ν * (Fintype.card ι : ℝ))
  let S : Set (ι → ℝ) := {α | OcsvmDualFeasible ν α}
  have hS_eq :
      S = (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) C) ∩ {α : ι → ℝ | ∑ i : ι, α i = 1} := by
    ext α
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    constructor
    · intro h
      exact ⟨fun i ↦ ⟨h.nonneg i, h.le_inv i⟩, h.sum_eq_one⟩
    · rintro ⟨hbox, hsum⟩
      exact ⟨fun i ↦ (hbox i).1, fun i ↦ (hbox i).2, hsum⟩
  have hbox_compact : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum_closed : IsClosed {α : ι → ℝ | ∑ i : ι, α i = 1} :=
    isClosed_eq
      (continuous_finset_sum_real Finset.univ (fun i (α : ι → ℝ) ↦ α i) fun i _ ↦
        continuous_apply i)
      continuous_const
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact hbox_compact.inter_right hsum_closed
  have hS_nonempty : S.Nonempty := (ocsvmDualFeasible_nonempty_iff hν).mpr hν1
  have hcont : Continuous (ocsvmDualObjective K) := by
    unfold ocsvmDualObjective
    exact continuous_const.mul
      (continuous_finset_sum_real Finset.univ
        (fun i (α : ι → ℝ) ↦ ∑ j : ι, α i * α j * K i j) fun i _ ↦
          continuous_finset_sum_real Finset.univ
            (fun j (α : ι → ℝ) ↦ α i * α j * K i j) fun j _ ↦
              ((continuous_apply i).mul (continuous_apply j)).mul continuous_const)
  obtain ⟨α, hαS, hαmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  exact ⟨α, hαS, fun β hβ ↦ hαmax hβ⟩

/-- First-order variational inequality for any OCSVM dual maximizer `α`: whenever `α i > 0` and
`α j < 1 / (ν n)`, the dual-reconstructed score satisfies `⟪w, φ i⟫ ≤ ⟪w, φ j⟫`. -/
private theorem ocsvm_dual_maximizer_score_le (φ : ι → E) {ν : ℝ} {α : ι → ℝ}
    (hα : OcsvmDualFeasible ν α)
    (hmax : ∀ β : ι → ℝ, OcsvmDualFeasible ν β →
      ocsvmDualObjective (gramMatrix φ) β ≤ ocsvmDualObjective (gramMatrix φ) α)
    {i j : ι} (hi : 0 < α i) (hj : α j < 1 / (ν * (Fintype.card ι : ℝ))) :
    inner ℝ (∑ k : ι, α k • φ k) (φ i) ≤ inner ℝ (∑ k : ι, α k • φ k) (φ j) := by
  classical
  set w : E := ∑ k : ι, α k • φ k
  set C : ℝ := 1 / (ν * (Fintype.card ι : ℝ))
  by_cases hij : i = j
  · subst hij
    exact le_rfl
  · by_contra hlt
    push Not at hlt
    let δ : ℝ := min (α i) (C - α j)
    have hδ : 0 < δ := lt_min hi (sub_pos.mpr hj)
    let d : E := φ j - φ i
    let t : ℝ := min δ ((inner ℝ w (φ i) - inner ℝ w (φ j)) / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min hδ (div_pos (sub_pos.mpr hlt) (by positivity))
    have ht_le_i : t ≤ α i := le_trans (min_le_left _ _) (min_le_left _ _)
    have ht_le_j : t ≤ C - α j := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_le_frac : t ≤ (inner ℝ w (φ i) - inner ℝ w (φ j)) / (‖d‖ ^ 2 + 1) := min_le_right _ _
    let β : ι → ℝ := fun k ↦ α k + (if k = j then t else 0) - (if k = i then t else 0)
    have hβ_feas : OcsvmDualFeasible ν β := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · dsimp only [β]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, Ne.symm hij, sub_zero]
          linarith [hα.nonneg k]
        · by_cases hki : k = i
          · subst hki
            simp only [hkj, ↓reduceIte, add_zero]
            linarith
          · simp only [hkj, hki, ↓reduceIte, add_zero, sub_zero]
            exact hα.nonneg k
      · dsimp only [β]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, Ne.symm hij, sub_zero]
          linarith
        · by_cases hki : k = i
          · subst hki
            simp only [hkj, ↓reduceIte, add_zero]
            linarith [hα.le_inv k]
          · simp only [hkj, hki, ↓reduceIte, add_zero, sub_zero]
            exact hα.le_inv k
      · simp only [β, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hα.sum_eq_one]
        ring
    have hsum_vec : ∑ k : ι, β k • φ k = w + t • d := by
      have hpt : ∀ k : ι, β k • φ k =
          α k • φ k + (if k = j then t • φ k else 0) - (if k = i then t • φ k else 0) := by
        intro k
        dsimp only [β]
        rw [sub_smul, add_smul]
        congr 1
        · congr 1
          split_ifs <;> simp
        · split_ifs <;> simp
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      simp only [d, smul_sub]
      abel
    have hineq := hmax β hβ_feas
    rw [ocsvmDualObjective_gramMatrix_eq, ocsvmDualObjective_gramMatrix_eq, hsum_vec] at hineq
    have hexpand : ‖w + t • d‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * inner ℝ w d + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      ring
    have hdiv : 0 ≤ 2 * inner ℝ w d + t * ‖d‖ ^ 2 := by
      nlinarith [hineq, hexpand, ht_pos]
    have hid : inner ℝ w d = inner ℝ w (φ j) - inner ℝ w (φ i) := inner_sub_right w (φ j) (φ i)
    have hbound : t * ‖d‖ ^ 2 < inner ℝ w (φ i) - inner ℝ w (φ j) := by
      have h1 : t * (‖d‖ ^ 2 + 1) ≤ inner ℝ w (φ i) - inner ℝ w (φ j) :=
        (le_div_iff₀ (by positivity)).mp ht_le_frac
      nlinarith [h1, ht_pos]
    linarith [hdiv, hid, hbound]

/-- Full Strong Duality and Representer Theorem for OCSVM on any real inner product space `E`:
for any nonempty finite dataset `φ : ι → E` and `0 < ν ≤ 1`, there exist a primal-feasible
`(w, ρ, ζ)` and a dual-feasible `α` achieving equal primal and dual values, global primal
minimality, global dual maximality, and the Representer relation `w = ∑ᵢ αᵢ φᵢ`. -/
theorem ocsvm_strong_duality [Nonempty ι] (φ : ι → E) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (w : E) (ρ : ℝ) (ζ : ι → ℝ) (α : ι → ℝ),
      OcsvmPrimalFeasible φ w ρ ζ ∧
      OcsvmDualFeasible ν α ∧
      w = ∑ i : ι, α i • φ i ∧
      ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (gramMatrix φ) α ∧
      (∀ (w' : E) (ρ' : ℝ) (ζ' : ι → ℝ),
        OcsvmPrimalFeasible φ w' ρ' ζ' →
        ocsvmPrimalObjective ν w ρ ζ ≤ ocsvmPrimalObjective ν w' ρ' ζ') ∧
      (∀ β : ι → ℝ, OcsvmDualFeasible ν β →
        ocsvmDualObjective (gramMatrix φ) β ≤ ocsvmDualObjective (gramMatrix φ) α) := by
  classical
  obtain ⟨α, hα, hαmax⟩ := ocsvm_exists_dual_maximizer (gramMatrix φ) hν hν1
  set w : E := ∑ i : ι, α i • φ i
  set C : ℝ := 1 / (ν * (Fintype.card ι : ℝ))
  let s : ι → ℝ := fun i ↦ inner ℝ w (φ i)
  let Ipos : Finset ι := Finset.univ.filter fun i ↦ 0 < α i
  have hIpos : Ipos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : ι, α i = 0 := by
      intro i
      have hnot : i ∉ Ipos := by rw [hemp]; exact Finset.notMem_empty i
      simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hα.nonneg i)
    have h0 : ∑ i : ι, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith [hα.sum_eq_one]
  let ρ : ℝ := Ipos.sup' hIpos s
  let ζ : ι → ℝ := fun i ↦ max 0 (ρ - s i)
  have hp : OcsvmPrimalFeasible φ w ρ ζ := by
    refine ⟨fun i ↦ ?_, fun i ↦ le_max_left 0 (ρ - s i)⟩
    have : ρ - s i ≤ ζ i := le_max_right 0 (ρ - s i)
    dsimp only [s] at this
    linarith
  have hcs1 : ∀ i : ι, α i * (inner ℝ w (φ i) - ρ + ζ i) = 0 := by
    intro i
    rcases eq_or_lt_of_le (hα.nonneg i) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hi_mem : i ∈ Ipos := by
        simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpos
      have hle : s i ≤ ρ := Finset.le_sup' s hi_mem
      have hζ : ζ i = ρ - s i := max_eq_right (sub_nonneg.mpr hle)
      rw [hζ]
      change α i * (s i - ρ + (ρ - s i)) = 0
      ring
  have hcs2 : ∀ i : ι, (C - α i) * ζ i = 0 := by
    intro i
    rcases eq_or_lt_of_le (hα.le_inv i) with hC | hlt
    · rw [hC, sub_self, zero_mul]
    · have hρ_le : ρ ≤ s i := by
        refine Finset.sup'_le hIpos s fun k hk ↦ ?_
        simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ocsvm_dual_maximizer_score_le φ hα hαmax hk hlt
      have hζ : ζ i = 0 := max_eq_left (sub_nonpos.mpr hρ_le)
      rw [hζ, mul_zero]
  have heq : ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (gramMatrix φ) α :=
    (ocsvm_duality_gap_eq_zero_iff φ ν hp hα).mpr ⟨rfl, hcs1, hcs2⟩
  refine ⟨w, ρ, ζ, α, hp, hα, rfl, heq, ?_, hαmax⟩
  intro w' ρ' ζ' hp'
  rw [heq]
  exact ocsvm_weak_duality φ ν hp' hα

/-- Outlier upper-bound property (`main.tex:665`): at any zero-gap optimal OCSVM primal-dual
solution `(w, ρ, ζ, α)` with `ν > 0`, the fraction of strict training outliers
`f(φ i) = ⟪w, φ i⟫ - ρ < 0` is at most `ν`. -/
theorem ocsvm_outlier_fraction_le_nu [Nonempty ι] (φ : ι → E) {ν : ℝ} (hν : 0 < ν)
    {w : E} {ρ : ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (hp : OcsvmPrimalFeasible φ w ρ ζ) (hd : OcsvmDualFeasible ν α)
    (hopt : ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (gramMatrix φ) α) :
    ((Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) < 0).card : ℝ) /
      (Fintype.card ι : ℝ) ≤ ν := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs2 := ((ocsvm_duality_gap_eq_zero_iff φ ν hp hd).mp hopt).2.2
  let O : Finset ι := Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) < 0
  have hα_on_O : ∀ i ∈ O, α i = 1 / (ν * (Fintype.card ι : ℝ)) := by
    intro i hi
    have hi' : inner ℝ w (φ i) - ρ < 0 := (Finset.mem_filter.mp hi).2
    have hζpos : 0 < ζ i := by linarith [hp.margin_ge i]
    have hzero : 1 / (ν * (Fintype.card ι : ℝ)) - α i = 0 :=
      (mul_eq_zero.mp (hcs2 i)).resolve_right (ne_of_gt hζpos)
    linarith
  have hsum_le : (O.card : ℝ) * (1 / (ν * (Fintype.card ι : ℝ))) ≤ 1 := by
    calc (O.card : ℝ) * (1 / (ν * (Fintype.card ι : ℝ)))
        = ∑ _i ∈ O, (1 / (ν * (Fintype.card ι : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ O, α i := Finset.sum_congr rfl fun i hi ↦ (hα_on_O i hi).symm
      _ ≤ ∑ i : ι, α i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ O) fun i _ _ ↦ hd.nonneg i
      _ = 1 := hd.sum_eq_one
  have hdenom : 0 < ν * (Fintype.card ι : ℝ) := mul_pos hν hcard_pos
  rw [div_le_iff₀ hcard_pos]
  have h1 : (O.card : ℝ) ≤ ν * (Fintype.card ι : ℝ) := by
    rwa [mul_one_div, div_le_one hdenom] at hsum_le
  exact h1

/-- Support-vector lower-bound property (Schölkopf et al. 2001): at any zero-gap optimal OCSVM
primal-dual solution `(w, ρ, ζ, α)` with `ν > 0`, the fraction of points on or outside the
hyperplane (`f(φ i) ≤ 0`) is at least `ν`. -/
theorem ocsvm_support_vector_fraction_ge_nu [Nonempty ι] (φ : ι → E) {ν : ℝ} (hν : 0 < ν)
    {w : E} {ρ : ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (hp : OcsvmPrimalFeasible φ w ρ ζ) (hd : OcsvmDualFeasible ν α)
    (hopt : ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (gramMatrix φ) α) :
    ν ≤ ((Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) ≤ 0).card : ℝ) /
      (Fintype.card ι : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs1 := ((ocsvm_duality_gap_eq_zero_iff φ ν hp hd).mp hopt).2.1
  let SV : Finset ι := Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) ≤ 0
  have hzero_off : ∀ i ∈ Finset.univ, i ∉ SV → α i = 0 := by
    intro i _ hnot
    have hgt : 0 < inner ℝ w (φ i) - ρ := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    have hpos : 0 < inner ℝ w (φ i) - ρ + ζ i := by linarith [hp.slack_nonneg i]
    exact (mul_eq_zero.mp (hcs1 i)).resolve_right (ne_of_gt hpos)
  have hsum_SV : ∑ i ∈ SV, α i = 1 := by
    rw [← hd.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ SV) hzero_off
  have hone_le : (1 : ℝ) ≤ (SV.card : ℝ) * (1 / (ν * (Fintype.card ι : ℝ))) := by
    calc (1 : ℝ) = ∑ i ∈ SV, α i := hsum_SV.symm
      _ ≤ ∑ _i ∈ SV, (1 / (ν * (Fintype.card ι : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hd.le_inv i
      _ = (SV.card : ℝ) * (1 / (ν * (Fintype.card ι : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdenom : 0 < ν * (Fintype.card ι : ℝ) := mul_pos hν hcard_pos
  rw [le_div_iff₀ hcard_pos]
  rwa [mul_one_div, one_le_div hdenom] at hone_le

end DualityTheory

section PositiveSemidefiniteAndQSVMBridge

/-- Strong duality for OCSVM on any real positive semidefinite kernel matrix `K` (via Gram
factorization into `EuclideanSpace ℝ ι` using `TauCeti.Analysis.Matrix.GramFactorization`):
there exists an explicit feature realization `φ : ι → EuclideanSpace ℝ ι` with `gramMatrix φ = K`
and an optimal primal-dual solution pair satisfying zero duality gap and both `ν`-bounds. -/
theorem ocsvm_strong_duality_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (φ : ι → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) (ρ : ℝ) (ζ : ι → ℝ) (α : ι → ℝ),
      gramMatrix φ = K ∧
      OcsvmPrimalFeasible φ w ρ ζ ∧
      OcsvmDualFeasible ν α ∧
      w = ∑ i : ι, α i • φ i ∧
      ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective K α ∧
      ((Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) < 0).card : ℝ) /
        (Fintype.card ι : ℝ) ≤ ν ∧
      ν ≤ ((Finset.univ.filter fun i : ι ↦ ocsvmDecision w ρ (φ i) ≤ 0).card : ℝ) /
        (Fintype.card ι : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := (Matrix.posSemidef_iff_eq_conjTranspose_mul_self (B := K)).mp hK
  let φ : ι → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (fun k ↦ A k i)
  have hgram : gramMatrix φ = K := by
    ext i j
    rw [gramMatrix_apply, PiLp.inner_apply, hA, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [φ, RCLike.inner_apply, conj_trivial, Matrix.conjTranspose_apply, star_trivial]
    ring
  obtain ⟨w, ρ, ζ, α, hp, hd, hw, heq, _, _⟩ := ocsvm_strong_duality φ hν hν1
  have hout := ocsvm_outlier_fraction_le_nu φ hν hp hd heq
  have hsv := ocsvm_support_vector_fraction_ge_nu φ hν hp hd heq
  rw [hgram] at heq
  exact ⟨φ, w, ρ, ζ, α, hgram, hp, hd, hw, heq, hout, hsv⟩

/-- End-to-end Quantum-Hybrid OCSVM Strong Duality and `ν`-Outlier Theorem for any quantum
fidelity kernel matrix `fidelityKernelMatrix U z₀ xs` (`main.tex:483-490, 654-671`). -/
theorem qsvm_fidelity_strong_duality {X ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [Nonempty m] (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (φ : m → EuclideanSpace ℝ m) (w : EuclideanSpace ℝ m) (ρ : ℝ) (ζ : m → ℝ) (α : m → ℝ),
      gramMatrix φ = fidelityKernelMatrix U z₀ xs ∧
      OcsvmPrimalFeasible φ w ρ ζ ∧
      OcsvmDualFeasible ν α ∧
      w = ∑ i : m, α i • φ i ∧
      ocsvmPrimalObjective ν w ρ ζ = ocsvmDualObjective (fidelityKernelMatrix U z₀ xs) α ∧
      ((Finset.univ.filter fun i : m ↦ ocsvmDecision w ρ (φ i) < 0).card : ℝ) /
        (Fintype.card m : ℝ) ≤ ν ∧
      ν ≤ ((Finset.univ.filter fun i : m ↦ ocsvmDecision w ρ (φ i) ≤ 0).card : ℝ) /
        (Fintype.card m : ℝ) :=
  ocsvm_strong_duality_of_posSemidef (fidelityKernelMatrix_posSemidef U z₀ xs) hν hν1

/-- End-to-end Quantum-Hybrid OCSVM Strong Duality and `ν`-Outlier Theorem for the exponentiated
post-processed quantum fidelity kernel `kₚ(xᵢ, xⱼ) = exp(k(xᵢ, xⱼ))` (`main.tex:613, 668-671`). -/
theorem qsvm_expPost_fidelity_strong_duality {X ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [Nonempty m] (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (φ : m → EuclideanSpace ℝ m) (w : EuclideanSpace ℝ m) (ρ : ℝ) (ζ : m → ℝ) (α : m → ℝ),
      gramMatrix φ = expPostKernelMatrix (fidelityKernelMatrix U z₀ xs) ∧
      OcsvmPrimalFeasible φ w ρ ζ ∧
      OcsvmDualFeasible ν α ∧
      w = ∑ i : m, α i • φ i ∧
      ocsvmPrimalObjective ν w ρ ζ =
        ocsvmDualObjective (expPostKernelMatrix (fidelityKernelMatrix U z₀ xs)) α ∧
      ((Finset.univ.filter fun i : m ↦ ocsvmDecision w ρ (φ i) < 0).card : ℝ) /
        (Fintype.card m : ℝ) ≤ ν ∧
      ν ≤ ((Finset.univ.filter fun i : m ↦ ocsvmDecision w ρ (φ i) ≤ 0).card : ℝ) /
        (Fintype.card m : ℝ) :=
  ocsvm_strong_duality_of_posSemidef (expPostKernelMatrix_fidelity_posSemidef U z₀ xs) hν hν1

end PositiveSemidefiniteAndQSVMBridge

end

end Papers.arxiv_2506_17824
