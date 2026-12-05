module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.ModifiedChiSqSOCP
public import Papers.arxiv_2504_01678.TriangularKernel

/-!
# Triangular Kernel SOCP Reformulations and Remark 3 Erratum

This module formalizes the remaining results of Section 5 (`5.tex:65-191`) of Fujiyama and Kanno
(`arXiv:2504.01678`) under standard Lean axioms:

1. **Full modified $\chi^2$ triangular-kernel SOCP
   (`\eqref{Extension_Modified_Triangular_Compliance}`, `5.tex:65-132`)**:
   `ExtensionModifiedTriangularVariables`, `extensionModifiedTriangularFeasible`, and
   `extensionModifiedTriangularObj`, together with epigraph, infimal-value, and `ECVaR`
   equivalences to `\eqref{Extension_Modified}`, `\eqref{DRO_Compliance}`, and `\eqref{ECVaR}`.
2. **Remark 3 erratum and repair (`\eqref{Extension_tau0_Triangular_Compliance}`,
   `5.tex:134-191`)**:
   - The literal source constraint at `5.tex:140` omits `+ s_{3i}`, yielding
     `extensionTau0TriangularPaperFeasible`, which is inhabited on a 1-bar, 1-sample truss at
     `ν = -(1 / 4)` where `\eqref{DRO_Compliance}` at `τ = 0` is infeasible
     (`not_extensionTau0TriangularPaper_equiv_droCompliance`).
   - Restoring `+ s_{3i}` (`extensionTau0TriangularFeasible`, matching `5.tex:87`) yields the
     exact epigraph, feasibility, and optimal-value equivalences to
     `\eqref{KDE-based approximation}` and `\eqref{DRO_Compliance}` at `τ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open Filter Set BigOperators ProbabilityTheory

/-! ### Section 5: `\eqref{Extension_Modified_Triangular_Compliance}` (`5.tex:65-132`) -/

section ExtensionModifiedTriangular

/-- Decision variables for `\eqref{Extension_Modified_Triangular_Compliance}` (`5.tex:132`). -/
@[ext]
structure ExtensionModifiedTriangularVariables (m n : ℕ) where
  /-- Cross-sectional areas of the `m` truss bars. -/
  x : Fin m → ℝ
  /-- CVaR auxiliary threshold `α`. -/
  α : ℝ
  /-- Divergence multiplier `λ₁` for the CVaR constraint. -/
  lam₁ : ℝ
  /-- Divergence multiplier `λ₂` for the objective. -/
  lam₂ : ℝ
  /-- Simplex multiplier `η₁` for the CVaR constraint. -/
  η₁ : ℝ
  /-- Simplex multiplier `η₂` for the objective. -/
  η₂ : ℝ
  /-- Epigraph slack vector `ι₁` for the CVaR constraint. -/
  ι₁ : Fin n → ℝ
  /-- Epigraph slack vector `ι₂` for the objective. -/
  ι₂ : Fin n → ℝ
  /-- Positive-part auxiliary vector `y₁`. -/
  y₁ : Fin n → ℝ
  /-- Positive-part auxiliary vector `y₂`. -/
  y₂ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₁`. -/
  z₁ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₂`. -/
  z₂ : Fin n → ℝ
  /-- First triangular cubic decomposition vector `c_{c1}`. -/
  cc₁ : Fin n → ℝ
  /-- Second triangular cubic decomposition vector `c_{c2}`. -/
  cc₂ : Fin n → ℝ
  /-- Triangular linear excess vector `c_a`. -/
  ca : Fin n → ℝ
  /-- Triangular cubic epigraph vector `s₁`. -/
  s₁ : Fin n → ℝ
  /-- Triangular cubic epigraph vector `s₂`. -/
  s₂ : Fin n → ℝ
  /-- Triangular offset epigraph vector `s₃`. -/
  s₃ : Fin n → ℝ
  /-- Triangular quadratic epigraph vector `r₁`. -/
  r₁ : Fin n → ℝ
  /-- Triangular quadratic epigraph vector `r₂`. -/
  r₂ : Fin n → ℝ
  /-- Compliance SOCP slack matrix `b_{ij}`. -/
  b : Fin n → Fin m → ℝ
  /-- Member force matrix `q_{ij}`. -/
  q : Fin n → Fin m → ℝ

/-- Feasible set for `\eqref{Extension_Modified_Triangular_Compliance}` (`5.tex:69-129`). -/
def extensionModifiedTriangularFeasible {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedTriangularVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
    (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧ (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
    (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
    (∀ i, v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i - v.η₁ ≤ v.ι₁ i) ∧
    (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
    (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
    (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i))

/-- Unfolding formula for `extensionModifiedTriangularFeasible`. -/
lemma extensionModifiedTriangularFeasible_def {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧
        (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧ (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i - v.η₁ ≤ v.ι₁ i) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  rfl

/-- Characterization of `extensionModifiedTriangularFeasible`. -/
@[simp, grind =]
lemma extensionModifiedTriangularFeasible_iff {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedTriangularVariables m n) :
    extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧
        (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧ (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i - v.η₁ ≤ v.ι₁ i) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  exact Iff.rfl

/-- Objective function of `\eqref{Extension_Modified_Triangular_Compliance}` (`5.tex:68`). -/
def extensionModifiedTriangularObj {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedTriangularVariables m n) : ℝ :=
  (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i

/-- Unfolding formula for `extensionModifiedTriangularObj`. -/
lemma extensionModifiedTriangularObj_def {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ) :
    extensionModifiedTriangularObj (m := m) w₀ τ =
      fun v ↦ (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by
  rfl

/-- Evaluation formula for `extensionModifiedTriangularObj`. -/
@[simp, grind =]
lemma extensionModifiedTriangularObj_apply {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedTriangularVariables m n) :
    extensionModifiedTriangularObj w₀ τ v = (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by
  rfl

private lemma compliance_toReal_le_of_socp {m d : ℕ} {T : StructuralTruss m d}
    (hT : T.IsWellPosed) {x b q : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, 0 ≤ x j) (hsocp : T.ComplianceSOCPConstraints x b q ξ) :
    T.compliance x ξ ≠ ⊤ ∧ (T.compliance x ξ).toReal ≤ ∑ j, 2 * b j := by
  have hle := compliance_le_socp_sum hT hx hsocp
  have hntop : T.compliance x ξ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))
  have hnbot : T.compliance x ξ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (compliance_nonneg T x ξ))
  refine ⟨hntop, ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot]
  exact hle

/-- Lifting a feasible point of `\eqref{Extension_Modified}` (with `triangularKernel`) to
`\eqref{Extension_Modified_Triangular_Compliance}` preserving `x`, `α`, and the objective. -/
theorem exists_extensionModifiedTriangular_of_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {v : ExtensionModifiedVariables m n}
    (hv : extensionModifiedFeasible T triangularKernel h w₀ τ γ ν ξ v) :
    ∃ vt : ExtensionModifiedTriangularVariables m n, vt.x = v.x ∧ vt.α = v.α ∧
      extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ vt ∧
      extensionModifiedTriangularObj w₀ τ vt = extensionModifiedObj w₀ τ v := by
  rw [extensionModifiedFeasible_iff] at hv
  rcases hv with ⟨hx, hcomp, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge, hι₂,
    hsum₁, hy₁_cone, hy₁_ge, hι₁⟩
  have hx_nn : ∀ j, 0 ≤ v.x j := ((StructuralTruss.mem_admissibleSet_iff T v.x).mp hx).1
  choose b q hsocp hcomp_eq using fun i ↦ exists_socp_eq_compliance hT hx_nn (hcomp i)
  have hsum_b : ∀ i, ∑ j, 2 * b i j = (T.compliance v.x (ξ i)).toReal := fun i ↦ by
    simpa using congrArg EReal.toReal (hcomp_eq i)
  choose u hu_feas hu_obj using fun i ↦
    exists_triangularUpsilon_eq_upsilonKernel hh ((T.compliance v.x (ξ i)).toReal - v.α)
  let vt : ExtensionModifiedTriangularVariables m n :=
    ⟨v.x, v.α, v.lam₁, v.lam₂, v.η₁, v.η₂, v.ι₁, v.ι₂, v.y₁, v.y₂, v.z₁, v.z₂,
      fun i ↦ (u i).cc₁, fun i ↦ (u i).cc₂, fun i ↦ (u i).ca, fun i ↦ (u i).s₁,
      fun i ↦ (u i).s₂, fun i ↦ (u i).s₃, fun i ↦ (u i).r₁, fun i ↦ (u i).r₂, b, q⟩
  refine ⟨vt, rfl, rfl, ?_, by simp [extensionModifiedTriangularObj_apply,
    extensionModifiedObj_apply, vt]⟩
  have hu_all := fun i ↦ triangularUpsilonFeasible_iff.mp (hu_feas i)
  rw [extensionModifiedTriangularFeasible_iff]
  refine ⟨hx, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge, fun i ↦ ?_, hsum₁, hy₁_cone, hy₁_ge,
    fun i ↦ ?_, fun i ↦ (hu_all i).1, fun i ↦ (hu_all i).2.1, fun i ↦ (hu_all i).2.2.1,
    fun i ↦ (hu_all i).2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.1, fun i ↦ ?_,
    fun i ↦ (hu_all i).2.2.2.2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.2.2.2.1,
    fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.2.1,
    fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.2.2, hsocp⟩
  · dsimp [vt]; rw [hsum_b i]; exact hι₂ i
  · have hobj := hu_obj i
    rw [triangularUpsilonObj_apply] at hobj
    dsimp [vt]; rw [hobj]; exact hι₁ i
  · dsimp [vt]; rw [hsum_b i]; exact (hu_all i).2.2.2.2.2.1

/-- Projecting a feasible point of `\eqref{Extension_Modified_Triangular_Compliance}` to
`\eqref{Extension_Modified}` (with `triangularKernel`) preserving `x`, `α`, and the objective. -/
theorem exists_extensionModified_of_extensionModifiedTriangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {vt : ExtensionModifiedTriangularVariables m n}
    (hvt : extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ vt) :
    ∃ v : ExtensionModifiedVariables m n, v.x = vt.x ∧ v.α = vt.α ∧
      extensionModifiedFeasible T triangularKernel h w₀ τ γ ν ξ v ∧
      extensionModifiedObj w₀ τ v = extensionModifiedTriangularObj w₀ τ vt := by
  rw [extensionModifiedTriangularFeasible_iff] at hvt
  rcases hvt with ⟨hx, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge, hι₂, hsum₁, hy₁_cone, hy₁_ge,
    hι₁, hs1, hr1, hs2, hr2, hs3, hcc, hcc10, hcc1h, hcc20, hcc2h, hca0, hsocp⟩
  have hx_nn : ∀ j, 0 ≤ vt.x j := ((StructuralTruss.mem_admissibleSet_iff T vt.x).mp hx).1
  have hcomp_bound := fun i ↦ compliance_toReal_le_of_socp hT hx_nn (hsocp i)
  let v : ExtensionModifiedVariables m n :=
    ⟨vt.x, vt.α, vt.lam₁, vt.lam₂, vt.η₁, vt.η₂, vt.ι₁, vt.ι₂, vt.y₁, vt.y₂, vt.z₁, vt.z₂⟩
  refine ⟨v, rfl, rfl, ?_, by simp [extensionModifiedTriangularObj_apply,
    extensionModifiedObj_apply, v]⟩
  rw [extensionModifiedFeasible_iff]
  refine ⟨hx, fun i ↦ (hcomp_bound i).1, hlam₁, hlam₂, hy₁0, hy₂0, hy₂_cone, hy₂_ge,
    fun i ↦ ?_, hsum₁, hy₁_cone, hy₁_ge, fun i ↦ ?_⟩
  · exact (sub_le_sub_right (hcomp_bound i).2 vt.η₂).trans (hι₂ i)
  · have htri : TriangularUpsilonFeasible h ((∑ j, 2 * vt.b i j) - vt.α)
        ⟨vt.cc₁ i, vt.cc₂ i, vt.ca i, vt.s₁ i, vt.s₂ i, vt.s₃ i, vt.r₁ i, vt.r₂ i⟩ :=
      triangularUpsilonFeasible_iff.mpr ⟨hs1 i, hr1 i, hs2 i, hr2 i, hs3 i, hcc i,
        hcc10 i, hcc1h i, hcc20 i, hcc2h i, hca0 i⟩
    have hmono := monotone_upsilonKernel isPaperKernel_triangularKernel hh
      (sub_le_sub_right (hcomp_bound i).2 vt.α)
    have hweak := upsilonKernel_triangularKernel_le_triangularUpsilonObj hh htri
    rw [triangularUpsilonObj_apply] at hweak
    exact (sub_le_sub_right (hmono.trans hweak) vt.η₁).trans (hι₁ i)

/-- Epigraph equivalence between `\eqref{Extension_Modified}` (with `triangularKernel`) and
`\eqref{Extension_Modified_Triangular_Compliance}` (`5.tex:65-132`). -/
theorem extensionModified_triangularKernel_epigraph_iff_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α r : ℝ) :
    (∃ v : ExtensionModifiedVariables m n, v.x = x ∧ v.α = α ∧
      extensionModifiedFeasible T triangularKernel h w₀ τ γ ν ξ v ∧
      extensionModifiedObj w₀ τ v ≤ r) ↔
    (∃ v : ExtensionModifiedTriangularVariables m n, v.x = x ∧ v.α = α ∧
      extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v ∧
      extensionModifiedTriangularObj w₀ τ v ≤ r) := by
  constructor
  · rintro ⟨v, rfl, rfl, hv_feas, hv_obj⟩
    obtain ⟨vt, hx, hα, hvt_feas, hvt_obj⟩ :=
      exists_extensionModifiedTriangular_of_extensionModified hT hh hv_feas
    exact ⟨vt, hx, hα, hvt_feas, hvt_obj.le.trans hv_obj⟩
  · rintro ⟨vt, rfl, rfl, hvt_feas, hvt_obj⟩
    obtain ⟨v, hx, hα, hv_feas, hv_obj⟩ :=
      exists_extensionModified_of_extensionModifiedTriangular hT hh hvt_feas
    exact ⟨v, hx, hα, hv_feas, hv_obj.le.trans hvt_obj⟩

/-- Optimal-value equality between `\eqref{Extension_Modified}` (with `triangularKernel`) and
`\eqref{Extension_Modified_Triangular_Compliance}`. -/
theorem iInf_extensionModified_triangularKernel_eq_iInf_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (v : {v : ExtensionModifiedVariables m n //
        extensionModifiedFeasible T triangularKernel h w₀ τ γ ν ξ v}),
        ((extensionModifiedObj w₀ τ v.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionModifiedTriangularVariables m n //
        extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v}),
        ((extensionModifiedTriangularObj w₀ τ v.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun vt ↦ ?_
    obtain ⟨v, _, _, hv_feas, hv_obj⟩ :=
      exists_extensionModified_of_extensionModifiedTriangular hT hh vt.2
    exact iInf_le_of_le ⟨v, hv_feas⟩ (EReal.coe_le_coe_iff.mpr hv_obj.le)
  · refine le_iInf fun v ↦ ?_
    obtain ⟨vt, _, _, hvt_feas, hvt_obj⟩ :=
      exists_extensionModifiedTriangular_of_extensionModified hT hh v.2
    exact iInf_le_of_le ⟨vt, hvt_feas⟩ (EReal.coe_le_coe_iff.mpr hvt_obj.le)

/-- End-to-end epigraph equivalence between `\eqref{DRO_Compliance}` (with modified $\chi^2$
divergence and `triangularKernel`) and `\eqref{Extension_Modified_Triangular_Compliance}`. -/
theorem droCompliance_modifiedChiSq_triangularKernel_epigraph_iff_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ τ γ ν ξ x α ∧
      droComplianceObj T modifiedChiSqPhi w₀ τ ξ x ≤ r) ↔
    ∃ v : ExtensionModifiedTriangularVariables m n, v.x = x ∧ v.α = α ∧
      extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v ∧
      extensionModifiedTriangularObj w₀ τ v ≤ r :=
  (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ x α r).trans
    (extensionModified_triangularKernel_epigraph_iff_triangular hT hh w₀ τ γ ν ξ x α r)

/-- End-to-end optimal-value equality between `\eqref{DRO_Compliance}` (with modified $\chi^2$
divergence and `triangularKernel`) and `\eqref{Extension_Modified_Triangular_Compliance}`. -/
theorem iInf_droCompliance_triangularKernel_eq_iInf_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ τ γ ν ξ p.1 p.2}),
        ((droComplianceObj T modifiedChiSqPhi w₀ τ ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionModifiedTriangularVariables m n //
        extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v}),
        ((extensionModifiedTriangularObj w₀ τ v.1 : ℝ) : EReal) :=
  (iInf_droCompliance_modifiedChiSq_eq_iInf_extensionModified hw₀ hw₀_pos hτ γ ν ξ).trans
    (iInf_extensionModified_triangularKernel_eq_iInf_triangular hT hh w₀ τ γ ν ξ)

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with modified $\chi^2$ divergence
and `triangularKernel`) and `\eqref{Extension_Modified_Triangular_Compliance}`. -/
theorem droECVaRFeasible_modifiedChiSq_triangularKernel_iff_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T triangularKernel h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedTriangularVariables m n,
        v.x = x ∧ extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v := by
  rw [droECVaRFeasible_modifiedChiSq_iff isPaperKernel_triangularKernel hh hw₀ hw₀_pos hτ hγ ν
    ξ x]
  constructor
  · rintro ⟨vm, rfl, hvm⟩
    obtain ⟨vt, hx, _, hvt, _⟩ :=
      exists_extensionModifiedTriangular_of_extensionModified hT hh hvm
    exact ⟨vt, hx, hvt⟩
  · rintro ⟨vt, rfl, hvt⟩
    obtain ⟨vm, hx, _, hvm, _⟩ :=
      exists_extensionModified_of_extensionModifiedTriangular hT hh hvt
    exact ⟨vm, hx, hvm⟩

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with modified $\chi^2$ divergence
and `triangularKernel`) and `\eqref{Extension_Modified_Triangular_Compliance}` over the full
confidence-level interval `γ ∈ [0, 1)` (`Set.Ico 0 1`). -/
theorem droECVaRFeasible_modifiedChiSq_triangularKernel_Ico_iff_triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T triangularKernel h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedTriangularVariables m n,
        v.x = x ∧ extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ v := by
  have hsupp : ∀ y < -(1 : ℝ), triangularKernel y = 0 := fun y hy ↦ by
    rw [triangularKernel_apply, abs_of_neg (by linarith), max_eq_right (by linarith)]
  rw [droECVaRFeasible_modifiedChiSq_Ico_iff isPaperKernel_triangularKernel (M := 1) hsupp
    hh hw₀ hw₀_pos hτ hγ ν ξ x]
  constructor
  · rintro ⟨vm, rfl, hvm⟩
    obtain ⟨vt, hx, _, hvt, _⟩ :=
      exists_extensionModifiedTriangular_of_extensionModified hT hh hvm
    exact ⟨vt, hx, hvt⟩
  · rintro ⟨vt, rfl, hvt⟩
    obtain ⟨vm, hx, _, hvm, _⟩ :=
      exists_extensionModified_of_extensionModifiedTriangular hT hh hvt
    exact ⟨vm, hx, hvm⟩

end ExtensionModifiedTriangular

/-! ### Section 5, Remark 3: Erratum & Repair -/

section ExtensionTau0Triangular

/-- Decision variables for Remark 3 (`\eqref{Extension_tau0_Triangular_Compliance}`,
`5.tex:184-190`). -/
@[ext]
structure ExtensionTau0TriangularVariables (m n : ℕ) where
  /-- Cross-sectional areas of the `m` truss bars. -/
  x : Fin m → ℝ
  /-- CVaR auxiliary threshold `α`. -/
  α : ℝ
  /-- First triangular cubic decomposition vector `c_{c1}`. -/
  cc₁ : Fin n → ℝ
  /-- Second triangular cubic decomposition vector `c_{c2}`. -/
  cc₂ : Fin n → ℝ
  /-- Triangular linear excess vector `c_a`. -/
  ca : Fin n → ℝ
  /-- Triangular cubic epigraph vector `s₁`. -/
  s₁ : Fin n → ℝ
  /-- Triangular cubic epigraph vector `s₂`. -/
  s₂ : Fin n → ℝ
  /-- Triangular offset epigraph vector `s₃`. -/
  s₃ : Fin n → ℝ
  /-- Triangular quadratic epigraph vector `r₁`. -/
  r₁ : Fin n → ℝ
  /-- Triangular quadratic epigraph vector `r₂`. -/
  r₂ : Fin n → ℝ
  /-- Compliance SOCP slack matrix `b_{ij}`. -/
  b : Fin n → Fin m → ℝ
  /-- Member force matrix `q_{ij}`. -/
  q : Fin n → Fin m → ℝ

/-- Literal Remark 3 constraint system (`5.tex:140-181`), omitting `+ s_{3i}` in `5.tex:140`. -/
def extensionTau0TriangularPaperFeasible {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0TriangularVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧
    ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2)) ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
    (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
    (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i))

/-- Unfolding formula for `extensionTau0TriangularPaperFeasible`. -/
lemma extensionTau0TriangularPaperFeasible_def {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionTau0TriangularPaperFeasible T w₀ h γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2)) ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  rfl

/-- Characterization of `extensionTau0TriangularPaperFeasible`. -/
@[simp, grind =]
lemma extensionTau0TriangularPaperFeasible_iff {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0TriangularVariables m n) :
    extensionTau0TriangularPaperFeasible T w₀ h γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2)) ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  exact Iff.rfl

/-- Witness showing that the literal Remark 3 problem `extensionTau0TriangularPaperFeasible` is
inhabited on a well-posed 1-bar, 1-sample truss at `h = 1, ν = -(1 / 4)` whenever
`γ ≤ 1 / 2`. -/
theorem exists_extensionTau0TriangularPaper_witness {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    let T : StructuralTruss 1 1 := ⟨fun _ ↦ 1, fun _ ↦ !₂[1], 1, 1⟩
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    T.IsWellPosed ∧ IsProbDist w₀ ∧ (∀ i, 0 < w₀ i) ∧
      ∃ v : ExtensionTau0TriangularVariables 1 1,
        extensionTau0TriangularPaperFeasible T w₀ 1 γ (-(1 / 4)) ξ v := by
  dsimp only
  have hT : (⟨fun _ ↦ 1, fun _ ↦ !₂[1], 1, 1⟩ : StructuralTruss 1 1).IsWellPosed :=
    (StructuralTruss.isWellPosed_iff _).mpr ⟨fun _ ↦ zero_lt_one, zero_lt_one, zero_lt_one⟩
  have hw₀ : IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩
  let v : ExtensionTau0TriangularVariables 1 1 :=
    ⟨0, -1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 5 / 6,
      fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  refine ⟨hT, hw₀, fun _ ↦ zero_lt_one, v, ?_⟩
  rw [extensionTau0TriangularPaperFeasible_iff]
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
    fun _ ↦ le_rfl, fun _ ↦ ?_⟩
  · rw [StructuralTruss.mem_admissibleSet_iff]
    exact ⟨fun _ ↦ by simp [v], by simp [v]⟩
  · dsimp [v]; simp only [Fin.sum_univ_one]
    nlinarith
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [v]
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [v]
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [v]
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [v]
  · norm_num [v]
  · dsimp [v]; simp only [Fin.sum_univ_one]; norm_num
  · rw [StructuralTruss.complianceSOCPConstraints_iff]
    refine ⟨fun _ ↦ ?_, by simp [v]⟩
    rw [mem_secondOrderCone_fin2_iff]
    norm_num [v]

/-- On the same 1-bar, 1-sample truss at `h = 1, τ = 0, ν = -(1 / 4)` and any `γ ∈ [0, 1)`,
`\eqref{DRO_Compliance}` (with modified $\chi^2$ divergence and `triangularKernel`) is
infeasible. -/
theorem not_exists_droCompliance_tau0_witness {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let T : StructuralTruss 1 1 := ⟨fun _ ↦ 1, fun _ ↦ !₂[1], 1, 1⟩
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    ¬ ∃ x α,
      droComplianceFeasible T triangularKernel 1 modifiedChiSqPhi w₀ 0 γ (-(1 / 4)) ξ x α := by
  dsimp only
  rintro ⟨x, α, hfeas⟩
  set T : StructuralTruss 1 1 := ⟨fun _ ↦ 1, fun _ ↦ !₂[1], 1, 1⟩
  rw [droComplianceFeasible_iff] at hfeas
  rcases hfeas with ⟨_, hcomp, hall⟩
  have hw₀ : IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩
  have hw_mem := mem_weightUncertaintySet_self isDivGenerator_modifiedChiSqPhi.map_one hw₀ le_rfl
  have hbound := hall _ hw_mem
  simp only [Fin.sum_univ_one, one_mul] at hbound
  have hcomp_nn : 0 ≤ (T.compliance x 0).toReal := by
    have hnbot : T.compliance x 0 ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (compliance_nonneg T x 0))
    rw [← EReal.coe_nonneg, EReal.coe_toReal (hcomp 0) hnbot]
    exact compliance_nonneg T x 0
  have hmax := upsilonKernel_ge_max isPaperKernel_triangularKernel zero_lt_one
    ((T.compliance x 0).toReal - α)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrhs_nn : 0 ≤ (1 - γ) * (-(1 / 4) - α) := (le_max_right _ _).trans (hmax.trans hbound)
  have hν_ge : 0 ≤ -(1 / 4) - α := nonneg_of_mul_nonneg_right hrhs_nn h1γ_pos
  have hrhs_le : (1 - γ) * (-(1 / 4) - α) ≤ -(1 / 4) - α := by nlinarith
  have hlhs_ge : -α ≤ upsilonKernel triangularKernel 1 ((T.compliance x 0).toReal - α) :=
    (by linarith : -α ≤ (T.compliance x 0).toReal - α).trans ((le_max_left _ _).trans hmax)
  linarith

/-- Erratum witness for Remark 3 (`\eqref{Extension_tau0_Triangular_Compliance}`, `5.tex:140`):
omitting `+ s_{3i}` breaks the equivalence with `\eqref{DRO_Compliance}` at `τ = 0` even on a
well-posed 1-bar, 1-sample truss. -/
theorem not_extensionTau0TriangularPaper_equiv_droCompliance :
    ¬ ∀ {m d n : ℕ} {T : StructuralTruss m d}, T.IsWellPosed →
      ∀ {h : ℝ}, 0 < h → ∀ {w₀ : Fin n → ℝ}, IsProbDist w₀ → (∀ i, 0 < w₀ i) →
      ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → ∀ (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
        (x : Fin m → ℝ) (α : ℝ),
        droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x α ↔
          ∃ v : ExtensionTau0TriangularVariables m n,
            v.x = x ∧ v.α = α ∧ extensionTau0TriangularPaperFeasible T w₀ h γ ν ξ v := by
  intro hall
  obtain ⟨hT, hw₀, hw₀_pos, v, hv⟩ :=
    exists_extensionTau0TriangularPaper_witness (γ := 0) (by norm_num)
  have hdro :=
    (hall hT zero_lt_one hw₀ hw₀_pos le_rfl zero_lt_one (-(1 / 4)) (fun _ ↦ 0) v.x v.α).mpr
      ⟨v, rfl, rfl, hv⟩
  exact not_exists_droCompliance_tau0_witness le_rfl zero_lt_one ⟨v.x, v.α, hdro⟩

/-- The literal Remark 3 equivalence also fails when `γ` is restricted to `Set.Ioo 0 1`
(witnessed at `γ = 1 / 2`). -/
theorem not_extensionTau0TriangularPaper_equiv_droCompliance_Ioo :
    ¬ ∀ {m d n : ℕ} {T : StructuralTruss m d}, T.IsWellPosed →
      ∀ {h : ℝ}, 0 < h → ∀ {w₀ : Fin n → ℝ}, IsProbDist w₀ → (∀ i, 0 < w₀ i) →
      ∀ {γ : ℝ}, γ ∈ Set.Ioo 0 1 → ∀ (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
        (x : Fin m → ℝ) (α : ℝ),
        droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x α ↔
          ∃ v : ExtensionTau0TriangularVariables m n,
            v.x = x ∧ v.α = α ∧ extensionTau0TriangularPaperFeasible T w₀ h γ ν ξ v := by
  intro hall
  obtain ⟨hT, hw₀, hw₀_pos, v, hv⟩ :=
    exists_extensionTau0TriangularPaper_witness (γ := 1 / 2) le_rfl
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hdro := (hall hT zero_lt_one hw₀ hw₀_pos hγ (-(1 / 4)) (fun _ ↦ 0) v.x v.α).mpr
    ⟨v, rfl, rfl, hv⟩
  exact not_exists_droCompliance_tau0_witness hγ.1.le hγ.2 ⟨v.x, v.α, hdro⟩

/-- Repaired Remark 3 feasible set (`5.tex:140` fixed with `+ v.s₃ i`, matching `5.tex:87`). -/
def extensionTau0TriangularFeasible {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0TriangularVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧
    ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i) ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
    (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
    (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i))

/-- Unfolding formula for `extensionTau0TriangularFeasible`. -/
lemma extensionTau0TriangularFeasible_def {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionTau0TriangularFeasible T w₀ h γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i) ≤
          (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  rfl

/-- Characterization of `extensionTau0TriangularFeasible`. -/
@[simp, grind =]
lemma extensionTau0TriangularFeasible_iff {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0TriangularVariables m n) :
    extensionTau0TriangularFeasible T w₀ h γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + (v.s₁ i + v.s₂ i) / (6 * h ^ 2) + v.s₃ i) ≤
          (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s₁ i + v.cc₁ i, (!₂[v.s₁ i - v.cc₁ i, 2 * v.r₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₁ i + 1 / 4, (!₂[v.r₁ i - 1 / 4, v.cc₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.s₂ i + v.cc₂ i, (!₂[v.s₂ i - v.cc₂ i, 2 * v.r₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (v.r₂ i + 1 / 4, (!₂[v.r₂ i - 1 / 4, v.cc₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 5 * h / 6 ≤ v.s₃ i + v.cc₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α ≤ v.ca i + v.cc₁ i - v.cc₂ i) ∧
        (∀ i, 0 ≤ v.cc₁ i) ∧ (∀ i, v.cc₁ i ≤ h) ∧ (∀ i, 0 ≤ v.cc₂ i) ∧ (∀ i, v.cc₂ i ≤ h) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  exact Iff.rfl

/-- Objective of Remark 3 (`\eqref{Extension_tau0_Triangular_Compliance}`, `5.tex:139`). -/
def extensionTau0TriangularObj {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionTau0TriangularVariables m n) : ℝ :=
  ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal

/-- Unfolding formula for `extensionTau0TriangularObj`. -/
lemma extensionTau0TriangularObj_def {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionTau0TriangularObj T w₀ ξ =
      fun v ↦ ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal := by
  rfl

/-- Evaluation formula for `extensionTau0TriangularObj`. -/
@[simp, grind =]
lemma extensionTau0TriangularObj_apply {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionTau0TriangularVariables m n) :
    extensionTau0TriangularObj T w₀ ξ v = ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal := by
  rfl

/-- Feasibility equivalence between `\eqref{KDE-based approximation}` (with `triangularKernel`)
and the repaired Remark 3 problem `extensionTau0TriangularFeasible`. -/
theorem kdeApproxFeasible_triangularKernel_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) :
    kdeApproxFeasible T triangularKernel h w₀ γ ν ξ x α ↔
      ∃ v : ExtensionTau0TriangularVariables m n,
        v.x = x ∧ v.α = α ∧ extensionTau0TriangularFeasible T w₀ h γ ν ξ v := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  constructor
  · intro hfeas
    rw [kdeApproxFeasible_iff] at hfeas
    rcases hfeas with ⟨hx, hcomp, hle⟩
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ h1γ] at hle
    have hx_nn : ∀ j, 0 ≤ x j := ((StructuralTruss.mem_admissibleSet_iff T x).mp hx).1
    choose b q hsocp hcomp_eq using fun i ↦ exists_socp_eq_compliance hT hx_nn (hcomp i)
    have hsum_b : ∀ i, ∑ j, 2 * b i j = (T.compliance x (ξ i)).toReal := fun i ↦ by
      simpa using congrArg EReal.toReal (hcomp_eq i)
    choose u hu_feas hu_obj using fun i ↦
      exists_triangularUpsilon_eq_upsilonKernel hh ((T.compliance x (ξ i)).toReal - α)
    let v : ExtensionTau0TriangularVariables m n :=
      ⟨x, α, fun i ↦ (u i).cc₁, fun i ↦ (u i).cc₂, fun i ↦ (u i).ca, fun i ↦ (u i).s₁,
        fun i ↦ (u i).s₂, fun i ↦ (u i).s₃, fun i ↦ (u i).r₁, fun i ↦ (u i).r₂, b, q⟩
    refine ⟨v, rfl, rfl, ?_⟩
    have hu_all := fun i ↦ triangularUpsilonFeasible_iff.mp (hu_feas i)
    rw [extensionTau0TriangularFeasible_iff]
    refine ⟨hx, ?_, fun i ↦ (hu_all i).1, fun i ↦ (hu_all i).2.1, fun i ↦ (hu_all i).2.2.1,
      fun i ↦ (hu_all i).2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.1, fun i ↦ ?_,
      fun i ↦ (hu_all i).2.2.2.2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.2.2.2.1,
      fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.1, fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.2.1,
      fun i ↦ (hu_all i).2.2.2.2.2.2.2.2.2.2, hsocp⟩
    · refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) hle
      have hobj := hu_obj i
      rw [triangularUpsilonObj_apply] at hobj
      dsimp [v]; rw [hobj]
    · dsimp [v]; rw [hsum_b i]; exact (hu_all i).2.2.2.2.2.1
  · rintro ⟨v, rfl, rfl, hv⟩
    rw [extensionTau0TriangularFeasible_iff] at hv
    rcases hv with ⟨hx, hsum, hs1, hr1, hs2, hr2, hs3, hcc,
      hcc10, hcc1h, hcc20, hcc2h, hca0, hsocp⟩
    have hx_nn : ∀ j, 0 ≤ v.x j := ((StructuralTruss.mem_admissibleSet_iff T v.x).mp hx).1
    have hcomp_bound := fun i ↦ compliance_toReal_le_of_socp hT hx_nn (hsocp i)
    rw [kdeApproxFeasible_iff]
    refine ⟨hx, fun i ↦ (hcomp_bound i).1, ?_⟩
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ h1γ]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw₀ i)) hsum
    have htri : TriangularUpsilonFeasible h ((∑ j, 2 * v.b i j) - v.α)
        ⟨v.cc₁ i, v.cc₂ i, v.ca i, v.s₁ i, v.s₂ i, v.s₃ i, v.r₁ i, v.r₂ i⟩ :=
      triangularUpsilonFeasible_iff.mpr ⟨hs1 i, hr1 i, hs2 i, hr2 i, hs3 i, hcc i,
        hcc10 i, hcc1h i, hcc20 i, hcc2h i, hca0 i⟩
    have hmono := monotone_upsilonKernel isPaperKernel_triangularKernel hh
      (sub_le_sub_right (hcomp_bound i).2 v.α)
    have hweak := upsilonKernel_triangularKernel_le_triangularUpsilonObj hh htri
    rw [triangularUpsilonObj_apply] at hweak
    exact hmono.trans hweak

/-- Epigraph equivalence between `\eqref{KDE-based approximation}` (with `triangularKernel`) and
the repaired Remark 3 problem `\eqref{Extension_tau0_Triangular_Compliance}`. -/
theorem kdeApprox_triangularKernel_epigraph_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α r : ℝ) :
    (kdeApproxFeasible T triangularKernel h w₀ γ ν ξ x α ∧ kdeApproxObj T w₀ ξ x ≤ r) ↔
      ∃ v : ExtensionTau0TriangularVariables m n, v.x = x ∧ v.α = α ∧
        extensionTau0TriangularFeasible T w₀ h γ ν ξ v ∧
        extensionTau0TriangularObj T w₀ ξ v ≤ r := by
  have hfeas := kdeApproxFeasible_triangularKernel_iff_tau0Triangular hT hh hw₀ hγ ν ξ x α
  constructor
  · rintro ⟨hkde, hobj⟩
    obtain ⟨v, hx, hα, hv⟩ := hfeas.mp hkde
    refine ⟨v, hx, hα, hv, ?_⟩
    rw [extensionTau0TriangularObj_apply, hx]
    simpa [kdeApproxObj_apply] using hobj
  · rintro ⟨v, hx, hα, hv, hobj⟩
    refine ⟨hfeas.mpr ⟨v, hx, hα, hv⟩, ?_⟩
    rw [kdeApproxObj_apply, ← hx]
    simpa [extensionTau0TriangularObj_apply] using hobj

/-- Repaired Remark 3 feasibility and objective equivalence with `\eqref{DRO_Compliance}` at
`τ = 0` for any `IsDivGenerator φ` vanishing strictly at `1`. -/
theorem droCompliance_tau_zero_triangularKernel_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α : ℝ) :
    (droComplianceFeasible T triangularKernel h φ w₀ 0 γ ν ξ x α ↔
      ∃ v : ExtensionTau0TriangularVariables m n,
        v.x = x ∧ v.α = α ∧ extensionTau0TriangularFeasible T w₀ h γ ν ξ v) ∧
      droComplianceObj T φ w₀ 0 ξ x = kdeApproxObj T w₀ ξ x := by
  have h1 :=
    droCompliance_tau_zero_iff_kdeApprox T triangularKernel h hφ hφ_nn hφ_eq hw₀ hγ ν ξ x α
  exact ⟨h1.1.trans
    (kdeApproxFeasible_triangularKernel_iff_tau0Triangular hT hh hw₀.nonneg hγ ν ξ x α), h1.2⟩

/-- Repaired Remark 3 epigraph equivalence with `\eqref{DRO_Compliance}` at `τ = 0` for any
`IsDivGenerator φ` vanishing strictly at `1`. -/
theorem droCompliance_tau_zero_triangularKernel_epigraph_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T triangularKernel h φ w₀ 0 γ ν ξ x α ∧
      droComplianceObj T φ w₀ 0 ξ x ≤ r) ↔
      ∃ v : ExtensionTau0TriangularVariables m n, v.x = x ∧ v.α = α ∧
        extensionTau0TriangularFeasible T w₀ h γ ν ξ v ∧
        extensionTau0TriangularObj T w₀ ξ v ≤ r := by
  have h1 :=
    droCompliance_tau_zero_iff_kdeApprox T triangularKernel h hφ hφ_nn hφ_eq hw₀ hγ ν ξ x α
  rw [h1.1, h1.2]
  exact kdeApprox_triangularKernel_epigraph_iff_tau0Triangular hT hh hw₀.nonneg hγ ν ξ x α r

/-- Repaired Remark 3 optimal-value equality between `\eqref{DRO_Compliance}` at `τ = 0` and
`\eqref{Extension_tau0_Triangular_Compliance}` for any `IsDivGenerator φ` vanishing strictly
at `1`. -/
theorem iInf_droCompliance_tau_zero_triangularKernel_eq_iInf_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T triangularKernel h φ w₀ 0 γ ν ξ p.1 p.2}),
        ((droComplianceObj T φ w₀ 0 ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionTau0TriangularVariables m n //
        extensionTau0TriangularFeasible T w₀ h γ ν ξ v}),
        ((extensionTau0TriangularObj T w₀ ξ v.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v ↦ ?_
    have hiff := droCompliance_tau_zero_triangularKernel_iff_tau0Triangular
      hT hh hφ hφ_nn hφ_eq hw₀ hγ ν ξ v.1.x v.1.α
    have hp : droComplianceFeasible T triangularKernel h φ w₀ 0 γ ν ξ v.1.x v.1.α :=
      hiff.1.mpr ⟨v.1, rfl, rfl, v.2⟩
    refine iInf_le_of_le ⟨(v.1.x, v.1.α), hp⟩ ?_
    rw [hiff.2, kdeApproxObj_apply, extensionTau0TriangularObj_apply]
  · refine le_iInf fun p ↦ ?_
    have hiff := droCompliance_tau_zero_triangularKernel_iff_tau0Triangular
      hT hh hφ hφ_nn hφ_eq hw₀ hγ ν ξ p.1.1 p.1.2
    obtain ⟨v, hx, _, hv⟩ := hiff.1.mp p.2
    refine iInf_le_of_le ⟨v, hv⟩ ?_
    rw [extensionTau0TriangularObj_apply, hx, ← kdeApproxObj_apply T w₀ ξ p.1.1, ← hiff.2]

/-- Specialized Remark 3 feasibility and objective equivalence for modified $\chi^2$
divergence. -/
theorem droCompliance_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) :
    (droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x α ↔
      ∃ v : ExtensionTau0TriangularVariables m n,
        v.x = x ∧ v.α = α ∧ extensionTau0TriangularFeasible T w₀ h γ ν ξ v) ∧
      droComplianceObj T modifiedChiSqPhi w₀ 0 ξ x = kdeApproxObj T w₀ ξ x :=
  droCompliance_tau_zero_triangularKernel_iff_tau0Triangular hT hh
    isDivGenerator_modifiedChiSqPhi (fun t _ ↦ modifiedChiSqPhi_nonneg t)
    (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp) hw₀ hγ ν ξ x α

/-- Specialized Remark 3 optimal-value equality for modified $\chi^2$ divergence. -/
theorem iInf_droCompliance_tau_zero_modifiedChiSq_triangularKernel_eq_iInf_tau0Triangular
    {m d n : ℕ} {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ p.1 p.2}),
        ((droComplianceObj T modifiedChiSqPhi w₀ 0 ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionTau0TriangularVariables m n //
        extensionTau0TriangularFeasible T w₀ h γ ν ξ v}),
        ((extensionTau0TriangularObj T w₀ ξ v.1 : ℝ) : EReal) :=
  iInf_droCompliance_tau_zero_triangularKernel_eq_iInf_tau0Triangular hT hh
    isDivGenerator_modifiedChiSqPhi (fun t _ ↦ modifiedChiSqPhi_nonneg t)
    (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp) hw₀ hγ ν ξ

/-- End-to-end `\eqref{ECVaR}` feasibility equivalence at `τ = 0` for modified $\chi^2$ divergence
and `triangularKernel`. -/
theorem droECVaRFeasible_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x ↔
      ∃ v : ExtensionTau0TriangularVariables m n,
        v.x = x ∧ extensionTau0TriangularFeasible T w₀ h γ ν ξ v := by
  rw [droECVaRFeasible_iff_exists_droComplianceFeasible isPaperKernel_triangularKernel hh
    isDivGenerator_modifiedChiSqPhi hw₀ le_rfl hγ ν ξ x]
  constructor
  · rintro ⟨α, hfeas⟩
    obtain ⟨v, hx, _, hv⟩ :=
      (droCompliance_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular hT hh hw₀ hγ.2
        ν ξ x α).1.mp hfeas
    exact ⟨v, hx, hv⟩
  · rintro ⟨v, rfl, hv⟩
    have hfeas := (droCompliance_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular
      hT hh hw₀ hγ.2 ν ξ v.x v.α).1.mpr ⟨v, rfl, rfl, hv⟩
    exact ⟨v.α, hfeas⟩

/-- End-to-end `\eqref{ECVaR}` feasibility equivalence at `τ = 0` for modified $\chi^2$ divergence
and `triangularKernel` over the full confidence-level interval `γ ∈ [0, 1)` (`Set.Ico 0 1`). -/
theorem droECVaRFeasible_tau_zero_modifiedChiSq_triangularKernel_Ico_iff_tau0Triangular
    {m d n : ℕ} {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T triangularKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x ↔
      ∃ v : ExtensionTau0TriangularVariables m n,
        v.x = x ∧ extensionTau0TriangularFeasible T w₀ h γ ν ξ v := by
  have hsupp : ∀ y < -(1 : ℝ), triangularKernel y = 0 := fun y hy ↦ by
    rw [triangularKernel_apply, abs_of_neg (by linarith), max_eq_right (by linarith)]
  rw [droECVaRFeasible_Ico_iff_exists_droComplianceFeasible isPaperKernel_triangularKernel
    (M := 1) hsupp hh isDivGenerator_modifiedChiSqPhi hw₀ le_rfl hγ ν ξ x]
  constructor
  · rintro ⟨α, hfeas⟩
    obtain ⟨v, hx, _, hv⟩ :=
      (droCompliance_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular hT hh hw₀ hγ.2
        ν ξ x α).1.mp hfeas
    exact ⟨v, hx, hv⟩
  · rintro ⟨v, rfl, hv⟩
    have hfeas := (droCompliance_tau_zero_modifiedChiSq_triangularKernel_iff_tau0Triangular
      hT hh hw₀ hγ.2 ν ξ v.x v.α).1.mpr ⟨v, rfl, rfl, hv⟩
    exact ⟨v.α, hfeas⟩

end ExtensionTau0Triangular

end Papers.arxiv_2504_01678

end

end
