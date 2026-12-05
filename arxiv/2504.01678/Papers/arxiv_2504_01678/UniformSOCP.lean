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
public import Papers.arxiv_2504_01678.UniformKernel

/-!
# Uniform-Kernel SOCP Reformulation (`\eqref{Extension_Modified_Uniform_Compliance}` and Remark 2)

This module formalizes Section 4 of Fujiyama and Kanno (`arXiv:2504.01678`) under standard Lean
axioms:

- `ExtensionModifiedUniformVariables`, `extensionModifiedUniformFeasible`, and
  `extensionModifiedUniformObj`: `\eqref{Extension_Modified_Uniform_Compliance}` (`4.tex:46-88`),
  with epigraph, optimal-value, and ECVaR equivalences to `\eqref{Extension_Modified}`,
  `\eqref{DRO_Compliance}`, and `\eqref{ECVaR}` under `modifiedChiSqPhi` and `rectKernel`.
- Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`, `4.tex:92-119`):
  `ExtensionTau0UniformVariables`, `extensionTau0UniformFeasible`, `extensionTau0UniformObj`,
  with feasibility, epigraph, and optimal-value equivalences to `kdeApprox` and `τ = 0`
  `\eqref{DRO_Compliance}` / `\eqref{ECVaR}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open Filter Set BigOperators ProbabilityTheory

private lemma compliance_ne_top_and_toReal_le_of_socp {m d : ℕ} {T : StructuralTruss m d}
    (hT : T.IsWellPosed) {x b q : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, 0 ≤ x j) (hsocp : T.ComplianceSOCPConstraints x b q ξ) :
    T.compliance x ξ ≠ ⊤ ∧ (T.compliance x ξ).toReal ≤ ∑ j, 2 * b j := by
  have hle := compliance_le_socp_sum hT hx hsocp
  have h0 := compliance_nonneg T x ξ
  have hne_top : T.compliance x ξ ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
  have hne_bot : T.compliance x ξ ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0).ne'
  refine ⟨hne_top, ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
  exact hle

private lemma upsilonKernel_rectKernel_comp_le_uniformUpsilon {m d : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {x b q : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin d)} (α : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hsocp : T.ComplianceSOCPConstraints x b q ξ)
    {u : UniformUpsilonVariables}
    (huf : UniformUpsilonFeasible h ((∑ j, 2 * b j) - α) u) :
    upsilonKernel rectKernel h ((T.compliance x ξ).toReal - α) ≤ u.ca + u.s := by
  have hcomp := (compliance_ne_top_and_toReal_le_of_socp hT hx hsocp).2
  have hmono := monotone_upsilonKernel isPaperKernel_rectKernel hh (sub_le_sub_right hcomp α)
  refine hmono.trans ?_
  simpa [uniformUpsilonObj_apply] using upsilonKernel_rectKernel_le_uniformUpsilonObj hh huf

private lemma exists_socp_uniformUpsilon_of_compliance {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (α : ℝ)
    {ξ : Fin n → EuclideanSpace ℝ (Fin d)} (hcomp : ∀ i, T.compliance x (ξ i) ≠ ⊤) :
    ∃ (b q : Fin n → Fin m → ℝ) (ca cq s : Fin n → ℝ),
      (∀ i, T.ComplianceSOCPConstraints x (b i) (q i) (ξ i)) ∧
      (∀ i, ∑ j, 2 * b i j = (T.compliance x (ξ i)).toReal) ∧
      (∀ i, ca i + s i =
        upsilonKernel rectKernel h ((T.compliance x (ξ i)).toReal - α)) ∧
      (∀ i, UniformUpsilonFeasible h ((∑ j, 2 * b i j) - α) ⟨ca i, cq i, s i⟩) := by
  choose b q hbq using fun i ↦ exists_socp_eq_compliance hT hx (hcomp i)
  have hsum_eq : ∀ i, ∑ j, 2 * b i j = (T.compliance x (ξ i)).toReal := fun i ↦ by
    rw [← (hbq i).2, EReal.toReal_coe]
  choose u hu using fun i ↦
    exists_uniformUpsilon_eq_upsilonKernel hh ((T.compliance x (ξ i)).toReal - α)
  refine ⟨b, q, fun i ↦ (u i).ca, fun i ↦ (u i).cq, fun i ↦ (u i).s,
    fun i ↦ (hbq i).1, hsum_eq, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [uniformUpsilonObj_apply] using (hu i).2
  · rw [hsum_eq i]
    exact (hu i).1

/-! ### Section 4: `\eqref{Extension_Modified_Uniform_Compliance}` -/

section ExtensionModifiedUniformSOCP

/-- Decision variables for the uniform-kernel modified $\chi^2$ SOCP reformulation
`\eqref{Extension_Modified_Uniform_Compliance}`. -/
@[ext]
structure ExtensionModifiedUniformVariables (m n : ℕ) where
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
  /-- Auxiliary positive-part vector `y₁`. -/
  y₁ : Fin n → ℝ
  /-- Auxiliary positive-part vector `y₂`. -/
  y₂ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₁`. -/
  z₁ : Fin n → ℝ
  /-- SOCP auxiliary vector `z₂`. -/
  z₂ : Fin n → ℝ
  /-- Quadratic-region uniform-kernel variables `c_{qi}`. -/
  cq : Fin n → ℝ
  /-- Linear-excess uniform-kernel variables `c_{ai}`. -/
  ca : Fin n → ℝ
  /-- Epigraph auxiliary variables `s_i` bounding `c_{qi}^2 / (4h)`. -/
  s : Fin n → ℝ
  /-- Compliance SOCP primal auxiliary bar variables `b_{ij}`. -/
  b : Fin n → Fin m → ℝ
  /-- Compliance SOCP internal-force variables `q_{ij}`. -/
  q : Fin n → Fin m → ℝ

/-- Feasible set for `\eqref{Extension_Modified_Uniform_Compliance}`. -/
def extensionModifiedUniformFeasible {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedUniformVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧ (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
    (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
    (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
    (∀ i, v.ca i + v.s i - v.η₁ ≤ v.ι₁ i) ∧
    (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
    (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h) ∧
    (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i))

/-- Unfolding formula for `extensionModifiedUniformFeasible`. -/
lemma extensionModifiedUniformFeasible_def {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionModifiedUniformFeasible T w₀ h τ γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧
        (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, v.ca i + v.s i - v.η₁ ≤ v.ι₁ i) ∧
        (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h) ∧
        (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by rfl

/-- Characterization of `extensionModifiedUniformFeasible`. -/
@[simp, grind =]
lemma extensionModifiedUniformFeasible_iff {m d n : ℕ} (T : StructuralTruss m d)
    (w₀ : Fin n → ℝ) (h τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionModifiedUniformVariables m n) :
    extensionModifiedUniformFeasible T w₀ h τ γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧
        (∀ i, 0 ≤ v.y₁ i) ∧ (∀ i, 0 ≤ v.y₂ i) ∧
        (∀ i, WithLp.toLp 2 (v.z₂ i + v.lam₂, (!₂[v.z₂ i - v.lam₂, v.y₂ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₂ i + 2 * v.lam₂ ≤ v.y₂ i) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.η₂ ≤ v.ι₂ i) ∧
        (τ - 1) * v.lam₁ + v.η₁ + ∑ i, w₀ i * v.z₁ i ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.z₁ i + v.lam₁, (!₂[v.z₁ i - v.lam₁, v.y₁ i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, v.ι₁ i + 2 * v.lam₁ ≤ v.y₁ i) ∧
        (∀ i, v.ca i + v.s i - v.η₁ ≤ v.ι₁ i) ∧
        (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h) ∧
        (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) := by
  exact Iff.rfl

/-- Bridge extracting `UniformUpsilonFeasible` from `extensionModifiedUniformFeasible`. -/
lemma uniformUpsilonFeasible_of_extensionModifiedUniform {m d n : ℕ}
    {T : StructuralTruss m d} {w₀ : Fin n → ℝ} {h τ γ ν : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin d)} {v : ExtensionModifiedUniformVariables m n}
    (hv : extensionModifiedUniformFeasible T w₀ h τ γ ν ξ v) (i : Fin n) :
    UniformUpsilonFeasible h ((∑ j, 2 * v.b i j) - v.α) ⟨v.ca i, v.cq i, v.s i⟩ := by
  rw [extensionModifiedUniformFeasible_iff] at hv
  rw [uniformUpsilonFeasible_iff]
  exact ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i⟩

/-- Objective function of `\eqref{Extension_Modified_Uniform_Compliance}`. -/
def extensionModifiedUniformObj {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedUniformVariables m n) : ℝ :=
  (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i

/-- Unfolding formula for `extensionModifiedUniformObj`. -/
lemma extensionModifiedUniformObj_def {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ) :
    extensionModifiedUniformObj (m := m) w₀ τ =
      fun v ↦ (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by rfl

/-- Evaluation formula for `extensionModifiedUniformObj`. -/
@[simp, grind =]
lemma extensionModifiedUniformObj_apply {m n : ℕ} (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionModifiedUniformVariables m n) :
    extensionModifiedUniformObj w₀ τ v = (τ - 1) * v.lam₂ + v.η₂ + ∑ i, w₀ i * v.z₂ i := by rfl

/-- Lifting a feasible point of `\eqref{Extension_Modified}` (with `rectKernel`) to a feasible
point of `\eqref{Extension_Modified_Uniform_Compliance}` with identical `(x, α)` and objective. -/
theorem exists_extensionModifiedUniform_of_extensionModified {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {vm : ExtensionModifiedVariables m n}
    (hvm : extensionModifiedFeasible T rectKernel h w₀ τ γ ν ξ vm) :
    ∃ vu : ExtensionModifiedUniformVariables m n,
      vu.x = vm.x ∧ vu.α = vm.α ∧
      extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu ∧
      extensionModifiedUniformObj w₀ τ vu = extensionModifiedObj w₀ τ vm := by
  rw [extensionModifiedFeasible_iff] at hvm
  rcases hvm with
    ⟨hx, hcomp, hlam₁, hlam₂, hy₁, hy₂, hcone₂, hy₂_ge, hι₂, hsum₁, hcone₁, hy₁_ge, hι₁⟩
  have hx_nn : ∀ j, 0 ≤ vm.x j := ((StructuralTruss.mem_admissibleSet_iff T vm.x).mp hx).1
  obtain ⟨b, q, ca, cq, s, hsocp, hsum_eq, hups_eq, huf⟩ :=
    exists_socp_uniformUpsilon_of_compliance hT hh hx_nn vm.α hcomp
  let vu : ExtensionModifiedUniformVariables m n :=
    ⟨vm.x, vm.α, vm.lam₁, vm.lam₂, vm.η₁, vm.η₂, vm.ι₁, vm.ι₂, vm.y₁, vm.y₂, vm.z₁, vm.z₂,
      cq, ca, s, b, q⟩
  refine ⟨vu, rfl, rfl, ?_, by
      simp only [vu, extensionModifiedUniformObj_apply, extensionModifiedObj_apply]⟩
  rw [extensionModifiedUniformFeasible_iff]
  refine ⟨hx, hlam₁, hlam₂, hy₁, hy₂, hcone₂, hy₂_ge, fun i ↦ ?_, hsum₁, hcone₁, hy₁_ge,
    fun i ↦ ?_, fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).1,
    fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.1,
    fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.1,
    fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.2.1,
    fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.2.2, hsocp⟩
  · rw [hsum_eq i]; exact hι₂ i
  · rw [hups_eq i]; exact hι₁ i

/-- Projecting a feasible point of `\eqref{Extension_Modified_Uniform_Compliance}` onto a
feasible point of `\eqref{Extension_Modified}` (with `rectKernel`) with identical `(x, α)` and
objective. -/
theorem exists_extensionModified_of_extensionModifiedUniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {vu : ExtensionModifiedUniformVariables m n}
    (hvu : extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu) :
    ∃ vm : ExtensionModifiedVariables m n,
      vm.x = vu.x ∧ vm.α = vu.α ∧
      extensionModifiedFeasible T rectKernel h w₀ τ γ ν ξ vm ∧
      extensionModifiedObj w₀ τ vm = extensionModifiedUniformObj w₀ τ vu := by
  have huf := fun i ↦ uniformUpsilonFeasible_of_extensionModifiedUniform hvu i
  rw [extensionModifiedUniformFeasible_iff] at hvu
  rcases hvu with
    ⟨hx, hlam₁, hlam₂, hy₁, hy₂, hcone₂, hy₂_ge, hι₂, hsum₁, hcone₁, hy₁_ge, hι₁, _, _, _, _,
      _, hsocp⟩
  have hx_nn : ∀ j, 0 ≤ vu.x j := ((StructuralTruss.mem_admissibleSet_iff T vu.x).mp hx).1
  have hcomp : ∀ i,
      T.compliance vu.x (ξ i) ≠ ⊤ ∧ (T.compliance vu.x (ξ i)).toReal ≤ ∑ j, 2 * vu.b i j :=
    fun i ↦ compliance_ne_top_and_toReal_le_of_socp hT hx_nn (hsocp i)
  let vm : ExtensionModifiedVariables m n :=
    ⟨vu.x, vu.α, vu.lam₁, vu.lam₂, vu.η₁, vu.η₂, vu.ι₁, vu.ι₂, vu.y₁, vu.y₂, vu.z₁, vu.z₂⟩
  refine ⟨vm, rfl, rfl, ?_, by
      simp only [vm, extensionModifiedObj_apply, extensionModifiedUniformObj_apply]⟩
  rw [extensionModifiedFeasible_iff]
  refine ⟨hx, fun i ↦ (hcomp i).1, hlam₁, hlam₂, hy₁, hy₂, hcone₂, hy₂_ge, fun i ↦ ?_, hsum₁,
    hcone₁, hy₁_ge, fun i ↦ ?_⟩
  · exact (sub_le_sub_right (hcomp i).2 vu.η₂).trans (hι₂ i)
  · have hups :=
      upsilonKernel_rectKernel_comp_le_uniformUpsilon hT hh vu.α hx_nn (hsocp i) (huf i)
    exact (sub_le_sub_right hups vu.η₁).trans (hι₁ i)

/-- Epigraph equivalence at fixed `(x, α, r)` between `\eqref{Extension_Modified}` (with
`rectKernel`) and `\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem extensionModified_rectKernel_epigraph_iff_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α r : ℝ) :
    (∃ vm : ExtensionModifiedVariables m n, vm.x = x ∧ vm.α = α ∧
      extensionModifiedFeasible T rectKernel h w₀ τ γ ν ξ vm ∧
      extensionModifiedObj w₀ τ vm ≤ r) ↔
    (∃ vu : ExtensionModifiedUniformVariables m n, vu.x = x ∧ vu.α = α ∧
      extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu ∧
      extensionModifiedUniformObj w₀ τ vu ≤ r) := by
  constructor
  · rintro ⟨vm, rfl, rfl, hvm, hobj⟩
    obtain ⟨vu, hux, huα, hvu, huobj⟩ :=
      exists_extensionModifiedUniform_of_extensionModified hT hh hvm
    exact ⟨vu, hux, huα, hvu, huobj.le.trans hobj⟩
  · rintro ⟨vu, rfl, rfl, hvu, hobj⟩
    obtain ⟨vm, hmx, hmα, hvm, hmobj⟩ :=
      exists_extensionModified_of_extensionModifiedUniform hT hh hvu
    exact ⟨vm, hmx, hmα, hvm, hmobj.le.trans hobj⟩

/-- Optimal-value equality between `\eqref{Extension_Modified}` (with `rectKernel`) and
`\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem iInf_extensionModified_rectKernel_eq_iInf_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (vm : {vm : ExtensionModifiedVariables m n //
        extensionModifiedFeasible T rectKernel h w₀ τ γ ν ξ vm}),
        ((extensionModifiedObj w₀ τ vm.1 : ℝ) : EReal) =
      ⨅ (vu : {vu : ExtensionModifiedUniformVariables m n //
        extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu}),
        ((extensionModifiedUniformObj w₀ τ vu.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun vu ↦ ?_
    obtain ⟨vm, _, _, hvm_feas, hvm_obj⟩ :=
      exists_extensionModified_of_extensionModifiedUniform hT hh vu.2
    exact iInf_le_of_le ⟨vm, hvm_feas⟩ (EReal.coe_le_coe_iff.mpr hvm_obj.le)
  · refine le_iInf fun vm ↦ ?_
    obtain ⟨vu, _, _, hvu_feas, hvu_obj⟩ :=
      exists_extensionModifiedUniform_of_extensionModified hT hh vm.2
    exact iInf_le_of_le ⟨vu, hvu_feas⟩ (EReal.coe_le_coe_iff.mpr hvu_obj.le)

/-- End-to-end epigraph equivalence between `\eqref{DRO_Compliance}` (with `modifiedChiSqPhi` and
`rectKernel`) and `\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem droCompliance_modifiedChiSq_rectKernel_epigraph_iff_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T rectKernel h modifiedChiSqPhi w₀ τ γ ν ξ x α ∧
      droComplianceObj T modifiedChiSqPhi w₀ τ ξ x ≤ r) ↔
    ∃ vu : ExtensionModifiedUniformVariables m n, vu.x = x ∧ vu.α = α ∧
      extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu ∧
      extensionModifiedUniformObj w₀ τ vu ≤ r :=
  (droCompliance_modifiedChiSq_epigraph_iff_extensionModified hw₀ hw₀_pos hτ γ ν ξ x α r).trans
    (extensionModified_rectKernel_epigraph_iff_uniform hT hh w₀ τ γ ν ξ x α r)

/-- End-to-end optimal-value equality between `\eqref{DRO_Compliance}` (with `modifiedChiSqPhi`
and `rectKernel`) and `\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem iInf_droCompliance_rectKernel_eq_iInf_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T rectKernel h modifiedChiSqPhi w₀ τ γ ν ξ p.1 p.2}),
        ((droComplianceObj T modifiedChiSqPhi w₀ τ ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionModifiedUniformVariables m n //
        extensionModifiedUniformFeasible T w₀ h τ γ ν ξ v}),
        ((extensionModifiedUniformObj w₀ τ v.1 : ℝ) : EReal) :=
  (iInf_droCompliance_modifiedChiSq_eq_iInf_extensionModified hw₀ hw₀_pos hτ γ ν ξ).trans
    (iInf_extensionModified_rectKernel_eq_iInf_uniform hT hh w₀ τ γ ν ξ)

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with `modifiedChiSqPhi` and
`rectKernel`) and `\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem droECVaRFeasible_modifiedChiSq_rectKernel_iff_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T rectKernel h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedUniformVariables m n,
        v.x = x ∧ extensionModifiedUniformFeasible T w₀ h τ γ ν ξ v := by
  rw [droECVaRFeasible_modifiedChiSq_iff isPaperKernel_rectKernel hh hw₀ hw₀_pos hτ hγ ν ξ x]
  constructor
  · rintro ⟨vm, rfl, hvm⟩
    obtain ⟨vu, hux, _, hvu, _⟩ := exists_extensionModifiedUniform_of_extensionModified hT hh hvm
    exact ⟨vu, hux, hvu⟩
  · rintro ⟨vu, rfl, hvu⟩
    obtain ⟨vm, hmx, _, hvm, _⟩ := exists_extensionModified_of_extensionModifiedUniform hT hh hvu
    exact ⟨vm, hmx, hvm⟩

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` (with `modifiedChiSqPhi` and
`rectKernel`) and `\eqref{Extension_Modified_Uniform_Compliance}` over the full paper
confidence-level interval `γ ∈ [0, 1)` (`Set.Ico 0 1`, `3.tex:69`). -/
theorem droECVaRFeasible_modifiedChiSq_rectKernel_Ico_iff_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i)
    {τ : ℝ} (hτ : 0 < τ) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T rectKernel h modifiedChiSqPhi w₀ τ γ ν ξ x ↔
      ∃ v : ExtensionModifiedUniformVariables m n,
        v.x = x ∧ extensionModifiedUniformFeasible T w₀ h τ γ ν ξ v := by
  rw [droECVaRFeasible_modifiedChiSq_Ico_iff isPaperKernel_rectKernel (M := 1)
    (fun y hy ↦ rectKernel_eq_zero_of_one_lt_abs (by linarith [neg_le_abs y]))
    hh hw₀ hw₀_pos hτ hγ ν ξ x]
  constructor
  · rintro ⟨vm, rfl, hvm⟩
    obtain ⟨vu, hux, _, hvu, _⟩ := exists_extensionModifiedUniform_of_extensionModified hT hh hvm
    exact ⟨vu, hux, hvu⟩
  · rintro ⟨vu, rfl, hvu⟩
    obtain ⟨vm, hmx, _, hvm, _⟩ := exists_extensionModified_of_extensionModifiedUniform hT hh hvu
    exact ⟨vm, hmx, hvm⟩

end ExtensionModifiedUniformSOCP

/-! ### Section 4 (Remark 2): `\eqref{Extension_tau0_Uniform_Compliance}` -/

section ExtensionTau0UniformSOCP

/-- Decision variables for the `τ = 0` uniform-kernel SOCP reformulation
`\eqref{Extension_tau0_Uniform_Compliance}` (Remark 2). -/
@[ext]
structure ExtensionTau0UniformVariables (m n : ℕ) where
  /-- Cross-sectional areas of the `m` truss bars. -/
  x : Fin m → ℝ
  /-- CVaR auxiliary threshold `α`. -/
  α : ℝ
  /-- Linear-excess uniform-kernel variables `c_{ai}`. -/
  ca : Fin n → ℝ
  /-- Quadratic-region uniform-kernel variables `c_{qi}`. -/
  cq : Fin n → ℝ
  /-- Epigraph auxiliary variables `s_i` bounding `c_{qi}^2 / (4h)`. -/
  s : Fin n → ℝ
  /-- Compliance SOCP primal auxiliary bar variables `b_{ij}`. -/
  b : Fin n → Fin m → ℝ
  /-- Compliance SOCP internal-force variables `q_{ij}`. -/
  q : Fin n → Fin m → ℝ

/-- Feasible set for `\eqref{Extension_tau0_Uniform_Compliance}` (Remark 2). -/
def extensionTau0UniformFeasible {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0UniformVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧
    ∑ i, w₀ i * (v.ca i + v.s i) ≤ (1 - γ) * (ν - v.α) ∧
    (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
      EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
    (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) ∧
    (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h)

/-- Unfolding formula for `extensionTau0UniformFeasible`. -/
lemma extensionTau0UniformFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionTau0UniformFeasible T w₀ h γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + v.s i) ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
        (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h) := by rfl

/-- Characterization of `extensionTau0UniformFeasible`. -/
@[simp, grind =]
lemma extensionTau0UniformFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (h γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : ExtensionTau0UniformVariables m n) :
    extensionTau0UniformFeasible T w₀ h γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧
        ∑ i, w₀ i * (v.ca i + v.s i) ≤ (1 - γ) * (ν - v.α) ∧
        (∀ i, WithLp.toLp 2 (v.s i + h, (!₂[v.s i - h, v.cq i] :
          EuclideanSpace ℝ (Fin 2))) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, (∑ j, 2 * v.b i j) - v.α + h ≤ v.ca i + v.cq i) ∧
        (∀ i, T.ComplianceSOCPConstraints v.x (v.b i) (v.q i) (ξ i)) ∧
        (∀ i, 0 ≤ v.ca i) ∧ (∀ i, 0 ≤ v.cq i) ∧ (∀ i, v.cq i ≤ 2 * h) := by exact Iff.rfl

/-- Bridge extracting `UniformUpsilonFeasible` from `extensionTau0UniformFeasible`. -/
lemma uniformUpsilonFeasible_of_extensionTau0Uniform {m d n : ℕ} {T : StructuralTruss m d}
    {w₀ : Fin n → ℝ} {h γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {v : ExtensionTau0UniformVariables m n}
    (hv : extensionTau0UniformFeasible T w₀ h γ ν ξ v) (i : Fin n) :
    UniformUpsilonFeasible h ((∑ j, 2 * v.b i j) - v.α) ⟨v.ca i, v.cq i, v.s i⟩ := by
  rw [extensionTau0UniformFeasible_iff] at hv
  rw [uniformUpsilonFeasible_iff]
  exact ⟨hv.2.2.1 i, hv.2.2.2.1 i, hv.2.2.2.2.2.1 i, hv.2.2.2.2.2.2.1 i,
    hv.2.2.2.2.2.2.2 i⟩

/-- Objective function of `\eqref{Extension_tau0_Uniform_Compliance}` (Remark 2). -/
def extensionTau0UniformObj {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionTau0UniformVariables m n) : ℝ :=
  ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal

/-- Unfolding formula for `extensionTau0UniformObj`. -/
lemma extensionTau0UniformObj_def {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionTau0UniformObj T w₀ ξ = fun v ↦ ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal := by rfl

/-- Evaluation formula for `extensionTau0UniformObj`. -/
@[simp, grind =]
lemma extensionTau0UniformObj_apply {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionTau0UniformVariables m n) :
    extensionTau0UniformObj T w₀ ξ v = ∑ i, w₀ i * (T.compliance v.x (ξ i)).toReal := by rfl

/-- Feasibility equivalence between Remark 1 (`\eqref{KDE-based approximation}` with `rectKernel`)
and Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem kdeApproxFeasible_rectKernel_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) :
    kdeApproxFeasible T rectKernel h w₀ γ ν ξ x α ↔
      ∃ v : ExtensionTau0UniformVariables m n,
        v.x = x ∧ v.α = α ∧ extensionTau0UniformFeasible T w₀ h γ ν ξ v := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  constructor
  · intro hkde
    rw [kdeApproxFeasible_iff] at hkde
    rcases hkde with ⟨hx, hcomp, hineq⟩
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ h1γ] at hineq
    have hx_nn : ∀ j, 0 ≤ x j := ((StructuralTruss.mem_admissibleSet_iff T x).mp hx).1
    obtain ⟨b, q, ca, cq, s, hsocp, _, hups_eq, huf⟩ :=
      exists_socp_uniformUpsilon_of_compliance hT hh hx_nn α hcomp
    let v : ExtensionTau0UniformVariables m n := ⟨x, α, ca, cq, s, b, q⟩
    refine ⟨v, rfl, rfl, ?_⟩
    rw [extensionTau0UniformFeasible_iff]
    refine ⟨hx, ?_, fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).1,
      fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.1, hsocp,
      fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.1,
      fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.2.1,
      fun i ↦ (uniformUpsilonFeasible_iff.mp (huf i)).2.2.2.2⟩
    have hsum_u : ∑ i, w₀ i * (ca i + s i) =
        ∑ i, w₀ i * upsilonKernel rectKernel h ((T.compliance x (ξ i)).toReal - α) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (w₀ i * ·) (hups_eq i)
    exact hsum_u.le.trans hineq
  · rintro ⟨v, rfl, rfl, hv⟩
    have huf := fun i ↦ uniformUpsilonFeasible_of_extensionTau0Uniform hv i
    rw [extensionTau0UniformFeasible_iff] at hv
    rcases hv with ⟨hx, hsum, _, _, hsocp, _, _, _⟩
    have hx_nn : ∀ j, 0 ≤ v.x j := ((StructuralTruss.mem_admissibleSet_iff T v.x).mp hx).1
    rw [kdeApproxFeasible_iff]
    refine ⟨hx, fun i ↦ (compliance_ne_top_and_toReal_le_of_socp hT hx_nn (hsocp i)).1, ?_⟩
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ h1γ]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (upsilonKernel_rectKernel_comp_le_uniformUpsilon hT hh v.α hx_nn (hsocp i) (huf i))
      (hw₀ i)).trans hsum

/-- Epigraph equivalence between Remark 1 (`\eqref{KDE-based approximation}` with `rectKernel`)
and Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem kdeApprox_rectKernel_epigraph_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α r : ℝ) :
    (kdeApproxFeasible T rectKernel h w₀ γ ν ξ x α ∧ kdeApproxObj T w₀ ξ x ≤ r) ↔
      ∃ v : ExtensionTau0UniformVariables m n, v.x = x ∧ v.α = α ∧
        extensionTau0UniformFeasible T w₀ h γ ν ξ v ∧ extensionTau0UniformObj T w₀ ξ v ≤ r := by
  constructor
  · rintro ⟨hkde, hobj⟩
    obtain ⟨v, hvx, hvα, hv⟩ :=
      (kdeApproxFeasible_rectKernel_iff_tau0Uniform hT hh hw₀ hγ ν ξ x α).mp hkde
    refine ⟨v, hvx, hvα, hv, ?_⟩
    simpa [extensionTau0UniformObj_apply, kdeApproxObj_apply, hvx] using hobj
  · rintro ⟨v, rfl, rfl, hv, hobj⟩
    refine ⟨(kdeApproxFeasible_rectKernel_iff_tau0Uniform hT hh hw₀ hγ ν ξ v.x v.α).mpr
      ⟨v, rfl, rfl, hv⟩, ?_⟩
    simpa [extensionTau0UniformObj_apply, kdeApproxObj_apply] using hobj

/-- Feasibility equivalence between `\eqref{DRO_Compliance}` at `τ = 0` (with `rectKernel`) and
Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem droCompliance_tau_zero_rectKernel_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α : ℝ) :
    droComplianceFeasible T rectKernel h φ w₀ 0 γ ν ξ x α ↔
      ∃ v : ExtensionTau0UniformVariables m n,
        v.x = x ∧ v.α = α ∧ extensionTau0UniformFeasible T w₀ h γ ν ξ v :=
  (droCompliance_tau_zero_iff_kdeApprox T rectKernel h hφ hφ_nn hφ_eq hw₀ hγ ν ξ x α).1.trans
    (kdeApproxFeasible_rectKernel_iff_tau0Uniform hT hh hw₀.nonneg hγ ν ξ x α)

/-- Epigraph equivalence between `\eqref{DRO_Compliance}` at `τ = 0` (with `rectKernel`) and
Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem droCompliance_tau_zero_rectKernel_epigraph_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T rectKernel h φ w₀ 0 γ ν ξ x α ∧
      droComplianceObj T φ w₀ 0 ξ x ≤ r) ↔
    ∃ v : ExtensionTau0UniformVariables m n, v.x = x ∧ v.α = α ∧
      extensionTau0UniformFeasible T w₀ h γ ν ξ v ∧ extensionTau0UniformObj T w₀ ξ v ≤ r := by
  have htau0 := droCompliance_tau_zero_iff_kdeApprox T rectKernel h hφ hφ_nn hφ_eq hw₀ hγ ν ξ x α
  rw [htau0.1, htau0.2]
  exact kdeApprox_rectKernel_epigraph_iff_tau0Uniform hT hh hw₀.nonneg hγ ν ξ x α r

/-- Optimal-value equality between `\eqref{DRO_Compliance}` at `τ = 0` (with `rectKernel`) and
Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem iInf_droCompliance_tau_zero_rectKernel_eq_iInf_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T rectKernel h φ w₀ 0 γ ν ξ p.1 p.2}),
        ((droComplianceObj T φ w₀ 0 ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionTau0UniformVariables m n //
        extensionTau0UniformFeasible T w₀ h γ ν ξ v}),
        ((extensionTau0UniformObj T w₀ ξ v.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v ↦ ?_
    have hepi := (droCompliance_tau_zero_rectKernel_epigraph_iff_tau0Uniform
      hT hh hφ hφ_nn hφ_eq hw₀ hγ ν ξ v.1.x v.1.α (extensionTau0UniformObj T w₀ ξ v.1)).mpr
      ⟨v.1, rfl, rfl, v.2, le_rfl⟩
    exact iInf_le_of_le ⟨(v.1.x, v.1.α), hepi.1⟩ (EReal.coe_le_coe_iff.mpr hepi.2)
  · refine le_iInf fun p ↦ ?_
    obtain ⟨v, _, _, hv_feas, hv_obj⟩ :=
      (droCompliance_tau_zero_rectKernel_epigraph_iff_tau0Uniform
        hT hh hφ hφ_nn hφ_eq hw₀ hγ ν ξ p.1.1 p.1.2
        (droComplianceObj T φ w₀ 0 ξ p.1.1)).mp ⟨p.2, le_rfl⟩
    exact iInf_le_of_le ⟨v, hv_feas⟩ (EReal.coe_le_coe_iff.mpr hv_obj)

/-- Epigraph specialization of Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`) for the
modified $\chi^2$ divergence `modifiedChiSqPhi` at `τ = 0`. -/
theorem droCompliance_modifiedChiSq_tau_zero_rectKernel_epigraph_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α r : ℝ) :
    (droComplianceFeasible T rectKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x α ∧
      droComplianceObj T modifiedChiSqPhi w₀ 0 ξ x ≤ r) ↔
    ∃ v : ExtensionTau0UniformVariables m n, v.x = x ∧ v.α = α ∧
      extensionTau0UniformFeasible T w₀ h γ ν ξ v ∧ extensionTau0UniformObj T w₀ ξ v ≤ r :=
  droCompliance_tau_zero_rectKernel_epigraph_iff_tau0Uniform hT hh isDivGenerator_modifiedChiSqPhi
    (fun _ _ ↦ modifiedChiSqPhi_nonneg _) (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp)
    hw₀ hγ ν ξ x α r

/-- Optimal-value specialization of Remark 2 (`\eqref{Extension_tau0_Uniform_Compliance}`) for the
modified $\chi^2$ divergence `modifiedChiSqPhi` at `τ = 0`. -/
theorem iInf_droCompliance_modifiedChiSq_tau_zero_rectKernel_eq_iInf_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ //
        droComplianceFeasible T rectKernel h modifiedChiSqPhi w₀ 0 γ ν ξ p.1 p.2}),
        ((droComplianceObj T modifiedChiSqPhi w₀ 0 ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionTau0UniformVariables m n //
        extensionTau0UniformFeasible T w₀ h γ ν ξ v}),
        ((extensionTau0UniformObj T w₀ ξ v.1 : ℝ) : EReal) :=
  iInf_droCompliance_tau_zero_rectKernel_eq_iInf_tau0Uniform hT hh isDivGenerator_modifiedChiSqPhi
    (fun _ _ ↦ modifiedChiSqPhi_nonneg _) (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp)
    hw₀ hγ ν ξ

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` at `τ = 0` (with
`modifiedChiSqPhi` and `rectKernel`) and Remark 2
(`\eqref{Extension_tau0_Uniform_Compliance}`). -/
theorem droECVaRFeasible_modifiedChiSq_tau_zero_rectKernel_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T rectKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x ↔
      ∃ v : ExtensionTau0UniformVariables m n,
        v.x = x ∧ extensionTau0UniformFeasible T w₀ h γ ν ξ v := by
  rw [droECVaRFeasible_iff_exists_droComplianceFeasible isPaperKernel_rectKernel hh
    isDivGenerator_modifiedChiSqPhi hw₀ le_rfl hγ ν ξ x]
  simp_rw [droCompliance_tau_zero_rectKernel_iff_tau0Uniform hT hh isDivGenerator_modifiedChiSqPhi
    (fun _ _ ↦ modifiedChiSqPhi_nonneg _) (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp)
    hw₀ hγ.2 ν ξ x]
  exact ⟨fun ⟨_, v, hvx, _, hv⟩ ↦ ⟨v, hvx, hv⟩, fun ⟨v, hvx, hv⟩ ↦ ⟨v.α, v, hvx, rfl, hv⟩⟩

/-- End-to-end feasibility equivalence between `\eqref{ECVaR}` at `τ = 0` (with
`modifiedChiSqPhi` and `rectKernel`) and Remark 2
(`\eqref{Extension_tau0_Uniform_Compliance}`) over the full paper confidence-level interval
`γ ∈ [0, 1)` (`Set.Ico 0 1`, `3.tex:69`). -/
theorem droECVaRFeasible_modifiedChiSq_tau_zero_rectKernel_Ico_iff_tau0Uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T rectKernel h modifiedChiSqPhi w₀ 0 γ ν ξ x ↔
      ∃ v : ExtensionTau0UniformVariables m n,
        v.x = x ∧ extensionTau0UniformFeasible T w₀ h γ ν ξ v := by
  rw [droECVaRFeasible_Ico_iff_exists_droComplianceFeasible isPaperKernel_rectKernel (M := 1)
    (fun y hy ↦ rectKernel_eq_zero_of_one_lt_abs (by linarith [neg_le_abs y])) hh
    isDivGenerator_modifiedChiSqPhi hw₀ le_rfl hγ ν ξ x]
  simp_rw [droCompliance_tau_zero_rectKernel_iff_tau0Uniform hT hh isDivGenerator_modifiedChiSqPhi
    (fun _ _ ↦ modifiedChiSqPhi_nonneg _) (fun _ ht ↦ (modifiedChiSqPhi_eq_zero_iff ht).mp)
    hw₀ hγ.2 ν ξ x]
  exact ⟨fun ⟨_, v, hvx, _, hv⟩ ↦ ⟨v, hvx, hv⟩, fun ⟨v, hvx, hv⟩ ↦ ⟨v.α, v, hvx, rfl, hv⟩⟩

end ExtensionTau0UniformSOCP

end Papers.arxiv_2504_01678

end

end
