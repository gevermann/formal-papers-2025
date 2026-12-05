module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2511_23175.DiscreteMonotonicity
public import Papers.arxiv_2511_23175.DiscreteProperties

/-!
# Bilinear Optimization Formulation, CVaR Equivalence, Monotonicity, and VaR Big-M IP

This module formalizes Section 3 and Section 3.1 of Chandra and Tawarmalani (`arXiv:2511.23175v1`,
`Manuscript.tex`, lines 1710–1899):

- Assumption `A3` (`jointPolytope`): the closed convex polyhedral feasible region
  $\mathcal{X}_T = \{(x, T) : A x + B T \le c\}$, bridged to `Matrix.halfspacePolyhedron`.
- The bilinear optimization problem `(16)` (`bilinearFeasible`, `nuStar`, `nuStar_eq_sInf_bilinear`)
  computing $\nu^* = \min_{(x, T) \in \mathcal{X}_T} \mathbb{E}_{\alpha - \gamma}[T]$.
- Proposition 3 (`nuStar_one_eq_sInf_finCVaR`, `sInf_ruEpigraph_eq_finCVaR`): setting $w' = 0$
  reduces `(16)` to minimizing $\mathrm{CVaR}_\alpha[T]$, proved via the Rockafellar–Uryasev LP
  `(18)` and its dual scaling `w = (1 - \alpha) d`.
- Corollary 2 (`nuStar_mono_right`): monotonicity of $\nu^*$ in $\gamma \in (\alpha, 1]$.
- Section 3.1 (`varStar`, `nuStar_eq_varStar_of_algoAlpha`, `varBigMFeasible`,
  `varStar_eq_sInf_varBigM`): reduction of VaR minimization to $\nu^*$ via Algorithm 1, and exact
  equivalence with the standard Big-$M$ mixed-integer linear program `(19)`.

## Main declarations

* `Papers.«arxiv-2511.23175».jointPolytope`: polyhedral feasible region $\mathcal{X}_T$.
* `Papers.«arxiv-2511.23175».bilinearFeasible`, `nuStar`, `nuStar_eq_sInf_bilinear`:
  bilinear program `(16)` and exact optimal-value equivalence with `(15)`.
* `Papers.«arxiv-2511.23175».ruEpigraphSet`, `scaledCVaRWeightPolytope`,
  `sInf_ruEpigraph_eq_finCVaR`, `nuStar_one_eq_sInf_finCVaR`: Proposition 3 and Equations
  `(17)`–`(18)`.
* `Papers.«arxiv-2511.23175».nuStar_mono_right`: Corollary 2.
* `Papers.«arxiv-2511.23175».varStar`, `nuStar_eq_varStar_of_algoAlpha`, `varBigMFeasible`,
  `finVaR_le_of_mem_varBigM`, `varStar_eq_sInf_varBigM`: VaR reduction and Big-$M$ IP `(19)`.

## Source correspondence

* Assumption `A3` (`\label{assumption_XT_polytope}`, lines 1712–1714): `jointPolytope`,
  `convex_jointPolytope`, `isClosed_jointPolytope`.
* Problem `(15)` and `(16)` (`\label{eq:problem_definition}`, `\label{eq:bilenear_formulation}`,
  lines 1577–1579, 1729–1736): `nuStar`, `bilinearFeasible`, `nuStar_eq_sInf_bilinear`.
* Proposition 3 (`\label{prop:CVar_a_special_case}`, lines 1761–1828) and Equations `(17)`–`(18)`
  (`\label{eq:gamma_w_0}`, `\label{eq:Cvar_recc_def}`): `ruEpigraphSet`,
  `scaledCVaRWeightPolytope`, `sInf_ruEpigraph_eq_finCVaR`, `nuStar_one_eq_sInf_finCVaR`.
* Corollary 2 (`\label{prop:monotonicity_nu_star}`, lines 1857–1863): `nuStar_mono_right`.
* Section 3.1 and IP `(19)` (`\label{subsubsection_Var_min}`, `\label{eq:IP_Var_form}`,
  lines 1885–1898): `varStar`, `nuStar_eq_varStar_of_algoAlpha`, `varBigMFeasible`,
  `varStar_eq_sInf_varBigM`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Assumption A3: Joint polyhedron `X_T` -/

section JointPolytope

variable {ιl ιk ιn : Type*}

/-- Joint polyhedral feasible set
$\mathcal{X}_T = \{(x, T) \in \mathbb{R}^{\iota_k} \times \mathbb{R}^{\iota_n} \mid
A x + B T \le c\}$. -/
def jointPolytope [Fintype ιk] [Fintype ιn] (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ)
    (c : ιl → ℝ) : Set ((ιk → ℝ) × (ιn → ℝ)) :=
  {z | A *ᵥ z.1 + B *ᵥ z.2 ≤ c}

/-- Unfolding identity for `jointPolytope`. -/
lemma jointPolytope_def [Fintype ιk] [Fintype ιn] (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ)
    (c : ιl → ℝ) :
    jointPolytope A B c = {z | A *ᵥ z.1 + B *ᵥ z.2 ≤ c} :=
  rfl

/-- Membership characterization for `jointPolytope`. -/
@[simp, grind =]
lemma mem_jointPolytope_iff [Fintype ιk] [Fintype ιn] {A : Matrix ιl ιk ℝ}
    {B : Matrix ιl ιn ℝ} {c : ιl → ℝ} {z : (ιk → ℝ) × (ιn → ℝ)} :
    z ∈ jointPolytope A B c ↔ A *ᵥ z.1 + B *ᵥ z.2 ≤ c :=
  Iff.rfl

private def prodToSumLinearEquiv (ιk ιn : Type*) :
    ((ιk → ℝ) × (ιn → ℝ)) ≃L[ℝ] (ιk ⊕ ιn → ℝ) where
  toFun z := Sum.elim z.1 z.2
  invFun u := (fun i ↦ u (.inl i), fun j ↦ u (.inr j))
  map_add' z₁ z₂ := by ext (i | j) <;> rfl
  map_smul' a z := by ext (i | j) <;> rfl
  left_inv z := by ext i <;> rfl
  right_inv u := by ext (i | j) <;> rfl
  continuous_toFun := continuous_pi fun x ↦ by
    cases x with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i))
    (continuous_pi fun j ↦ continuous_apply (Sum.inr j))

private noncomputable def jointMatrix (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) :
    Matrix ιl (ιk ⊕ ιn) ℝ :=
  Matrix.of fun r ↦ Sum.elim (fun i ↦ A r i) (fun j ↦ B r j)

private lemma jointPolytope_eq_preimage_halfspacePolyhedron [Fintype ιk] [Fintype ιn]
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    jointPolytope A B c =
      (prodToSumLinearEquiv ιk ιn) ⁻¹' Matrix.halfspacePolyhedron (jointMatrix A B) c := by
  ext z
  rw [mem_jointPolytope_iff, Set.mem_preimage, Matrix.mem_halfspacePolyhedron_iff]
  have hmul : jointMatrix A B *ᵥ prodToSumLinearEquiv ιk ιn z = A *ᵥ z.1 + B *ᵥ z.2 := by
    ext r
    simp [jointMatrix, prodToSumLinearEquiv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hmul]

/-- `jointPolytope A B c` is convex (Assumption `A3`). -/
theorem convex_jointPolytope [Fintype ιk] [Fintype ιn] (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ)
    (c : ιl → ℝ) : Convex ℝ (jointPolytope A B c) := by
  rw [jointPolytope_eq_preimage_halfspacePolyhedron]
  exact (Matrix.convex_halfspacePolyhedron (jointMatrix A B) c).linear_preimage
    (prodToSumLinearEquiv ιk ιn).toLinearMap

/-- `jointPolytope A B c` is closed in `(ιk → ℝ) × (ιn → ℝ)` (Assumption `A3`). -/
theorem isClosed_jointPolytope [Fintype ιk] [Fintype ιn] (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ)
    (c : ιl → ℝ) : IsClosed (jointPolytope A B c) := by
  rw [jointPolytope_eq_preimage_halfspacePolyhedron]
  exact (Matrix.isClosed_halfspacePolyhedron (jointMatrix A B) c).preimage
    (prodToSumLinearEquiv ιk ιn).continuous

end JointPolytope

/-! ### Bilinear program and equivalence with ν* -/

section BilinearProgram

variable {XSpace ιn : Type*}

/-- Optimal value $\nu^* = \inf_{(x, T) \in \mathcal{X}_T} \mathbb{E}_{\alpha - \gamma}[T]$ of
the $\alpha\text{--}\gamma$ expectation minimization problem over `XT`. -/
noncomputable def nuStar [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    ℝ :=
  sInf ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT)

/-- Unfolding identity for `nuStar`. -/
lemma nuStar_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    nuStar p α γ XT = sInf ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT) :=
  rfl

/-- Feasible set of the bilinear program pairing `(z, q, w')` with `z ∈ XT`,
`q ∈ stPolytope p z.2`, and `w' ∈ weightPolytope p γ`. -/
def bilinearFeasible [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    Set ((XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) :=
  {ψ | ψ.1 ∈ XT ∧ ψ.2.1 ∈ stPolytope p ψ.1.2 ∧ ψ.2.2 ∈ weightPolytope p γ}

/-- Unfolding identity for `bilinearFeasible`. -/
lemma bilinearFeasible_def [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    bilinearFeasible p γ XT =
      {ψ | ψ.1 ∈ XT ∧ ψ.2.1 ∈ stPolytope p ψ.1.2 ∧ ψ.2.2 ∈ weightPolytope p γ} :=
  rfl

/-- Membership characterization for `bilinearFeasible`. -/
@[simp, grind =]
lemma mem_bilinearFeasible_iff [Fintype ιn] {p : ιn → ℝ} {γ : ℝ}
    {XT : Set (XSpace × (ιn → ℝ))}
    {ψ : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)} :
    ψ ∈ bilinearFeasible p γ XT ↔
      ψ.1 ∈ XT ∧ ψ.2.1 ∈ stPolytope p ψ.1.2 ∧ ψ.2.2 ∈ weightPolytope p γ :=
  Iff.rfl

/-- Objective value of the bilinear program evaluated at `ψ = ((x, T), (s, θ), w')`. -/
noncomputable def bilinearObj [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (ψ : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) : ℝ :=
  dualInnerObj p α γ ψ.1.2 ψ.2.2 ψ.2.1.1 ψ.2.1.2

/-- Unfolding identity for `bilinearObj`. -/
lemma bilinearObj_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (ψ : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) :
    bilinearObj p α γ ψ = dualInnerObj p α γ ψ.1.2 ψ.2.2 ψ.2.1.1 ψ.2.1.2 :=
  rfl

/-- Pointwise lower bound on `bilinearFeasible`: every feasible triple `(z, q, w')` satisfies
`discRangeExp p α γ z.2 ≤ bilinearObj p α γ (z, q, w')`. -/
lemma discRangeExp_le_bilinearObj [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) {XT : Set (XSpace × (ιn → ℝ))}
    {ψ : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)}
    (hψ : ψ ∈ bilinearFeasible p γ XT) :
    discRangeExp p α γ ψ.1.2 ≤ bilinearObj p α γ ψ := by
  have : Nonempty ιn := hp.nonempty
  obtain ⟨wα, hwα, _, _, hPα, _⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ1⟩ ψ.1.2
  have hinv_pos : 0 < (γ - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hαγ)
  rw [discRangeExp_def, bilinearObj_def, dualInnerObj_def]
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) hinv_pos.le
  · exact hPα.symm.trans_le (sum_mul_weight_le_dual hwα hψ.2.1)
  · simp_rw [mul_right_comm (ψ.1.2 _) (p _) (ψ.2.2 _)]
    exact le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ ψ.1.2) ⟨ψ.2.2, hψ.2.2, rfl⟩

/-- Exact equivalence between the risk minimization problem `nuStar` and the bilinear program:
`nuStar p α γ XT = sInf (bilinearObj p α γ '' bilinearFeasible p γ XT)` whenever `XT` is
nonempty and bounded below. -/
theorem nuStar_eq_sInf_bilinear [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) {XT : Set (XSpace × (ιn → ℝ))}
    (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT)) :
    nuStar p α γ XT = sInf (bilinearObj p α γ '' bilinearFeasible p γ XT) := by
  have : Nonempty ιn := hp.nonempty
  have hbil_ne : (bilinearFeasible p γ XT).Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    obtain ⟨q, hq⟩ := nonempty_stPolytope p z.2
    obtain ⟨w', hw'⟩ := nonempty_weightPolytope hp.sum_eq_one ⟨hα0.trans hαγ.le, hγ1⟩
    exact ⟨(z, q, w'), hz, hq, hw'⟩
  have hbil_bdd : BddBelow (bilinearObj p α γ '' bilinearFeasible p γ XT) := by
    refine ⟨nuStar p α γ XT, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (csInf_le hbdd ⟨ψ.1, hψ.1, rfl⟩).trans
      (discRangeExp_le_bilinearObj hp hα0 hαγ hγ1 hψ)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hbil_ne.image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (csInf_le hbdd ⟨ψ.1, hψ.1, rfl⟩).trans
      (discRangeExp_le_bilinearObj hp hα0 hαγ hγ1 hψ)
  · rw [nuStar_def]
    refine le_csInf (hXT_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, w', hw', hatt⟩ := exists_dualInnerObj_optimal hp hα0 hαγ hγ1 z.2
    exact (csInf_le hbil_bdd ⟨(z, q, w'), ⟨hz, hq, hw'⟩, rfl⟩).trans_eq hatt

end BilinearProgram

/-! ### Proposition 3: CVaR as the `w' = 0` (`γ = 1`) special case and LP `(18)` -/

section Proposition3CVaR

variable {XSpace ιn : Type*}

/-- Rockafellar–Uryasev epigraph feasible set
$\{(\eta, \Psi) \mid \Psi_i \ge (T_i - \eta) p_i / (1 - \alpha),\; \Psi_i \ge 0\}$. -/
def ruEpigraphSet (p : ιn → ℝ) (α : ℝ) (T : ιn → ℝ) : Set (ℝ × (ιn → ℝ)) :=
  {q | (∀ i, (T i - q.1) * p i / (1 - α) ≤ q.2 i) ∧ ∀ i, 0 ≤ q.2 i}

/-- Unfolding identity for `ruEpigraphSet`. -/
lemma ruEpigraphSet_def (p : ιn → ℝ) (α : ℝ) (T : ιn → ℝ) :
    ruEpigraphSet p α T = {q | (∀ i, (T i - q.1) * p i / (1 - α) ≤ q.2 i) ∧ ∀ i, 0 ≤ q.2 i} :=
  rfl

/-- Membership characterization for `ruEpigraphSet`. -/
@[simp, grind =]
lemma mem_ruEpigraphSet_iff {p : ιn → ℝ} {α : ℝ} {T : ιn → ℝ} {q : ℝ × (ιn → ℝ)} :
    q ∈ ruEpigraphSet p α T ↔
      (∀ i, (T i - q.1) * p i / (1 - α) ≤ q.2 i) ∧ ∀ i, 0 ≤ q.2 i :=
  Iff.rfl

/-- Dual scaled-weight polytope
$\{d \in [0, (1 - \alpha)^{-1}]^{\iota_n} \mid \sum_i d_i p_i = 1\}$. -/
def scaledCVaRWeightPolytope [Fintype ιn] (p : ιn → ℝ) (α : ℝ) : Set (ιn → ℝ) :=
  {d | (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 - α)⁻¹) ∧ ∑ i, d i * p i = 1}

/-- Unfolding identity for `scaledCVaRWeightPolytope`. -/
lemma scaledCVaRWeightPolytope_def [Fintype ιn] (p : ιn → ℝ) (α : ℝ) :
    scaledCVaRWeightPolytope p α =
      {d | (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 - α)⁻¹) ∧ ∑ i, d i * p i = 1} :=
  rfl

/-- Membership characterization for `scaledCVaRWeightPolytope`. -/
@[simp, grind =]
lemma mem_scaledCVaRWeightPolytope_iff [Fintype ιn] {p : ιn → ℝ} {α : ℝ} {d : ιn → ℝ} :
    d ∈ scaledCVaRWeightPolytope p α ↔
      (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 - α)⁻¹) ∧ ∑ i, d i * p i = 1 :=
  Iff.rfl

/-- Weight scaling equivalence `(1 - α)⁻¹ • w ↔ d` between `weightPolytope p α` and
`scaledCVaRWeightPolytope p α`. -/
lemma mem_scaledCVaRWeightPolytope_iff_smul_mem [Fintype ιn] {p : ιn → ℝ} {α : ℝ}
    (hα1 : α < 1) (d : ιn → ℝ) :
    d ∈ scaledCVaRWeightPolytope p α ↔ (fun i ↦ (1 - α) * d i) ∈ weightPolytope p α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  simp only [mem_scaledCVaRWeightPolytope_iff, mem_weightPolytope_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hd, hsum⟩
    refine ⟨fun i ↦ ⟨mul_nonneg h1α.le (hd i).1, ?_⟩, ?_⟩
    · calc (1 - α) * d i ≤ (1 - α) * (1 - α)⁻¹ := mul_le_mul_of_nonneg_left (hd i).2 h1α.le
        _ = 1 := mul_inv_cancel₀ h1α.ne'
    · calc ∑ i, ((1 - α) * d i) * p i = (1 - α) * ∑ i, d i * p i := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = 1 - α := by rw [hsum, mul_one]
  · rintro ⟨hw, hsum⟩
    refine ⟨fun i ↦ ⟨nonneg_of_mul_nonneg_right (hw i).1 h1α, ?_⟩, ?_⟩
    · calc d i = (1 - α)⁻¹ * ((1 - α) * d i) := by
            rw [← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul]
        _ ≤ (1 - α)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hw i).2 (inv_nonneg.mpr h1α.le)
        _ = (1 - α)⁻¹ := mul_one _
    · have hmul : (1 - α) * ∑ i, d i * p i = (1 - α) * 1 := by
        calc (1 - α) * ∑ i, d i * p i = ∑ i, ((1 - α) * d i) * p i := by
              simp_rw [mul_assoc, ← Finset.mul_sum]
          _ = (1 - α) * 1 := by rw [hsum, mul_one]
      exact mul_left_cancel₀ h1α.ne' hmul

/-- Weak and strong LP duality for the Rockafellar–Uryasev epigraph formulation and its dual
`scaledCVaRWeightPolytope`: both equal `finCVaR p α T`. -/
theorem sInf_ruEpigraph_eq_finCVaR [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (T : ιn → ℝ) :
    sInf ((fun q : ℝ × (ιn → ℝ) ↦ q.1 + ∑ i, q.2 i) '' ruEpigraphSet p α T) =
      finCVaR p α T ∧
    sSup ((fun d ↦ ∑ i, T i * d i * p i) '' scaledCVaRWeightPolytope p α) = finCVaR p α T := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hweak : ∀ (q : ℝ × (ιn → ℝ)) (d : ιn → ℝ),
      q ∈ ruEpigraphSet p α T → d ∈ scaledCVaRWeightPolytope p α →
      ∑ i, T i * d i * p i ≤ q.1 + ∑ i, q.2 i := fun q d hq hd ↦ by
    have hterm : ∀ i, T i * d i * p i ≤ d i * ((1 - α) * q.2 i) + q.1 * (d i * p i) :=
      fun i ↦ by
        have hi := hq.1 i
        have hi' : (T i - q.1) * p i ≤ (1 - α) * q.2 i := by linarith [(div_le_iff₀ h1α).mp hi]
        have hmul := mul_le_mul_of_nonneg_left hi' (hd.1 i).1
        linarith
    have hterm2 : ∀ i, d i * ((1 - α) * q.2 i) ≤ q.2 i := fun i ↦ by
      have hd1 : d i * (1 - α) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hd.1 i).2 h1α.le).trans_eq (inv_mul_cancel₀ h1α.ne')
      calc d i * ((1 - α) * q.2 i) = (d i * (1 - α)) * q.2 i := by ring
        _ ≤ 1 * q.2 i := mul_le_mul_of_nonneg_right hd1 (hq.2 i)
        _ = q.2 i := one_mul _
    calc ∑ i, T i * d i * p i
        ≤ ∑ i, (q.2 i + q.1 * (d i * p i)) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).trans (add_le_add (hterm2 i) le_rfl)
      _ = q.1 + ∑ i, q.2 i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd.2]; ring
  obtain ⟨w, hw, q, hq, hP, hD⟩ := exists_optimal_discTailIntegral hp ⟨hα0, hα1.le⟩ T
  have hCVaR_eq : discTailIntegral p α T = (1 - α) * finCVaR p α T :=
    discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ T
  let d0 : ιn → ℝ := fun i ↦ (1 - α)⁻¹ * w i
  have hd0 : d0 ∈ scaledCVaRWeightPolytope p α := by
    refine ⟨fun i ↦ ⟨mul_nonneg (inv_nonneg.mpr h1α.le) (hw.1 i).1, ?_⟩, ?_⟩
    · exact mul_le_of_le_one_right (inv_nonneg.mpr h1α.le) (hw.1 i).2
    · calc ∑ i, d0 i * p i = (1 - α)⁻¹ * ∑ i, w i * p i := by
              simp_rw [d0, mul_assoc, ← Finset.mul_sum]
          _ = 1 := by rw [hw.2, inv_mul_cancel₀ h1α.ne']
  have hd0_val : ∑ i, T i * d0 i * p i = finCVaR p α T := by
    calc ∑ i, T i * d0 i * p i = (1 - α)⁻¹ * ∑ i, T i * w i * p i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [d0]; ring
        _ = (1 - α)⁻¹ * discTailIntegral p α T := by rw [hP]
        _ = finCVaR p α T := by rw [hCVaR_eq, inv_mul_cancel_left₀ h1α.ne']
  let qru : ℝ × (ιn → ℝ) := (q.1, fun i ↦ q.2 i / (1 - α))
  have hqru : qru ∈ ruEpigraphSet p α T := by
    refine ⟨fun i ↦ ?_, fun i ↦ div_nonneg (hq.2 i) h1α.le⟩
    exact div_le_div_of_nonneg_right (by linarith [hq.1 i]) h1α.le
  have hqru_val : qru.1 + ∑ i, qru.2 i = finCVaR p α T := by
    dsimp only [qru]
    have hsum : ∑ i, q.2 i / (1 - α) = (1 - α)⁻¹ * ∑ i, q.2 i := by
      simp_rw [div_eq_mul_inv, mul_comm _ (1 - α)⁻¹, ← Finset.mul_sum]
    rw [hsum]
    have hval := hD.trans hCVaR_eq
    have hdiv : (1 - α)⁻¹ * ((1 - α) * q.1 + ∑ i, q.2 i) = finCVaR p α T := by
      rw [hval, inv_mul_cancel_left₀ h1α.ne']
    linarith [show (1 - α)⁻¹ * ((1 - α) * q.1 + ∑ i, q.2 i) =
      q.1 + (1 - α)⁻¹ * ∑ i, q.2 i by field_simp [h1α.ne']]
  have hmem_ru : qru.1 + ∑ i, qru.2 i ∈
      (fun q : ℝ × (ιn → ℝ) ↦ q.1 + ∑ i, q.2 i) '' ruEpigraphSet p α T :=
    ⟨qru, hqru, rfl⟩
  have hmem_d : ∑ i, T i * d0 i * p i ∈
      (fun d ↦ ∑ i, T i * d i * p i) '' scaledCVaRWeightPolytope p α :=
    ⟨d0, hd0, rfl⟩
  refine ⟨le_antisymm ?_ (le_csInf ⟨_, hmem_ru⟩ ?_),
    le_antisymm (csSup_le ⟨_, hmem_d⟩ ?_) ?_⟩
  · exact (csInf_le ⟨finCVaR p α T, by
      rintro _ ⟨q', hq', rfl⟩; exact hd0_val.symm.trans_le (hweak q' d0 hq' hd0)⟩
      hmem_ru).trans_eq hqru_val
  · rintro _ ⟨q', hq', rfl⟩
    exact hd0_val.symm.trans_le (hweak q' d0 hq' hd0)
  · rintro _ ⟨d', hd', rfl⟩
    exact (hweak qru d' hqru hd').trans_eq hqru_val
  · exact hd0_val.symm.trans_le
      (le_csSup ⟨finCVaR p α T, by
        rintro _ ⟨d', hd', rfl⟩; exact (hweak qru d' hqru hd').trans_eq hqru_val⟩ hmem_d)

/-- Fixing `w' = 0` in the bilinear program forces `γ = 1` (since `IsProbDist p`) and reduces
`nuStar` to minimizing `finCVaR p α T` over `XT`. -/
theorem nuStar_one_eq_sInf_finCVaR [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {XT : Set (XSpace × (ιn → ℝ))} (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT)) :
    nuStar p α 1 XT = sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) ∧
    (∀ w' : ιn → ℝ, w' = 0 → ∀ γ : ℝ, w' ∈ weightPolytope p γ → γ = 1) ∧
    nuStar p α 1 XT =
      sInf (bilinearObj p α 1 '' {ψ ∈ bilinearFeasible p 1 XT | ψ.2.2 = 0}) := by
  have hdisc_eq : ∀ z : XSpace × (ιn → ℝ), discRangeExp p α 1 z.2 = finCVaR p α z.2 := fun z ↦ by
    rw [discRangeExp_def, discTailIntegral_one hp z.2, sub_zero,
      discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
      inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
  have hnu_eq : nuStar p α 1 XT =
      sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) := by
    rw [nuStar_def]
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hdisc_eq z).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hdisc_eq z⟩
  have hγ_force : ∀ w' : ιn → ℝ, w' = 0 → ∀ γ : ℝ, w' ∈ weightPolytope p γ → γ = 1 := by
    rintro w' rfl γ hw'
    have hsum := hw'.2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hsum
    linarith
  have h0_mem : (0 : ιn → ℝ) ∈ weightPolytope p 1 :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hsub_ne : {ψ ∈ bilinearFeasible p 1 XT | ψ.2.2 = 0}.Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    obtain ⟨q, hq⟩ := nonempty_stPolytope p z.2
    exact ⟨(z, q, 0), ⟨hz, hq, h0_mem⟩, rfl⟩
  have hbdd_disc : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α 1 z.2) '' XT) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hdisc_eq z]
    exact hb ⟨z, hz, rfl⟩
  have hsub_bdd : BddBelow (bilinearObj p α 1 '' {ψ ∈ bilinearFeasible p 1 XT | ψ.2.2 = 0}) := by
    refine ⟨nuStar p α 1 XT, ?_⟩
    rintro _ ⟨ψ, ⟨hψ, _⟩, rfl⟩
    exact (csInf_le hbdd_disc ⟨ψ.1, hψ.1, rfl⟩).trans
      (discRangeExp_le_bilinearObj hp hα0 hα1 le_rfl hψ)
  have hsub_eq : nuStar p α 1 XT =
      sInf (bilinearObj p α 1 '' {ψ ∈ bilinearFeasible p 1 XT | ψ.2.2 = 0}) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf (hsub_ne.image _) ?_
      rintro _ ⟨ψ, ⟨hψ, _⟩, rfl⟩
      exact (csInf_le hbdd_disc ⟨ψ.1, hψ.1, rfl⟩).trans
        (discRangeExp_le_bilinearObj hp hα0 hα1 le_rfl hψ)
    · rw [hnu_eq]
      refine le_csInf (hXT_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, _, q, hq, _, hD⟩ := exists_optimal_discTailIntegral hp ⟨hα0, hα1.le⟩ z.2
      have hval : bilinearObj p α 1 (z, q, 0) = finCVaR p α z.2 := by
        rw [bilinearObj_def, dualInnerObj_def]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        rw [hD, discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
          inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
      exact (csInf_le hsub_bdd ⟨(z, q, 0), ⟨⟨hz, hq, h0_mem⟩, rfl⟩, rfl⟩).trans_eq hval
  exact ⟨hnu_eq, hγ_force, hsub_eq⟩

end Proposition3CVaR

/-! ### Corollary 2: Monotonicity of `nuStar` and Section 3.1 VaR Big-M IP -/

section MonotonicityAndVaRIP

variable {XSpace ιn : Type*}

/-- Monotonicity of `nuStar` in the upper probability level: for fixed `α ≥ 0` and
`α < γ₁ ≤ γ₂ ≤ 1`, `nuStar p α γ₁ XT ≤ nuStar p α γ₂ XT`. -/
theorem nuStar_mono_right [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ₁ γ₂ : ℝ}
    (hα0 : 0 ≤ α) (hγ₁ : α < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1)
    {XT : Set (XSpace × (ιn → ℝ))} (hXT_ne : XT.Nonempty)
    (hbdd₁ : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ₁ z.2) '' XT)) :
    nuStar p α γ₁ XT ≤ nuStar p α γ₂ XT := by
  have hbdd₂ : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ₂ z.2) '' XT) := by
    obtain ⟨b, hb⟩ := hbdd₁
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hb ⟨z, hz, rfl⟩).trans (discRangeExp_mono_right hp hα0 hγ₁ hγ₁₂ hγ₂ z.2)
  refine le_csInf (hXT_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (csInf_le hbdd₁ ⟨z, hz, rfl⟩).trans (discRangeExp_mono_right hp hα0 hγ₁ hγ₁₂ hγ₂ z.2)

/-- Optimal value $\nu^*_V = \inf_{(x, T) \in \mathcal{X}_T} \mathrm{VaR}_\gamma(T)$ of the
VaR minimization problem. -/
noncomputable def varStar [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    ℝ :=
  sInf ((fun z : XSpace × (ιn → ℝ) ↦ finVaR p γ z.2) '' XT)

/-- Unfolding identity for `varStar`. -/
lemma varStar_def [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    varStar p γ XT = sInf ((fun z : XSpace × (ιn → ℝ) ↦ finVaR p γ z.2) '' XT) :=
  rfl

/-- Exact reduction of `varStar p γ XT` to `nuStar p α γ XT` for every `α` above the threshold
`algoAlpha hp hγ0 hγ1 hb`. -/
theorem nuStar_eq_varStar_of_algoAlpha [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha hp hγ0 hγ1 hb ≤ α) (hα_hi : α < γ)
    (XT : Set (XSpace × (ιn → ℝ))) :
    nuStar p α γ XT = varStar p γ XT := by
  rw [nuStar_def, varStar_def]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (discRangeExp_eq_finVaR_of_algoAlpha hp hγ0 hγ1 hb hα_lo hα_hi z.2).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, discRangeExp_eq_finVaR_of_algoAlpha hp hγ0 hγ1 hb hα_lo hα_hi z.2⟩

/-- Feasible set of the classical Big-$M$ integer programming formulation for VaR minimization:
`((z, κ), (x, T))` with `z ∈ {0, 1}^{ιn}`, `∑ z_i p_i ≥ γ`, `(x, T) ∈ XT`, and
`T_i ≤ κ + M * (1 - z_i)`. -/
def varBigMFeasible [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ)))
    (M : ℝ) : Set ((ιn → ℝ) × ℝ × (XSpace × (ιn → ℝ))) :=
  {q | q.2.2 ∈ XT ∧ (∀ i, Optimization.IsBinary (q.1 i)) ∧
    γ ≤ ∑ i, q.1 i * p i ∧ ∀ i, q.2.2.2 i ≤ q.2.1 + M * (1 - q.1 i)}

/-- Unfolding identity for `varBigMFeasible`. -/
lemma varBigMFeasible_def [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (XT : Set (XSpace × (ιn → ℝ)))
    (M : ℝ) :
    varBigMFeasible p γ XT M =
      {q | q.2.2 ∈ XT ∧ (∀ i, Optimization.IsBinary (q.1 i)) ∧
        γ ≤ ∑ i, q.1 i * p i ∧ ∀ i, q.2.2.2 i ≤ q.2.1 + M * (1 - q.1 i)} :=
  rfl

/-- Membership characterization for `varBigMFeasible`. -/
@[simp, grind =]
lemma mem_varBigMFeasible_iff [Fintype ιn] {p : ιn → ℝ} {γ : ℝ}
    {XT : Set (XSpace × (ιn → ℝ))} {M : ℝ} {q : (ιn → ℝ) × ℝ × (XSpace × (ιn → ℝ))} :
    q ∈ varBigMFeasible p γ XT M ↔
      q.2.2 ∈ XT ∧ (∀ i, Optimization.IsBinary (q.1 i)) ∧
        γ ≤ ∑ i, q.1 i * p i ∧ ∀ i, q.2.2.2 i ≤ q.2.1 + M * (1 - q.1 i) :=
  Iff.rfl

/-- Soundness of the Big-$M$ VaR IP: any feasible `(z, κ, xt)` satisfies `finVaR p γ xt.2 ≤ κ`
(and hence `varStar p γ XT ≤ κ` when `varStar` is bounded below). -/
lemma finVaR_le_of_mem_varBigM [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) {XT : Set (XSpace × (ιn → ℝ))} {M : ℝ}
    {q : (ιn → ℝ) × ℝ × (XSpace × (ιn → ℝ))} (hq : q ∈ varBigMFeasible p γ XT M) :
    finVaR p γ q.2.2.2 ≤ q.2.1 := by
  classical
  have : Nonempty ιn := hp.nonempty
  obtain ⟨_, hbin, hsum, hle⟩ := hq
  have hcdf : γ ≤ finCdf p q.2.2.2 q.2.1 := by
    have hsplit : ∑ i : ιn, q.1 i * p i ≤
        ∑ i : ιn, {i | q.2.2.2 i ≤ q.2.1}.indicator p i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases hbin i with h0 | h1
      · rw [h0, zero_mul]
        exact Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) _
      · have hTi : q.2.2.2 i ≤ q.2.1 := by simpa [h1] using hle i
        rw [h1, one_mul, Set.indicator_of_mem hTi p]
    rw [finCdf_apply]
    exact hsum.trans hsplit
  rw [finVaR_def]
  refine csInf_le ?_ hcdf
  refine ⟨Finset.univ.inf' Finset.univ_nonempty q.2.2.2, fun η hη ↦ ?_⟩
  by_contra! hlt
  have hcdf0 : finCdf p q.2.2.2 η = 0 := by
    rw [finCdf_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (fun hle' ↦ hlt.not_ge ((Finset.inf'_le q.2.2.2 (Finset.mem_univ i)).trans hle')) p
  have hη' : γ ≤ finCdf p q.2.2.2 η := hη
  linarith [hγ0, hη', hcdf0]

/-- Exactness of the Big-$M$ VaR IP: when `M` dominates `T i - finVaR p γ T` on `XT`,
`varStar p γ XT` equals the optimal value of the Big-$M$ integer program. -/
theorem varStar_eq_sInf_varBigM [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {XT : Set (XSpace × (ιn → ℝ))} (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ finVaR p γ z.2) '' XT)) {M : ℝ}
    (hM : ∀ z ∈ XT, ∀ i, z.2 i - finVaR p γ z.2 ≤ M) :
    varStar p γ XT = sInf ((fun q ↦ q.2.1) '' varBigMFeasible p γ XT M) := by
  classical
  have hmem_of : ∀ z ∈ XT,
      ((fun i ↦ if z.2 i ≤ finVaR p γ z.2 then (1 : ℝ) else 0), finVaR p γ z.2, z) ∈
        varBigMFeasible p γ XT M := fun z hz ↦ by
    refine ⟨hz, fun i ↦ Optimization.isBinary_ite _, ?_, fun i ↦ ?_⟩
    · have hcdf := le_finCdf_finVaR hp ⟨hγ0, hγ1⟩ z.2
      rw [finCdf_apply] at hcdf
      refine hcdf.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hi : z.2 i ≤ finVaR p γ z.2 <;> simp [hi]
    · by_cases hi : z.2 i ≤ finVaR p γ z.2
      · simp only [hi, ↓reduceIte, sub_self, mul_zero, add_zero]
      · simp only [hi, ↓reduceIte, sub_zero, mul_one]; linarith [hM z hz i]
  have hfeas_ne : (varBigMFeasible p γ XT M).Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    exact ⟨_, hmem_of z hz⟩
  have hbigM_bdd : BddBelow ((fun q ↦ q.2.1) '' varBigMFeasible p γ XT M) := by
    refine ⟨varStar p γ XT, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (csInf_le hbdd ⟨q.2.2, hq.1, rfl⟩).trans (finVaR_le_of_mem_varBigM hp hγ0 hq)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hfeas_ne.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (csInf_le hbdd ⟨q.2.2, hq.1, rfl⟩).trans (finVaR_le_of_mem_varBigM hp hγ0 hq)
  · rw [varStar_def]
    refine le_csInf (hXT_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact csInf_le hbigM_bdd ⟨_, hmem_of z hz, rfl⟩

end MonotonicityAndVaRIP

end Papers.arxiv_2511_23175
