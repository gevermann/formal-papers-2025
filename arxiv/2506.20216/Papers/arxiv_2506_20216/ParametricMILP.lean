/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import Papers.arxiv_2506_20216.Coverage
public import Papers.arxiv_2506_20216.Model

/-!
# Parametric Concave Closure (`Ĩ_d`), Proposition 1, Speed-Aware MCND-U (`P₂`), and MILP Equivalence

Formalization of Section 3.3 (`\eqref{eq:prob_formulation}`) and Section 4.1–4.2
(`\eqref{eq:set_CPT}`, `\eqref{eq:interpGV}`, Proposition `\ref{Prop1}`, and
`\eqref{eq:prob_formulation_joint_optimization}`) of Rosolia et al. (`arXiv:2506.20216`):

1. **Hypercube vertex domain (`Z_d`)**: `hypercubeVertexSet` (`\eqref{eq:set_CPT}`), binary
   characterization `mem_hypercubeVertexSet_iff_binary`, and exact cardinality `2 ^ n_O`
   (`card_hypercubeVertexSet`).
2. **Parametric LP coverage extension (`Ĩ_d(z_d)`)**: `paramCoverage` (`\eqref{eq:interpGV}`),
   LP attainment `exists_attains_paramCoverage`, global concavity `concaveOn_paramCoverage` on
   `[0, 1]^{O}`, and lower bound `coverageFun_le_paramCoverage` vs the multilinear extension.
3. **Proposition 1**: exactness `prop1_paramCoverage_exact`
   (`I_d(z_d) = Ĩ_d(z_d)`) at all integer points `z_d ∈ Z_d` together with simplex-fiber
   singleton uniqueness `prop1_unique_simplex_witness`.
4. **Speed-Aware MCND-U (`P₂`) and MILP reformulation**: `IsFeasibleP2`, `objP2`, `optValP2`,
   `IsOptimalP2`, `IsFeasibleMILP`, `objMILP`, `optValMILP`, `IsOptimalMILP`, exact feasibility,
   objective, optimal-value (`optValMILP_eq_optValP2`), and optimal-solution (`isOptimalMILP_iff`)
   equivalence between the MILP (`\eqref{eq:prob_formulation_joint_optimization}`) and `P₂`
   (`\eqref{eq:prob_formulation}`), optimal solution attainment (`exists_isOptimalP2`,
   `exists_isOptimalMILP`), and parametric `γ`-tradeoff monotonicity (`p2_gamma_tradeoff_monotone`).

## Main declarations

- `Papers.arxiv_2506_20216.hypercubeVertexSet`,
  `Papers.arxiv_2506_20216.card_hypercubeVertexSet`: hypercube vertex set `Z_d`
  (`2^{n_O}` points).
- `Papers.arxiv_2506_20216.paramCoverage`,
  `Papers.arxiv_2506_20216.concaveOn_paramCoverage`,
  `Papers.arxiv_2506_20216.coverageFun_le_paramCoverage`: parametric LP concave closure `Ĩ_d`.
- `Papers.arxiv_2506_20216.prop1_paramCoverage_exact`,
  `Papers.arxiv_2506_20216.prop1_unique_simplex_witness`: Proposition 1.
- `Papers.arxiv_2506_20216.IsFeasibleP2`, `Papers.arxiv_2506_20216.objP2`,
  `Papers.arxiv_2506_20216.optValP2`, `Papers.arxiv_2506_20216.IsOptimalP2`,
  `Papers.arxiv_2506_20216.IsFeasibleMILP`, `Papers.arxiv_2506_20216.objMILP`,
  `Papers.arxiv_2506_20216.optValMILP`, `Papers.arxiv_2506_20216.IsOptimalMILP`,
  `Papers.arxiv_2506_20216.optValP2_zero_eq_optCostP1`,
  `Papers.arxiv_2506_20216.isOptimalP2_zero_iff`,
  `Papers.arxiv_2506_20216.exists_min_objMILP_simplex_eq`,
  `Papers.arxiv_2506_20216.optValMILP_eq_optValP2`,
  `Papers.arxiv_2506_20216.isOptimalMILP_iff`,
  `Papers.arxiv_2506_20216.exists_isOptimalP2`,
  `Papers.arxiv_2506_20216.p2_gamma_tradeoff_monotone`: exact MILP reformulation of `P₂`.

## Source correspondence

Corresponds to Section 3.3 (`\eqref{eq:prob_formulation}`) and Section 4.1–4.2
(`\eqref{eq:set_CPT}`–`\eqref{eq:prob_formulation_joint_optimization}`, Proposition `\ref{Prop1}`)
of `arXiv:2506.20216v1` (`sec3-model.tex`,
`sec4-solution.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open BigOperators Finset TauCeti
open Optimization.ConcaveClosure PaperLib.Optimization.PseudoBoolean

namespace Papers.arxiv_2506_20216

/-! ### 1. Hypercube Vertex Domain `Z_d` (`2^{n_O}` points) -/

section HypercubeDomain

variable (O : Type*) [Fintype O] [DecidableEq O]

/-- Finite set `Z_d = {z_d^1, ..., z_d^{2^{n_O}}} ⊆ {0, 1}^{O}` of all Boolean hypercube
vertices (`\eqref{eq:set_CPT}`). -/
noncomputable def hypercubeVertexSet : Finset (O → ℝ) :=
  by classical exact Finset.univ.image (hypercubeVertex (O := O))

/-- Membership characterization for `hypercubeVertexSet`. -/
@[simp, grind =]
lemma mem_hypercubeVertexSet_iff (z : O → ℝ) :
    z ∈ hypercubeVertexSet O ↔ ∃ b : O → Bool, hypercubeVertex b = z := by
  unfold hypercubeVertexSet
  simp

/-- Boolean vector decoding a binary point `z : O → ℝ`. -/
noncomputable def boolOfBinaryVec {O : Type*} (z : O → ℝ) : O → Bool :=
  fun o ↦ by classical exact decide (z o = 1)

@[simp]
lemma boolOfBinaryVec_eq_true_iff {O : Type*} (z : O → ℝ) (o : O) :
    boolOfBinaryVec z o = true ↔ z o = 1 := by
  unfold boolOfBinaryVec
  simp

theorem hypercubeVertex_boolOfBinaryVec {O : Type*} {z : O → ℝ}
    (hz : ∀ o : O, z o = 0 ∨ z o = 1) :
    hypercubeVertex (boolOfBinaryVec z) = z := by
  ext o
  rw [hypercubeVertex_apply]
  rcases hz o with h0 | h1
  · have hnot : ¬ boolOfBinaryVec z o = true := by simp [h0]
    simp [Bool.eq_false_iff.mpr hnot, h0]
  · simp [h1]

/-- A vector `z : O → ℝ` belongs to `Z_d` if and only if every coordinate `z_o` lies in `{0, 1}`. -/
theorem mem_hypercubeVertexSet_iff_binary (z : O → ℝ) :
    z ∈ hypercubeVertexSet O ↔ ∀ o : O, z o = 0 ∨ z o = 1 := by
  rw [mem_hypercubeVertexSet_iff]
  constructor
  · rintro ⟨b, rfl⟩ o
    rw [hypercubeVertex_apply]
    cases b o <;> simp
  · intro hz
    exact ⟨boolOfBinaryVec z, hypercubeVertex_boolOfBinaryVec hz⟩

/-- Cardinality of `Z_d` is `n_comb = 2^{n_O}` (`\eqref{eq:set_CPT}`). -/
theorem card_hypercubeVertexSet :
    (hypercubeVertexSet O).card = 2 ^ Fintype.card O := by
  unfold hypercubeVertexSet
  rw [Finset.card_image_of_injective Finset.univ (hypercubeVertex_injective (O := O)),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

end HypercubeDomain

/-! ### 2. Parametric LP Concave Closure (`Ĩ_d`) and Proposition 1 -/

section ParametricClosure

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  {Item : Type*} [Fintype Item] [DecidableEq Item]

/-- Parametric LP concave closure `Ĩ_d(z_d)` (`\eqref{eq:interpGV}`) interpolating `I_d` over
`Z_d`. -/
noncomputable def paramCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (z : ↥N.origins → ℝ) : ℝ :=
  hypercubeConcaveClosure (coverageBool D inv d) z

/-- Definitional unfolding of `paramCoverage`. -/
lemma paramCoverage_def (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (z : ↥N.origins → ℝ) :
    paramCoverage D inv d z = hypercubeConcaveClosure (coverageBool D inv d) z := rfl

/-- Explicit LP representation of `paramCoverage` matching `\eqref{eq:interpGV}`:
`Ĩ_d(z_d) = max_{α_d ≥ 0} ∑_b α_d^b I_d(z_d^b)` subject to `∑_b α_d^b z_d^b = z_d`,
`∑_b α_d^b = 1`. -/
theorem paramCoverage_eq_concaveClosure (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (z : ↥N.origins → ℝ) :
    paramCoverage D inv d z =
      concaveClosure (hypercubeVertex (O := ↥N.origins))
        (fun b ↦ coverageFun D inv d (hypercubeVertex b)) z := by
  rw [paramCoverage_def, hypercubeConcaveClosure_def]
  congr 1
  ext b
  exact (coverageFun_hypercubeVertex D inv d b).symm

/-- For every `z_d ∈ [0, 1]^{O}`, the parametric LP `\eqref{eq:interpGV}` attains its maximum. -/
theorem exists_attains_paramCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) {z : ↥N.origins → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1) :
    ∃ α ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) z,
      paramCoverage D inv d z =
        ∑ b : ↥N.origins → Bool, α b * coverageFun D inv d (hypercubeVertex b) := by
  rw [← convexHull_range_hypercubeVertex] at hz
  obtain ⟨α, hα, heq⟩ := exists_attains_concaveClosure
    (hypercubeVertex (O := ↥N.origins)) (fun b ↦ coverageFun D inv d (hypercubeVertex b)) hz
  refine ⟨α, hα, ?_⟩
  rw [paramCoverage_eq_concaveClosure, heq]

/-- `Ĩ_d` is globally concave on `[0, 1]^{O}` (`sec4-solution.tex`, Section 4.1). -/
theorem concaveOn_paramCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1)
      (paramCoverage D inv d) :=
  concaveOn_hypercubeConcaveClosure (coverageBool D inv d)

/-- On `[0, 1]^{O}`, the multilinear coverage extension `I_d(z_d)` lower-bounds the parametric
concave closure `Ĩ_d(z_d)`. -/
theorem coverageFun_le_paramCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) {z : ↥N.origins → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1) :
    coverageFun D inv d z ≤ paramCoverage D inv d z := by
  rw [coverageFun_eq_evalReal, paramCoverage_def]
  exact evalReal_le_hypercubeConcaveClosure (coverageBool D inv d) hz

theorem paramCoverage_nonneg_of_mem_Icc (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V) {z : ↥N.origins → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1) :
    0 ≤ paramCoverage D inv d z :=
  (coverageFun_nonneg_of_mem_Icc D inv d hz).trans (coverageFun_le_paramCoverage D inv d hz)

/-- **Proposition 1**: at every hypercube vertex `z_d^b`, the simplex fiber
`\eqref{eq:interpGV}` is the singleton `{e_b}` (`α_d^b = 1` is the unique feasible solution). -/
theorem prop1_unique_simplex_witness (O : Type*) [Fintype O] [DecidableEq O] (b : O → Bool) :
    simplexCombSet (hypercubeVertex (O := O)) (hypercubeVertex b) = {Pi.single b 1} :=
  simplexCombSet_eq_singleton_of_notMem_convexHull (hypercubeVertex (O := O)) b
    (hypercubeVertex_notMem_convexHull_ne b)

/-- **Proposition 1**: for all integer points `z_d ∈ Z_d`,
`I_d(z_d) = Ĩ_d(z_d)`. -/
theorem prop1_paramCoverage_exact (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) {z : ↥N.origins → ℝ} (hz : z ∈ hypercubeVertexSet ↥N.origins) :
    coverageFun D inv d z = paramCoverage D inv d z := by
  obtain ⟨b, rfl⟩ := (mem_hypercubeVertexSet_iff ↥N.origins z).mp hz
  rw [coverageFun_hypercubeVertex, paramCoverage_def, hypercubeConcaveClosure_vertex]

/-- Binary-coordinate version of Proposition 1. -/
theorem prop1_paramCoverage_exact_binary (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) {z : ↥N.origins → ℝ} (hz : ∀ o : ↥N.origins, z o = 0 ∨ z o = 1) :
    coverageFun D inv d z = paramCoverage D inv d z :=
  prop1_paramCoverage_exact D inv d ((mem_hypercubeVertexSet_iff_binary ↥N.origins z).mpr hz)

end ParametricClosure

/-! ### 3. Speed-Aware MCND-U (`P₂`) and Exact MILP Equivalence -/

section SpeedAwareMILP

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  {Item : Type*} [Fintype Item] [DecidableEq Item]

/-- Total Next-Day Delivery unique-item coverage `∑_{d ∈ D} I_d(z_d)` across all destinations. -/
noncomputable def totalCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (z : V → ↥N.origins → ℝ) : ℝ :=
  ∑ d ∈ N.destinations, coverageFun D inv d (z d)

lemma totalCoverage_def (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (z : V → ↥N.origins → ℝ) :
    totalCoverage D inv z = ∑ d ∈ N.destinations, coverageFun D inv d (z d) := rfl

lemma coverageFun_congr_originsFor (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) {z₁ z₂ : ↥N.origins → ℝ} (h : ∀ o ∈ originsFor D d, z₁ o = z₂ o) :
    coverageFun D inv d z₁ = coverageFun D inv d z₂ := by
  rw [coverageFun_def, coverageFun_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsOd : s ⊆ originsFor D d := Finset.mem_powerset.mp hs
  have hp1 : (∏ i ∈ s, z₁ i) = ∏ i ∈ s, z₂ i :=
    Finset.prod_congr rfl fun i hi ↦ h i (hsOd hi)
  have hp2 : (∏ j ∈ originsFor D d \ s, (1 - z₁ j)) =
      ∏ j ∈ originsFor D d \ s, (1 - z₂ j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_sdiff.mp hj).1]
  rw [hp1, hp2]

/-- Feasibility predicate for the Speed-Aware MCND-U problem `P₂`
(`\eqref{eq:prob_formulation}`). -/
def IsFeasibleP2 (D : CommodityDemand N K) (x : ∀ k, D.PathId k → ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) : Prop :=
  IsBinaryPathSel D x ∧
    (∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ)) ∧
    (∀ d ∈ N.destinations, ∀ o : ↥N.origins, z d o = 0 ∨ z d o = 1) ∧
    (∀ k : K, z (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
      ∑ p : D.PathId k, pathShortWeight D k p * x k p)

/-- Characterization of `IsFeasibleP2`. -/
@[simp, grind =]
lemma isFeasibleP2_iff (D : CommodityDemand N K) (x : ∀ k, D.PathId k → ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) :
    IsFeasibleP2 D x y z ↔
      IsBinaryPathSel D x ∧
        (∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ)) ∧
        (∀ d ∈ N.destinations, ∀ o : ↥N.origins, z d o = 0 ∨ z d o = 1) ∧
        (∀ k : K, z (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
          ∑ p : D.PathId k, pathShortWeight D k p * x k p) :=
  Iff.rfl

/-- Objective function `∑_{e ∈ E} c_e y_e - γ ∑_{d ∈ D} I_d(z_d)` of `P₂`
(`\eqref{eq:prob_formulation}`). -/
noncomputable def objP2 (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) : ℝ :=
  truckDeploymentCost N y - γ * totalCoverage D inv z

lemma objP2_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) :
    objP2 D inv γ y z = truckDeploymentCost N y - γ * totalCoverage D inv z := rfl

/-- Optimal objective value of `P₂` (`\eqref{eq:prob_formulation}`). -/
noncomputable def optValP2 (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ x y z, IsFeasibleP2 D x y z ∧ objP2 D inv γ y z = val}

lemma optValP2_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ) :
    optValP2 D inv γ =
      sInf {val : ℝ | ∃ x y z, IsFeasibleP2 D x y z ∧ objP2 D inv γ y z = val} := rfl

/-- Global optimality of `(x, y, z)` for `P₂` (`\eqref{eq:prob_formulation}`). -/
def IsOptimalP2 (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) : Prop :=
  IsFeasibleP2 D x y z ∧
    ∀ x' y' z', IsFeasibleP2 D x' y' z' → objP2 D inv γ y z ≤ objP2 D inv γ y' z'

@[simp, grind =]
lemma isOptimalP2_iff (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) :
    IsOptimalP2 D inv γ x y z ↔
      IsFeasibleP2 D x y z ∧
        ∀ x' y' z', IsFeasibleP2 D x' y' z' → objP2 D inv γ y z ≤ objP2 D inv γ y' z' :=
  Iff.rfl

/-- At `γ = 0` (baseline cost-only optimization, Section 5.1), `P₂` has the exact same optimal
value as the minimum-cost MCND-U problem `P₁`. -/
theorem optValP2_zero_eq_optCostP1 (D : CommodityDemand N K) (inv : OriginInventory N Item) :
    optValP2 D inv 0 = optCostP1 D := by
  rw [optValP2_def, optCostP1_def]
  congr 1
  ext cost
  constructor
  · rintro ⟨x, y, z, ⟨hx, hcap, _, _⟩, rfl⟩
    refine ⟨x, y, ⟨hx, hcap⟩, ?_⟩
    simp [objP2_def]
  · rintro ⟨x, y, ⟨hx, hcap⟩, rfl⟩
    refine ⟨x, y, speedVarOfPathSel D x,
      ⟨hx, hcap, fun d _ o ↦ speedVarOfPathSel_binary D hx d o,
        fun k ↦ speedVarOfPathSel_commodity D x k⟩, ?_⟩
    simp [objP2_def]

/-- At `γ = 0`, `(x, y, z)` is globally optimal for `P₂` if and only if `(x, y, z)` is feasible
for `P₂` and `(x, y)` is globally optimal for `P₁`. -/
theorem isOptimalP2_zero_iff (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) :
    IsOptimalP2 D inv 0 x y z ↔ IsFeasibleP2 D x y z ∧ IsOptimalP1 D x y := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, ⟨hfeas.1, hfeas.2.1⟩, fun x' y' ⟨hx', hcap'⟩ ↦ ?_⟩
    have hfeas' : IsFeasibleP2 D x' y' (speedVarOfPathSel D x') :=
      ⟨hx', hcap', fun d _ o ↦ speedVarOfPathSel_binary D hx' d o,
        fun k ↦ speedVarOfPathSel_commodity D x' k⟩
    have hle := hmin x' y' (speedVarOfPathSel D x') hfeas'
    simpa [objP2_def] using hle
  · rintro ⟨hfeas, _, hmin⟩
    refine ⟨hfeas, fun x' y' z' hfeas' ↦ ?_⟩
    have hle := hmin x' y' ⟨hfeas'.1, hfeas'.2.1⟩
    simpa [objP2_def] using hle

/-- Feasibility predicate for the parametric MILP reformulation
(`\eqref{eq:prob_formulation_joint_optimization}`). -/
def IsFeasibleMILP (D : CommodityDemand N K) (x : ∀ k, D.PathId k → ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : V → (↥N.origins → Bool) → ℝ) : Prop :=
  IsBinaryPathSel D x ∧
    (∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ)) ∧
    (∀ d ∈ N.destinations, ∀ o : ↥N.origins, z d o = 0 ∨ z d o = 1) ∧
    (∀ k : K, z (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
      ∑ p : D.PathId k, pathShortWeight D k p * x k p) ∧
    (∀ d ∈ N.destinations, α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d))

@[simp, grind =]
lemma isFeasibleMILP_iff (D : CommodityDemand N K) (x : ∀ k, D.PathId k → ℝ)
    (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : V → (↥N.origins → Bool) → ℝ) :
    IsFeasibleMILP D x y z α ↔
      IsBinaryPathSel D x ∧
        (∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ)) ∧
        (∀ d ∈ N.destinations, ∀ o : ↥N.origins, z d o = 0 ∨ z d o = 1) ∧
        (∀ k : K, z (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
          ∑ p : D.PathId k, pathShortWeight D k p * x k p) ∧
        (∀ d ∈ N.destinations, α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d)) :=
  Iff.rfl

/-- Objective function `∑_{e ∈ E} c_e y_e - γ ∑_{d ∈ D} ∑_i α_d^i I_d(z_d^i)` of the MILP
(`\eqref{eq:prob_formulation_joint_optimization}`). -/
noncomputable def objMILP (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (y : TauCeti.Assignment Hom ℕ) (α : V → (↥N.origins → Bool) → ℝ) : ℝ :=
  truckDeploymentCost N y -
    γ * ∑ d ∈ N.destinations,
      ∑ b : ↥N.origins → Bool, α d b * coverageFun D inv d (hypercubeVertex b)

lemma objMILP_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (y : TauCeti.Assignment Hom ℕ) (α : V → (↥N.origins → Bool) → ℝ) :
    objMILP D inv γ y α =
      truckDeploymentCost N y -
        γ * ∑ d ∈ N.destinations,
          ∑ b : ↥N.origins → Bool, α d b * coverageFun D inv d (hypercubeVertex b) := rfl

/-- **Continuous-relaxation inner-`α` minimization** (`sec4-solution.tex`, Section 4.1–4.2): for
`γ ≥ 0` and any (possibly fractional) speed vectors `z_d ∈ [0, 1]^{O}`, minimizing
`objMILP D inv γ y α` over simplex weights `α_d ∈ Δ(Z_d, z_d)` attains
`∑_e c_e y_e - γ ∑_{d ∈ D} Ĩ_d(z_d)` and lower-bounds `objP2 D inv γ y z`. -/
theorem exists_min_objMILP_simplex_eq (D : CommodityDemand N K) (inv : OriginInventory N Item)
    {γ : ℝ} (hγ : 0 ≤ γ) (y : TauCeti.Assignment Hom ℕ) {z : V → ↥N.origins → ℝ}
    (hz : ∀ d ∈ N.destinations,
      z d ∈ Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1) :
    (∃ α : V → (↥N.origins → Bool) → ℝ,
      (∀ d ∈ N.destinations, α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d)) ∧
      objMILP D inv γ y α =
        truckDeploymentCost N y - γ * ∑ d ∈ N.destinations, paramCoverage D inv d (z d) ∧
      ∀ α' : V → (↥N.origins → Bool) → ℝ,
        (∀ d ∈ N.destinations, α' d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d)) →
        objMILP D inv γ y α ≤ objMILP D inv γ y α') ∧
    truckDeploymentCost N y - γ * ∑ d ∈ N.destinations, paramCoverage D inv d (z d) ≤
      objP2 D inv γ y z := by
  let α : V → (↥N.origins → Bool) → ℝ := fun d ↦
    if hd : d ∈ N.destinations then
      Classical.choose (exists_attains_paramCoverage D inv d (hz d hd))
    else fun _ ↦ 0
  have hα_spec : ∀ d (hd : d ∈ N.destinations),
      α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d) ∧
        paramCoverage D inv d (z d) =
          ∑ b : ↥N.origins → Bool, α d b * coverageFun D inv d (hypercubeVertex b) :=
    fun d hd ↦ by
      have hα_eq : α d = Classical.choose (exists_attains_paramCoverage D inv d (hz d hd)) := by
        simp [α, hd]
      rw [hα_eq]
      exact Classical.choose_spec (exists_attains_paramCoverage D inv d (hz d hd))
  have hobj_eq : objMILP D inv γ y α =
      truckDeploymentCost N y - γ * ∑ d ∈ N.destinations, paramCoverage D inv d (z d) := by
    rw [objMILP_def]
    congr 2
    refine Finset.sum_congr rfl fun d hd ↦ (hα_spec d hd).2.symm
  refine ⟨⟨α, fun d hd ↦ (hα_spec d hd).1, hobj_eq, fun α' hα' ↦ ?_⟩, ?_⟩
  · rw [hobj_eq, objMILP_def]
    have hsum_le : (∑ d ∈ N.destinations,
        ∑ b : ↥N.origins → Bool, α' d b * coverageFun D inv d (hypercubeVertex b)) ≤
        ∑ d ∈ N.destinations, paramCoverage D inv d (z d) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [paramCoverage_eq_concaveClosure]
      exact le_concaveClosure_of_mem (hypercubeVertex (O := ↥N.origins))
        (fun b ↦ coverageFun D inv d (hypercubeVertex b)) (hα' d hd)
    linarith [mul_le_mul_of_nonneg_left hsum_le hγ]
  · rw [objP2_def, totalCoverage_def]
    have hcov_le : (∑ d ∈ N.destinations, coverageFun D inv d (z d)) ≤
        ∑ d ∈ N.destinations, paramCoverage D inv d (z d) :=
      Finset.sum_le_sum fun d hd ↦ coverageFun_le_paramCoverage D inv d (hz d hd)
    linarith [mul_le_mul_of_nonneg_left hcov_le hγ]

/-- Optimal objective value of the MILP reformulation
(`\eqref{eq:prob_formulation_joint_optimization}`). -/
noncomputable def optValMILP (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ) :
    ℝ :=
  sInf {val : ℝ | ∃ x y z α, IsFeasibleMILP D x y z α ∧ objMILP D inv γ y α = val}

lemma optValMILP_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ) :
    optValMILP D inv γ =
      sInf {val : ℝ | ∃ x y z α, IsFeasibleMILP D x y z α ∧ objMILP D inv γ y α = val} := rfl

/-- Global optimality of `(x, y, z, α)` for the MILP reformulation
(`\eqref{eq:prob_formulation_joint_optimization}`). -/
def IsOptimalMILP (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : V → (↥N.origins → Bool) → ℝ) : Prop :=
  IsFeasibleMILP D x y z α ∧
    ∀ x' y' z' α', IsFeasibleMILP D x' y' z' α' → objMILP D inv γ y α ≤ objMILP D inv γ y' α'

@[simp, grind =]
lemma isOptimalMILP_iff_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : V → (↥N.origins → Bool) → ℝ) :
    IsOptimalMILP D inv γ x y z α ↔
      IsFeasibleMILP D x y z α ∧
        ∀ x' y' z' α', IsFeasibleMILP D x' y' z' α' →
          objMILP D inv γ y α ≤ objMILP D inv γ y' α' :=
  Iff.rfl

/-- Any MILP-feasible solution `(x, y, z, α)` projects to a `P₂`-feasible solution `(x, y, z)`
with uniquely determined simplex weights `α_d = e_{b_d}` and identical objective value. -/
theorem isFeasibleP2_of_isFeasibleMILP (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (γ : ℝ) {x : ∀ k, D.PathId k → ℝ} {y : TauCeti.Assignment Hom ℕ}
    {z : V → ↥N.origins → ℝ} {α : V → (↥N.origins → Bool) → ℝ}
    (h : IsFeasibleMILP D x y z α) :
    IsFeasibleP2 D x y z ∧
      (∀ d ∈ N.destinations, α d = Pi.single (boolOfBinaryVec (z d)) 1) ∧
      objMILP D inv γ y α = objP2 D inv γ y z := by
  rcases h with ⟨hx, hcap, hzbin, hzspeed, hα⟩
  have hP2 : IsFeasibleP2 D x y z := ⟨hx, hcap, hzbin, hzspeed⟩
  have hα_eq : ∀ d ∈ N.destinations, α d = Pi.single (boolOfBinaryVec (z d)) 1 := fun d hd ↦ by
    have hzd : hypercubeVertex (boolOfBinaryVec (z d)) = z d :=
      hypercubeVertex_boolOfBinaryVec (hzbin d hd)
    have hmem : α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins))
        (hypercubeVertex (boolOfBinaryVec (z d))) := by
      rw [hzd]
      exact hα d hd
    rw [prop1_unique_simplex_witness ↥N.origins (boolOfBinaryVec (z d)), Set.mem_singleton_iff]
      at hmem
    exact hmem
  have hobj : objMILP D inv γ y α = objP2 D inv γ y z := by
    rw [objMILP_def, objP2_def, totalCoverage_def]
    congr 2
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hα_eq d hd]
    have hzd : hypercubeVertex (boolOfBinaryVec (z d)) = z d :=
      hypercubeVertex_boolOfBinaryVec (hzbin d hd)
    rw [Finset.sum_eq_single (boolOfBinaryVec (z d))]
    · simp [hzd]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  exact ⟨hP2, hα_eq, hobj⟩

/-- Any `P₂`-feasible solution `(x, y, z)` lifts to a MILP-feasible solution `(x, y, z, α)`
with identical objective value. -/
theorem exists_isFeasibleMILP_of_isFeasibleP2 (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (γ : ℝ) {x : ∀ k, D.PathId k → ℝ}
    {y : TauCeti.Assignment Hom ℕ} {z : V → ↥N.origins → ℝ} (h : IsFeasibleP2 D x y z) :
    ∃ α, IsFeasibleMILP D x y z α ∧ objMILP D inv γ y α = objP2 D inv γ y z := by
  rcases h with ⟨hx, hcap, hzbin, hzspeed⟩
  let α : V → (↥N.origins → Bool) → ℝ := fun d ↦ Pi.single (boolOfBinaryVec (z d)) 1
  have hα : ∀ d ∈ N.destinations,
      α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d) := fun d hd ↦ by
    have hzd : hypercubeVertex (boolOfBinaryVec (z d)) = z d :=
      hypercubeVertex_boolOfBinaryVec (hzbin d hd)
    rw [← hzd, prop1_unique_simplex_witness ↥N.origins (boolOfBinaryVec (z d)),
      Set.mem_singleton_iff]
  have hMILP : IsFeasibleMILP D x y z α := ⟨hx, hcap, hzbin, hzspeed, hα⟩
  exact ⟨α, hMILP, (isFeasibleP2_of_isFeasibleMILP D inv γ hMILP).2.2⟩

/-- Exact equality of achievable objective-value sets between the MILP
(`\eqref{eq:prob_formulation_joint_optimization}`) and `P₂` (`\eqref{eq:prob_formulation}`). -/
theorem feasibleObjSetMILP_eq_feasibleObjSetP2 (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (γ : ℝ) :
    {val : ℝ | ∃ x y z α, IsFeasibleMILP D x y z α ∧ objMILP D inv γ y α = val} =
      {val : ℝ | ∃ x y z, IsFeasibleP2 D x y z ∧ objP2 D inv γ y z = val} := by
  ext val
  constructor
  · rintro ⟨x, y, z, α, hMILP, rfl⟩
    obtain ⟨hP2, _, hobj⟩ := isFeasibleP2_of_isFeasibleMILP D inv γ hMILP
    exact ⟨x, y, z, hP2, hobj.symm⟩
  · rintro ⟨x, y, z, hP2, rfl⟩
    obtain ⟨α, hMILP, hobj⟩ := exists_isFeasibleMILP_of_isFeasibleP2 D inv γ hP2
    exact ⟨x, y, z, α, hMILP, hobj⟩

/-- Exact optimal-value equivalence: `optValMILP D inv γ = optValP2 D inv γ`. -/
theorem optValMILP_eq_optValP2 (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ) :
    optValMILP D inv γ = optValP2 D inv γ := by
  rw [optValMILP_def, optValP2_def, feasibleObjSetMILP_eq_feasibleObjSetP2]

/-- Exact 1-to-1 optimal-solution correspondence between the MILP
(`\eqref{eq:prob_formulation_joint_optimization}`) and `P₂` (`\eqref{eq:prob_formulation}`). -/
theorem isOptimalMILP_iff (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : V → (↥N.origins → Bool) → ℝ) :
    IsOptimalMILP D inv γ x y z α ↔
      IsOptimalP2 D inv γ x y z ∧
        ∀ d ∈ N.destinations, α d = Pi.single (boolOfBinaryVec (z d)) 1 := by
  constructor
  · rintro ⟨hMILP, hmin⟩
    obtain ⟨hP2, hα_eq, hobj⟩ := isFeasibleP2_of_isFeasibleMILP D inv γ hMILP
    refine ⟨⟨hP2, fun x' y' z' hP2' ↦ ?_⟩, hα_eq⟩
    obtain ⟨α', hMILP', hobj'⟩ := exists_isFeasibleMILP_of_isFeasibleP2 D inv γ hP2'
    linarith [hmin x' y' z' α' hMILP']
  · rintro ⟨⟨hP2, hmin⟩, hα_eq⟩
    have hα : ∀ d ∈ N.destinations,
        α d ∈ simplexCombSet (hypercubeVertex (O := ↥N.origins)) (z d) := fun d hd ↦ by
      have hzd : hypercubeVertex (boolOfBinaryVec (z d)) = z d :=
        hypercubeVertex_boolOfBinaryVec (hP2.2.2.1 d hd)
      have hmem : Pi.single (boolOfBinaryVec (z d)) (1 : ℝ) ∈
          simplexCombSet (hypercubeVertex (O := ↥N.origins))
            (hypercubeVertex (boolOfBinaryVec (z d))) := by
        rw [prop1_unique_simplex_witness ↥N.origins (boolOfBinaryVec (z d)), Set.mem_singleton_iff]
      rw [hzd] at hmem
      rw [hα_eq d hd]
      exact hmem
    have hMILP : IsFeasibleMILP D x y z α := ⟨hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2, hα⟩
    have hobj := (isFeasibleP2_of_isFeasibleMILP D inv γ hMILP).2.2
    refine ⟨hMILP, fun x' y' z' α' hMILP' ↦ ?_⟩
    obtain ⟨hP2', _, hobj'⟩ := isFeasibleP2_of_isFeasibleMILP D inv γ hMILP'
    linarith [hmin x' y' z' hP2']

/-- Attainment of a global optimal solution `(x*, y*, z*)` for Speed-Aware MCND-U `P₂`
whenever truck opening costs are nonnegative and truck capacities are positive. -/
theorem exists_isOptimalP2 (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e) :
    ∃ x y z, IsOptimalP2 D inv γ x y z := by
  let Choice := ∀ k : K, D.PathId k
  have hne : Nonempty Choice := ⟨fun k ↦ Classical.choice (D.pathId_nonempty k)⟩
  let xOf : Choice → ∀ k, D.PathId k → ℝ := pathSelOfChoice D
  let yOf : Choice → TauCeti.Assignment Hom ℕ := fun c ↦ minTrucksForFlow N (arcFlow D (xOf c))
  let zOf : Choice → V → ↥N.origins → ℝ := fun c ↦ speedVarOfPathSel D (xOf c)
  obtain ⟨c₀, _, hc₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun c : Choice ↦ objP2 D inv γ (yOf c) (zOf c)) Finset.univ_nonempty
  have hfeas₀ : IsFeasibleP2 D (xOf c₀) (yOf c₀) (zOf c₀) := by
    refine ⟨isBinaryPathSel_pathSelOfChoice D c₀,
      fun u v e ↦ flow_le_truckCapacity_mul_minTrucks N hcap _ e,
      fun d _ o ↦ speedVarOfPathSel_binary D (isBinaryPathSel_pathSelOfChoice D c₀) d o,
      fun k ↦ ?_⟩
    dsimp only [zOf]
    rw [speedVarOfPathSel_commodity]
  refine ⟨xOf c₀, yOf c₀, zOf c₀, hfeas₀, fun x' y' z' hx'y'z' ↦ ?_⟩
  rcases hx'y'z' with ⟨hx', hcap', _, hz'speed⟩
  let c' : Choice := activePath D hx'
  have hx'_eq : x' = xOf c' := eq_pathSelOfChoice_of_isBinaryPathSel D hx'
  have hy_le : ∀ u v (e : Hom u v), (yOf c' e : ℝ) ≤ (y' e : ℝ) := fun u v e ↦
    Nat.cast_le.mpr (minTrucksForFlow_le N hcap (fun a b e' ↦ hx'_eq ▸ hcap' a b e') e)
  have hcost_le : truckDeploymentCost N (yOf c') ≤ truckDeploymentCost N y' :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hy_le u v e) (hcost u v e)
  have hcov_eq : totalCoverage D inv (zOf c') = totalCoverage D inv z' := by
    rw [totalCoverage_def, totalCoverage_def]
    refine Finset.sum_congr rfl fun d _ ↦ coverageFun_congr_originsFor D inv d fun o ho ↦ ?_
    set k := commodityOfOrigin D d o ho
    have hspec := commodityOfOrigin_spec D d o ho
    have ho_eq : (⟨D.origin k, D.origin_mem k⟩ : ↥N.origins) = o := Subtype.ext hspec.1
    rw [← ho_eq, ← hspec.2]
    dsimp only [zOf]
    rw [speedVarOfPathSel_commodity, hz'speed k, hx'_eq]
  have hobj_le : objP2 D inv γ (yOf c') (zOf c') ≤ objP2 D inv γ y' z' := by
    rw [objP2_def, objP2_def, hcov_eq]
    linarith
  exact (hc₀_min c' (Finset.mem_univ c')).trans hobj_le

/-- Attainment of a global optimal solution `(x*, y*, z*, α*)` for the MILP reformulation
(`\eqref{eq:prob_formulation_joint_optimization}`). -/
theorem exists_isOptimalMILP (D : CommodityDemand N K) (inv : OriginInventory N Item) (γ : ℝ)
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e) :
    ∃ x y z α, IsOptimalMILP D inv γ x y z α := by
  obtain ⟨x, y, z, hopt⟩ := exists_isOptimalP2 D inv γ hcost hcap
  let α : V → (↥N.origins → Bool) → ℝ := fun d ↦ Pi.single (boolOfBinaryVec (z d)) 1
  exact ⟨x, y, z, α, (isOptimalMILP_iff D inv γ x y z α).mpr ⟨hopt, fun _ _ ↦ rfl⟩⟩

/-- **Parametric `γ`-tradeoff monotonicity** (`sec5-experiments.tex`, Section 5.1): increasing the
customer conversion factor `γ₁ < γ₂` monotonically increases total NDD unique-item coverage
`∑_{d ∈ D} I_d(z_d)` and total truck deployment cost `∑_{e ∈ E} c_e y_e` across optimal solutions
of `P₂`. -/
theorem p2_gamma_tradeoff_monotone (D : CommodityDemand N K) (inv : OriginInventory N Item)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγlt : γ₁ < γ₂)
    {x₁ : ∀ k, D.PathId k → ℝ} {y₁ : TauCeti.Assignment Hom ℕ} {z₁ : V → ↥N.origins → ℝ}
    {x₂ : ∀ k, D.PathId k → ℝ} {y₂ : TauCeti.Assignment Hom ℕ} {z₂ : V → ↥N.origins → ℝ}
    (hopt₁ : IsOptimalP2 D inv γ₁ x₁ y₁ z₁) (hopt₂ : IsOptimalP2 D inv γ₂ x₂ y₂ z₂) :
    totalCoverage D inv z₁ ≤ totalCoverage D inv z₂ ∧
      truckDeploymentCost N y₁ ≤ truckDeploymentCost N y₂ := by
  have h12 := hopt₁.2 x₂ y₂ z₂ hopt₂.1
  have h21 := hopt₂.2 x₁ y₁ z₁ hopt₁.1
  rw [objP2_def, objP2_def] at h12 h21
  have hdiff_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hγlt
  have hprod_nonneg : 0 ≤ (γ₂ - γ₁) * (totalCoverage D inv z₂ - totalCoverage D inv z₁) := by
    linarith
  have hcov_le : totalCoverage D inv z₁ ≤ totalCoverage D inv z₂ := by
    nlinarith
  have hcost_le : truckDeploymentCost N y₁ ≤ truckDeploymentCost N y₂ := by
    nlinarith
  exact ⟨hcov_le, hcost_le⟩

end SpeedAwareMILP

end Papers.arxiv_2506_20216
