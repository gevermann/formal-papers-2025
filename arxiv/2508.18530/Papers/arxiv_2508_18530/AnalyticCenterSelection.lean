module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh R. Agrawal, Haejoon Lee, Dimitra
   Panagou, "Reformulations of Quadratic Programs for Lipschitz Continuity", arXiv:2508.18530v1,
   https://arxiv.org/abs/2508.18530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18530.AnalyticCenter
public import Papers.arxiv_2508_18530.RobinsonCaseStudy

/-!
# Analytic-Center Selection and Second-Order Cone Reformulation Regularity

Parametric analytic-center feasible selection, second-order cone quadratic-program reformulation
under local and global Lipschitz regularity, and instantiation on the box-extended 4D Robinson
counterexample in Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou, *Reformulations of
Quadratic Programs for Lipschitz Continuity* (`arXiv:2508.18530v1`), formalized in Lean with
standard Lean axioms:

- **Parametric analytic-center selection**: `Papers.arxiv_2508_18530.analyticCenterSelection`
  evaluates $\pi_{\mathrm{f}}(x) = \mathrm{Ac}(K(x))$ on parameterized affine half-space systems
  $(a_i(x), b_i(x))$, with strict and closed polyhedral feasibility under compactness and Slater's
  condition (`Papers.arxiv_2508_18530.analyticCenterSelection_mem_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.analyticCenterSelection_mem_paramPolyhedralSet`) and local Lipschitz
  continuity on $\mathcal{X}$ under locally Lipschitz or $C^2$ constraint data
  (`Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenterSelection`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenterSelection_of_contDiff`).
- **Analytic-center SOCP Lipschitz regularity**: choosing
  $\pi_{\mathrm{f}} = \mathrm{analyticCenterSelection}\, a\, b$ inside
  `Papers.arxiv_2508_18530.socpClosedForm` and `Papers.arxiv_2508_18530.socpFeasibleSet` yields
  unique SOCP optimality, polyhedral feasibility in $K(x)$, and local Lipschitz continuity on
  $\mathcal{X}$ both under the paper's smooth hypotheses
  (`Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm_analyticCenter`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_qpMinimizer_socpFeasibleSet_analyticCenter`) and
  under purely locally Lipschitz constraint data
  (`Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm_analyticCenter_of_local`), upgrading
  on compact parameter domains $\mathcal{X}$ to global Lipschitz continuity and
  `Papers.arxiv_2508_18530.SolvesLipschitzReformulation`
  (`Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_analyticCenter_of_isCompact`).
- **Box-extended 4D Robinson counterexample via the analytic center**: instantiating the
  analytic-center SOCP reformulation on the 12-constraint box-extended Robinson system over
  `Papers.arxiv_2508_18530.robinsonDomain` establishes unique SOCP optimality, feasibility in both
  the box-extended polyhedron and Robinson's original 4-constraint polyhedron, local Lipschitz
  continuity (`Papers.arxiv_2508_18530.robinson_box_analyticCenter_socp_locallyLipschitz`), and
  — via compactness of `Papers.arxiv_2508_18530.robinsonDomain`
  (`Papers.arxiv_2508_18530.isCompact_robinsonDomain`) — global Lipschitz reformulation
  (`Papers.arxiv_2508_18530.robinson_box_analyticCenter_socp_lipschitz_reformulation`).

## Main declarations

- `Papers.arxiv_2508_18530.analyticCenterSelection`,
  `Papers.arxiv_2508_18530.analyticCenterSelection_def`,
  `Papers.arxiv_2508_18530.analyticCenterSelection_mem_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.analyticCenterSelection_mem_paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenterSelection`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenterSelection_of_contDiff`.
- `Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm_analyticCenter`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_qpMinimizer_socpFeasibleSet_analyticCenter`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm_analyticCenter_of_local`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_analyticCenter_of_isCompact`.
- `Papers.arxiv_2508_18530.robinson_box_analyticCenter_socp_locallyLipschitz`,
  `Papers.arxiv_2508_18530.isCompact_robinsonDomain`,
  `Papers.arxiv_2508_18530.robinson_box_analyticCenter_socp_lipschitz_reformulation`.

## Source correspondence

All references below correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`):

- Subsection `\label{sec:pi_f}`, Equation `\label{eq:analytic_center_}`, and Appendix Lemma 1
  `\label{lemma:analytic_center}`: `analyticCenterSelection`, `analyticCenterSelection_def`,
  `analyticCenterSelection_mem_strictPolyhedralSet`,
  `analyticCenterSelection_mem_paramPolyhedralSet`, `locallyLipschitzOn_analyticCenterSelection`,
  `locallyLipschitzOn_analyticCenterSelection_of_contDiff`.
- Corollary 2 `\label{cor:main_and_analytic}` (referencing `\label{assum:Ab}`, and
  `\label{cor:locally_lip}`):
  `locallyLipschitzOn_socpClosedForm_analyticCenter`,
  `locallyLipschitzOn_qpMinimizer_socpFeasibleSet_analyticCenter`,
  `locallyLipschitzOn_socpClosedForm_analyticCenter_of_local`,
  `isLipschitzMapOn_socpClosedForm_analyticCenter_of_isCompact`.
- Section IV `\label{sec:application}` (Robinson box-extended analytic-center SOCP reformulation,
  line 868; referencing `\label{eq:robin_raw}`, and `\label{cor:main_and_analytic}`):
  `robinson_box_analyticCenter_socp_locallyLipschitz`, `isCompact_robinsonDomain`,
  `robinson_box_analyticCenter_socp_lipschitz_reformulation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set

/-! ### Parametric analytic-center feasible selection -/

section AnalyticCenterSelection

/-- Parametric analytic-center selection $\pi_{\mathrm{f}}(x) = \mathrm{Ac}(K(x))$ evaluating the
polyhedral analytic center of the parameterized affine inequality system
$\langle a_i(x), u \rangle \le b_i(x)$ at each parameter $x \in \mathbb{R}^n$. -/
@[expose] noncomputable def analyticCenterSelection {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  analyticCenter (fun i ↦ a i x) (fun i ↦ b i x)

/-- Definitional expansion of `analyticCenterSelection` in terms of `analyticCenter`. -/
theorem analyticCenterSelection_def {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    analyticCenterSelection a b x = analyticCenter (fun i ↦ a i x) (fun i ↦ b i x) :=
  rfl

/-- Whenever $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x$ is compact and satisfies Slater's
condition at $x$, `analyticCenterSelection a b x` lies in the strict polyhedral interior
`strictPolyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)`. -/
theorem analyticCenterSelection_mem_strictPolyhedralSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hcpt : IsCompact (paramPolyhedralSet a b x))
    (hslater : HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    analyticCenterSelection a b x ∈ strictPolyhedralSet (fun i ↦ a i x) (fun i ↦ b i x) := by
  rw [paramPolyhedralSet_def] at hcpt
  rw [analyticCenterSelection_def]
  exact analyticCenter_mem_strictPolyhedralSet hcpt hslater

/-- Whenever $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x$ is compact and satisfies Slater's
condition at $x$, `analyticCenterSelection a b x` belongs to $K(x)$. -/
theorem analyticCenterSelection_mem_paramPolyhedralSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hcpt : IsCompact (paramPolyhedralSet a b x))
    (hslater : HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    analyticCenterSelection a b x ∈ paramPolyhedralSet a b x := by
  rw [paramPolyhedralSet_def]
  exact strictPolyhedralSet_subset_polyhedralSet _ _
    (analyticCenterSelection_mem_strictPolyhedralSet hcpt hslater)

/-- If every constraint normal $a_i$ and right-hand side $b_i$ is locally Lipschitz on
$\mathcal{X} \subseteq \mathbb{R}^n$, and at every $x \in \mathcal{X}$ the polyhedral feasible set
$K(x)$ is compact and satisfies Slater's condition, then `analyticCenterSelection a b` is locally
Lipschitz on $\mathcal{X}$ and satisfies $\mathrm{Ac}(K(x)) \in K(x)$ for all $x \in \mathcal{X}$.
-/
theorem locallyLipschitzOn_analyticCenterSelection {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i))
    (hb_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    LocallyLipschitzOn 𝒳 (analyticCenterSelection a b) ∧
      ∀ x ∈ 𝒳, analyticCenterSelection a b x ∈ paramPolyhedralSet a b x := by
  have hcpt' : ∀ x ∈ 𝒳, IsCompact (polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)) := by
    intro x hx
    simpa only [paramPolyhedralSet_def] using hcpt x hx
  obtain ⟨hlip, hfeas⟩ := locallyLipschitzOn_analyticCenter ha_lip hb_lip hcpt' hslater
  have h_eq : (fun x ↦ analyticCenter (fun i ↦ a i x) (fun i ↦ b i x)) =
      analyticCenterSelection a b := by
    funext x
    exact (analyticCenterSelection_def a b x).symm
  refine ⟨h_eq ▸ hlip, fun x hx ↦ ?_⟩
  rw [analyticCenterSelection_def]
  exact hfeas x hx

/-- Smooth specialization: if $a_i, b_i \in C^2$ on $\mathbb{R}^n$, and at every $x \in \mathcal{X}$
the polyhedral feasible set $K(x)$ is compact and satisfies Slater's condition, then
`analyticCenterSelection a b` is locally Lipschitz on $\mathcal{X}$ and takes values in $K(x)$ on
$\mathcal{X}$. -/
theorem locallyLipschitzOn_analyticCenterSelection_of_contDiff {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_c2 : ∀ i : Fin p, ContDiff ℝ 2 (a i))
    (hb_c2 : ∀ i : Fin p, ContDiff ℝ 2 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    LocallyLipschitzOn 𝒳 (analyticCenterSelection a b) ∧
      ∀ x ∈ 𝒳, analyticCenterSelection a b x ∈ paramPolyhedralSet a b x := by
  have hcpt' : ∀ x ∈ 𝒳, IsCompact (polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)) := by
    intro x hx
    simpa only [paramPolyhedralSet_def] using hcpt x hx
  obtain ⟨hlip, hfeas⟩ := locallyLipschitzOn_analyticCenter_of_contDiff ha_c2 hb_c2 hcpt' hslater
  have h_eq : (fun x ↦ analyticCenter (fun i ↦ a i x) (fun i ↦ b i x)) =
      analyticCenterSelection a b := by
    funext x
    exact (analyticCenterSelection_def a b x).symm
  refine ⟨h_eq ▸ hlip, fun x hx ↦ ?_⟩
  rw [analyticCenterSelection_def]
  exact hfeas x hx

end AnalyticCenterSelection

/-! ### Second-order cone reformulation via the analytic center -/

section AnalyticCenterSOCP

/-- Suppose (i) standing regularity `HoldsAssumptionAb 𝒳 a b π_des` holds, (ii) $a_i, b_i \in C^2$
for all $i$, (iii) $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x$ is compact for all
$x \in \mathcal{X}$, and (iv) Slater's condition holds at every $x \in \mathcal{X}$. Then with
$\pi_{\mathrm{f}} = \mathrm{analyticCenterSelection}\, a\, b$, the closed-form SOCP solution
`socpClosedForm a b π_des (analyticCenterSelection a b)` is at every $x \in \mathcal{X}$ the unique
minimizer over `socpFeasibleSet a b (analyticCenterSelection a b) x`, lies in $K(x)$, and is locally
Lipschitz continuous on $\mathcal{X}$. -/
theorem locallyLipschitzOn_socpClosedForm_analyticCenter {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (ha_c2 : ∀ i : Fin p, ContDiff ℝ 2 (a i))
    (hb_c2 : ∀ i : Fin p, ContDiff ℝ 2 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b (analyticCenterSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (analyticCenterSelection a b) x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des (analyticCenterSelection a b) x ∈
        paramPolyhedralSet a b x) ∧
      LocallyLipschitzOn 𝒳 (socpClosedForm a b π_des (analyticCenterSelection a b)) := by
  obtain ⟨h_lip, h_feas⟩ :=
    locallyLipschitzOn_analyticCenterSelection_of_contDiff ha_c2 hb_c2 hcpt hslater
  exact locallyLipschitzOn_socpClosedForm hAb.holdsLocalAssumptionAb h_feas h_lip

/-- Under `HoldsAssumptionAb 𝒳 a b π_des`, $a_i, b_i \in C^2$, pointwise compactness of $K(x)$, and
pointwise Slater regularity on $\mathcal{X}$, the Hilbert-projection SOCP solution map
`x ↦ qpMinimizer (socpFeasibleSet a b (analyticCenterSelection a b) x) (π_des x)` is locally
Lipschitz on $\mathcal{X}$. -/
theorem locallyLipschitzOn_qpMinimizer_socpFeasibleSet_analyticCenter {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (ha_c2 : ∀ i : Fin p, ContDiff ℝ 2 (a i))
    (hb_c2 : ∀ i : Fin p, ContDiff ℝ 2 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    LocallyLipschitzOn 𝒳
      (fun x ↦ qpMinimizer (socpFeasibleSet a b (analyticCenterSelection a b) x) (π_des x)) := by
  obtain ⟨h_lip, h_feas⟩ :=
    locallyLipschitzOn_analyticCenterSelection_of_contDiff ha_c2 hb_c2 hcpt hslater
  exact locallyLipschitzOn_qpMinimizer_socpFeasibleSet hAb.holdsLocalAssumptionAb h_feas h_lip

/-- Local-Lipschitz generalization: under `HoldsLocalAssumptionAb 𝒳 a b π_des`, pointwise
compactness of $K(x)$, and pointwise Slater regularity on $\mathcal{X}$ (requiring neither $C^2$
smoothness nor global Lipschitz constants), `socpClosedForm a b π_des (analyticCenterSelection a b)`
is at every $x \in \mathcal{X}$ the unique SOCP minimizer, belongs to $K(x)$, and is locally
Lipschitz on $\mathcal{X}$. -/
theorem locallyLipschitzOn_socpClosedForm_analyticCenter_of_local {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsLocalAssumptionAb 𝒳 a b π_des)
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b (analyticCenterSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (analyticCenterSelection a b) x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des (analyticCenterSelection a b) x ∈
        paramPolyhedralSet a b x) ∧
      LocallyLipschitzOn 𝒳 (socpClosedForm a b π_des (analyticCenterSelection a b)) := by
  obtain ⟨h_lip, h_feas⟩ :=
    locallyLipschitzOn_analyticCenterSelection
      hAb.locallyLipschitz_a hAb.locallyLipschitz_b hcpt hslater
  exact locallyLipschitzOn_socpClosedForm hAb h_feas h_lip

/-- On a compact parameter domain $\mathcal{X} \subseteq \mathbb{R}^n$, under
`HoldsAssumptionAb 𝒳 a b π_des`, $a_i, b_i \in C^2$, pointwise compactness of $K(x)$, and pointwise
Slater regularity on $\mathcal{X}$, the analytic-center SOCP solution
`socpClosedForm a b π_des (analyticCenterSelection a b)` is globally Lipschitz on $\mathcal{X}$ and
solves the Lipschitz reformulation problem for `socpFeasibleSet a b (analyticCenterSelection a b)`.
-/
theorem isLipschitzMapOn_socpClosedForm_analyticCenter_of_isCompact {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h𝒳_cpt : IsCompact 𝒳)
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (ha_c2 : ∀ i : Fin p, ContDiff ℝ 2 (a i))
    (hb_c2 : ∀ i : Fin p, ContDiff ℝ 2 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b (analyticCenterSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (analyticCenterSelection a b) x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des (analyticCenterSelection a b) x ∈
        paramPolyhedralSet a b x) ∧
      IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des (analyticCenterSelection a b)) ∧
      SolvesLipschitzReformulation 𝒳 a b π_des
        (socpFeasibleSet a b (analyticCenterSelection a b)) := by
  obtain ⟨h_sing, h_feas, h_loc⟩ :=
    locallyLipschitzOn_socpClosedForm_analyticCenter hAb ha_c2 hb_c2 hcpt hslater
  have h_lip : IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des (analyticCenterSelection a b)) :=
    isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr
      (h_loc.exists_lipschitzOnWith_of_compact h𝒳_cpt)
  refine ⟨h_sing, h_feas, h_lip,
    (solvesLipschitzReformulation_def 𝒳 a b π_des
      (socpFeasibleSet a b (analyticCenterSelection a b))).mpr ?_⟩
  exact ⟨fun x hx ↦ socpFeasibleSet_subset_paramPolyhedralSet (hAb.norm_eq_one hx),
    socpClosedForm a b π_des (analyticCenterSelection a b), h_sing, h_lip⟩

end AnalyticCenterSOCP

/-! ### Box-extended 4D Robinson counterexample via the analytic center -/

section RobinsonAnalyticCenter

/-- Analytic-center SOCP reformulation for the 12-constraint box-extended 4D Robinson system on
`robinsonDomain`: `socpClosedForm` centered at
`analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB` is at every
$x \in \mathrm{robinsonDomain}$ the unique SOCP minimizer, belongs both to the box-extended feasible
set and to Robinson's original 4-constraint feasible set
`paramPolyhedralSet robinsonRawA robinsonRawB x`, and is locally Lipschitz continuous on
`robinsonDomain`. -/
theorem robinson_box_analyticCenter_socp_locallyLipschitz :
    (∀ x ∈ robinsonDomain,
      qpMinimizerSet
          (socpFeasibleSet robinsonBoxUnitA robinsonBoxUnitB
            (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB) x)
          (robinsonDes x) =
        {socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB) x}) ∧
      (∀ x ∈ robinsonDomain,
        socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB) x ∈
          paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x) ∧
      (∀ x ∈ robinsonDomain,
        socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB) x ∈
          paramPolyhedralSet robinsonRawA robinsonRawB x) ∧
      LocallyLipschitzOn robinsonDomain
        (socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB)) := by
  obtain ⟨h_sing, h_box, h_loc⟩ :=
    locallyLipschitzOn_socpClosedForm_analyticCenter
      holdsAssumptionAb_robinsonBox
      contDiff_robinsonBoxUnitA
      contDiff_robinsonBoxUnitB
      (fun x _ ↦ isCompact_robinsonBoxPolyhedralSet x)
      (fun _ hx ↦ holdsSlaterAt_robinsonBox hx)
  refine ⟨h_sing, h_box, fun x hx ↦ ?_, h_loc⟩
  have hmem := h_box x hx
  rw [paramPolyhedralSet_robinsonBoxUnit_eq] at hmem
  exact hmem.1

/-- Compactness of the parameter box domain
$\mathrm{robinsonDomain} = \{x \in \mathbb{R}^2 \mid \|x\|_\infty \le 2\}$. -/
theorem isCompact_robinsonDomain : IsCompact robinsonDomain := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h_eq : robinsonDomain =
        {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 2} ∩
          {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 2} := by
      ext x
      simp only [mem_robinsonDomain, mem_inter_iff, Set.mem_ofPred_eq]
    rw [h_eq]
    exact (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨4, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1⟩ := mem_robinsonDomain.mp hx
    have hx_eq : x = EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1) := by
      ext j
      fin_cases j <;> simp
    calc
      ‖x‖ = ‖EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1)‖ := by rw [← hx_eq]
      _ ≤ ‖EuclideanSpace.single (0 : Fin 2) (x 0)‖ +
            ‖EuclideanSpace.single (1 : Fin 2) (x 1)‖ := norm_add_le _ _
      _ = |x 0| + |x 1| := by simp [PiLp.norm_single, Real.norm_eq_abs]
      _ ≤ 4 := by linarith

/-- Global Lipschitz SOCP reformulation on the compact parameter box `robinsonDomain` via the
box-extended analytic center, solving `SolvesLipschitzReformulation` both for the 12-constraint
box-extended system and for Robinson's original 4-constraint system. -/
theorem robinson_box_analyticCenter_socp_lipschitz_reformulation :
    IsLipschitzMapOn robinsonDomain
      (socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
        (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB)) ∧
      SolvesLipschitzReformulation robinsonDomain robinsonBoxUnitA robinsonBoxUnitB robinsonDes
        (socpFeasibleSet robinsonBoxUnitA robinsonBoxUnitB
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB)) ∧
      SolvesLipschitzReformulation robinsonDomain robinsonRawA robinsonRawB robinsonDes
        (socpFeasibleSet robinsonBoxUnitA robinsonBoxUnitB
          (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB)) := by
  obtain ⟨h_sing, _, h_lip, h_solves_box⟩ :=
    isLipschitzMapOn_socpClosedForm_analyticCenter_of_isCompact
      isCompact_robinsonDomain
      holdsAssumptionAb_robinsonBox
      contDiff_robinsonBoxUnitA
      contDiff_robinsonBoxUnitB
      (fun x _ ↦ isCompact_robinsonBoxPolyhedralSet x)
      (fun _ hx ↦ holdsSlaterAt_robinsonBox hx)
  refine ⟨h_lip, h_solves_box,
    (solvesLipschitzReformulation_def robinsonDomain robinsonRawA robinsonRawB robinsonDes
      (socpFeasibleSet robinsonBoxUnitA robinsonBoxUnitB
        (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB))).mpr ?_⟩
  refine ⟨fun x hx u hu ↦ ?_,
    socpClosedForm robinsonBoxUnitA robinsonBoxUnitB robinsonDes
      (analyticCenterSelection robinsonBoxUnitA robinsonBoxUnitB), h_sing, h_lip⟩
  have hmem := socpFeasibleSet_subset_paramPolyhedralSet
    (holdsAssumptionAb_robinsonBox.norm_eq_one hx) hu
  rw [paramPolyhedralSet_robinsonBoxUnit_eq] at hmem
  exact hmem.1

end RobinsonAnalyticCenter

end Papers.arxiv_2508_18530
