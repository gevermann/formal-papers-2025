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

public import PaperLib.Geometry.Convex.SteinerPoint
public import Papers.arxiv_2508_18530.MainTheorem

/-!
# Steiner-Point Lipschitz Selection and Second-Order Cone Reformulation

Steiner-point selection of parameterized polyhedral feasible sets, sharp dimensional Hausdorff
Lipschitz regularity, intrinsic inscribed-radius Lipschitz bounds without parameter or selection
boundedness, and global Lipschitz continuity of the second-order cone quadratic-program
reformulation in Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou, *Reformulations of Quadratic
Programs for Lipschitz Continuity* (`arXiv:2508.18530v1`), formalized under standard Lean axioms:

- **Steiner selection of parametric polyhedra**: `Papers.arxiv_2508_18530.steinerSelection`
  bundles a nonempty compact polyhedral feasible set $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x
  \subseteq \mathbb{R}^m$ as a `ConvexBody` and evaluates `ConvexBody.steinerPoint`, admitting the
  explicit unit-ball support-gradient Bochner integral formula
  $\mathrm{St}(K(x)) = \mu(B(0, 1))^{-1} \int_{B(0, 1)} \nabla \sigma_{K(x)}(y)\, d\mu(y)$
  (`Papers.arxiv_2508_18530.steinerSelection_eq_inv_volume_smul_integral`), pointwise polyhedral
  membership (`Papers.arxiv_2508_18530.steinerSelection_mem_paramPolyhedralSet`), the dimensional
  Lipschitz selection constant $L = m L_K$
  (`Papers.arxiv_2508_18530.norm_steinerSelection_sub_le`,
  `Papers.arxiv_2508_18530.norm_steinerSelection_sub_le_of_hausdorffEDist`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_steinerSelection`), and bounded Lipschitz feasibility
  over bounded parameter domains
  (`Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_steinerSelection_of_isBounded`).
- **Steiner-point SOCP Lipschitz regularity without boundedness**: under unit-norm constraint rows
  $\|a_i(x)\| = 1$, `Papers.arxiv_2508_18530.socpRadius_steinerSelection_eq_inscribedRadiusAt`
  identifies the SOCP slack radius `socpRadius a b (steinerSelection a b) x` with the intrinsic
  anchor-relative inscribed radius `ConvexBody.inscribedRadiusAt` at the Steiner point, yielding a
  $(1 + m) L_K$ Lipschitz bound for the SOCP radius
  (`Papers.arxiv_2508_18530.lipschitzOnWith_socpRadius_steinerSelection`) and the quantitative
  $L_{\pi_{\mathrm{des}}} + (3 m + 1) L_K$ Lipschitz bound for
  `socpClosedForm a b π_des (steinerSelection a b)`
  (`Papers.arxiv_2508_18530.lipschitzOnWith_socpClosedForm_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_steinerSelection_of_unitNorm`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_qpMinimizer_socpFeasibleSet_steinerSelection`) even
  when both $\mathcal{X}$ and `steinerSelection a b` are unbounded.
- **Multidimensional unbounded-domain witness**: the translating unit square
  $K(x) = [x_0 - 1, x_0 + 1] \times [-1, 1] \subseteq \mathbb{R}^2$ ($m = 2$, $n = 1$, $p = 4$) on
  $\mathcal{X} = \mathbb{R}^1$ satisfies `HoldsAssumptionAb`, compact-valuedness, and
  `IsLipschitzSetMapOn` while having unbounded Steiner selection
  $\mathrm{St}(K(x)) = (x_0, 0)$
  (`Papers.arxiv_2508_18530.not_isBoundedLipschitzFeasible_steinerSelection_translatingSquare`),
  and witnesses all hypotheses and conclusions of
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_steinerSelection`
  (`Papers.arxiv_2508_18530.socpClosedForm_steinerSelection_translatingSquare`).

## Main declarations

- `Papers.arxiv_2508_18530.steinerSelection`,
  `Papers.arxiv_2508_18530.steinerSelection_eq_steinerPoint`,
  `Papers.arxiv_2508_18530.steinerSelection_of_not`,
  `Papers.arxiv_2508_18530.steinerSelection_eq_inv_volume_smul_integral`,
  `Papers.arxiv_2508_18530.steinerSelection_mem_paramPolyhedralSet`.
- `Papers.arxiv_2508_18530.norm_steinerSelection_sub_le_hausdorffDist`,
  `Papers.arxiv_2508_18530.norm_steinerSelection_sub_le`,
  `Papers.arxiv_2508_18530.norm_steinerSelection_sub_le_of_hausdorffEDist`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_steinerSelection`,
  `Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_steinerSelection_of_isBounded`.
- `Papers.arxiv_2508_18530.socpRadius_steinerSelection_eq_inscribedRadiusAt`,
  `Papers.arxiv_2508_18530.abs_socpRadius_steinerSelection_sub_le_hausdorffDist`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpRadius_steinerSelection`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpClosedForm_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_steinerSelection_of_unitNorm`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_socpClosedForm_steinerSelection`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_qpMinimizer_socpFeasibleSet_steinerSelection`.
- `Papers.arxiv_2508_18530.translatingSquareNormal`,
  `Papers.arxiv_2508_18530.translatingSquareBound`,
  `Papers.arxiv_2508_18530.translatingSquareTarget`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_translatingSquare`,
  `Papers.arxiv_2508_18530.isLipschitzSetMapOn_translatingSquare`,
  `Papers.arxiv_2508_18530.steinerSelection_translatingSquare`,
  `Papers.arxiv_2508_18530.not_isBoundedLipschitzFeasible_steinerSelection_translatingSquare`,
  `Papers.arxiv_2508_18530.socpClosedForm_steinerSelection_translatingSquare`.

## Source correspondence

All references below correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`):

- Subsection `\label{sec:pi_f}` ("Steiner Point", Equation (13), and Lipschitz constant
  $L = m L_K$, Section III-B, lines 640–645; referencing `\label{def:set_lipschitz}`):
  `steinerSelection`, `steinerSelection_eq_steinerPoint`,
  `steinerSelection_eq_inv_volume_smul_integral`, `steinerSelection_mem_paramPolyhedralSet`,
  `norm_steinerSelection_sub_le_hausdorffDist`, `norm_steinerSelection_sub_le`,
  `norm_steinerSelection_sub_le_of_hausdorffEDist`, `lipschitzOnWith_steinerSelection`,
  `isLipschitzMapOn_steinerSelection`,
  `isBoundedLipschitzFeasible_steinerSelection_of_isBounded`.
- Subsection `\label{sec:pi_f}` (Steiner-point SOCP Lipschitz corollary, Section III-B,
  lines 646–648; referencing `\label{eqn:socp_r}`, and `\label{theorem:main}`):
  `socpRadius_steinerSelection_eq_inscribedRadiusAt`,
  `abs_socpRadius_steinerSelection_sub_le_hausdorffDist`,
  `lipschitzOnWith_socpRadius_steinerSelection`,
  `lipschitzOnWith_socpClosedForm_steinerSelection`,
  `isLipschitzMapOn_socpClosedForm_steinerSelection_of_unitNorm`,
  `isLipschitzMapOn_socpClosedForm_steinerSelection`,
  `isLipschitzMapOn_qpMinimizer_socpFeasibleSet_steinerSelection`,
  `socpClosedForm_steinerSelection_translatingSquare`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open MeasureTheory Metric Set
open scoped NNReal ENNReal Pointwise RealInnerProductSpace Topology

/-! ### Steiner selection of parametric polyhedral sets -/

section SteinerSelection

/-- Steiner-point feasible selection $\pi_{\mathrm{f}}(x) = \mathrm{St}(K(x))$ of the
parameterized polyhedral feasible set $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x$, returning
the Steiner point of $K(x)$ whenever $K(x)$ is nonempty and compact (and $0$ outside that domain).
-/
noncomputable def steinerSelection {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x) then
    (ConvexBody.mk (paramPolyhedralSet a b x)
      (convex_paramPolyhedralSet a b x) h.2 h.1).steinerPoint
  else 0

/-- Whenever $K(x)$ is nonempty and compact, `steinerSelection a b x` evaluates to the Steiner
point of $K(x)$ bundled as a `ConvexBody`. -/
theorem steinerSelection_eq_steinerPoint {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (paramPolyhedralSet a b x).Nonempty)
    (hcpt : IsCompact (paramPolyhedralSet a b x)) :
    steinerSelection a b x =
      (ConvexBody.mk (paramPolyhedralSet a b x)
        (convex_paramPolyhedralSet a b x) hcpt hne).steinerPoint := by
  have h : (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x) :=
    ⟨hne, hcpt⟩
  rw [steinerSelection, dite_eq_left_of_eq_true (eq_true h)]

/-- Outside the nonempty compact domain of $K(x)$, `steinerSelection a b x` returns $0$. -/
theorem steinerSelection_of_not {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : ¬ ((paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))) :
    steinerSelection a b x = 0 := by
  rw [steinerSelection, dite_eq_right_of_eq_false (eq_false h)]

/-- Explicit inverse-volume Bochner integral representation of `steinerSelection` over the open
Euclidean unit ball $B(0, 1) \subseteq \mathbb{R}^m$:
$\mathrm{St}(K(x)) = \mu(B(0, 1))^{-1} \int_{B(0, 1)} \nabla \sigma_{K(x)}(y)\, d\mu(y)$. -/
theorem steinerSelection_eq_inv_volume_smul_integral {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (paramPolyhedralSet a b x).Nonempty)
    (hcpt : IsCompact (paramPolyhedralSet a b x)) :
    steinerSelection a b x =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ •
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
          gradient (ConvexBody.mk (paramPolyhedralSet a b x)
            (convex_paramPolyhedralSet a b x) hcpt hne).innerSupportFun y ∂volume := by
  rw [steinerSelection_eq_steinerPoint hne hcpt,
    ConvexBody.steinerPoint_eq_inv_volume_smul_integral]
  simp only [ConvexBody.supportGrad_def]

/-- Pointwise polyhedral feasibility of `steinerSelection`: whenever $K(x)$ is nonempty and
compact, $\mathrm{St}(K(x)) \in K(x)$. -/
theorem steinerSelection_mem_paramPolyhedralSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (paramPolyhedralSet a b x).Nonempty)
    (hcpt : IsCompact (paramPolyhedralSet a b x)) :
    steinerSelection a b x ∈ paramPolyhedralSet a b x := by
  rw [steinerSelection_eq_steinerPoint hne hcpt]
  exact (ConvexBody.mk (paramPolyhedralSet a b x)
    (convex_paramPolyhedralSet a b x) hcpt hne).steinerPoint_mem

/-- Pointwise dimensional Hausdorff bound for `steinerSelection`: whenever $K(x_1)$ and $K(x_2)$
are nonempty and compact in $\mathbb{R}^m$,
$\|\mathrm{St}(K(x_1)) - \mathrm{St}(K(x_2))\| \le m \, d_{\mathrm{H}}(K(x_1), K(x_2))$. -/
theorem norm_steinerSelection_sub_le_hausdorffDist {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hne₁ : (paramPolyhedralSet a b x₁).Nonempty)
    (hcpt₁ : IsCompact (paramPolyhedralSet a b x₁))
    (hne₂ : (paramPolyhedralSet a b x₂).Nonempty)
    (hcpt₂ : IsCompact (paramPolyhedralSet a b x₂)) :
    ‖steinerSelection a b x₁ - steinerSelection a b x₂‖ ≤
      (m : ℝ) *
        Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) := by
  rw [steinerSelection_eq_steinerPoint hne₁ hcpt₁, steinerSelection_eq_steinerPoint hne₂ hcpt₂]
  exact ConvexBody.norm_steinerPoint_sub_le_euclidean _ _

/-- Quantitative $L = m L_K$ Lipschitz selection bound for `steinerSelection` on $\mathcal{X}$ from
a real-valued Hausdorff distance bound $d_{\mathrm{H}}(K(x_1), K(x_2)) \le L_K \|x_1 - x_2\|$. -/
theorem norm_steinerSelection_sub_le {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_K : ℝ}
    (hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))
    (hDist : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) ≤
        L_K * ‖x₁ - x₂‖) :
    ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      ‖steinerSelection a b x₁ - steinerSelection a b x₂‖ ≤ ((m : ℝ) * L_K) * ‖x₁ - x₂‖ := by
  intro x₁ hx₁ x₂ hx₂
  calc
    ‖steinerSelection a b x₁ - steinerSelection a b x₂‖
      ≤ (m : ℝ) *
          Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) :=
        norm_steinerSelection_sub_le_hausdorffDist
          (hK x₁ hx₁).1 (hK x₁ hx₁).2 (hK x₂ hx₂).1 (hK x₂ hx₂).2
    _ ≤ (m : ℝ) * (L_K * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (hDist x₁ hx₁ x₂ hx₂) (Nat.cast_nonneg m)
    _ = ((m : ℝ) * L_K) * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm

/-- Quantitative $L = m L_K$ Lipschitz selection bound for `steinerSelection` on $\mathcal{X}$ from
an extended Hausdorff distance bound
$d_{\mathrm{H}}(K(x_1), K(x_2)) \le \mathrm{ofReal}(L_K \|x_1 - x_2\|)$ with $L_K \ge 0$. -/
theorem norm_steinerSelection_sub_le_of_hausdorffEDist {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_K : ℝ}
    (hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))
    (hLK : 0 ≤ L_K)
    (hEdist : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffEDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) ≤
        ENNReal.ofReal (L_K * ‖x₁ - x₂‖)) :
    ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      ‖steinerSelection a b x₁ - steinerSelection a b x₂‖ ≤ ((m : ℝ) * L_K) * ‖x₁ - x₂‖ :=
  norm_steinerSelection_sub_le hK fun x₁ hx₁ x₂ hx₂ ↦
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hLK (norm_nonneg _)) (hEdist x₁ hx₁ x₂ hx₂)

/-- `LipschitzOnWith` form of the $m L_K$ bound for `steinerSelection` on $\mathcal{X}$. -/
theorem lipschitzOnWith_steinerSelection {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_K : ℝ≥0}
    (hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))
    (hDist : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) ≤
        L_K * ‖x₁ - x₂‖) :
    LipschitzOnWith ((m : ℝ≥0) * L_K) (steinerSelection a b) 𝒳 := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_natCast]
  exact norm_steinerSelection_sub_le hK hDist x₁ hx₁ x₂ hx₂

/-- If the parameterized polyhedral map $K(x) = \mathrm{paramPolyhedralSet}\, a\, b\, x$ is
Hausdorff Lipschitz on $\mathcal{X}$ and compact-valued on $\mathcal{X}$, then
`steinerSelection a b` is Lipschitz on $\mathcal{X}$. -/
theorem isLipschitzMapOn_steinerSelection {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_lip : IsLipschitzSetMapOn 𝒳 (paramPolyhedralSet a b))
    (hK_cpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x)) :
    IsLipschitzMapOn 𝒳 (steinerSelection a b) := by
  have hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x) :=
    fun x hx ↦ ⟨hK_lip.nonempty hx, hK_cpt x hx⟩
  obtain ⟨L_K, hLK, hDist⟩ :=
    (isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact hK).mp hK_lip
  exact isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr
    ⟨(m : ℝ≥0) * ⟨L_K, hLK⟩, lipschitzOnWith_steinerSelection hK (L_K := ⟨L_K, hLK⟩) hDist⟩

/-- Over any bounded parameter set $\mathcal{X} \subseteq \mathbb{R}^n$, a compact-valued Hausdorff
Lipschitz polyhedral family $K(x)$ has `steinerSelection a b` satisfying
`IsBoundedLipschitzFeasible 𝒳 a b (steinerSelection a b)`. -/
theorem isBoundedLipschitzFeasible_steinerSelection_of_isBounded {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hK_lip : IsLipschitzSetMapOn 𝒳 (paramPolyhedralSet a b))
    (hK_cpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x)) :
    IsBoundedLipschitzFeasible 𝒳 a b (steinerSelection a b) := by
  have h_feas : ∀ x ∈ 𝒳, steinerSelection a b x ∈ paramPolyhedralSet a b x :=
    fun x hx ↦ steinerSelection_mem_paramPolyhedralSet (hK_lip.nonempty hx) (hK_cpt x hx)
  have h_lip : IsLipschitzMapOn 𝒳 (steinerSelection a b) :=
    isLipschitzMapOn_steinerSelection hK_lip hK_cpt
  rw [isBoundedLipschitzFeasible_def]
  refine ⟨h_feas, h_lip, ?_⟩
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨K, hK_on⟩ := isLipschitzMapOn_iff_exists_lipschitzOnWith.mp h_lip
    obtain ⟨R, hR⟩ := h𝒳_bdd.subset_closedBall x₀
    let R_pos : ℝ := max R 0
    refine ⟨‖steinerSelection a b x₀‖ + (K : ℝ) * R_pos + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_dist : dist x x₀ ≤ R_pos :=
      (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    have hdiff : ‖steinerSelection a b x - steinerSelection a b x₀‖ ≤ (K : ℝ) * R_pos := by
      calc
        ‖steinerSelection a b x - steinerSelection a b x₀‖
          ≤ (K : ℝ) * dist x x₀ := by
            simpa only [dist_eq_norm] using hK_on.dist_le_mul x hx x₀ hx₀
        _ ≤ (K : ℝ) * R_pos := mul_le_mul_of_nonneg_left hx_dist K.coe_nonneg
    calc
      ‖steinerSelection a b x‖
        = ‖steinerSelection a b x₀ + (steinerSelection a b x - steinerSelection a b x₀)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖steinerSelection a b x₀‖ + ‖steinerSelection a b x - steinerSelection a b x₀‖ :=
          norm_add_le _ _
      _ ≤ ‖steinerSelection a b x₀‖ + (K : ℝ) * R_pos + 1 := by linarith

end SteinerSelection

/-! ### Inscribed radius regularity and Steiner-point SOCP reformulation -/

section SteinerSOCP

/-- Under unit-norm constraint rows $\|a_i(x)\| = 1$, the SOCP ball radius centered at
`steinerSelection a b x` coincides with the intrinsic anchor-relative inscribed radius of the
polyhedral convex body $K(x)$ at its Steiner point. -/
theorem socpRadius_steinerSelection_eq_inscribedRadiusAt {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (paramPolyhedralSet a b x).Nonempty)
    (hcpt : IsCompact (paramPolyhedralSet a b x))
    (ha : ∀ i : Fin p, ‖a i x‖ = 1) :
    socpRadius a b (steinerSelection a b) x =
      (ConvexBody.mk (paramPolyhedralSet a b x)
        (convex_paramPolyhedralSet a b x) hcpt hne).inscribedRadiusAt
        ((ConvexBody.mk (paramPolyhedralSet a b x)
          (convex_paramPolyhedralSet a b x) hcpt hne).steinerPoint) := by
  let C : ConvexBody (EuclideanSpace ℝ (Fin m)) :=
    ConvexBody.mk (paramPolyhedralSet a b x) (convex_paramPolyhedralSet a b x) hcpt hne
  have hC : (C : Set (EuclideanSpace ℝ (Fin m))) =
      {u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin p, inner ℝ (a i x) u ≤ b i x} := by
    ext u
    simp [C]
  rw [socpRadius_def, steinerSelection_eq_steinerPoint hne hcpt]
  exact (ConvexBody.inscribedRadiusAt_eq_inf'_of_polyhedron hC ha C.steinerPoint_mem).symm

/-- Pointwise $(1 + m)$ Hausdorff bound for the SOCP radius centered at `steinerSelection a b`
under unit-norm constraint rows, requiring no norm bound on $x_1, x_2$ or on
`steinerSelection a b`. -/
theorem abs_socpRadius_steinerSelection_sub_le_hausdorffDist {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hne₁ : (paramPolyhedralSet a b x₁).Nonempty)
    (hcpt₁ : IsCompact (paramPolyhedralSet a b x₁))
    (ha₁ : ∀ i : Fin p, ‖a i x₁‖ = 1)
    (hne₂ : (paramPolyhedralSet a b x₂).Nonempty)
    (hcpt₂ : IsCompact (paramPolyhedralSet a b x₂))
    (ha₂ : ∀ i : Fin p, ‖a i x₂‖ = 1) :
    |socpRadius a b (steinerSelection a b) x₁ -
        socpRadius a b (steinerSelection a b) x₂| ≤
      (1 + (m : ℝ)) *
        Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) := by
  rw [socpRadius_steinerSelection_eq_inscribedRadiusAt hne₁ hcpt₁ ha₁,
    socpRadius_steinerSelection_eq_inscribedRadiusAt hne₂ hcpt₂ ha₂]
  simpa [finrank_euclideanSpace_fin, ← ConvexBody.hausdorffDist_coe] using
    ConvexBody.abs_inscribedRadiusAt_steinerPoint_sub_le
      (ConvexBody.mk (paramPolyhedralSet a b x₁) (convex_paramPolyhedralSet a b x₁) hcpt₁ hne₁)
      (ConvexBody.mk (paramPolyhedralSet a b x₂) (convex_paramPolyhedralSet a b x₂) hcpt₂ hne₂)

/-- Quantitative $(1 + m) L_K$-Lipschitz bound on $\mathcal{X}$ for the SOCP ball radius centered
at `steinerSelection a b`, without requiring boundedness of $\mathcal{X}$ or of
`steinerSelection a b`. -/
theorem lipschitzOnWith_socpRadius_steinerSelection {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_K : ℝ≥0}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))
    (hDist : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) ≤
        L_K * ‖x₁ - x₂‖) :
    LipschitzOnWith ((1 + (m : ℝ≥0)) * L_K) (socpRadius a b (steinerSelection a b)) 𝒳 := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  push_cast
  calc
    |socpRadius a b (steinerSelection a b) x₁ -
        socpRadius a b (steinerSelection a b) x₂|
      ≤ (1 + (m : ℝ)) *
          Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) :=
        abs_socpRadius_steinerSelection_sub_le_hausdorffDist
          (hK x₁ hx₁).1 (hK x₁ hx₁).2 (h_norm_a x₁ hx₁)
          (hK x₂ hx₂).1 (hK x₂ hx₂).2 (h_norm_a x₂ hx₂)
    _ ≤ (1 + (m : ℝ)) * ((L_K : ℝ) * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (hDist x₁ hx₁ x₂ hx₂) (by positivity)
    _ = ((1 + (m : ℝ)) * (L_K : ℝ)) * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm

/-- Quantitative $(L_{\pi_{\mathrm{des}}} + (3 m + 1) L_K)$-Lipschitz bound on $\mathcal{X}$ for
`socpClosedForm a b π_des (steinerSelection a b)`, requiring neither boundedness of $\mathcal{X}$
nor individual Lipschitz hypotheses on $a_i$ and $b_i$. -/
theorem lipschitzOnWith_socpClosedForm_steinerSelection {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_des L_K : ℝ≥0}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (hdes_lip : LipschitzOnWith L_des π_des 𝒳)
    (hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x))
    (hDist : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffDist (paramPolyhedralSet a b x₁) (paramPolyhedralSet a b x₂) ≤
        L_K * ‖x₁ - x₂‖) :
    LipschitzOnWith (L_des + (3 * (m : ℝ≥0) + 1) * L_K)
      (socpClosedForm a b π_des (steinerSelection a b)) 𝒳 := by
  have hf_lip : LipschitzOnWith ((m : ℝ≥0) * L_K) (steinerSelection a b) 𝒳 :=
    lipschitzOnWith_steinerSelection hK hDist
  have hr_lip :
      LipschitzOnWith ((1 + (m : ℝ≥0)) * L_K) (socpRadius a b (steinerSelection a b)) 𝒳 :=
    lipschitzOnWith_socpRadius_steinerSelection h_norm_a hK hDist
  have hv_lip :
      LipschitzOnWith (L_des + (m : ℝ≥0) * L_K) (fun x ↦ π_des x - steinerSelection a b x) 𝒳 :=
    hdes_lip.sub hf_lip
  have hr_nonneg : ∀ x ∈ 𝒳, 0 ≤ socpRadius a b (steinerSelection a b) x := fun x hx ↦
    socpRadius_nonneg_of_mem
      (steinerSelection_mem_paramPolyhedralSet (hK x hx).1 (hK x hx).2)
  have hproj_lip :
      LipschitzOnWith ((L_des + (m : ℝ≥0) * L_K) + (1 + (m : ℝ≥0)) * L_K)
        (fun x ↦ ballProj (socpRadius a b (steinerSelection a b) x)
          (π_des x - steinerSelection a b x)) 𝒳 :=
    lipschitzOnWith_ballProj hr_nonneg hv_lip hr_lip
  have hsum_lip :
      LipschitzOnWith
        ((m : ℝ≥0) * L_K + ((L_des + (m : ℝ≥0) * L_K) + (1 + (m : ℝ≥0)) * L_K))
        (fun x ↦ steinerSelection a b x +
          ballProj (socpRadius a b (steinerSelection a b) x)
            (π_des x - steinerSelection a b x)) 𝒳 :=
    hf_lip.add hproj_lip
  have h_const :
      (m : ℝ≥0) * L_K + ((L_des + (m : ℝ≥0) * L_K) + (1 + (m : ℝ≥0)) * L_K) =
        L_des + (3 * (m : ℝ≥0) + 1) * L_K := by ring
  have h_fun :
      (fun x ↦ steinerSelection a b x +
          ballProj (socpRadius a b (steinerSelection a b) x)
            (π_des x - steinerSelection a b x)) =
        socpClosedForm a b π_des (steinerSelection a b) := by
    funext x
    exact (socpClosedForm_def a b π_des (steinerSelection a b) x).symm
  rwa [h_const, h_fun] at hsum_lip

/-- Under unit-norm constraint rows $\|a_i(x)\| = 1$, Lipschitz target $\pi_{\mathrm{des}}$ on
$\mathcal{X}$, and a compact-valued Hausdorff Lipschitz polyhedral mapping $K(x)$ on $\mathcal{X}$
(with no boundedness assumption on $\mathcal{X}$ or on `steinerSelection a b`), the Steiner-point
SOCP closed-form solution is the unique SOCP minimizer at every $x \in \mathcal{X}$, lies in
$K(x)$, is globally Lipschitz on $\mathcal{X}$, and solves the Lipschitz reformulation problem. -/
theorem isLipschitzMapOn_socpClosedForm_steinerSelection_of_unitNorm {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (hdes_lip : IsLipschitzMapOn 𝒳 π_des)
    (hK_lip : IsLipschitzSetMapOn 𝒳 (paramPolyhedralSet a b))
    (hK_cpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x)) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b (steinerSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (steinerSelection a b) x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des (steinerSelection a b) x ∈
        paramPolyhedralSet a b x) ∧
      IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des (steinerSelection a b)) ∧
      SolvesLipschitzReformulation 𝒳 a b π_des (socpFeasibleSet a b (steinerSelection a b)) := by
  have hK : ∀ x ∈ 𝒳, (paramPolyhedralSet a b x).Nonempty ∧ IsCompact (paramPolyhedralSet a b x) :=
    fun x hx ↦ ⟨hK_lip.nonempty hx, hK_cpt x hx⟩
  have hf_feas : ∀ x ∈ 𝒳, steinerSelection a b x ∈ paramPolyhedralSet a b x :=
    fun x hx ↦ steinerSelection_mem_paramPolyhedralSet (hK x hx).1 (hK x hx).2
  have h_sing : ∀ x ∈ 𝒳,
      qpMinimizerSet (socpFeasibleSet a b (steinerSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (steinerSelection a b) x} :=
    fun x hx ↦ qpMinimizerSet_socpFeasibleSet_eq_singleton (hf_feas x hx)
  have h_feas : ∀ x ∈ 𝒳,
      socpClosedForm a b π_des (steinerSelection a b) x ∈ paramPolyhedralSet a b x :=
    fun x hx ↦ socpClosedForm_mem_paramPolyhedralSet (hf_feas x hx) (h_norm_a x hx)
  obtain ⟨L_des, hdes_on⟩ := isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hdes_lip
  obtain ⟨L_K, hLK, hDist⟩ :=
    (isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact hK).mp hK_lip
  have h_lip : IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des (steinerSelection a b)) :=
    isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr
      ⟨_, lipschitzOnWith_socpClosedForm_steinerSelection h_norm_a hdes_on hK
        (L_K := ⟨L_K, hLK⟩) hDist⟩
  refine ⟨h_sing, h_feas, h_lip,
    (solvesLipschitzReformulation_def 𝒳 a b π_des
      (socpFeasibleSet a b (steinerSelection a b))).mpr ?_⟩
  exact ⟨fun x hx ↦ socpFeasibleSet_subset_paramPolyhedralSet (h_norm_a x hx),
    socpClosedForm a b π_des (steinerSelection a b), h_sing, h_lip⟩

/-- Under standing global regularity `HoldsAssumptionAb 𝒳 a b π_des` and a compact-valued
Hausdorff Lipschitz polyhedral mapping $K(x)$ on $\mathcal{X}$, choosing
$\pi_{\mathrm{f}}(x) = \mathrm{steinerSelection}\, a\, b\, x$ yields a globally Lipschitz SOCP
solution on $\mathcal{X}$ that uniquely minimizes the quadratic objective over
`socpFeasibleSet a b (steinerSelection a b) x`, lies in $K(x)$ at each $x \in \mathcal{X}$, and
solves the Lipschitz reformulation problem. -/
theorem isLipschitzMapOn_socpClosedForm_steinerSelection {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hK_lip : IsLipschitzSetMapOn 𝒳 (paramPolyhedralSet a b))
    (hK_cpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x)) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b (steinerSelection a b) x) (π_des x) =
        {socpClosedForm a b π_des (steinerSelection a b) x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des (steinerSelection a b) x ∈
        paramPolyhedralSet a b x) ∧
      IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des (steinerSelection a b)) ∧
      SolvesLipschitzReformulation 𝒳 a b π_des (socpFeasibleSet a b (steinerSelection a b)) :=
  isLipschitzMapOn_socpClosedForm_steinerSelection_of_unitNorm
    (fun x hx i ↦ hAb.norm_eq_one (x := x) hx i) hAb.lipschitz_des hK_lip hK_cpt

/-- Under `HoldsAssumptionAb`, `IsLipschitzSetMapOn`, and pointwise compactness of $K(x)$, the
Hilbert-projection solution map
`x ↦ qpMinimizer (socpFeasibleSet a b (steinerSelection a b) x) (π_des x)` is Lipschitz on
$\mathcal{X}$. -/
theorem isLipschitzMapOn_qpMinimizer_socpFeasibleSet_steinerSelection {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hK_lip : IsLipschitzSetMapOn 𝒳 (paramPolyhedralSet a b))
    (hK_cpt : ∀ x ∈ 𝒳, IsCompact (paramPolyhedralSet a b x)) :
    IsLipschitzMapOn 𝒳
      (fun x ↦ qpMinimizer (socpFeasibleSet a b (steinerSelection a b) x) (π_des x)) := by
  obtain ⟨_, _, h_lip, _⟩ := isLipschitzMapOn_socpClosedForm_steinerSelection hAb hK_lip hK_cpt
  obtain ⟨K, hK_on⟩ := isLipschitzMapOn_iff_exists_lipschitzOnWith.mp h_lip
  refine isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr ⟨K, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hfx : steinerSelection a b x ∈ paramPolyhedralSet a b x :=
    steinerSelection_mem_paramPolyhedralSet (hK_lip.nonempty hx) (hK_cpt x hx)
  have hfy : steinerSelection a b y ∈ paramPolyhedralSet a b y :=
    steinerSelection_mem_paramPolyhedralSet (hK_lip.nonempty hy) (hK_cpt y hy)
  rw [qpMinimizer_socpFeasibleSet_eq hfx, qpMinimizer_socpFeasibleSet_eq hfy]
  exact hK_on.dist_le_mul x hx y hy

end SteinerSOCP

/-! ### Multidimensional unbounded-domain translating-square witness -/

section TranslatingSquareWitness

/-- Four unit-norm facet normals $(1, 0), (-1, 0), (0, 1), (0, -1) \in \mathbb{R}^2$ defining the
translating unit square $K(x) = [x_0 - 1, x_0 + 1] \times [-1, 1]$ for
$x \in \mathbb{R}^1$. -/
@[expose] noncomputable def translatingSquareNormal (i : Fin 4) (_ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => EuclideanSpace.single 0 1
  | 1 => -EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => -EuclideanSpace.single 1 1

theorem translatingSquareNormal_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    translatingSquareNormal i x =
      match i with
      | 0 => EuclideanSpace.single 0 1
      | 1 => -EuclideanSpace.single 0 1
      | 2 => EuclideanSpace.single 1 1
      | 3 => -EuclideanSpace.single 1 1 :=
  rfl

/-- Right-hand side vector $b(x) = (x_0 + 1, -x_0 + 1, 1, 1)$ for the translating unit square
$K(x) = [x_0 - 1, x_0 + 1] \times [-1, 1] \subseteq \mathbb{R}^2$. -/
@[expose] def translatingSquareBound (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  match i with
  | 0 => x 0 + 1
  | 1 => -x 0 + 1
  | 2 => 1
  | 3 => 1

theorem translatingSquareBound_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    translatingSquareBound i x =
      match i with
      | 0 => x 0 + 1
      | 1 => -x 0 + 1
      | 2 => 1
      | 3 => 1 :=
  rfl

/-- Desired unconstrained target $\pi_{\mathrm{des}}(x) = (2 x_0, 1) \in \mathbb{R}^2$ for the
translating-square benchmark on $\mathbb{R}^1$. -/
@[expose] noncomputable def translatingSquareTarget (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (2 * x 0) + EuclideanSpace.single 1 1

theorem translatingSquareTarget_def (x : EuclideanSpace ℝ (Fin 1)) :
    translatingSquareTarget x =
      EuclideanSpace.single 0 (2 * x 0) + EuclideanSpace.single 1 1 :=
  rfl

private lemma norm_euclidean_fin_one (z : EuclideanSpace ℝ (Fin 1)) :
    ‖z‖ = |z 0| := by
  have hz : z = EuclideanSpace.single (0 : Fin 1) (z 0) := by
    ext j
    fin_cases j
    simp
  conv_lhs => rw [hz]
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma norm_euclidean_fin_two_le_add (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ≤ |u 0| + |u 1| := by
  have hu : u = EuclideanSpace.single (0 : Fin 2) (u 0) +
      EuclideanSpace.single (1 : Fin 2) (u 1) := by
    ext j
    fin_cases j <;> simp
  calc
    ‖u‖ = ‖EuclideanSpace.single (0 : Fin 2) (u 0) +
            EuclideanSpace.single (1 : Fin 2) (u 1)‖ := by rw [← hu]
    _ ≤ ‖EuclideanSpace.single (0 : Fin 2) (u 0)‖ +
          ‖EuclideanSpace.single (1 : Fin 2) (u 1)‖ := norm_add_le _ _
    _ = |u 0| + |u 1| := by simp [PiLp.norm_single, Real.norm_eq_abs]

private lemma single_zero_fin_two_zero (r : ℝ) :
    (EuclideanSpace.single (0 : Fin 2) r) 0 = r := by
  simp

private lemma single_zero_fin_two_one (r : ℝ) :
    (EuclideanSpace.single (0 : Fin 2) r) 1 = 0 := by
  simp

/-- Coordinate box characterization of the translating unit square
$K(x) = [x_0 - 1, x_0 + 1] \times [-1, 1] \subseteq \mathbb{R}^2$. -/
theorem mem_paramPolyhedralSet_translatingSquare_iff
    {x : EuclideanSpace ℝ (Fin 1)} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ paramPolyhedralSet translatingSquareNormal translatingSquareBound x ↔
      |u 0 - x 0| ≤ 1 ∧ |u 1| ≤ 1 := by
  rw [mem_paramPolyhedralSet]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [translatingSquareNormal_def, translatingSquareBound_def,
      inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h0 h1 h2 h3
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hx0, hu1⟩ i
    rw [abs_le] at hx0 hu1
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        translatingSquareNormal_def, translatingSquareBound_def,
        inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] <;>
      linarith

/-- Nonemptiness of the translating square $K(x)$ at every $x \in \mathbb{R}^1$. -/
theorem nonempty_paramPolyhedralSet_translatingSquare (x : EuclideanSpace ℝ (Fin 1)) :
    (paramPolyhedralSet translatingSquareNormal translatingSquareBound x).Nonempty :=
  ⟨EuclideanSpace.single 0 (x 0),
    mem_paramPolyhedralSet_translatingSquare_iff.mpr
      ⟨by rw [single_zero_fin_two_zero]; simp, by rw [single_zero_fin_two_one]; norm_num⟩⟩

/-- Compactness of the translating square $K(x)$ at every $x \in \mathbb{R}^1$. -/
theorem isCompact_paramPolyhedralSet_translatingSquare (x : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (paramPolyhedralSet translatingSquareNormal translatingSquareBound x) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_paramPolyhedralSet translatingSquareNormal translatingSquareBound x) ?_
  have hball :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|x 0| + 2)) :=
    Metric.isBounded_closedBall
  refine hball.subset fun u hu ↦ ?_
  rw [mem_paramPolyhedralSet_translatingSquare_iff] at hu
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu0 : |u 0| ≤ |x 0| + 1 := by
    calc
      |u 0| = |(u 0 - x 0) + x 0| := by ring_nf
      _ ≤ |u 0 - x 0| + |x 0| := abs_add_le _ _
      _ ≤ 1 + |x 0| := by linarith [hu.1]
      _ = |x 0| + 1 := add_comm _ _
  linarith [norm_euclidean_fin_two_le_add u, hu.2]

/-- Standing global regularity `HoldsAssumptionAb` holds on the unbounded domain
$\mathcal{X} = \mathbb{R}^1$ for the translating-square QP data. -/
theorem holdsAssumptionAb_translatingSquare :
    HoldsAssumptionAb Set.univ
      translatingSquareNormal translatingSquareBound translatingSquareTarget := by
  rw [holdsAssumptionAb_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ i
    fin_cases i <;>
      simp [translatingSquareNormal_def, PiLp.norm_single]
  · intro i
    rw [isLipschitzMapOn_def]
    refine ⟨0, le_rfl, fun x₁ _ x₂ _ ↦ ?_⟩
    fin_cases i <;> simp [translatingSquareNormal_def]
  · intro i
    rw [isLipschitzMapOn_def]
    refine ⟨1, zero_le_one, fun x₁ _ x₂ _ ↦ ?_⟩
    rw [one_mul, Real.norm_eq_abs, norm_euclidean_fin_one]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, translatingSquareBound_def]
    · rw [show (x₁ 0 + 1) - (x₂ 0 + 1) = x₁ 0 - x₂ 0 by ring, PiLp.sub_apply]
    · rw [show (-x₁ 0 + 1) - (-x₂ 0 + 1) = -(x₁ 0 - x₂ 0) by ring, abs_neg, PiLp.sub_apply]
    · simp [abs_nonneg]
    · simp [abs_nonneg]
  · rw [isLipschitzMapOn_def]
    refine ⟨2, by norm_num, fun x₁ _ x₂ _ ↦ ?_⟩
    have hdiff : translatingSquareTarget x₁ - translatingSquareTarget x₂ =
        EuclideanSpace.single (0 : Fin 2) (2 * (x₁ 0 - x₂ 0)) := by
      ext j
      fin_cases j
      · simp [translatingSquareTarget_def]
        ring
      · simp [translatingSquareTarget_def]
    rw [hdiff, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_euclidean_fin_one, PiLp.sub_apply]

/-- The translating-square polyhedral mapping $K(x)$ is $1$-Hausdorff Lipschitz across all of
$\mathcal{X} = \mathbb{R}^1$. -/
theorem isLipschitzSetMapOn_translatingSquare :
    IsLipschitzSetMapOn Set.univ
      (paramPolyhedralSet translatingSquareNormal translatingSquareBound) := by
  have hK : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      (paramPolyhedralSet translatingSquareNormal translatingSquareBound x).Nonempty ∧
        IsCompact (paramPolyhedralSet translatingSquareNormal translatingSquareBound x) :=
    fun x _ ↦ ⟨nonempty_paramPolyhedralSet_translatingSquare x,
      isCompact_paramPolyhedralSet_translatingSquare x⟩
  rw [isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact hK]
  refine ⟨1, zero_le_one, fun x₁ _ x₂ _ ↦ ?_⟩
  rw [one_mul]
  refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg _) ?_ ?_
  · intro u hu
    rw [mem_paramPolyhedralSet_translatingSquare_iff] at hu
    refine ⟨u + EuclideanSpace.single (0 : Fin 2) (x₂ 0 - x₁ 0), ?_, ?_⟩
    · rw [mem_paramPolyhedralSet_translatingSquare_iff]
      refine ⟨?_, ?_⟩
      · rw [PiLp.add_apply, single_zero_fin_two_zero,
          show u 0 + (x₂ 0 - x₁ 0) - x₂ 0 = u 0 - x₁ 0 by ring]
        exact hu.1
      · rw [PiLp.add_apply, single_zero_fin_two_one, add_zero]
        exact hu.2
    · rw [dist_eq_norm, show u - (u + EuclideanSpace.single (0 : Fin 2) (x₂ 0 - x₁ 0)) =
          EuclideanSpace.single (0 : Fin 2) (-(x₂ 0 - x₁ 0)) by
            ext j; fin_cases j <;> simp,
        PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_sub_comm,
        norm_euclidean_fin_one, PiLp.sub_apply]
  · intro v hv
    rw [mem_paramPolyhedralSet_translatingSquare_iff] at hv
    refine ⟨v + EuclideanSpace.single (0 : Fin 2) (x₁ 0 - x₂ 0), ?_, ?_⟩
    · rw [mem_paramPolyhedralSet_translatingSquare_iff]
      refine ⟨?_, ?_⟩
      · rw [PiLp.add_apply, single_zero_fin_two_zero,
          show v 0 + (x₁ 0 - x₂ 0) - x₁ 0 = v 0 - x₂ 0 by ring]
        exact hv.1
      · rw [PiLp.add_apply, single_zero_fin_two_one, add_zero]
        exact hv.2
    · rw [dist_eq_norm, show v - (v + EuclideanSpace.single (0 : Fin 2) (x₁ 0 - x₂ 0)) =
          EuclideanSpace.single (0 : Fin 2) (-(x₁ 0 - x₂ 0)) by
            ext j; fin_cases j <;> simp,
        PiLp.norm_single, Real.norm_eq_abs, abs_neg,
        norm_euclidean_fin_one, PiLp.sub_apply]

/-- Exact Steiner point of the translating unit square:
`steinerSelection translatingSquareNormal translatingSquareBound x = (x 0, 0)`. -/
@[simp, grind =]
theorem steinerSelection_translatingSquare (x : EuclideanSpace ℝ (Fin 1)) :
    steinerSelection translatingSquareNormal translatingSquareBound x =
      EuclideanSpace.single 0 (x 0) := by
  let S₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ConvexBody.mk
      (paramPolyhedralSet translatingSquareNormal translatingSquareBound 0)
      (convex_paramPolyhedralSet translatingSquareNormal translatingSquareBound 0)
      (isCompact_paramPolyhedralSet_translatingSquare 0)
      (nonempty_paramPolyhedralSet_translatingSquare 0)
  have hS₀_zero : S₀.steinerPoint = 0 := by
    refine ConvexBody.steinerPoint_eq_zero_of_symm S₀ fun u ↦ ?_
    change -u ∈ paramPolyhedralSet translatingSquareNormal translatingSquareBound 0 ↔
      u ∈ paramPolyhedralSet translatingSquareNormal translatingSquareBound 0
    rw [mem_paramPolyhedralSet_translatingSquare_iff,
      mem_paramPolyhedralSet_translatingSquare_iff]
    simp
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (x 0)
  have hbody_eq :
      ConvexBody.mk
        (paramPolyhedralSet translatingSquareNormal translatingSquareBound x)
        (convex_paramPolyhedralSet translatingSquareNormal translatingSquareBound x)
        (isCompact_paramPolyhedralSet_translatingSquare x)
        (nonempty_paramPolyhedralSet_translatingSquare x) =
      ConvexBody.singleton c + S₀ := by
    apply ConvexBody.ext
    ext u
    rw [ConvexBody.coe_mk, ConvexBody.coe_add, ConvexBody.coe_singleton, Set.singleton_add]
    change u ∈ paramPolyhedralSet translatingSquareNormal translatingSquareBound x ↔
      ∃ z ∈ paramPolyhedralSet translatingSquareNormal translatingSquareBound 0, c + z = u
    constructor
    · intro hu
      rw [mem_paramPolyhedralSet_translatingSquare_iff] at hu
      refine ⟨u - c, ?_, add_sub_cancel c u⟩
      rw [mem_paramPolyhedralSet_translatingSquare_iff]
      simpa [c] using hu
    · rintro ⟨z, hz, rfl⟩
      rw [mem_paramPolyhedralSet_translatingSquare_iff] at hz ⊢
      simpa [c] using hz
  rw [steinerSelection_eq_steinerPoint
      (nonempty_paramPolyhedralSet_translatingSquare x)
      (isCompact_paramPolyhedralSet_translatingSquare x),
    hbody_eq, ConvexBody.steinerPoint_singleton_add, hS₀_zero, add_zero]

/-- On the unbounded parameter domain $\mathcal{X} = \mathbb{R}^1$, the Steiner selection of the
translating unit square is unbounded and therefore does not satisfy `IsBoundedLipschitzFeasible`. -/
theorem not_isBoundedLipschitzFeasible_steinerSelection_translatingSquare :
    ¬ IsBoundedLipschitzFeasible Set.univ
        translatingSquareNormal translatingSquareBound
        (steinerSelection translatingSquareNormal translatingSquareBound) := by
  rw [isBoundedLipschitzFeasible_def]
  rintro ⟨_, _, U_f, hUf_pos, hBdd⟩
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (U_f + 1)
  have hx0 : x 0 = U_f + 1 := by simp [x]
  have hx := hBdd x trivial
  rw [steinerSelection_translatingSquare, PiLp.norm_single, Real.norm_eq_abs, hx0,
    abs_of_pos (by linarith)] at hx
  linarith

/-- Non-degenerate two-dimensional unbounded-domain benchmark ($m = 2$, $n = 1$, $p = 4$,
$\mathcal{X} = \mathbb{R}^1$): even though `steinerSelection` is unbounded on $\mathbb{R}^1$,
`isLipschitzMapOn_socpClosedForm_steinerSelection` applies to the translating unit square and
produces a globally Lipschitz SOCP solution solving `SolvesLipschitzReformulation`. -/
theorem socpClosedForm_steinerSelection_translatingSquare :
    (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        qpMinimizerSet
          (socpFeasibleSet translatingSquareNormal translatingSquareBound
            (steinerSelection translatingSquareNormal translatingSquareBound) x)
          (translatingSquareTarget x) =
          {socpClosedForm translatingSquareNormal translatingSquareBound
            translatingSquareTarget
            (steinerSelection translatingSquareNormal translatingSquareBound) x}) ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        socpClosedForm translatingSquareNormal translatingSquareBound
          translatingSquareTarget
          (steinerSelection translatingSquareNormal translatingSquareBound) x ∈
          paramPolyhedralSet translatingSquareNormal translatingSquareBound x) ∧
      IsLipschitzMapOn Set.univ
        (socpClosedForm translatingSquareNormal translatingSquareBound
          translatingSquareTarget
          (steinerSelection translatingSquareNormal translatingSquareBound)) ∧
      SolvesLipschitzReformulation Set.univ
        translatingSquareNormal translatingSquareBound translatingSquareTarget
        (socpFeasibleSet translatingSquareNormal translatingSquareBound
          (steinerSelection translatingSquareNormal translatingSquareBound)) :=
  isLipschitzMapOn_socpClosedForm_steinerSelection
    holdsAssumptionAb_translatingSquare
    isLipschitzSetMapOn_translatingSquare
    fun x _ ↦ isCompact_paramPolyhedralSet_translatingSquare x

end TranslatingSquareWitness

end Papers.arxiv_2508_18530
