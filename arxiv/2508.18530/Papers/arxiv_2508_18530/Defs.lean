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

public import PaperLib.Optimization.NonsmoothOptimization.SetSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parametric Quadratic Programs and Second-Order Cone Lipschitz Reformulations: Definitions

Foundational definitions, constraint qualifications, standing assumptions, problem statement, and
basic structural APIs for Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou, *Reformulations of
Quadratic Programs for Lipschitz Continuity* (`arXiv:2508.18530v1`), formalized in Lean with
standard Lean axioms:

- **Lipschitz and locally Lipschitz maps**: `Papers.arxiv_2508_18530.IsLipschitzMapOn` and
  `Papers.arxiv_2508_18530.IsLocallyLipschitzAtWithin` between seminormed additive commutative
  groups, bridges to `LipschitzOnWith`, `LipschitzWith`, and `LocallyLipschitzOn`, implication from
  Lipschitz to locally Lipschitz (`Papers.arxiv_2508_18530.IsLipschitzMapOn.locallyLipschitzOn`),
  and the counterexample $x \mapsto x^2$ on $\mathbb{R}$
  (`Papers.arxiv_2508_18530.not_isLipschitzMapOn_sq_univ`).
- **Hausdorff Lipschitz set-valued mappings**: `Papers.arxiv_2508_18530.IsLipschitzSetMapOn` via
  `Metric.hausdorffEDist`, bridge to `NonsmoothOptimization.IsHausdorffLipschitzOn`, and equivalence
  with `Metric.hausdorffDist` for nonempty compact-valued mappings
  (`Papers.arxiv_2508_18530.isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact`).
- **Polyhedral feasible sets and Euclidean projection QPs**:
  `Papers.arxiv_2508_18530.polyhedralSet`, `Papers.arxiv_2508_18530.paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.qpMinimizerSet`, and `Papers.arxiv_2508_18530.qpMinimizer`,
  with closedness, convexity, variational inequality characterization
  (`Papers.arxiv_2508_18530.mem_qpMinimizerSet_iff_inner_le`), and Hilbert-projection existence
  and uniqueness (`Papers.arxiv_2508_18530.existsUnique_mem_qpMinimizerSet`,
  `Papers.arxiv_2508_18530.existsUnique_mem_paramPolyhedral_qpMinimizerSet`).
- **Active constraints, linear dependence, and Slater's condition**:
  `Papers.arxiv_2508_18530.IsActiveConstraintAt`,
  `Papers.arxiv_2508_18530.AreConstraintsLinearlyDependent`, and
  `Papers.arxiv_2508_18530.HoldsSlaterAt` with nonemptiness of the feasible set and its interior.
- **Lipschitz reformulation problem and singleton witness**:
  `Papers.arxiv_2508_18530.SolvesLipschitzReformulation` and
  `Papers.arxiv_2508_18530.solvesLipschitzReformulation_singleton`.
- **Standing assumptions and SOCP inner approximation**:
  `Papers.arxiv_2508_18530.HoldsAssumptionAb`,
  `Papers.arxiv_2508_18530.HoldsLocalAssumptionAb`,
  `Papers.arxiv_2508_18530.IsBoundedLipschitzFeasible`,
  `Papers.arxiv_2508_18530.socpConstraintFun`,
  `Papers.arxiv_2508_18530.socpFeasibleSet`, and `Papers.arxiv_2508_18530.socpRadius`,
  together with closed-ball representation
  (`Papers.arxiv_2508_18530.socpFeasibleSet_eq_closedBall`) and polyhedral inclusion via the
  Cauchy–Schwarz inequality
  (`Papers.arxiv_2508_18530.socpFeasibleSet_subset_paramPolyhedralSet`).

## Main declarations

- `Papers.arxiv_2508_18530.IsLipschitzMapOn`,
  `Papers.arxiv_2508_18530.IsLocallyLipschitzAtWithin`,
  `Papers.arxiv_2508_18530.IsLipschitzMapOn.locallyLipschitzOn`,
  `Papers.arxiv_2508_18530.not_isLipschitzMapOn_sq_univ`.
- `Papers.arxiv_2508_18530.IsLipschitzSetMapOn`,
  `Papers.arxiv_2508_18530.isLipschitzSetMapOn_iff_exists_isHausdorffLipschitzOn`,
  `Papers.arxiv_2508_18530.isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact`.
- `Papers.arxiv_2508_18530.polyhedralSet`, `Papers.arxiv_2508_18530.paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.qpMinimizerSet`, `Papers.arxiv_2508_18530.qpMinimizer`,
  `Papers.arxiv_2508_18530.existsUnique_mem_qpMinimizerSet`,
  `Papers.arxiv_2508_18530.mem_qpMinimizerSet_iff_inner_le`,
  `Papers.arxiv_2508_18530.existsUnique_mem_paramPolyhedral_qpMinimizerSet`.
- `Papers.arxiv_2508_18530.IsActiveConstraintAt`,
  `Papers.arxiv_2508_18530.AreConstraintsLinearlyDependent`,
  `Papers.arxiv_2508_18530.HoldsSlaterAt`.
- `Papers.arxiv_2508_18530.SolvesLipschitzReformulation`,
  `Papers.arxiv_2508_18530.solvesLipschitzReformulation_singleton`.
- `Papers.arxiv_2508_18530.HoldsAssumptionAb`,
  `Papers.arxiv_2508_18530.HoldsLocalAssumptionAb`,
  `Papers.arxiv_2508_18530.IsBoundedLipschitzFeasible`,
  `Papers.arxiv_2508_18530.socpConstraintFun`,
  `Papers.arxiv_2508_18530.socpFeasibleSet`, `Papers.arxiv_2508_18530.socpRadius`,
  `Papers.arxiv_2508_18530.socpFeasibleSet_eq_closedBall`,
  `Papers.arxiv_2508_18530.socpFeasibleSet_subset_paramPolyhedralSet`.

## Source correspondence

All references below correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`):

- Equations `\label{eqn:intro_qp}`, `\label{eqn:main_qp}` (Section I):
  `polyhedralSet`, `paramPolyhedralSet`, `qpMinimizerSet`, `qpMinimizer`,
  `existsUnique_mem_qpMinimizerSet`, `existsUnique_mem_paramPolyhedral_qpMinimizerSet`.
- Definition 1 and following paragraph (Section II): `IsLipschitzMapOn`,
  `IsLocallyLipschitzAtWithin`, `isLipschitzMapOn_iff_exists_lipschitzOnWith`,
  `forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn`,
  `IsLipschitzMapOn.locallyLipschitzOn`, `not_isLipschitzMapOn_sq_univ`.
- Definition 2 `\label{def:set_lipschitz}`: `IsLipschitzSetMapOn`,
  `isLipschitzSetMapOn_iff_exists_isHausdorffLipschitzOn`,
  `isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact`.
- Active constraints, linear dependence, and Definition 3 `\label{def:slaters}`:
  `IsActiveConstraintAt`, `AreConstraintsLinearlyDependent`, `HoldsSlaterAt`.
- Problem 1 `\label{prob:problem}` and Remark 1: `SolvesLipschitzReformulation`,
  `solvesLipschitzReformulation_singleton`.
- Assumption 1 `\label{assum:Ab}` and Corollary 1 `\label{cor:locally_lip}` hypotheses:
  `HoldsAssumptionAb`, `HoldsLocalAssumptionAb`, `HoldsAssumptionAb.holdsLocalAssumptionAb`.
- Assumption 2 `\label{assum:main}`: `IsBoundedLipschitzFeasible`.
- Equations `\label{eqn:g_i}`, and Second Claim of
  Theorem 1 `\label{theorem:main}`: `socpConstraintFun`, `socpFeasibleSet`, `socpRadius`,
  `socpFeasibleSet_eq_closedBall`, `socpRadius_nonneg_of_mem`, `self_mem_socpFeasibleSet_of_mem`,
  `socpFeasibleSet_subset_paramPolyhedralSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal ENNReal Topology

/-! ### Lipschitz and locally Lipschitz mappings -/

section LipschitzMaps

/-- Lipschitz continuity of a map $f : X \to Y$ between seminormed additive commutative groups on a
subset $\mathcal{X} \subseteq X$: there exists $L \ge 0$ such that
$\|f(x_1) - f(x_2)\| \le L \|x_1 - x_2\|$ for all $x_1, x_2 \in \mathcal{X}$. -/
def IsLipschitzMapOn {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (𝒳 : Set X) (f : X → Y) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖

theorem isLipschitzMapOn_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (𝒳 : Set X) (f : X → Y) :
    IsLipschitzMapOn 𝒳 f ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  Iff.rfl

@[simp, grind =]
theorem isLipschitzMapOn_iff_exists_lipschitzOnWith {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {𝒳 : Set X} {f : X → Y} :
    IsLipschitzMapOn 𝒳 f ↔ ∃ K : ℝ≥0, LipschitzOnWith K f 𝒳 := by
  rw [isLipschitzMapOn_def]
  constructor
  · rintro ⟨L, hL, hf⟩
    refine ⟨Real.toNNReal L, lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hf x₁ hx₁ x₂ hx₂
  · rintro ⟨K, hK⟩
    refine ⟨K, K.coe_nonneg, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simpa only [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hK x₁ hx₁ x₂ hx₂

/-- Global Lipschitz continuity on `Set.univ` is equivalent to `∃ K : ℝ≥0, LipschitzWith K f`. -/
theorem isLipschitzMapOn_univ_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {f : X → Y} :
    IsLipschitzMapOn Set.univ f ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  simp

/-- Monotonicity of `IsLipschitzMapOn` with respect to subset inclusion. -/
theorem IsLipschitzMapOn.mono {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {𝒮 𝒳 : Set X} {f : X → Y} (hf : IsLipschitzMapOn 𝒳 f) (hsub : 𝒮 ⊆ 𝒳) :
    IsLipschitzMapOn 𝒮 f := by
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hf with ⟨K, hK⟩
  exact isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr ⟨K, hK.mono hsub⟩

/-- Local Lipschitz continuity of $f : X \to Y$ at $x$ relative to $\mathcal{X} \subseteq X$:
there exists a neighborhood $B \in \mathcal{N}_{\mathcal{X}}(x)$ on which $f$ is Lipschitz. -/
def IsLocallyLipschitzAtWithin {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (𝒳 : Set X) (f : X → Y) (x : X) : Prop :=
  ∃ B ∈ nhdsWithin x 𝒳, IsLipschitzMapOn B f

theorem isLocallyLipschitzAtWithin_def {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (𝒳 : Set X) (f : X → Y) (x : X) :
    IsLocallyLipschitzAtWithin 𝒳 f x ↔ ∃ B ∈ nhdsWithin x 𝒳, IsLipschitzMapOn B f :=
  Iff.rfl

@[simp]
theorem forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {𝒳 : Set X} {f : X → Y} :
    (∀ x ∈ 𝒳, IsLocallyLipschitzAtWithin 𝒳 f x) ↔ LocallyLipschitzOn 𝒳 f := by
  constructor
  · intro h x hx
    rcases h x hx with ⟨B, hB, hLip⟩
    rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hLip with ⟨K, hKB⟩
    exact ⟨K, B, hB, hKB⟩
  · intro h x hx
    rcases h hx with ⟨K, B, hB, hKB⟩
    exact ⟨B, hB, isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr ⟨K, hKB⟩⟩

/-- Every map that is Lipschitz on $\mathcal{X}$ is locally Lipschitz on $\mathcal{X}$. -/
theorem IsLipschitzMapOn.locallyLipschitzOn {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {𝒳 : Set X} {f : X → Y} (hf : IsLipschitzMapOn 𝒳 f) :
    LocallyLipschitzOn 𝒳 f := by
  rw [← forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn]
  exact fun _ _ ↦ ⟨𝒳, self_mem_nhdsWithin, hf⟩

/-- The squaring map $x \mapsto x^2$ on $\mathbb{R}$ is locally Lipschitz on $\mathbb{R}$,
whereas it is not globally Lipschitz on $\mathbb{R}$. -/
theorem not_isLipschitzMapOn_sq_univ :
    LocallyLipschitzOn (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) ∧
      ¬ IsLipschitzMapOn (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) := by
  constructor
  · rw [← forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn]
    intro x _
    refine ⟨Metric.ball x 1, ?_, 2 * |x| + 2, by positivity, fun a ha b hb ↦ ?_⟩
    · rw [nhdsWithin_univ]
      exact Metric.ball_mem_nhds x zero_lt_one
    · rw [Metric.mem_ball, Real.dist_eq] at ha hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring,
        abs_mul]
      have hsum : |a + b| ≤ 2 * |x| + 2 := by
        calc
          |a + b| = |(a - x) + (b - x) + 2 * x| := by ring_nf
          _ ≤ |(a - x) + (b - x)| + |2 * x| := abs_add_le _ _
          _ ≤ |a - x| + |b - x| + 2 * |x| := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 1 + 1 + 2 * |x| := by linarith
          _ = 2 * |x| + 2 := by ring
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  · rw [isLipschitzMapOn_def]
    rintro ⟨L, hL, h⟩
    have hbound := h (L + 1) trivial 0 trivial
    have hpos : 0 < L + 1 := by linarith
    rw [sub_zero, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos hpos 2), abs_of_pos hpos] at hbound
    nlinarith

end LipschitzMaps

/-! ### Hausdorff Lipschitz set-valued mappings -/

section SetLipschitz

/-- Hausdorff Lipschitz continuity of a set-valued mapping
$K : \mathbb{R}^n \to \mathrm{Set}\,\mathbb{R}^m$ on $\mathcal{X} \subseteq \mathbb{R}^n$:
$K(x)$ is nonempty and closed for every $x \in \mathcal{X}$, and there exists $L \ge 0$ such that
the extended Hausdorff distance satisfies
$d_H(K(x_1), K(x_2)) \le L \|x_1 - x_2\|$ for all $x_1, x_2 \in \mathcal{X}$. -/
def IsLipschitzSetMapOn {n m : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  (∀ x ∈ 𝒳, (K x).Nonempty ∧ IsClosed (K x)) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
      Metric.hausdorffEDist (K x₁) (K x₂) ≤ ENNReal.ofReal (L * ‖x₁ - x₂‖)

theorem isLipschitzSetMapOn_def {n m : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsLipschitzSetMapOn 𝒳 K ↔
      (∀ x ∈ 𝒳, (K x).Nonempty ∧ IsClosed (K x)) ∧
        ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
          Metric.hausdorffEDist (K x₁) (K x₂) ≤ ENNReal.ofReal (L * ‖x₁ - x₂‖) :=
  Iff.rfl

/-- Nonemptiness of $K(x)$ at $x \in \mathcal{X}$ for a Hausdorff Lipschitz set-valued map. -/
theorem IsLipschitzSetMapOn.nonempty {n m : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsLipschitzSetMapOn 𝒳 K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    (K x).Nonempty :=
  (hK.1 x hx).1

/-- Closedness of $K(x)$ at $x \in \mathcal{X}$ for a Hausdorff Lipschitz set-valued map. -/
theorem IsLipschitzSetMapOn.isClosed {n m : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsLipschitzSetMapOn 𝒳 K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    IsClosed (K x) :=
  (hK.1 x hx).2

/-- Equivalence between `IsLipschitzSetMapOn` and nonemptiness, closedness, plus
`NonsmoothOptimization.IsHausdorffLipschitzOn`. -/
theorem isLipschitzSetMapOn_iff_exists_isHausdorffLipschitzOn {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))} :
    IsLipschitzSetMapOn 𝒳 K ↔
      (∀ x ∈ 𝒳, (K x).Nonempty ∧ IsClosed (K x)) ∧
        ∃ L : ℝ, NonsmoothOptimization.IsHausdorffLipschitzOn L 𝒳 K := by
  simp only [isLipschitzSetMapOn_def, NonsmoothOptimization.isHausdorffLipschitzOn_iff,
    dist_eq_norm]

/-- For nonempty compact-valued mappings on $\mathcal{X}$, `IsLipschitzSetMapOn` is equivalent to
the real-valued `Metric.hausdorffDist` Lipschitz bound. -/
theorem isLipschitzSetMapOn_iff_hausdorffDist_of_isCompact {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hK : ∀ x ∈ 𝒳, (K x).Nonempty ∧ IsCompact (K x)) :
    IsLipschitzSetMapOn 𝒳 K ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳,
        Metric.hausdorffDist (K x₁) (K x₂) ≤ L * ‖x₁ - x₂‖ := by
  rw [isLipschitzSetMapOn_def]
  constructor
  · rintro ⟨_, L, hL, hEdist⟩
    refine ⟨L, hL, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL (norm_nonneg _)) (hEdist x₁ hx₁ x₂ hx₂)
  · rintro ⟨L, hL, hDist⟩
    refine ⟨fun x hx ↦ ⟨(hK x hx).1, (hK x hx).2.isClosed⟩, L, hL, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hfin : Metric.hausdorffEDist (K x₁) (K x₂) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hK x₁ hx₁).1 (hK x₂ hx₂).1
        (hK x₁ hx₁).2.isBounded (hK x₂ hx₂).2.isBounded
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (mul_nonneg hL (norm_nonneg _))).mpr
      (hDist x₁ hx₁ x₂ hx₂)

end SetLipschitz

/-! ### Polyhedral feasible sets and parametric Euclidean projection QPs -/

section PolyhedralAndQP

/-- Polyhedral feasible set
$\{u \in \mathbb{R}^m \mid \forall i,\, \langle a_i, u \rangle \le b_i\}$
defined by $p$ affine half-space inequalities. -/
@[expose] def polyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin p, inner ℝ (a i) u ≤ b i}

theorem polyhedralSet_def {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    polyhedralSet a b = {u | ∀ i : Fin p, inner ℝ (a i) u ≤ b i} :=
  rfl

@[simp, grind =]
theorem mem_polyhedralSet {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ polyhedralSet a b ↔ ∀ i : Fin p, inner ℝ (a i) u ≤ b i :=
  Iff.rfl

/-- Every polyhedral feasible set is closed in $\mathbb{R}^m$. -/
theorem isClosed_polyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    IsClosed (polyhedralSet a b) := by
  have h_eq : polyhedralSet a b = ⋂ i : Fin p, {u | inner ℝ (a i) u ≤ b i} := by
    ext u; simp
  rw [h_eq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every polyhedral feasible set is convex over $\mathbb{R}$. -/
theorem convex_polyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    Convex ℝ (polyhedralSet a b) := by
  intro u hu v hv α β hα hβ hαβ
  simp only [mem_polyhedralSet] at hu hv ⊢
  intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    α * inner ℝ (a i) u + β * inner ℝ (a i) v ≤ α * b i + β * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hu i) hα) (mul_le_mul_of_nonneg_left (hv i) hβ)
    _ = (α + β) * b i := by ring
    _ = b i := by rw [hαβ, one_mul]

/-- Parameterized polyhedral feasible set
$K(x) = \{u \in \mathbb{R}^m \mid \forall i,\, \langle a_i(x), u \rangle \le b_i(x)\}$. -/
@[expose] def paramPolyhedralSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)

theorem paramPolyhedralSet_def {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    paramPolyhedralSet a b x = polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x) :=
  rfl

@[simp, grind =]
theorem mem_paramPolyhedralSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ paramPolyhedralSet a b x ↔ ∀ i : Fin p, inner ℝ (a i x) u ≤ b i x :=
  Iff.rfl

/-- Closedness of the parameterized polyhedral feasible set $K(x)$ at each parameter $x$. -/
theorem isClosed_paramPolyhedralSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed (paramPolyhedralSet a b x) :=
  isClosed_polyhedralSet _ _

/-- Convexity of the parameterized polyhedral feasible set $K(x)$ at each parameter $x$. -/
theorem convex_paramPolyhedralSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (paramPolyhedralSet a b x) :=
  convex_polyhedralSet _ _

/-- Set of global minimizers of the squared Euclidean distance $\|u - u_{\mathrm{des}}\|^2$ over a
feasible subset $S \subseteq \mathbb{R}^m$. -/
@[expose] def qpMinimizerSet {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (u_des : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ S | ∀ w ∈ S, ‖u - u_des‖ ^ 2 ≤ ‖w - u_des‖ ^ 2}

theorem qpMinimizerSet_def {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (u_des : EuclideanSpace ℝ (Fin m)) :
    qpMinimizerSet S u_des = {u ∈ S | ∀ w ∈ S, ‖u - u_des‖ ^ 2 ≤ ‖w - u_des‖ ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_qpMinimizerSet {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {u_des u : EuclideanSpace ℝ (Fin m)} :
    u ∈ qpMinimizerSet S u_des ↔ u ∈ S ∧ ∀ w ∈ S, ‖u - u_des‖ ^ 2 ≤ ‖w - u_des‖ ^ 2 :=
  Iff.rfl

/-- Minimizing $\|u - u_{\mathrm{des}}\|^2$ over a singleton $\{u_0\}$ yields $\{u_0\}$. -/
@[simp]
theorem qpMinimizerSet_singleton {m : ℕ} (u₀ u_des : EuclideanSpace ℝ (Fin m)) :
    qpMinimizerSet {u₀} u_des = {u₀} := by
  ext u
  simp only [mem_qpMinimizerSet, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ by rw [h, hw]⟩⟩

/-- Variational inequality characterization of `qpMinimizerSet` on a convex set
$S \subseteq \mathbb{R}^m$: $u$ minimizes $\|w - u_{\mathrm{des}}\|^2$ over $S$ if and only if
$u \in S$ and $\langle u_{\mathrm{des}} - u, w - u \rangle \le 0$ for every $w \in S$. -/
theorem mem_qpMinimizerSet_iff_inner_le {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_cvx : Convex ℝ S) {u_des u : EuclideanSpace ℝ (Fin m)} :
    u ∈ qpMinimizerSet S u_des ↔ u ∈ S ∧ ∀ w ∈ S, inner ℝ (u_des - u) (w - u) ≤ 0 := by
  by_cases hu : u ∈ S
  · rw [mem_qpMinimizerSet, and_iff_right hu, and_iff_right hu]
    constructor
    · intro hmin w hw
      by_contra hpos
      rw [not_le] at hpos
      let p : ℝ := inner ℝ (u_des - u) (w - u)
      let q : ℝ := ‖w - u‖ ^ 2
      have hq_pos : 0 < q := by
        have hw_ne : w - u ≠ 0 := fun h0 ↦ by
          rw [h0, inner_zero_right] at hpos
          exact lt_irrefl 0 hpos
        exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
      let θ : ℝ := min 1 (p / q)
      have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hpos hq_pos)
      have hθ_le : θ ≤ 1 := min_le_left 1 (p / q)
      have hθq : θ * q ≤ p := by
        calc
          θ * q ≤ (p / q) * q := mul_le_mul_of_nonneg_right (min_le_right 1 (p / q)) hq_pos.le
          _ = p := div_mul_cancel₀ p hq_pos.ne'
      let z : EuclideanSpace ℝ (Fin m) := (1 - θ) • u + θ • w
      have hzS : z ∈ S := hS_cvx hu hw (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
      have hmin_z := hmin z hzS
      have hdiff : z - u_des = θ • (w - u) - (u_des - u) := by
        simp only [z]; module
      have hexp : ‖z - u_des‖ ^ 2 = θ ^ 2 * q - 2 * θ * p + ‖u - u_des‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, mul_pow,
          inner_smul_left, RCLike.conj_to_real, real_inner_comm (u_des - u) (w - u),
          norm_sub_rev u_des u]
        simp only [p, q]
        ring
      rw [hexp] at hmin_z
      nlinarith
    · intro hvi w hw
      have hdiff : w - u_des = (w - u) - (u_des - u) := by abel
      have hexp : ‖w - u_des‖ ^ 2 =
          ‖w - u‖ ^ 2 - 2 * inner ℝ (u_des - u) (w - u) + ‖u - u_des‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, real_inner_comm (u_des - u) (w - u), norm_sub_rev u_des u]
      linarith [hvi w hw, sq_nonneg ‖w - u‖]
  · simp [hu]

/-- On any convex set $S \subseteq \mathbb{R}^m$, `qpMinimizerSet S u_des` contains at most one
element. -/
theorem qpMinimizerSet_subsingleton {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_cvx : Convex ℝ S) (u_des : EuclideanSpace ℝ (Fin m)) :
    (qpMinimizerSet S u_des).Subsingleton := by
  intro u₁ hu₁ u₂ hu₂
  rw [mem_qpMinimizerSet_iff_inner_le hS_cvx] at hu₁ hu₂
  have h₁ := hu₁.2 u₂ hu₂.1
  have h₂ := hu₂.2 u₁ hu₁.1
  have hnorm : ‖u₂ - u₁‖ ^ 2 ≤ 0 := by
    calc
      ‖u₂ - u₁‖ ^ 2 = inner ℝ (u₂ - u₁) (u₂ - u₁) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (u_des - u₁) (u₂ - u₁) + inner ℝ (u_des - u₂) (u₁ - u₂) := by
        rw [show u₁ - u₂ = -(u₂ - u₁) by abel, inner_neg_right, ← sub_eq_add_neg,
          ← inner_sub_left, show u_des - u₁ - (u_des - u₂) = u₂ - u₁ by abel]
      _ ≤ 0 := add_nonpos h₁ h₂
  have hzero : ‖u₂ - u₁‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Existence and uniqueness of the Euclidean projection minimizer on any nonempty closed convex
subset $S \subseteq \mathbb{R}^m$. -/
theorem existsUnique_mem_qpMinimizerSet {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    (u_des : EuclideanSpace ℝ (Fin m)) :
    ∃! u, u ∈ qpMinimizerSet S u_des := by
  obtain ⟨u, huS, huInf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hS_ne hS_cl.isComplete hS_cvx u_des
  have huMin : u ∈ qpMinimizerSet S u_des :=
    (mem_qpMinimizerSet_iff_inner_le hS_cvx).mpr
      ⟨huS, (norm_eq_iInf_iff_real_inner_le_zero hS_cvx huS).mp huInf⟩
  exact ⟨u, huMin, fun w hw ↦ qpMinimizerSet_subsingleton hS_cvx u_des hw huMin⟩

/-- Unique minimizer of $\|u - u_{\mathrm{des}}\|^2$ over a nonempty closed convex subset
$S \subseteq \mathbb{R}^m$ (returning $u_{\mathrm{des}}$ outside that domain). -/
noncomputable def qpMinimizer {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (u_des : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : S.Nonempty ∧ IsClosed S ∧ Convex ℝ S then
    (existsUnique_mem_qpMinimizerSet h.1 h.2.1 h.2.2 u_des).choose
  else u_des

/-- On a nonempty closed convex set $S$, `qpMinimizer S u_des` belongs to `qpMinimizerSet S u_des`.
-/
theorem qpMinimizer_mem_qpMinimizerSet {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    (u_des : EuclideanSpace ℝ (Fin m)) :
    qpMinimizer S u_des ∈ qpMinimizerSet S u_des := by
  have h : S.Nonempty ∧ IsClosed S ∧ Convex ℝ S := ⟨hS_ne, hS_cl, hS_cvx⟩
  rw [qpMinimizer, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_mem_qpMinimizerSet hS_ne hS_cl hS_cvx u_des).choose_spec.1

/-- On a nonempty closed convex set $S$, `qpMinimizer S u_des` lies in $S$. -/
theorem qpMinimizer_mem {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    (u_des : EuclideanSpace ℝ (Fin m)) :
    qpMinimizer S u_des ∈ S :=
  (qpMinimizer_mem_qpMinimizerSet hS_ne hS_cl hS_cvx u_des).1

/-- Uniqueness characterization: any element of `qpMinimizerSet S u_des` on a closed convex set $S$
coincides with `qpMinimizer S u_des`. -/
theorem eq_qpMinimizer_of_mem_qpMinimizerSet {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S) {u_des u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ qpMinimizerSet S u_des) :
    u = qpMinimizer S u_des :=
  qpMinimizerSet_subsingleton hS_cvx u_des hu
    (qpMinimizer_mem_qpMinimizerSet ⟨u, hu.1⟩ hS_cl hS_cvx u_des)

/-- On a nonempty closed convex set $S$, the set of minimizers `qpMinimizerSet S u_des` is the
singleton `{qpMinimizer S u_des}`. -/
theorem qpMinimizerSet_eq_singleton {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    (u_des : EuclideanSpace ℝ (Fin m)) :
    qpMinimizerSet S u_des = {qpMinimizer S u_des} := by
  ext u
  simp only [mem_singleton_iff]
  exact ⟨eq_qpMinimizer_of_mem_qpMinimizerSet hS_cl hS_cvx,
    fun h ↦ h ▸ qpMinimizer_mem_qpMinimizerSet hS_ne hS_cl hS_cvx u_des⟩

/-- If $u_{\mathrm{des}} \in S$ for a closed convex set $S$, then `qpMinimizer S u_des = u_des`. -/
theorem qpMinimizer_eq_self_of_mem {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S) {u_des : EuclideanSpace ℝ (Fin m)}
    (hu : u_des ∈ S) :
    qpMinimizer S u_des = u_des :=
  (eq_qpMinimizer_of_mem_qpMinimizerSet hS_cl hS_cvx
    ⟨hu, fun w _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩).symm

/-- Whenever the parameterized polyhedral feasible set $K(x)$ is nonempty, the parametric QP admits
a unique minimizer at $x$. -/
theorem existsUnique_mem_paramPolyhedral_qpMinimizerSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hne : (paramPolyhedralSet a b x).Nonempty) :
    ∃! u, u ∈ qpMinimizerSet (paramPolyhedralSet a b x) (π_des x) :=
  existsUnique_mem_qpMinimizerSet hne (isClosed_paramPolyhedralSet a b x)
    (convex_paramPolyhedralSet a b x) (π_des x)

end PolyhedralAndQP

/-! ### Active constraints, linear dependence, and Slater's condition -/

section ConstraintQualifications

/-- The $i$-th affine inequality $\langle a_i, u \rangle \le b_i$ is active at $u \in \mathbb{R}^m$
if $b_i = \langle a_i, u \rangle$. -/
def IsActiveConstraintAt {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin p) : Prop :=
  b i = inner ℝ (a i) u

theorem isActiveConstraintAt_def {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    IsActiveConstraintAt a b u i ↔ b i = inner ℝ (a i) u :=
  Iff.rfl

@[simp, grind =]
theorem isActiveConstraintAt_iff {m p : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {i : Fin p} :
    IsActiveConstraintAt a b u i ↔ b i = inner ℝ (a i) u :=
  Iff.rfl

/-- Constraints indexed by $\mathcal{I} \subseteq \{1, \dots, p\}$ are linearly dependent if the
family of normal vectors $(a_i)_{i \in \mathcal{I}}$ is not linearly independent over $\mathbb{R}$.
-/
def AreConstraintsLinearlyDependent {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (ℐ : Set (Fin p)) : Prop :=
  ¬ LinearIndependent ℝ (fun i : ℐ ↦ a i.1)

theorem areConstraintsLinearlyDependent_def {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (ℐ : Set (Fin p)) :
    AreConstraintsLinearlyDependent a ℐ ↔ ¬ LinearIndependent ℝ (fun i : ℐ ↦ a i.1) :=
  Iff.rfl

/-- Slater's condition for the polyhedral system $\langle a_i, u \rangle \le b_i$: there exists a
strictly feasible vector $u \in \mathbb{R}^m$ satisfying $\langle a_i, u \rangle < b_i$ for every
$i \in \{1, \dots, p\}$. -/
def HoldsSlaterAt {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin m), ∀ i : Fin p, inner ℝ (a i) u < b i

theorem holdsSlaterAt_def {m p : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    HoldsSlaterAt a b ↔ ∃ u : EuclideanSpace ℝ (Fin m), ∀ i : Fin p, inner ℝ (a i) u < b i :=
  Iff.rfl

/-- Slater's condition implies that the polyhedral feasible set is nonempty. -/
theorem HoldsSlaterAt.nonempty_polyhedralSet {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} (h : HoldsSlaterAt a b) :
    (polyhedralSet a b).Nonempty :=
  let ⟨u, hu⟩ := h
  ⟨u, mem_polyhedralSet.mpr fun i ↦ (hu i).le⟩

/-- Slater's condition holds if and only if the strict polyhedral set is nonempty. -/
theorem holdsSlaterAt_iff_nonempty_strictSet {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} :
    HoldsSlaterAt a b ↔
      ({u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin p, inner ℝ (a i) u < b i}).Nonempty :=
  Iff.rfl

/-- Slater's condition implies that the interior of `polyhedralSet a b` is nonempty. -/
theorem HoldsSlaterAt.nonempty_interior_polyhedralSet {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} (h : HoldsSlaterAt a b) :
    (interior (polyhedralSet a b)).Nonempty := by
  rcases h with ⟨u, hu⟩
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin p, inner ℝ (a i) w < b i} := by
    have h_eq :
        {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin p, inner ℝ (a i) w < b i} =
          ⋂ i : Fin p, {w | inner ℝ (a i) w < b i} := by
      ext w; simp
    rw [h_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  refine ⟨u, hopen.subset_interior_iff.mpr ?_ hu⟩
  exact fun w hw ↦ mem_polyhedralSet.mpr fun i ↦ (hw i).le

end ConstraintQualifications

/-! ### Lipschitz reformulation problem statement -/

section ProblemStatement

/-- A set-valued mapping $\Phi : \mathbb{R}^n \to \mathrm{Set}\,\mathbb{R}^m$ solves the Lipschitz
reformulation problem on $\mathcal{X} \subseteq \mathbb{R}^n$ for the parametric QP with data
$(a, b, \pi_{\mathrm{des}})$ if $\Phi(x) \subseteq K(x)$ for all $x \in \mathcal{X}$ and there
exists a Lipschitz map $\pi : \mathbb{R}^n \to \mathbb{R}^m$ on $\mathcal{X}$ that is the unique
minimizer of $\|u - \pi_{\mathrm{des}}(x)\|^2$ over $\Phi(x)$ at each $x \in \mathcal{X}$. -/
def SolvesLipschitzReformulation {n m p : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  (∀ x ∈ 𝒳, Φ x ⊆ paramPolyhedralSet a b x) ∧
    ∃ π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      (∀ x ∈ 𝒳, qpMinimizerSet (Φ x) (π_des x) = {π x}) ∧ IsLipschitzMapOn 𝒳 π

theorem solvesLipschitzReformulation_def {n m p : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    SolvesLipschitzReformulation 𝒳 a b π_des Φ ↔
      (∀ x ∈ 𝒳, Φ x ⊆ paramPolyhedralSet a b x) ∧
        ∃ π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          (∀ x ∈ 𝒳, qpMinimizerSet (Φ x) (π_des x) = {π x}) ∧ IsLipschitzMapOn 𝒳 π :=
  Iff.rfl

/-- Any Lipschitz feasible selection $\pi_{\mathrm{f}}$ on $\mathcal{X}$ yields a singleton
reformulation $\Phi(x) = \{\pi_{\mathrm{f}}(x)\}$ satisfying `SolvesLipschitzReformulation`. -/
theorem solvesLipschitzReformulation_singleton {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h_feas : ∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x)
    (h_lip : IsLipschitzMapOn 𝒳 π_f) :
    SolvesLipschitzReformulation 𝒳 a b π_des (fun x ↦ {π_f x}) :=
  ⟨fun x hx ↦ singleton_subset_iff.mpr (h_feas x hx),
    π_f, fun x _ ↦ qpMinimizerSet_singleton (π_f x) (π_des x), h_lip⟩

end ProblemStatement

/-! ### Standing regularity assumptions and SOCP feasible set -/

section AssumptionsAndSOCP

/-- Standing global regularity condition on the parametric QP data $(a, b, \pi_{\mathrm{des}})$ over
$\mathcal{X} \subseteq \mathbb{R}^n$: each constraint normal $a_i(x)$ has unit Euclidean norm on
$\mathcal{X}$, and $a_i$, $b_i$, and $\pi_{\mathrm{des}}$ are Lipschitz on $\mathcal{X}$. -/
def HoldsAssumptionAb {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1) ∧
    (∀ i : Fin p, IsLipschitzMapOn 𝒳 (a i)) ∧
    (∀ i : Fin p, IsLipschitzMapOn 𝒳 (b i)) ∧
    IsLipschitzMapOn 𝒳 π_des

theorem holdsAssumptionAb_def {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HoldsAssumptionAb 𝒳 a b π_des ↔
      (∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1) ∧
        (∀ i : Fin p, IsLipschitzMapOn 𝒳 (a i)) ∧
        (∀ i : Fin p, IsLipschitzMapOn 𝒳 (b i)) ∧
        IsLipschitzMapOn 𝒳 π_des :=
  Iff.rfl

/-- Unit-norm projection from `HoldsAssumptionAb`. -/
theorem HoldsAssumptionAb.norm_eq_one {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsAssumptionAb 𝒳 a b π_des) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) (i : Fin p) :
    ‖a i x‖ = 1 := h.1 x hx i

/-- Lipschitz regularity of $a_i$ from `HoldsAssumptionAb`. -/
theorem HoldsAssumptionAb.lipschitz_a {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsAssumptionAb 𝒳 a b π_des) (i : Fin p) :
    IsLipschitzMapOn 𝒳 (a i) := h.2.1 i

/-- Lipschitz regularity of $b_i$ from `HoldsAssumptionAb`. -/
theorem HoldsAssumptionAb.lipschitz_b {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsAssumptionAb 𝒳 a b π_des) (i : Fin p) :
    IsLipschitzMapOn 𝒳 (b i) := h.2.2.1 i

/-- Lipschitz regularity of $\pi_{\mathrm{des}}$ from `HoldsAssumptionAb`. -/
theorem HoldsAssumptionAb.lipschitz_des {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsAssumptionAb 𝒳 a b π_des) :
    IsLipschitzMapOn 𝒳 π_des := h.2.2.2

/-- Local Lipschitz relaxation of `HoldsAssumptionAb` over $\mathcal{X} \subseteq \mathbb{R}^n$:
each constraint normal $a_i(x)$ has unit Euclidean norm on $\mathcal{X}$, and $a_i$, $b_i$, and
$\pi_{\mathrm{des}}$ are locally Lipschitz on $\mathcal{X}$. -/
def HoldsLocalAssumptionAb {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1) ∧
    (∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i)) ∧
    (∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i)) ∧
    LocallyLipschitzOn 𝒳 π_des

theorem holdsLocalAssumptionAb_def {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HoldsLocalAssumptionAb 𝒳 a b π_des ↔
      (∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1) ∧
        (∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i)) ∧
        (∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i)) ∧
        LocallyLipschitzOn 𝒳 π_des := Iff.rfl

/-- Global `HoldsAssumptionAb` implies its local counterpart `HoldsLocalAssumptionAb`. -/
theorem HoldsAssumptionAb.holdsLocalAssumptionAb {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsAssumptionAb 𝒳 a b π_des) :
    HoldsLocalAssumptionAb 𝒳 a b π_des :=
  ⟨h.1, fun i ↦ (h.2.1 i).locallyLipschitzOn, fun i ↦ (h.2.2.1 i).locallyLipschitzOn,
    h.2.2.2.locallyLipschitzOn⟩

/-- Unit-norm projection from `HoldsLocalAssumptionAb`. -/
theorem HoldsLocalAssumptionAb.norm_eq_one {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsLocalAssumptionAb 𝒳 a b π_des) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳)
    (i : Fin p) : ‖a i x‖ = 1 := h.1 x hx i

/-- Local Lipschitz regularity of $a_i$ from `HoldsLocalAssumptionAb`. -/
theorem HoldsLocalAssumptionAb.locallyLipschitz_a {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsLocalAssumptionAb 𝒳 a b π_des) (i : Fin p) :
    LocallyLipschitzOn 𝒳 (a i) := h.2.1 i

/-- Local Lipschitz regularity of $b_i$ from `HoldsLocalAssumptionAb`. -/
theorem HoldsLocalAssumptionAb.locallyLipschitz_b {n m p : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsLocalAssumptionAb 𝒳 a b π_des) (i : Fin p) :
    LocallyLipschitzOn 𝒳 (b i) := h.2.2.1 i

/-- Local Lipschitz regularity of $\pi_{\mathrm{des}}$ from `HoldsLocalAssumptionAb`. -/
theorem HoldsLocalAssumptionAb.locallyLipschitz_des {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : HoldsLocalAssumptionAb 𝒳 a b π_des) :
    LocallyLipschitzOn 𝒳 π_des := h.2.2.2

/-- Bounded Lipschitz feasibility condition for a candidate map
$\pi_{\mathrm{f}} : \mathbb{R}^n \to \mathbb{R}^m$ on $\mathcal{X}$:
$\pi_{\mathrm{f}}(x) \in K(x)$ for all $x \in \mathcal{X}$, $\pi_{\mathrm{f}}$ is Lipschitz on
$\mathcal{X}$, and there exists $U_{\mathrm{f}} > 0$ such that
$\|\pi_{\mathrm{f}}(x)\| \le U_{\mathrm{f}}$ for all $x \in \mathcal{X}$. -/
def IsBoundedLipschitzFeasible {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x) ∧
    IsLipschitzMapOn 𝒳 π_f ∧
    ∃ U_f : ℝ, 0 < U_f ∧ ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f

theorem isBoundedLipschitzFeasible_def {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsBoundedLipschitzFeasible 𝒳 a b π_f ↔
      (∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x) ∧
        IsLipschitzMapOn 𝒳 π_f ∧
        ∃ U_f : ℝ, 0 < U_f ∧ ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f := Iff.rfl

/-- Pointwise polyhedral feasibility of $\pi_{\mathrm{f}}$ from `IsBoundedLipschitzFeasible`. -/
theorem IsBoundedLipschitzFeasible.mem_paramPolyhedralSet {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : IsBoundedLipschitzFeasible 𝒳 a b π_f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    π_f x ∈ paramPolyhedralSet a b x := h.1 x hx

/-- Lipschitz continuity of $\pi_{\mathrm{f}}$ from `IsBoundedLipschitzFeasible`. -/
theorem IsBoundedLipschitzFeasible.lipschitz {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    IsLipschitzMapOn 𝒳 π_f := h.2.1

/-- Norm bound existence for $\pi_{\mathrm{f}}$ from `IsBoundedLipschitzFeasible`. -/
theorem IsBoundedLipschitzFeasible.exists_norm_bound {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    ∃ U_f : ℝ, 0 < U_f ∧ ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f := h.2.2

/-- Second-order cone constraint function
$g_i(x, u) = \|u - \pi_{\mathrm{f}}(x)\| - (b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle)$
centered at $\pi_{\mathrm{f}}(x)$. -/
@[expose] noncomputable def socpConstraintFun {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - π_f x‖ - (b i x - inner ℝ (a i x) (π_f x))

theorem socpConstraintFun_def {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    socpConstraintFun a b π_f i x u = ‖u - π_f x‖ - (b i x - inner ℝ (a i x) (π_f x)) := rfl

/-- Second-order cone feasible set
$\Phi(x) = \{u \in \mathbb{R}^m \mid \forall i,\, g_i(x, u) \le 0\}$. -/
@[expose] def socpFeasibleSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin p, socpConstraintFun a b π_f i x u ≤ 0}

theorem socpFeasibleSet_def {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpFeasibleSet a b π_f x = {u | ∀ i : Fin p, socpConstraintFun a b π_f i x u ≤ 0} := rfl

@[simp, grind =]
theorem mem_socpFeasibleSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ socpFeasibleSet a b π_f x ↔ ∀ i : Fin p, socpConstraintFun a b π_f i x u ≤ 0 := Iff.rfl

private lemma socpFeasibleSet_eq_iInter_closedBall {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpFeasibleSet a b π_f x =
      ⋂ i : Fin p, Metric.closedBall (π_f x) (b i x - inner ℝ (a i x) (π_f x)) := by
  ext u
  simp [socpConstraintFun_def, Metric.mem_closedBall, dist_eq_norm]

/-- Closedness of the SOCP feasible set $\Phi(x)$ for every $x \in \mathbb{R}^n$. -/
theorem isClosed_socpFeasibleSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (socpFeasibleSet a b π_f x) := by
  rw [socpFeasibleSet_eq_iInter_closedBall]
  exact isClosed_iInter fun _ ↦ Metric.isClosed_closedBall

/-- Convexity of the SOCP feasible set $\Phi(x)$ for every $x \in \mathbb{R}^n$. -/
theorem convex_socpFeasibleSet {n m p : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (socpFeasibleSet a b π_f x) := by
  rw [socpFeasibleSet_eq_iInter_closedBall]
  exact convex_iInter fun i ↦ convex_closedBall (π_f x) (b i x - inner ℝ (a i x) (π_f x))

/-- Inscribed SOCP ball radius
$r(x) = \min_{i \in \{1, \dots, p\}} (b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle)$
for nonempty constraint index sets ($p \ne 0$). -/
@[expose] noncomputable def socpRadius {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ b i x - inner ℝ (a i x) (π_f x))

theorem socpRadius_def {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpRadius a b π_f x =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ b i x - inner ℝ (a i x) (π_f x)) :=
  rfl

/-- The SOCP radius $r(x)$ is bounded above by every constraint slack
$b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle$. -/
theorem socpRadius_le_slack {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    socpRadius a b π_f x ≤ b i x - inner ℝ (a i x) (π_f x) :=
  Finset.inf'_le _ (Finset.mem_univ i)

@[simp, grind =]
theorem le_socpRadius_iff {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    c ≤ socpRadius a b π_f x ↔ ∀ i : Fin p, c ≤ b i x - inner ℝ (a i x) (π_f x) := by
  simp [socpRadius_def]

/-- When $p \ne 0$, the SOCP feasible set $\Phi(x)$ equals the closed Euclidean ball of radius
`socpRadius a b π_f x` centered at $\pi_{\mathrm{f}}(x)$. -/
theorem socpFeasibleSet_eq_closedBall {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpFeasibleSet a b π_f x = Metric.closedBall (π_f x) (socpRadius a b π_f x) := by
  ext u
  simp [socpConstraintFun_def, Metric.mem_closedBall, dist_eq_norm]

/-- If $\pi_{\mathrm{f}}(x) \in K(x)$, then the SOCP ball radius $r(x)$ is nonnegative. -/
theorem socpRadius_nonneg_of_mem {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    0 ≤ socpRadius a b π_f x :=
  le_socpRadius_iff.mpr fun i ↦ sub_nonneg.mpr (mem_paramPolyhedralSet.mp hmem i)

/-- Any polyhedrally feasible center $\pi_{\mathrm{f}}(x) \in K(x)$ belongs to the SOCP feasible
set $\Phi(x)$. -/
theorem self_mem_socpFeasibleSet_of_mem {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    π_f x ∈ socpFeasibleSet a b π_f x := by
  rw [mem_socpFeasibleSet]
  intro i
  rw [socpConstraintFun_def, sub_self, norm_zero, zero_sub, neg_nonpos, sub_nonneg]
  exact mem_paramPolyhedralSet.mp hmem i

/-- Under unit-norm constraint rows ($\|a_i(x)\| = 1$ for all $i$), every point of the SOCP
feasible set $\Phi(x)$ lies in the polyhedral feasible set $K(x)$. -/
theorem socpFeasibleSet_subset_paramPolyhedralSet {n m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : ∀ i : Fin p, ‖a i x‖ = 1) :
    socpFeasibleSet a b π_f x ⊆ paramPolyhedralSet a b x := by
  intro u hu
  rw [mem_socpFeasibleSet] at hu
  rw [mem_paramPolyhedralSet]
  intro i
  have hi : ‖u - π_f x‖ ≤ b i x - inner ℝ (a i x) (π_f x) :=
    sub_nonpos.mp (hu i)
  have hcs : inner ℝ (a i x) (u - π_f x) ≤ ‖u - π_f x‖ := by
    calc
      inner ℝ (a i x) (u - π_f x) ≤ ‖a i x‖ * ‖u - π_f x‖ := real_inner_le_norm _ _
      _ = ‖u - π_f x‖ := by rw [ha i, one_mul]
  rw [inner_sub_right] at hcs
  linarith

end AssumptionsAndSOCP

end Papers.arxiv_2508_18530
