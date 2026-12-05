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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2508_18530.Defs

import PaperLib.Optimization.NonlinearProgramming.GeneralizedIFT
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polyhedral Analytic Center: Well-Posedness, Optimality, and Local Lipschitz Regularity

Well-posedness, logarithmic barrier calculus, global strong monotonicity, translation and central
symmetry properties, and parametric local Lipschitz continuity of the analytic center of compact
strictly feasible polyhedra, formalizing the analytic center construction and Appendix Lemma 1 of
Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou, *Reformulations of Quadratic Programs for
Lipschitz Continuity* (`arXiv:2508.18530v1`), under standard Lean axioms:

- **Strict polyhedral interior and logarithmic barrier**:
  `Papers.arxiv_2508_18530.strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.logBarrierObjective`, and
  `Papers.arxiv_2508_18530.logBarrierGrad`, with openness, convexity, interior inclusion,
  equivalence of nonemptiness with Slater's condition
  (`Papers.arxiv_2508_18530.nonempty_strictPolyhedralSet_iff_holdsSlaterAt`), exponential
  slack-product identity (`Papers.arxiv_2508_18530.exp_neg_logBarrierObjective`), and Fréchet /
  Hilbert-gradient differentiability on the strict polyhedral domain
  (`Papers.arxiv_2508_18530.hasFDerivAt_logBarrierObjective`,
  `Papers.arxiv_2508_18530.hasGradientAt_logBarrierObjective`).
- **Coercivity, strict convexity, strong monotonicity, and unique analytic center**:
  triviality of the normal kernel and positive-definite quadratic coercivity of
  $\sum_i a_i a_i^\top$ on compact strictly feasible polyhedra
  (`Papers.arxiv_2508_18530.eq_zero_of_forall_inner_eq_zero_of_isCompact`,
  `Papers.arxiv_2508_18530.exists_pos_norm_sq_le_sum_inner_sq_of_isCompact`), exact algebraic
  monotonicity identity and global strong monotonicity of
  `Papers.arxiv_2508_18530.logBarrierGrad`
  (`Papers.arxiv_2508_18530.inner_logBarrierGrad_sub`,
  `Papers.arxiv_2508_18530.isStronglyMonotoneOperatorOn_logBarrierGrad`), strict convexity and
  first-order stationarity (`Papers.arxiv_2508_18530.strictConvexOn_logBarrierObjective`,
  `Papers.arxiv_2508_18530.isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero`), sublevel
  compactness and unique minimizer existence
  (`Papers.arxiv_2508_18530.existsUnique_isMinOn_logBarrierObjective`), and
  `Papers.arxiv_2508_18530.analyticCenter` with translation equivariance
  (`Papers.arxiv_2508_18530.analyticCenter_translate`) and central symmetry
  (`Papers.arxiv_2508_18530.analyticCenter_eq_zero_of_neg_symm`).
- **Parametric local Lipschitz regularity**: local Lipschitz continuity and polyhedral feasibility
  of $x \mapsto \mathrm{Ac}(K(x))$ under locally Lipschitz constraint maps `(a_i, b_i)` via the
  strongly monotone implicit function theorem
  (`Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenter`), together with its $C^2$
  specialization (`Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenter_of_contDiff`).

## Main declarations

- `Papers.arxiv_2508_18530.strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.mem_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.isOpen_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.convex_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.strictPolyhedralSet_subset_polyhedralSet`,
  `Papers.arxiv_2508_18530.strictPolyhedralSet_subset_interior_polyhedralSet`,
  `Papers.arxiv_2508_18530.nonempty_strictPolyhedralSet_iff_holdsSlaterAt`.
- `Papers.arxiv_2508_18530.logBarrierObjective`,
  `Papers.arxiv_2508_18530.exp_neg_logBarrierObjective`,
  `Papers.arxiv_2508_18530.logBarrierGrad`,
  `Papers.arxiv_2508_18530.hasFDerivAt_logBarrierObjective`,
  `Papers.arxiv_2508_18530.hasGradientAt_logBarrierObjective`,
  `Papers.arxiv_2508_18530.continuousOn_logBarrierObjective`.
- `Papers.arxiv_2508_18530.eq_zero_of_forall_inner_eq_zero_of_isCompact`,
  `Papers.arxiv_2508_18530.exists_pos_norm_sq_le_sum_inner_sq_of_isCompact`,
  `Papers.arxiv_2508_18530.inner_logBarrierGrad_sub`,
  `Papers.arxiv_2508_18530.isStronglyMonotoneOperatorOn_logBarrierGrad`,
  `Papers.arxiv_2508_18530.convexOn_logBarrierObjective`,
  `Papers.arxiv_2508_18530.strictConvexOn_logBarrierObjective`,
  `Papers.arxiv_2508_18530.isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero`.
- `Papers.arxiv_2508_18530.existsUnique_isMinOn_logBarrierObjective`,
  `Papers.arxiv_2508_18530.analyticCenter`,
  `Papers.arxiv_2508_18530.analyticCenter_mem_strictPolyhedralSet`,
  `Papers.arxiv_2508_18530.analyticCenter_mem_polyhedralSet`,
  `Papers.arxiv_2508_18530.isMinOn_logBarrierObjective_analyticCenter`,
  `Papers.arxiv_2508_18530.logBarrierGrad_analyticCenter_eq_zero`,
  `Papers.arxiv_2508_18530.eq_analyticCenter_iff_isMinOn`,
  `Papers.arxiv_2508_18530.eq_analyticCenter_iff_logBarrierGrad_eq_zero`,
  `Papers.arxiv_2508_18530.analyticCenter_translate`,
  `Papers.arxiv_2508_18530.analyticCenter_eq_zero_of_neg_symm`.
- `Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenter`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_analyticCenter_of_contDiff`.

## Source correspondence

Anchored to compiled text in `root.tex` (`arXiv:2508.18530v1`):

- Equation `\label{eq:analytic_center_}` (Section III-B): `strictPolyhedralSet`,
  `logBarrierObjective`, `exp_neg_logBarrierObjective`, `logBarrierGrad`,
  `hasFDerivAt_logBarrierObjective`, `strictConvexOn_logBarrierObjective`,
  `existsUnique_isMinOn_logBarrierObjective`, `analyticCenter`,
  `analyticCenter_mem_strictPolyhedralSet`, `analyticCenter_mem_polyhedralSet`,
  `isMinOn_logBarrierObjective_analyticCenter`, `eq_analyticCenter_iff_isMinOn`,
  `eq_analyticCenter_iff_logBarrierGrad_eq_zero`, `logBarrierGrad_analyticCenter_eq_zero`,
  `analyticCenter_translate`, `analyticCenter_eq_zero_of_neg_symm`.
- Appendix Lemma 1 `\label{lemma:analytic_center}`: `inner_logBarrierGrad_sub`,
  `isStronglyMonotoneOperatorOn_logBarrierGrad`, `locallyLipschitzOn_analyticCenter`,
  `locallyLipschitzOn_analyticCenter_of_contDiff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal Topology

/-! ### Strict polyhedral interior and logarithmic barrier calculus -/

section BarrierCalculus

/-- Strict polyhedral set
$\{u \in \mathbb{R}^m \mid \forall i,\, \langle a_i, u \rangle < b_i\}$
defined by $p$ strict affine half-space inequalities. -/
@[expose] def strictPolyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin p, inner ℝ (a i) u < b i}

/-- Definitional expansion of `strictPolyhedralSet`. -/
theorem strictPolyhedralSet_def {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    strictPolyhedralSet a b = {u | ∀ i : Fin p, inner ℝ (a i) u < b i} :=
  rfl

@[simp, grind =]
theorem mem_strictPolyhedralSet {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ strictPolyhedralSet a b ↔ ∀ i : Fin p, inner ℝ (a i) u < b i :=
  Iff.rfl

/-- Every strict polyhedral set is open in $\mathbb{R}^m$. -/
theorem isOpen_strictPolyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    IsOpen (strictPolyhedralSet a b) := by
  have h_eq : strictPolyhedralSet a b = ⋂ i : Fin p, {u | inner ℝ (a i) u < b i} := by
    ext u; simp
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_const.inner continuous_id) continuous_const

/-- Every strict polyhedral set is convex over $\mathbb{R}$. -/
theorem convex_strictPolyhedralSet {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    Convex ℝ (strictPolyhedralSet a b) := by
  intro u hu v hv α β hα hβ hαβ
  simp only [mem_strictPolyhedralSet] at hu hv ⊢
  intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ
    subst hαβ
    simpa using hv i
  · have h₁ : α * inner ℝ (a i) u < α * b i := mul_lt_mul_of_pos_left (hu i) hα_pos
    have h₂ : β * inner ℝ (a i) v ≤ β * b i := mul_le_mul_of_nonneg_left (hv i).le hβ
    calc
      α * inner ℝ (a i) u + β * inner ℝ (a i) v < α * b i + β * b i := add_lt_add_of_lt_of_le h₁ h₂
      _ = (α + β) * b i := by ring
      _ = b i := by rw [hαβ, one_mul]

/-- The strict polyhedral set is contained in the closed polyhedral feasible set. -/
theorem strictPolyhedralSet_subset_polyhedralSet {p m : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    strictPolyhedralSet a b ⊆ polyhedralSet a b :=
  fun _ hu ↦ mem_polyhedralSet.mpr fun i ↦ (mem_strictPolyhedralSet.mp hu i).le

/-- The strict polyhedral set is contained in the topological interior of `polyhedralSet a b`. -/
theorem strictPolyhedralSet_subset_interior_polyhedralSet {p m : ℕ}
    (a : Fin p → EuclideanSpace ℝ (Fin m)) (b : Fin p → ℝ) :
    strictPolyhedralSet a b ⊆ interior (polyhedralSet a b) :=
  (isOpen_strictPolyhedralSet a b).subset_interior_iff.mpr
    (strictPolyhedralSet_subset_polyhedralSet a b)

/-- Nonemptiness of `strictPolyhedralSet a b` is equivalent to Slater's condition
`HoldsSlaterAt a b`. -/
@[simp, grind =]
theorem nonempty_strictPolyhedralSet_iff_holdsSlaterAt {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} :
    (strictPolyhedralSet a b).Nonempty ↔ HoldsSlaterAt a b := by
  rw [holdsSlaterAt_iff_nonempty_strictSet, strictPolyhedralSet_def]

/-- Logarithmic barrier objective
$G(u) = -\sum_{i=1}^p \log(b_i - \langle a_i, u \rangle)$ associated with the affine system
$\langle a_i, u \rangle < b_i$. -/
noncomputable def logBarrierObjective {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -∑ i : Fin p, Real.log (b i - inner ℝ (a i) u)

/-- On `strictPolyhedralSet a b`, `Real.exp (-logBarrierObjective a b u)` equals the product of the
positive affine slacks $\prod_{i=1}^p (b_i - \langle a_i, u \rangle)$. -/
theorem exp_neg_logBarrierObjective {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ strictPolyhedralSet a b) :
    Real.exp (-logBarrierObjective a b u) = ∏ i : Fin p, (b i - inner ℝ (a i) u) := by
  rw [logBarrierObjective, neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.exp_log (sub_pos.mpr (mem_strictPolyhedralSet.mp hu i))

/-- Euclidean gradient $\sum_{i=1}^p (b_i - \langle a_i, u \rangle)^{-1} a_i$ of the logarithmic
barrier objective on `strictPolyhedralSet a b`. -/
@[expose] noncomputable def logBarrierGrad {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin p, (b i - inner ℝ (a i) u)⁻¹ • a i

/-- Definitional expansion of `logBarrierGrad`. -/
theorem logBarrierGrad_def {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    logBarrierGrad a b u = ∑ i : Fin p, (b i - inner ℝ (a i) u)⁻¹ • a i :=
  rfl

/-- At every strictly feasible point `u ∈ strictPolyhedralSet a b`, `logBarrierObjective a b` has
Fréchet derivative `InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (logBarrierGrad a b u)`.
-/
theorem hasFDerivAt_logBarrierObjective {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ strictPolyhedralSet a b) :
    HasFDerivAt (logBarrierObjective a b)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (logBarrierGrad a b u)) u := by
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
  have hterm : ∀ i : Fin p,
      HasFDerivAt (fun w ↦ Real.log (b i - inner ℝ (a i) w))
        (-((b i - inner ℝ (a i) u)⁻¹ • (toD (a i) : StrongDual ℝ (EuclideanSpace ℝ (Fin m))))) u :=
    fun i ↦ by
      have hlin : HasFDerivAt (fun w ↦ inner ℝ (a i) w) (toD (a i)) u :=
        (toD (a i) : StrongDual ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt
      have hsub := (hasFDerivAt_const (b i) u).sub hlin
      rw [zero_sub] at hsub
      have hpos : b i - inner ℝ (a i) u ≠ 0 :=
        (sub_pos.mpr (mem_strictPolyhedralSet.mp hu i)).ne'
      have hlog := hsub.log hpos
      rwa [smul_neg] at hlog
  have hsum_fn : HasFDerivAt (∑ i : Fin p, fun w ↦ Real.log (b i - inner ℝ (a i) w))
      (∑ i : Fin p,
        -((b i - inner ℝ (a i) u)⁻¹ • (toD (a i) : StrongDual ℝ (EuclideanSpace ℝ (Fin m))))) u :=
    HasFDerivAt.sum fun i _ ↦ hterm i
  have hfn_eq : (∑ i : Fin p, fun w ↦ Real.log (b i - inner ℝ (a i) w)) =
      fun w ↦ ∑ i : Fin p, Real.log (b i - inner ℝ (a i) w) := by
    ext w; simp
  rw [hfn_eq] at hsum_fn
  have hneg := hsum_fn.neg
  have hdual : -(∑ i : Fin p,
      -((b i - inner ℝ (a i) u)⁻¹ • (toD (a i) : StrongDual ℝ (EuclideanSpace ℝ (Fin m))))) =
      toD (logBarrierGrad a b u) := by
    rw [Finset.sum_neg_distrib, neg_neg, logBarrierGrad_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [hdual] at hneg
  exact hneg

/-- Hilbert-gradient form of `hasFDerivAt_logBarrierObjective` at `u ∈ strictPolyhedralSet a b`. -/
theorem hasGradientAt_logBarrierObjective {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ strictPolyhedralSet a b) :
    HasGradientAt (logBarrierObjective a b) (logBarrierGrad a b u) u :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_logBarrierObjective hu)

/-- Continuity of `logBarrierObjective a b` on `strictPolyhedralSet a b`. -/
theorem continuousOn_logBarrierObjective {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    ContinuousOn (logBarrierObjective a b) (strictPolyhedralSet a b) :=
  fun _ hu ↦ (hasFDerivAt_logBarrierObjective hu).continuousAt.continuousWithinAt

end BarrierCalculus

/-! ### Coercivity, strict convexity, strong monotonicity, and the analytic center -/

section AnalyticCenterExistence

/-- If `polyhedralSet a b` is compact and satisfies `HoldsSlaterAt a b`, then the constraint
normals have trivial common kernel: $\langle a_i, v \rangle = 0$ for all $i$ implies $v = 0$. -/
theorem eq_zero_of_forall_inner_eq_zero_of_isCompact {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i : Fin p, inner ℝ (a i) v = 0) :
    v = 0 := by
  by_contra hv_ne
  rcases nonempty_strictPolyhedralSet_iff_holdsSlaterAt.mpr hslater with ⟨u₀, hu₀⟩
  obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (max R 0 + ‖u₀‖ + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by positivity) hv_pos
  have hmem : u₀ + t • v ∈ polyhedralSet a b := by
    rw [mem_polyhedralSet]
    intro i
    rw [inner_add_right, inner_smul_right, hv i, mul_zero, add_zero]
    exact (mem_strictPolyhedralSet.mp hu₀ i).le
  have hle : ‖u₀ + t • v‖ ≤ R := hR (u₀ + t • v) hmem
  have htri : ‖t • v‖ ≤ ‖u₀ + t • v‖ + ‖u₀‖ := by
    calc
      ‖t • v‖ = ‖(u₀ + t • v) - u₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖u₀ + t • v‖ + ‖u₀‖ := norm_sub_le _ _
  have htv : ‖t • v‖ = max R 0 + ‖u₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    exact div_mul_cancel₀ _ hv_pos.ne'
  linarith [le_max_left R 0]

/-- If `polyhedralSet a b` is compact and satisfies `HoldsSlaterAt a b`, there exists $\alpha > 0$
such that $\alpha \|v\|^2 \le \sum_{i=1}^p \langle a_i, v \rangle^2$ for every
$v \in \mathbb{R}^m$. -/
theorem exists_pos_norm_sq_le_sum_inner_sq_of_isCompact {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    ∃ α > 0, ∀ v : EuclideanSpace ℝ (Fin m), α * ‖v‖ ^ 2 ≤ ∑ i : Fin p, inner ℝ (a i) v ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero, sq, mul_zero, mul_zero]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
    let v₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
    have hv₁_mem : v₁ ∈ S := by simp [S, v₁]
    have hS_ne : S.Nonempty := ⟨v₁, hv₁_mem⟩
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    let q : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦ ∑ i : Fin p, inner ℝ (a i) v ^ 2
    have hq_cont : Continuous q := by fun_prop
    obtain ⟨w, hwS, hw_min⟩ := hS_cpt.exists_isMinOn hS_ne hq_cont.continuousOn
    have hw_norm : ‖w‖ = 1 := by simpa [S] using hwS
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_norm
      exact zero_ne_one hw_norm
    have hq_pos : 0 < q w := by
      by_contra hle
      push Not at hle
      have hzero_sum : q w = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hall : ∀ i : Fin p, inner ℝ (a i) w = 0 := fun i ↦ by
        have hsq : inner ℝ (a i) w ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero_sum i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      exact hw_ne (eq_zero_of_forall_inner_eq_zero_of_isCompact hcpt hslater hall)
    refine ⟨q w, hq_pos, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp [q]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
      have huS : u ∈ S := by simp [S, u, norm_smul, hv_pos.ne']
      have hmin_u : q w ≤ q u := isMinOn_iff.mp hw_min u huS
      have hqu : q u = ‖v‖⁻¹ ^ 2 * q v := by
        simp only [q, u, inner_smul_right, mul_pow, Finset.mul_sum]
      rw [hqu] at hmin_u
      have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖v‖)
      have hcancel : ‖v‖⁻¹ ^ 2 * q v * ‖v‖ ^ 2 = q v := by
        have hne2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
        rw [inv_pow]
        field_simp
      rwa [hcancel] at hmul

/-- Exact algebraic monotonicity identity for `logBarrierGrad a b` on `strictPolyhedralSet a b`:
$\langle \nabla G(u_1) - \nabla G(u_2), u_1 - u_2 \rangle =
\sum_{i=1}^p \frac{\langle a_i, u_1 - u_2 \rangle^2}{(b_i - \langle a_i, u_1 \rangle)
(b_i - \langle a_i, u_2 \rangle)}$. -/
theorem inner_logBarrierGrad_sub {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin m)}
    (hu₁ : u₁ ∈ strictPolyhedralSet a b) (hu₂ : u₂ ∈ strictPolyhedralSet a b) :
    inner ℝ (logBarrierGrad a b u₁ - logBarrierGrad a b u₂) (u₁ - u₂) =
      ∑ i : Fin p,
        inner ℝ (a i) (u₁ - u₂) ^ 2 /
          ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) := by
  rw [logBarrierGrad_def, logBarrierGrad_def, ← Finset.sum_sub_distrib, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs₁ : b i - inner ℝ (a i) u₁ ≠ 0 :=
    (sub_pos.mpr (mem_strictPolyhedralSet.mp hu₁ i)).ne'
  have hs₂ : b i - inner ℝ (a i) u₂ ≠ 0 :=
    (sub_pos.mpr (mem_strictPolyhedralSet.mp hu₂ i)).ne'
  rw [← sub_smul, inner_smul_left, RCLike.conj_to_real, inv_sub_inv hs₁ hs₂]
  have hdiff : (b i - inner ℝ (a i) u₂) - (b i - inner ℝ (a i) u₁) = inner ℝ (a i) (u₁ - u₂) := by
    rw [inner_sub_right]
    ring
  rw [hdiff]
  ring

private lemma exists_slack_upper_bound_of_isCompact {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u ∈ polyhedralSet a b, ∀ i : Fin p, b i - inner ℝ (a i) u ≤ M := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
  let R' : ℝ := max R 0
  let M : ℝ := 1 + ∑ i : Fin p, (|b i| + ‖a i‖ * R')
  have hM_ge : 1 ≤ M := by
    have hsum_nn : 0 ≤ ∑ i : Fin p, (|b i| + ‖a i‖ * R') :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  refine ⟨M, hM_ge, fun u hu i ↦ ?_⟩
  have huR : ‖u‖ ≤ R' := (hR u hu).trans (le_max_left R 0)
  have hterm : b i - inner ℝ (a i) u ≤ |b i| + ‖a i‖ * R' := by
    have hcs : -inner ℝ (a i) u ≤ ‖a i‖ * ‖u‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-a i) u
    have hmul : ‖a i‖ * ‖u‖ ≤ ‖a i‖ * R' := mul_le_mul_of_nonneg_left huR (norm_nonneg _)
    linarith [le_abs_self (b i)]
  have hle_sum : |b i| + ‖a i‖ * R' ≤ ∑ j : Fin p, (|b j| + ‖a j‖ * R') :=
    Finset.single_le_sum (f := fun j : Fin p ↦ |b j| + ‖a j‖ * R') (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)
  linarith

/-- On any compact polyhedral set satisfying `HoldsSlaterAt a b`, the logarithmic barrier gradient
`logBarrierGrad a b` is globally $\sigma$-strongly monotone on `strictPolyhedralSet a b` for some
$\sigma > 0$. -/
theorem isStronglyMonotoneOperatorOn_logBarrierGrad {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    ∃ σ > 0, GameTheory.IsStronglyMonotoneOperatorOn (strictPolyhedralSet a b) σ
      (logBarrierGrad a b) := by
  obtain ⟨α, hα, hcoerc⟩ := exists_pos_norm_sq_le_sum_inner_sq_of_isCompact hcpt hslater
  obtain ⟨M, hM₁, hM_bound⟩ := exists_slack_upper_bound_of_isCompact hcpt
  have hM_pos : 0 < M := zero_lt_one.trans_le hM₁
  refine ⟨α / M ^ 2, div_pos hα (sq_pos_of_pos hM_pos), ?_⟩
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro u₁ hu₁ u₂ hu₂
  rw [inner_logBarrierGrad_sub hu₁ hu₂]
  have hdom : ∀ i : Fin p,
      inner ℝ (a i) (u₁ - u₂) ^ 2 / M ^ 2 ≤
        inner ℝ (a i) (u₁ - u₂) ^ 2 /
          ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) := fun i ↦ by
    have hs₁_pos : 0 < b i - inner ℝ (a i) u₁ := sub_pos.mpr (mem_strictPolyhedralSet.mp hu₁ i)
    have hs₂_pos : 0 < b i - inner ℝ (a i) u₂ := sub_pos.mpr (mem_strictPolyhedralSet.mp hu₂ i)
    have hs₁_le : b i - inner ℝ (a i) u₁ ≤ M :=
      hM_bound u₁ (strictPolyhedralSet_subset_polyhedralSet a b hu₁) i
    have hs₂_le : b i - inner ℝ (a i) u₂ ≤ M :=
      hM_bound u₂ (strictPolyhedralSet_subset_polyhedralSet a b hu₂) i
    have hprod_le : (b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂) ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul hs₁_le hs₂_le hs₂_pos.le hM_pos.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hs₁_pos hs₂_pos) hprod_le
  calc
    (α / M ^ 2) * ‖u₁ - u₂‖ ^ 2 = (α * ‖u₁ - u₂‖ ^ 2) / M ^ 2 := div_mul_eq_mul_div _ _ _
    _ ≤ (∑ i : Fin p, inner ℝ (a i) (u₁ - u₂) ^ 2) / M ^ 2 :=
      div_le_div_of_nonneg_right (hcoerc (u₁ - u₂)) (sq_nonneg M)
    _ = ∑ i : Fin p, inner ℝ (a i) (u₁ - u₂) ^ 2 / M ^ 2 := Finset.sum_div _ _ _
    _ ≤ ∑ i : Fin p,
          inner ℝ (a i) (u₁ - u₂) ^ 2 /
            ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) :=
      Finset.sum_le_sum fun i _ ↦ hdom i

private lemma slack_affine_comb {m : ℕ} (ai u v : EuclideanSpace ℝ (Fin m)) (bi α β : ℝ)
    (hαβ : α + β = 1) :
    bi - inner ℝ ai (α • u + β • v) = α • (bi - inner ℝ ai u) + β • (bi - inner ℝ ai v) := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]
  calc
    bi - (α * inner ℝ ai u + β * inner ℝ ai v) =
        (α + β) * bi - (α * inner ℝ ai u + β * inner ℝ ai v) := by rw [hαβ, one_mul]
    _ = α * (bi - inner ℝ ai u) + β * (bi - inner ℝ ai v) := by ring

/-- Convexity of `logBarrierObjective a b` on `strictPolyhedralSet a b`. -/
theorem convexOn_logBarrierObjective {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) :
    ConvexOn ℝ (strictPolyhedralSet a b) (logBarrierObjective a b) := by
  refine ⟨convex_strictPolyhedralSet a b, fun u hu v hv α β hα hβ hαβ ↦ ?_⟩
  simp only [logBarrierObjective, smul_eq_mul, mul_neg, ← neg_add, neg_le_neg_iff, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsu : b i - inner ℝ (a i) u ∈ Ioi (0 : ℝ) :=
    sub_pos.mpr (mem_strictPolyhedralSet.mp hu i)
  have hsv : b i - inner ℝ (a i) v ∈ Ioi (0 : ℝ) :=
    sub_pos.mpr (mem_strictPolyhedralSet.mp hv i)
  rw [slack_affine_comb (a i) u v (b i) α β hαβ]
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hsu hsv hα hβ hαβ

/-- When `polyhedralSet a b` is compact, `logBarrierObjective a b` is strictly convex on
`strictPolyhedralSet a b`. -/
theorem strictConvexOn_logBarrierObjective {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} (hcpt : IsCompact (polyhedralSet a b)) :
    StrictConvexOn ℝ (strictPolyhedralSet a b) (logBarrierObjective a b) := by
  refine ⟨convex_strictPolyhedralSet a b, fun u hu v hv huv α β hα hβ hαβ ↦ ?_⟩
  have hslater : HoldsSlaterAt a b := nonempty_strictPolyhedralSet_iff_holdsSlaterAt.mp ⟨u, hu⟩
  have hex_ne : ∃ i : Fin p, inner ℝ (a i) (u - v) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact huv (sub_eq_zero.mp (eq_zero_of_forall_inner_eq_zero_of_isCompact hcpt hslater hall))
  rcases hex_ne with ⟨i₀, hi₀⟩
  simp only [logBarrierObjective, smul_eq_mul, mul_neg, ← neg_add, neg_lt_neg_iff, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hle : ∀ i ∈ Finset.univ,
      α * Real.log (b i - inner ℝ (a i) u) + β * Real.log (b i - inner ℝ (a i) v) ≤
        Real.log (b i - inner ℝ (a i) (α • u + β • v)) := fun i _ ↦ by
    have hsu : b i - inner ℝ (a i) u ∈ Ioi (0 : ℝ) :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp hu i)
    have hsv : b i - inner ℝ (a i) v ∈ Ioi (0 : ℝ) :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp hv i)
    rw [slack_affine_comb (a i) u v (b i) α β hαβ]
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 hsu hsv hα.le hβ.le hαβ
  have hlt : α * Real.log (b i₀ - inner ℝ (a i₀) u) + β * Real.log (b i₀ - inner ℝ (a i₀) v) <
      Real.log (b i₀ - inner ℝ (a i₀) (α • u + β • v)) := by
    have hsu : b i₀ - inner ℝ (a i₀) u ∈ Ioi (0 : ℝ) :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp hu i₀)
    have hsv : b i₀ - inner ℝ (a i₀) v ∈ Ioi (0 : ℝ) :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp hv i₀)
    have hs_ne : b i₀ - inner ℝ (a i₀) u ≠ b i₀ - inner ℝ (a i₀) v := fun heq ↦
      hi₀ (by rw [inner_sub_right]; linarith)
    rw [slack_affine_comb (a i₀) u v (b i₀) α β hαβ]
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.2 hsu hsv hs_ne hα hβ hαβ
  exact Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩

/-- First-order optimality characterization on `strictPolyhedralSet a b`: a strictly feasible point
`u ∈ strictPolyhedralSet a b` minimizes `logBarrierObjective a b` on `strictPolyhedralSet a b` if
and only if `logBarrierGrad a b u = 0`. -/
theorem isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ strictPolyhedralSet a b) :
    IsMinOn (logBarrierObjective a b) (strictPolyhedralSet a b) u ↔ logBarrierGrad a b u = 0 := by
  rw [GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
    (convexOn_logBarrierObjective a b) hu (hasGradientAt_logBarrierObjective hu),
    GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨_, hvi⟩
    by_contra hne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_strictPolyhedralSet a b) u hu
    have hg_pos : 0 < ‖logBarrierGrad a b u‖ := norm_pos_iff.mpr hne
    let t : ℝ := (r / 2) / ‖logBarrierGrad a b u‖
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) hg_pos
    let z : EuclideanSpace ℝ (Fin m) := u - t • logBarrierGrad a b u
    have hz_mem : z ∈ strictPolyhedralSet a b := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, show z - u = -(t • logBarrierGrad a b u) by simp [z],
        norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      rw [div_mul_cancel₀ _ hg_pos.ne']
      linarith
    have h0 := hvi z hz_mem
    rw [show z - u = -(t • logBarrierGrad a b u) by simp [z], inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at h0
    linarith [mul_pos ht_pos (sq_pos_of_pos hg_pos)]
  · intro h0
    exact ⟨hu, fun _ _ ↦ by rw [h0, inner_zero_left]⟩

private lemma sublevel_slack_lower_bound {p m : ℕ} {a : Fin p → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → ℝ} {u₀ u : EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM₁ : 1 ≤ M)
    (hM_bound : ∀ w ∈ polyhedralSet a b, ∀ i : Fin p, b i - inner ℝ (a i) w ≤ M)
    (hu : u ∈ strictPolyhedralSet a b)
    (hle : logBarrierObjective a b u ≤ logBarrierObjective a b u₀) (i : Fin p) :
    Real.exp (-logBarrierObjective a b u₀) / M ^ p ≤ b i - inner ℝ (a i) u := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM₁
  have hexp_le : Real.exp (-logBarrierObjective a b u₀) ≤
      ∏ j : Fin p, (b j - inner ℝ (a j) u) := by
    rw [← exp_neg_logBarrierObjective hu]
    exact Real.exp_le_exp.mpr (neg_le_neg hle)
  have hsplit : ∏ j : Fin p, (b j - inner ℝ (a j) u) =
      (b i - inner ℝ (a i) u) * ∏ j ∈ Finset.univ.erase i, (b j - inner ℝ (a j) u) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ b j - inner ℝ (a j) u) (Finset.mem_univ i)).symm
  have herase_le : ∏ j ∈ Finset.univ.erase i, (b j - inner ℝ (a j) u) ≤ M ^ p := by
    have hprod_M : ∏ j ∈ Finset.univ.erase i, (b j - inner ℝ (a j) u) ≤
        ∏ _j ∈ Finset.univ.erase i, M :=
      Finset.prod_le_prod₀
        (fun j _ ↦ (sub_pos.mpr (mem_strictPolyhedralSet.mp hu j)).le)
        (fun j _ ↦ hM_bound u (strictPolyhedralSet_subset_polyhedralSet a b hu) j)
    rw [Finset.prod_const] at hprod_M
    have hcard : (Finset.univ.erase i).card ≤ p := by
      calc
        (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin p)).card :=
          Finset.card_le_card (Finset.erase_subset i Finset.univ)
        _ = p := Finset.card_fin p
    exact hprod_M.trans (pow_le_pow_right₀ hM₁ hcard)
  have hsi_pos : 0 < b i - inner ℝ (a i) u := sub_pos.mpr (mem_strictPolyhedralSet.mp hu i)
  have hbound : Real.exp (-logBarrierObjective a b u₀) ≤ (b i - inner ℝ (a i) u) * M ^ p := by
    calc
      Real.exp (-logBarrierObjective a b u₀) ≤ ∏ j : Fin p, (b j - inner ℝ (a j) u) := hexp_le
      _ = (b i - inner ℝ (a i) u) * ∏ j ∈ Finset.univ.erase i, (b j - inner ℝ (a j) u) := hsplit
      _ ≤ (b i - inner ℝ (a i) u) * M ^ p := mul_le_mul_of_nonneg_left herase_le hsi_pos.le
  exact (div_le_iff₀ (pow_pos hM_pos p)).mpr hbound

/-- Existence and uniqueness of the analytic center: when `polyhedralSet a b` is compact and
satisfies `HoldsSlaterAt a b`, `logBarrierObjective a b` admits a unique minimizer on
`strictPolyhedralSet a b`. -/
theorem existsUnique_isMinOn_logBarrierObjective {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    ∃! u, u ∈ strictPolyhedralSet a b ∧
      IsMinOn (logBarrierObjective a b) (strictPolyhedralSet a b) u := by
  rcases nonempty_strictPolyhedralSet_iff_holdsSlaterAt.mpr hslater with ⟨u₀, hu₀⟩
  obtain ⟨M, hM₁, hM_bound⟩ := exists_slack_upper_bound_of_isCompact hcpt
  have hM_pos : 0 < M := zero_lt_one.trans_le hM₁
  let δ : ℝ := Real.exp (-logBarrierObjective a b u₀) / M ^ p
  have hδ_pos : 0 < δ := div_pos (Real.exp_pos _) (pow_pos hM_pos p)
  let Kδ : Set (EuclideanSpace ℝ (Fin m)) := {u | ∀ i : Fin p, δ ≤ b i - inner ℝ (a i) u}
  have hKδ_sub_strict : Kδ ⊆ strictPolyhedralSet a b := fun u hu ↦
    mem_strictPolyhedralSet.mpr fun i ↦ sub_pos.mp (hδ_pos.trans_le (hu i))
  have hKδ_sub_poly : Kδ ⊆ polyhedralSet a b :=
    hKδ_sub_strict.trans (strictPolyhedralSet_subset_polyhedralSet a b)
  have hKδ_closed : IsClosed Kδ := by
    have heq : Kδ = ⋂ i : Fin p, {u | δ ≤ b i - inner ℝ (a i) u} := by
      ext u; simp [Kδ]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_const.sub (continuous_const.inner continuous_id))
  have hKδ_cpt : IsCompact Kδ := hcpt.of_isClosed_subset hKδ_closed hKδ_sub_poly
  have hu₀_mem : u₀ ∈ Kδ := fun i ↦ sublevel_slack_lower_bound hM₁ hM_bound hu₀ le_rfl i
  obtain ⟨u_bar, hu_bar_Kδ, hu_bar_min_Kδ⟩ :=
    hKδ_cpt.exists_isMinOn ⟨u₀, hu₀_mem⟩
      ((continuousOn_logBarrierObjective a b).mono hKδ_sub_strict)
  have hu_bar_strict : u_bar ∈ strictPolyhedralSet a b := hKδ_sub_strict hu_bar_Kδ
  have hu_bar_le_u₀ : logBarrierObjective a b u_bar ≤ logBarrierObjective a b u₀ :=
    isMinOn_iff.mp hu_bar_min_Kδ u₀ hu₀_mem
  have hu_bar_min : IsMinOn (logBarrierObjective a b) (strictPolyhedralSet a b) u_bar := by
    rw [isMinOn_iff]
    intro w hw
    rcases le_or_gt (logBarrierObjective a b w) (logBarrierObjective a b u₀) with hle | hgt
    · exact isMinOn_iff.mp hu_bar_min_Kδ w
        (fun i ↦ sublevel_slack_lower_bound hM₁ hM_bound hw hle i)
    · exact hu_bar_le_u₀.trans hgt.le
  obtain ⟨σ, hσ, hstrong⟩ := isStronglyMonotoneOperatorOn_logBarrierGrad hcpt hslater
  have hstrict_mono := hstrong.isStrictlyMonotoneOperatorOn hσ
  refine ⟨u_bar, ⟨hu_bar_strict, hu_bar_min⟩, fun w ⟨hw_strict, hw_min⟩ ↦ ?_⟩
  by_contra hne
  have hg_w : logBarrierGrad a b w = 0 :=
    (isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero hw_strict).mp hw_min
  have hg_bar : logBarrierGrad a b u_bar = 0 :=
    (isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero hu_bar_strict).mp hu_bar_min
  have hpos := hstrict_mono w hw_strict u_bar hu_bar_strict hne
  rw [hg_w, hg_bar, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Analytic center $\mathrm{Ac}(K)$ of the polyhedral set
$K = \{u \in \mathbb{R}^m \mid \forall i,\, \langle a_i, u \rangle \le b_i\}$, defined as the
unique minimizer of `logBarrierObjective a b` on `strictPolyhedralSet a b` when `polyhedralSet a b`
is compact and satisfies `HoldsSlaterAt a b` (returning `0` outside that domain). -/
noncomputable def analyticCenter {p m : ℕ} (a : Fin p → EuclideanSpace ℝ (Fin m))
    (b : Fin p → ℝ) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : IsCompact (polyhedralSet a b) ∧ HoldsSlaterAt a b then
    (existsUnique_isMinOn_logBarrierObjective h.1 h.2).choose
  else 0

/-- Under compactness and Slater's condition, `analyticCenter a b` lies in
`strictPolyhedralSet a b`. -/
theorem analyticCenter_mem_strictPolyhedralSet {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    analyticCenter a b ∈ strictPolyhedralSet a b := by
  have h : IsCompact (polyhedralSet a b) ∧ HoldsSlaterAt a b := ⟨hcpt, hslater⟩
  rw [analyticCenter, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_isMinOn_logBarrierObjective hcpt hslater).choose_spec.1.1

/-- Under compactness and Slater's condition, `analyticCenter a b` lies in `polyhedralSet a b`. -/
theorem analyticCenter_mem_polyhedralSet {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    analyticCenter a b ∈ polyhedralSet a b :=
  strictPolyhedralSet_subset_polyhedralSet a b
    (analyticCenter_mem_strictPolyhedralSet hcpt hslater)

/-- Under compactness and Slater's condition, `analyticCenter a b` minimizes
`logBarrierObjective a b` over `strictPolyhedralSet a b`. -/
theorem isMinOn_logBarrierObjective_analyticCenter {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    IsMinOn (logBarrierObjective a b) (strictPolyhedralSet a b) (analyticCenter a b) := by
  have h : IsCompact (polyhedralSet a b) ∧ HoldsSlaterAt a b := ⟨hcpt, hslater⟩
  rw [analyticCenter, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_isMinOn_logBarrierObjective hcpt hslater).choose_spec.1.2

/-- Under compactness and Slater's condition, `u = analyticCenter a b` if and only if
`u ∈ strictPolyhedralSet a b` and `u` minimizes `logBarrierObjective a b` on
`strictPolyhedralSet a b`. -/
theorem eq_analyticCenter_iff_isMinOn {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    u = analyticCenter a b ↔
      u ∈ strictPolyhedralSet a b ∧
        IsMinOn (logBarrierObjective a b) (strictPolyhedralSet a b) u := by
  constructor
  · rintro rfl
    exact ⟨analyticCenter_mem_strictPolyhedralSet hcpt hslater,
      isMinOn_logBarrierObjective_analyticCenter hcpt hslater⟩
  · intro hu
    have h : IsCompact (polyhedralSet a b) ∧ HoldsSlaterAt a b := ⟨hcpt, hslater⟩
    rw [analyticCenter, dite_eq_left_of_eq_true (eq_true h)]
    exact (existsUnique_isMinOn_logBarrierObjective hcpt hslater).choose_spec.2 u hu

/-- First-order uniqueness characterization of `analyticCenter a b`: under compactness and Slater's
condition, `u = analyticCenter a b` if and only if `u ∈ strictPolyhedralSet a b` and
`logBarrierGrad a b u = 0`. -/
theorem eq_analyticCenter_iff_logBarrierGrad_eq_zero {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    u = analyticCenter a b ↔ u ∈ strictPolyhedralSet a b ∧ logBarrierGrad a b u = 0 := by
  rw [eq_analyticCenter_iff_isMinOn hcpt hslater]
  exact and_congr_right fun hu ↦ isMinOn_logBarrierObjective_iff_logBarrierGrad_eq_zero hu

/-- Under compactness and Slater's condition, the barrier gradient vanishes at
`analyticCenter a b`. -/
theorem logBarrierGrad_analyticCenter_eq_zero {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    logBarrierGrad a b (analyticCenter a b) = 0 :=
  ((eq_analyticCenter_iff_logBarrierGrad_eq_zero hcpt hslater).mp rfl).2

/-- Translation equivariance of `analyticCenter`: shifting a compact strictly feasible polyhedron
by $c \in \mathbb{R}^m$ via $b_i \mapsto b_i + \langle a_i, c \rangle$ shifts its analytic center
by $c$. -/
theorem analyticCenter_translate {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} (c : EuclideanSpace ℝ (Fin m))
    (hcpt : IsCompact (polyhedralSet a b)) (hslater : HoldsSlaterAt a b) :
    analyticCenter a (fun i ↦ b i + inner ℝ (a i) c) = analyticCenter a b + c := by
  let b' : Fin p → ℝ := fun i ↦ b i + inner ℝ (a i) c
  have hpoly_eq : polyhedralSet a b' = (· + c) '' polyhedralSet a b := by
    ext u
    simp only [mem_polyhedralSet, mem_image, b']
    refine ⟨fun hu ↦ ⟨u - c, fun i ↦ ?_, sub_add_cancel u c⟩, ?_⟩
    · have hi := hu i
      rw [inner_sub_right]
      linarith
    · rintro ⟨w, hw, rfl⟩ i
      rw [inner_add_right]
      linarith [hw i]
  have hcpt' : IsCompact (polyhedralSet a b') := by
    rw [hpoly_eq]
    exact hcpt.image (continuous_id.add continuous_const)
  have hu_mem : analyticCenter a b + c ∈ strictPolyhedralSet a b' := by
    rw [mem_strictPolyhedralSet]
    intro i
    have hi := mem_strictPolyhedralSet.mp (analyticCenter_mem_strictPolyhedralSet hcpt hslater) i
    dsimp [b']
    rw [inner_add_right]
    linarith
  have hslater' : HoldsSlaterAt a b' :=
    nonempty_strictPolyhedralSet_iff_holdsSlaterAt.mp ⟨analyticCenter a b + c, hu_mem⟩
  symm
  rw [eq_analyticCenter_iff_logBarrierGrad_eq_zero hcpt' hslater']
  refine ⟨hu_mem, ?_⟩
  have hgrad : logBarrierGrad a b' (analyticCenter a b + c) =
      logBarrierGrad a b (analyticCenter a b) := by
    rw [logBarrierGrad_def, logBarrierGrad_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [b']
    rw [inner_add_right]
    congr 2
    ring
  rw [hgrad, logBarrierGrad_analyticCenter_eq_zero hcpt hslater]

/-- Central symmetry: if `polyhedralSet a b` is compact, $b_i > 0$ for all $i$, and a permutation
$\sigma$ pairs every normal $a_i$ with $-a_i$ while preserving $b_i$, then `analyticCenter a b = 0`.
-/
theorem analyticCenter_eq_zero_of_neg_symm {p m : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ} (σ : Equiv.Perm (Fin p))
    (hcpt : IsCompact (polyhedralSet a b)) (hb_pos : ∀ i : Fin p, 0 < b i)
    (ha_symm : ∀ i : Fin p, a (σ i) = -a i) (hb_symm : ∀ i : Fin p, b (σ i) = b i) :
    analyticCenter a b = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ strictPolyhedralSet a b := by
    rw [mem_strictPolyhedralSet]
    intro i
    simpa using hb_pos i
  have hslater : HoldsSlaterAt a b :=
    nonempty_strictPolyhedralSet_iff_holdsSlaterAt.mp ⟨0, h0_mem⟩
  symm
  rw [eq_analyticCenter_iff_logBarrierGrad_eq_zero hcpt hslater]
  refine ⟨h0_mem, ?_⟩
  have hgrad0 : logBarrierGrad a b 0 = ∑ i : Fin p, (b i)⁻¹ • a i := by
    simp [logBarrierGrad_def]
  have hneg : logBarrierGrad a b 0 = -logBarrierGrad a b 0 := by
    rw [hgrad0, ← Finset.sum_neg_distrib, ← Equiv.sum_comp σ (fun i ↦ (b i)⁻¹ • a i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_symm i, ha_symm i, smul_neg]
  have htwo : (2 : ℝ) • logBarrierGrad a b 0 = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

end AnalyticCenterExistence

/-! ### Parametric local Lipschitz regularity of the analytic center -/

section ParametricLipschitz

private lemma quad_coercivity_perturbation {n m p : ℕ} (hp : 0 < p)
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {α₀ A₀ L_a r₀ r_x : ℝ}
    (hL_a : 0 ≤ L_a) (hr_le : r_x ≤ r₀)
    (hA₀ : ∀ i : Fin p, ‖a i x₀‖ ≤ A₀)
    (ha_lip : ∀ i : Fin p, ‖a i x - a i x₀‖ ≤ L_a * ‖x - x₀‖)
    (hx_ball : ‖x - x₀‖ ≤ r_x)
    (hcoerc₀ : ∀ v : EuclideanSpace ℝ (Fin m), α₀ * ‖v‖ ^ 2 ≤ ∑ i : Fin p, inner ℝ (a i x₀) v ^ 2)
    (hr_small : ((p : ℝ) * (2 * A₀ + L_a * r₀) * L_a + 1) * r_x ≤ α₀ / 2)
    (hrx_pos : 0 < r_x) :
    ∀ v : EuclideanSpace ℝ (Fin m), (α₀ / 2) * ‖v‖ ^ 2 ≤ ∑ i : Fin p, inner ℝ (a i x) v ^ 2 := by
  intro v
  have hA₀_nn : 0 ≤ A₀ := (norm_nonneg _).trans (hA₀ ⟨0, hp⟩)
  have hr₀_nn : 0 ≤ r₀ := hrx_pos.le.trans hr_le
  have hdiff_sum : ∑ i : Fin p, inner ℝ (a i x₀) v ^ 2 - ∑ i : Fin p, inner ℝ (a i x) v ^ 2 ≤
      ((p : ℝ) * (2 * A₀ + L_a * r₀) * L_a) * r_x * ‖v‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin p,
        inner ℝ (a i x₀) v ^ 2 - inner ℝ (a i x) v ^ 2 ≤
          ((2 * A₀ + L_a * r₀) * L_a * r_x) * ‖v‖ ^ 2 := fun i ↦ by
      have hsq : inner ℝ (a i x₀) v ^ 2 - inner ℝ (a i x) v ^ 2 =
          inner ℝ (a i x₀ - a i x) v * inner ℝ (a i x₀ + a i x) v := by
        rw [inner_sub_left, inner_add_left]
        ring
      have hnorm_x : ‖a i x‖ ≤ A₀ + L_a * r₀ := by
        have htri := norm_le_insert' (a i x) (a i x₀)
        have hlip_i : ‖a i x - a i x₀‖ ≤ L_a * r₀ :=
          (ha_lip i).trans (mul_le_mul_of_nonneg_left (hx_ball.trans hr_le) hL_a)
        linarith [hA₀ i]
      have h1 : |inner ℝ (a i x₀ - a i x) v| ≤ (L_a * r_x) * ‖v‖ := by
        calc
          |inner ℝ (a i x₀ - a i x) v| ≤ ‖a i x₀ - a i x‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ = ‖a i x - a i x₀‖ * ‖v‖ := by rw [norm_sub_rev]
          _ ≤ (L_a * ‖x - x₀‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ha_lip i) (norm_nonneg _)
          _ ≤ (L_a * r_x) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_ball hL_a) (norm_nonneg _)
      have h2 : |inner ℝ (a i x₀ + a i x) v| ≤ (2 * A₀ + L_a * r₀) * ‖v‖ := by
        calc
          |inner ℝ (a i x₀ + a i x) v| ≤ ‖a i x₀ + a i x‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖a i x₀‖ + ‖a i x‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ ≤ (2 * A₀ + L_a * r₀) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hA₀ i]) (norm_nonneg _)
      calc
        inner ℝ (a i x₀) v ^ 2 - inner ℝ (a i x) v ^ 2 ≤
            |inner ℝ (a i x₀) v ^ 2 - inner ℝ (a i x) v ^ 2| := le_abs_self _
        _ = |inner ℝ (a i x₀ - a i x) v| * |inner ℝ (a i x₀ + a i x) v| := by
          rw [hsq, abs_mul]
        _ ≤ ((L_a * r_x) * ‖v‖) * ((2 * A₀ + L_a * r₀) * ‖v‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = ((2 * A₀ + L_a * r₀) * L_a * r_x) * ‖v‖ ^ 2 := by ring
    calc
      ∑ i : Fin p, (inner ℝ (a i x₀) v ^ 2 - inner ℝ (a i x) v ^ 2) ≤
          ∑ _i : Fin p, ((2 * A₀ + L_a * r₀) * L_a * r_x) * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((p : ℝ) * (2 * A₀ + L_a * r₀) * L_a) * r_x * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
  have hhalf : ((p : ℝ) * (2 * A₀ + L_a * r₀) * L_a) * r_x ≤ α₀ / 2 := by nlinarith
  have hmul : ((p : ℝ) * (2 * A₀ + L_a * r₀) * L_a) * r_x * ‖v‖ ^ 2 ≤ (α₀ / 2) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
  linarith [hcoerc₀ v]

private lemma slack_perturbation_bounds {m : ℕ}
    {a_x a₀ u u₀ : EuclideanSpace ℝ (Fin m)} {b_x b₀ s₀ M₀ A₀ L_a L_b r_u r_x : ℝ}
    (hs₀_pos : 0 < s₀) (hA₀_pos : 0 < A₀) (hLa : 0 ≤ L_a)
    (hru_eq : r_u = s₀ / (4 * A₀))
    (hrx_small : (L_b + L_a * (‖u₀‖ + r_u) + 1) * r_x ≤ s₀ / 4) (hrx_pos : 0 < r_x)
    (hs₀_le : s₀ ≤ b₀ - inner ℝ a₀ u₀) (hle_M₀ : b₀ - inner ℝ a₀ u₀ ≤ M₀)
    (hA₀ : ‖a₀‖ ≤ A₀) (ha_diff : ‖a_x - a₀‖ ≤ L_a * r_x) (hb_diff : |b_x - b₀| ≤ L_b * r_x)
    (hu_ball : ‖u - u₀‖ ≤ r_u) :
    s₀ / 2 ≤ b_x - inner ℝ a_x u ∧ b_x - inner ℝ a_x u ≤ M₀ + s₀ / 2 := by
  have hu_bound : ‖u‖ ≤ ‖u₀‖ + r_u := by
    have htri := norm_le_insert' u u₀; linarith
  have hdiff_a : |inner ℝ (a_x - a₀) u| ≤ L_a * (‖u₀‖ + r_u) * r_x := by
    calc
      |inner ℝ (a_x - a₀) u| ≤ ‖a_x - a₀‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_a * r_x) * (‖u₀‖ + r_u) :=
        mul_le_mul ha_diff hu_bound (norm_nonneg _) (by positivity)
      _ = L_a * (‖u₀‖ + r_u) * r_x := by ring
  have hdiff_u : |inner ℝ a₀ (u - u₀)| ≤ s₀ / 4 := by
    calc
      |inner ℝ a₀ (u - u₀)| ≤ ‖a₀‖ * ‖u - u₀‖ := abs_real_inner_le_norm _ _
      _ ≤ A₀ * r_u := mul_le_mul hA₀ hu_ball (norm_nonneg _) hA₀_pos.le
      _ = s₀ / 4 := by rw [hru_eq]; field_simp [hA₀_pos.ne']
  have hident : (b_x - inner ℝ a_x u) - (b₀ - inner ℝ a₀ u₀) =
      (b_x - b₀) - inner ℝ (a_x - a₀) u - inner ℝ a₀ (u - u₀) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have habs : |(b_x - inner ℝ a_x u) - (b₀ - inner ℝ a₀ u₀)| ≤ s₀ / 2 := by
    rw [hident]
    have htri₁ := abs_sub ((b_x - b₀) - inner ℝ (a_x - a₀) u) (inner ℝ a₀ (u - u₀))
    have htri₂ := abs_sub (b_x - b₀) (inner ℝ (a_x - a₀) u)
    have hsum_x : L_b * r_x + L_a * (‖u₀‖ + r_u) * r_x ≤ s₀ / 4 := by nlinarith
    linarith
  obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp habs
  exact ⟨by linarith, by linarith⟩

private lemma lipschitz_u_logBarrierGrad {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} {s_min Amax : ℝ}
    (hs_min : 0 < s_min) (hAmax : 0 ≤ Amax)
    (hnorm_a : ∀ i : Fin p, ‖a i‖ ≤ Amax)
    (hsl₁ : ∀ i : Fin p, s_min ≤ b i - inner ℝ (a i) u₁)
    (hsl₂ : ∀ i : Fin p, s_min ≤ b i - inner ℝ (a i) u₂) :
    ‖logBarrierGrad a b u₁ - logBarrierGrad a b u₂‖ ≤
      ((p : ℝ) * (Amax ^ 2 / s_min ^ 2)) * ‖u₁ - u₂‖ := by
  rw [logBarrierGrad_def, logBarrierGrad_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin p,
      ‖(b i - inner ℝ (a i) u₁)⁻¹ • a i - (b i - inner ℝ (a i) u₂)⁻¹ • a i‖ ≤
        (Amax ^ 2 / s_min ^ 2) * ‖u₁ - u₂‖ := fun i ↦ by
    have hs₁_pos : 0 < b i - inner ℝ (a i) u₁ := hs_min.trans_le (hsl₁ i)
    have hs₂_pos : 0 < b i - inner ℝ (a i) u₂ := hs_min.trans_le (hsl₂ i)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, inv_sub_inv hs₁_pos.ne' hs₂_pos.ne',
      abs_div, abs_of_pos (mul_pos hs₁_pos hs₂_pos)]
    have hnum : |(b i - inner ℝ (a i) u₂) - (b i - inner ℝ (a i) u₁)| ≤ Amax * ‖u₁ - u₂‖ := by
      have heq :
          (b i - inner ℝ (a i) u₂) - (b i - inner ℝ (a i) u₁) = inner ℝ (a i) (u₁ - u₂) := by
        rw [inner_sub_right]; ring
      rw [heq]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hnorm_a i) (norm_nonneg _))
    have hden : s_min ^ 2 ≤ (b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂) := by
      rw [sq]
      exact mul_le_mul (hsl₁ i) (hsl₂ i) hs_min.le hs₁_pos.le
    have hquot : |(b i - inner ℝ (a i) u₂) - (b i - inner ℝ (a i) u₁)| /
        ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) ≤
        (Amax * ‖u₁ - u₂‖) / s_min ^ 2 :=
      div_le_div₀ (by positivity) hnum (sq_pos_of_pos hs_min) hden
    calc
      (|(b i - inner ℝ (a i) u₂) - (b i - inner ℝ (a i) u₁)| /
          ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂))) * ‖a i‖ ≤
          ((Amax * ‖u₁ - u₂‖) / s_min ^ 2) * Amax :=
        mul_le_mul hquot (hnorm_a i) (norm_nonneg _) (by positivity)
      _ = (Amax ^ 2 / s_min ^ 2) * ‖u₁ - u₂‖ := by ring
  calc
    ‖∑ i : Fin p, ((b i - inner ℝ (a i) u₁)⁻¹ • a i - (b i - inner ℝ (a i) u₂)⁻¹ • a i)‖ ≤
        ∑ i : Fin p, ‖(b i - inner ℝ (a i) u₁)⁻¹ • a i - (b i - inner ℝ (a i) u₂)⁻¹ • a i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, (Amax ^ 2 / s_min ^ 2) * ‖u₁ - u₂‖ :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((p : ℝ) * (Amax ^ 2 / s_min ^ 2)) * ‖u₁ - u₂‖ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma lipschitz_param_logBarrierGrad {m p : ℕ}
    {a₁ a₂ : Fin p → EuclideanSpace ℝ (Fin m)} {b₁ b₂ : Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {s_min Amax L_a L_b U_max d : ℝ}
    (hs_min : 0 < s_min) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (hU : 0 ≤ U_max) (hd : 0 ≤ d) (hu : ‖u‖ ≤ U_max)
    (hnorm_a₁ : ∀ i : Fin p, ‖a₁ i‖ ≤ Amax)
    (ha_diff : ∀ i : Fin p, ‖a₁ i - a₂ i‖ ≤ L_a * d)
    (hb_diff : ∀ i : Fin p, |b₁ i - b₂ i| ≤ L_b * d)
    (hsl₁ : ∀ i : Fin p, s_min ≤ b₁ i - inner ℝ (a₁ i) u)
    (hsl₂ : ∀ i : Fin p, s_min ≤ b₂ i - inner ℝ (a₂ i) u) :
    ‖logBarrierGrad a₁ b₁ u - logBarrierGrad a₂ b₂ u‖ ≤
      ((p : ℝ) * (Amax * (L_b + L_a * U_max) / s_min ^ 2 + L_a / s_min)) * d := by
  rw [logBarrierGrad_def, logBarrierGrad_def, ← Finset.sum_sub_distrib]
  let K : ℝ := Amax * (L_b + L_a * U_max) / s_min ^ 2 + L_a / s_min
  have hterm : ∀ i : Fin p,
      ‖(b₁ i - inner ℝ (a₁ i) u)⁻¹ • a₁ i - (b₂ i - inner ℝ (a₂ i) u)⁻¹ • a₂ i‖ ≤ K * d :=
    fun i ↦ by
      let t₁ : ℝ := b₁ i - inner ℝ (a₁ i) u
      let t₂ : ℝ := b₂ i - inner ℝ (a₂ i) u
      have ht₁_pos : 0 < t₁ := hs_min.trans_le (hsl₁ i)
      have ht₂_pos : 0 < t₂ := hs_min.trans_le (hsl₂ i)
      have hsplit : t₁⁻¹ • a₁ i - t₂⁻¹ • a₂ i =
          (t₁⁻¹ - t₂⁻¹) • a₁ i + t₂⁻¹ • (a₁ i - a₂ i) := by
        rw [sub_smul, smul_sub]; abel
      have ht_diff : |t₂ - t₁| ≤ (L_b + L_a * U_max) * d := by
        have heq : t₂ - t₁ = (b₂ i - b₁ i) - inner ℝ (a₂ i - a₁ i) u := by
          dsimp [t₁, t₂]; rw [inner_sub_left]; ring
        have hcs : |inner ℝ (a₂ i - a₁ i) u| ≤ (L_a * U_max) * d := by
          calc
            |inner ℝ (a₂ i - a₁ i) u| ≤ ‖a₂ i - a₁ i‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ = ‖a₁ i - a₂ i‖ * ‖u‖ := by rw [norm_sub_rev]
            _ ≤ (L_a * d) * U_max := mul_le_mul (ha_diff i) hu (norm_nonneg _) (mul_nonneg hLa hd)
            _ = (L_a * U_max) * d := by ring
        have hb_rev : |b₂ i - b₁ i| ≤ L_b * d := by
          rw [abs_sub_comm]; exact hb_diff i
        rw [heq]
        calc
          |(b₂ i - b₁ i) - inner ℝ (a₂ i - a₁ i) u| ≤
              |b₂ i - b₁ i| + |inner ℝ (a₂ i - a₁ i) u| := abs_sub _ _
          _ ≤ L_b * d + (L_a * U_max) * d := add_le_add hb_rev hcs
          _ = (L_b + L_a * U_max) * d := by ring
      have hp₁ : ‖(t₁⁻¹ - t₂⁻¹) • a₁ i‖ ≤ (Amax * (L_b + L_a * U_max) / s_min ^ 2) * d := by
        rw [norm_smul, Real.norm_eq_abs, inv_sub_inv ht₁_pos.ne' ht₂_pos.ne', abs_div,
          abs_of_pos (mul_pos ht₁_pos ht₂_pos)]
        have hden : s_min ^ 2 ≤ t₁ * t₂ := by
          rw [sq]; exact mul_le_mul (hsl₁ i) (hsl₂ i) hs_min.le ht₁_pos.le
        have hquot : |t₂ - t₁| / (t₁ * t₂) ≤ ((L_b + L_a * U_max) * d) / s_min ^ 2 :=
          div_le_div₀ (by positivity) ht_diff (sq_pos_of_pos hs_min) hden
        calc
          (|t₂ - t₁| / (t₁ * t₂)) * ‖a₁ i‖ ≤ (((L_b + L_a * U_max) * d) / s_min ^ 2) * Amax :=
            mul_le_mul hquot (hnorm_a₁ i) (norm_nonneg _) (by positivity)
          _ = (Amax * (L_b + L_a * U_max) / s_min ^ 2) * d := by ring
      have hp₂ : ‖t₂⁻¹ • (a₁ i - a₂ i)‖ ≤ (L_a / s_min) * d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₂_pos)]
        calc
          t₂⁻¹ * ‖a₁ i - a₂ i‖ ≤ s_min⁻¹ * (L_a * d) :=
            mul_le_mul (inv_anti₀ hs_min (hsl₂ i)) (ha_diff i) (norm_nonneg _)
              (inv_nonneg.mpr hs_min.le)
          _ = (L_a / s_min) * d := by ring
      rw [hsplit]
      calc
        ‖(t₁⁻¹ - t₂⁻¹) • a₁ i + t₂⁻¹ • (a₁ i - a₂ i)‖ ≤
            ‖(t₁⁻¹ - t₂⁻¹) • a₁ i‖ + ‖t₂⁻¹ • (a₁ i - a₂ i)‖ := norm_add_le _ _
        _ ≤ (Amax * (L_b + L_a * U_max) / s_min ^ 2) * d + (L_a / s_min) * d := add_le_add hp₁ hp₂
        _ = K * d := by dsimp [K]; ring
  calc
    ‖∑ i : Fin p, ((b₁ i - inner ℝ (a₁ i) u)⁻¹ • a₁ i - (b₂ i - inner ℝ (a₂ i) u)⁻¹ • a₂ i)‖ ≤
        ∑ i : Fin p, ‖(b₁ i - inner ℝ (a₁ i) u)⁻¹ • a₁ i -
          (b₂ i - inner ℝ (a₂ i) u)⁻¹ • a₂ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, K * d := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((p : ℝ) * K) * d := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma strong_mono_logBarrierGrad_on_ball {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin m)} {r_u α M : ℝ}
    (hM_pos : 0 < M)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin m), α * ‖v‖ ^ 2 ≤ ∑ i : Fin p, inner ℝ (a i) v ^ 2)
    (hstrict : ∀ u ∈ Metric.closedBall u₀ r_u, u ∈ strictPolyhedralSet a b)
    (hupper : ∀ u ∈ Metric.closedBall u₀ r_u, ∀ i : Fin p, b i - inner ℝ (a i) u ≤ M) :
    GameTheory.IsStronglyMonotoneOperatorOn (Metric.closedBall u₀ r_u) (α / M ^ 2)
      (logBarrierGrad a b) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro u₁ hu₁ u₂ hu₂
  rw [inner_logBarrierGrad_sub (hstrict u₁ hu₁) (hstrict u₂ hu₂)]
  have hdom : ∀ i : Fin p,
      inner ℝ (a i) (u₁ - u₂) ^ 2 / M ^ 2 ≤
        inner ℝ (a i) (u₁ - u₂) ^ 2 /
          ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) := fun i ↦ by
    have hs₁_pos : 0 < b i - inner ℝ (a i) u₁ :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp (hstrict u₁ hu₁) i)
    have hs₂_pos : 0 < b i - inner ℝ (a i) u₂ :=
      sub_pos.mpr (mem_strictPolyhedralSet.mp (hstrict u₂ hu₂) i)
    have hprod_le : (b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂) ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul (hupper u₁ hu₁ i) (hupper u₂ hu₂ i) hs₂_pos.le hM_pos.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hs₁_pos hs₂_pos) hprod_le
  calc
    (α / M ^ 2) * ‖u₁ - u₂‖ ^ 2 = (α * ‖u₁ - u₂‖ ^ 2) / M ^ 2 := div_mul_eq_mul_div _ _ _
    _ ≤ (∑ i : Fin p, inner ℝ (a i) (u₁ - u₂) ^ 2) / M ^ 2 :=
      div_le_div_of_nonneg_right (hcoerc (u₁ - u₂)) (sq_nonneg M)
    _ = ∑ i : Fin p, inner ℝ (a i) (u₁ - u₂) ^ 2 / M ^ 2 := Finset.sum_div _ _ _
    _ ≤ ∑ i : Fin p,
          inner ℝ (a i) (u₁ - u₂) ^ 2 /
            ((b i - inner ℝ (a i) u₁) * (b i - inner ℝ (a i) u₂)) :=
      Finset.sum_le_sum fun i _ ↦ hdom i

private lemma exists_common_lipschitz_closedBall {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒳)
    (ha_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i))
    (hb_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i)) :
    ∃ r₀ > 0, ∃ L_a ≥ 0, ∃ L_b ≥ 0,
      (∀ x₁ ∈ Metric.closedBall x₀ r₀ ∩ 𝒳, ∀ x₂ ∈ Metric.closedBall x₀ r₀ ∩ 𝒳,
        ∀ i : Fin p, ‖a i x₁ - a i x₂‖ ≤ L_a * ‖x₁ - x₂‖) ∧
      (∀ x₁ ∈ Metric.closedBall x₀ r₀ ∩ 𝒳, ∀ x₂ ∈ Metric.closedBall x₀ r₀ ∩ 𝒳,
        ∀ i : Fin p, |b i x₁ - b i x₂| ≤ L_b * ‖x₁ - x₂‖) := by
  choose Ka Ba hBa_mem hKa_lip using fun i : Fin p ↦ ha_lip i hx₀
  choose Kb Bb hBb_mem hKb_lip using fun i : Fin p ↦ hb_lip i hx₀
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := 𝒳 ∩ (⋂ i : Fin p, Ba i) ∩ (⋂ i : Fin p, Bb i)
  have hB₀_nhds : B₀ ∈ nhdsWithin x₀ 𝒳 :=
    Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin (Filter.iInter_mem.mpr hBa_mem))
      (Filter.iInter_mem.mpr hBb_mem)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hB₀_nhds
  let r₀ : ℝ := ε₀ / 2
  have hr₀_sub : Metric.closedBall x₀ r₀ ∩ 𝒳 ⊆ B₀ := fun x ⟨hx_cb, hx_X⟩ ↦
    hε₀_sub ⟨Metric.closedBall_subset_ball (half_lt_self hε₀_pos) hx_cb, hx_X⟩
  let L_a : ℝ := ∑ i : Fin p, (Ka i : ℝ)
  let L_b : ℝ := ∑ i : Fin p, (Kb i : ℝ)
  refine ⟨r₀, half_pos hε₀_pos, L_a, Finset.sum_nonneg fun i _ ↦ (Ka i).coe_nonneg,
    L_b, Finset.sum_nonneg fun i _ ↦ (Kb i).coe_nonneg, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ i
    have hdist := (hKa_lip i).dist_le_mul x₁ (mem_iInter.mp (hr₀_sub hx₁).1.2 i)
      x₂ (mem_iInter.mp (hr₀_sub hx₂).1.2 i)
    have hle := hdist.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j : Fin p ↦ (Ka j : ℝ))
        (fun j _ ↦ (Ka j).coe_nonneg) (Finset.mem_univ i)) dist_nonneg)
    rwa [dist_eq_norm, dist_eq_norm] at hle
  · intro x₁ hx₁ x₂ hx₂ i
    have hdist := (hKb_lip i).dist_le_mul x₁ (mem_iInter.mp (hr₀_sub hx₁).2 i)
      x₂ (mem_iInter.mp (hr₀_sub hx₂).2 i)
    have hle := hdist.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j : Fin p ↦ (Kb j : ℝ))
        (fun j _ ↦ (Kb j).coe_nonneg) (Finset.mem_univ i)) dist_nonneg)
    rwa [Real.dist_eq, dist_eq_norm] at hle

/-- If every constraint normal $a_i$ and offset $b_i$ is locally Lipschitz on
$\mathcal{X} \subseteq \mathbb{R}^n$, and at every $x \in \mathcal{X}$ the polyhedral set $K(x)$
is compact and satisfies Slater's condition, then the analytic center map
$x \mapsto \mathrm{Ac}(K(x))$ is locally Lipschitz on $\mathcal{X}$ and satisfies
$\mathrm{Ac}(K(x)) \in K(x)$ for all $x \in \mathcal{X}$. -/
theorem locallyLipschitzOn_analyticCenter {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i))
    (hb_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    LocallyLipschitzOn 𝒳 (fun x ↦ analyticCenter (fun i ↦ a i x) (fun i ↦ b i x)) ∧
      ∀ x ∈ 𝒳, analyticCenter (fun i ↦ a i x) (fun i ↦ b i x) ∈ paramPolyhedralSet a b x := by
  refine ⟨?_, fun x hx ↦ analyticCenter_mem_polyhedralSet (hcpt x hx) (hslater x hx)⟩
  rw [← forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn]
  intro x₀ hx₀
  simp only [isLocallyLipschitzAtWithin_def, isLipschitzMapOn_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨𝒳, self_mem_nhdsWithin, 0, le_rfl, fun x₁ _ x₂ _ ↦ ?_⟩
    have hzero : analyticCenter (fun i ↦ a i x₁) (fun i ↦ b i x₁) -
        analyticCenter (fun i ↦ a i x₂) (fun i ↦ b i x₂) = 0 :=
      eq_zero_of_forall_inner_eq_zero_of_isCompact (hcpt x₀ hx₀) (hslater x₀ hx₀) fun i ↦
        Fin.elim0 i
    rw [hzero, norm_zero, zero_mul]
  · have hne_fin : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, hr₀_pos, L_a, hLa_nn, L_b, hLb_nn, ha_lip_r₀, hb_lip_r₀⟩ :=
      exists_common_lipschitz_closedBall hx₀ ha_lip hb_lip
    let u₀ : EuclideanSpace ℝ (Fin m) := analyticCenter (fun i ↦ a i x₀) (fun i ↦ b i x₀)
    have hu₀_strict : u₀ ∈ strictPolyhedralSet (fun i ↦ a i x₀) (fun i ↦ b i x₀) :=
      analyticCenter_mem_strictPolyhedralSet (hcpt x₀ hx₀) (hslater x₀ hx₀)
    obtain ⟨α₀, hα₀_pos, hcoerc₀⟩ :=
      exists_pos_norm_sq_le_sum_inner_sq_of_isCompact (hcpt x₀ hx₀) (hslater x₀ hx₀)
    let s₀ : ℝ := Finset.univ.inf' hne_fin (fun i : Fin p ↦ b i x₀ - inner ℝ (a i x₀) u₀)
    have hs₀_pos : 0 < s₀ :=
      (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦
        sub_pos.mpr (mem_strictPolyhedralSet.mp hu₀_strict i)
    let M₀ : ℝ := Finset.univ.sup' hne_fin (fun i : Fin p ↦ b i x₀ - inner ℝ (a i x₀) u₀)
    have hs₀_le_M₀ : s₀ ≤ M₀ :=
      (Finset.inf'_le _ (Finset.mem_univ ⟨0, hp⟩)).trans
        (Finset.le_sup' (fun i : Fin p ↦ b i x₀ - inner ℝ (a i x₀) u₀)
          (Finset.mem_univ ⟨0, hp⟩))
    let A₀ : ℝ := 1 + ∑ i : Fin p, ‖a i x₀‖
    have hA₀_pos : 0 < A₀ := by
      have hnn : 0 ≤ ∑ i : Fin p, ‖a i x₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hA₀_bound : ∀ i : Fin p, ‖a i x₀‖ ≤ A₀ := fun i ↦ by
      have hle : ‖a i x₀‖ ≤ ∑ j : Fin p, ‖a j x₀‖ :=
        Finset.single_le_sum (f := fun j : Fin p ↦ ‖a j x₀‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      linarith
    let r_u : ℝ := s₀ / (4 * A₀)
    have hru_pos : 0 < r_u := div_pos hs₀_pos (by positivity)
    let C₁ : ℝ := L_b + L_a * (‖u₀‖ + r_u) + 1
    let C₂ : ℝ := (p : ℝ) * (2 * A₀ + L_a * r₀) * L_a + 1
    have hC₁_pos : 0 < C₁ := by positivity
    have hC₂_pos : 0 < C₂ := by positivity
    let r_x : ℝ := min r₀ (min ((s₀ / 4) / C₁) ((α₀ / 2) / C₂))
    have hrx_pos : 0 < r_x :=
      lt_min hr₀_pos (lt_min (div_pos (by positivity) hC₁_pos) (div_pos (by positivity) hC₂_pos))
    have hrx_le_r₀ : r_x ≤ r₀ := min_le_left _ _
    have hC₁_rx : C₁ * r_x ≤ s₀ / 4 := by
      have hle : r_x ≤ (s₀ / 4) / C₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hle hC₁_pos.le
      rwa [mul_div_cancel₀ _ hC₁_pos.ne'] at hmul
    have hC₂_rx : C₂ * r_x ≤ α₀ / 2 := by
      have hle : r_x ≤ (α₀ / 2) / C₂ := (min_le_right _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hle hC₂_pos.le
      rwa [mul_div_cancel₀ _ hC₂_pos.ne'] at hmul
    let Sx : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ r_x ∩ 𝒳
    have hx₀_Sx : x₀ ∈ Sx := ⟨Metric.mem_closedBall_self hrx_pos.le, hx₀⟩
    have hSx_sub_r₀ : Sx ⊆ Metric.closedBall x₀ r₀ ∩ 𝒳 := fun x ⟨hcb, hxX⟩ ↦
      ⟨Metric.closedBall_subset_closedBall hrx_le_r₀ hcb, hxX⟩
    let Θ := ↥Sx
    let θ₀ : Θ := ⟨x₀, hx₀_Sx⟩
    let G : Θ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun θ u ↦ logBarrierGrad (fun i ↦ a i θ.1) (fun i ↦ b i θ.1) u
    have hu₀_grad : G θ₀ u₀ = 0 :=
      logBarrierGrad_analyticCenter_eq_zero (hcpt x₀ hx₀) (hslater x₀ hx₀)
    let M : ℝ := M₀ + s₀ / 2
    have hM_pos : 0 < M := by dsimp [M]; linarith [hs₀_pos, hs₀_le_M₀]
    let Amax : ℝ := A₀ + L_a * r₀
    have hAmax_pos : 0 < Amax := by positivity
    have hnorm_a : ∀ θ : Θ, ∀ i : Fin p, ‖a i θ.1‖ ≤ Amax := fun θ i ↦ by
      have htri := norm_le_insert' (a i θ.1) (a i x₀)
      have hlip_i := ha_lip_r₀ θ.1 (hSx_sub_r₀ θ.2) x₀ (hSx_sub_r₀ hx₀_Sx) i
      have hdist : ‖θ.1 - x₀‖ ≤ r₀ :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using θ.2.1 : ‖θ.1 - x₀‖ ≤ r_x).trans
          hrx_le_r₀
      have hmul : L_a * ‖θ.1 - x₀‖ ≤ L_a * r₀ := mul_le_mul_of_nonneg_left hdist hLa_nn
      dsimp [Amax]; linarith [hA₀_bound i]
    have hslack_bounds : ∀ θ : Θ, ∀ u ∈ Metric.closedBall u₀ r_u, ∀ i : Fin p,
        s₀ / 2 ≤ b i θ.1 - inner ℝ (a i θ.1) u ∧ b i θ.1 - inner ℝ (a i θ.1) u ≤ M :=
      fun θ u hu i ↦ by
        have hθ_norm : ‖θ.1 - x₀‖ ≤ r_x := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using θ.2.1
        exact slack_perturbation_bounds hs₀_pos hA₀_pos hLa_nn rfl hC₁_rx hrx_pos
          (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_sup' (fun j : Fin p ↦ b j x₀ - inner ℝ (a j x₀) u₀) (Finset.mem_univ i))
          (hA₀_bound i)
          ((ha_lip_r₀ θ.1 (hSx_sub_r₀ θ.2) x₀ (hSx_sub_r₀ hx₀_Sx) i).trans
            (mul_le_mul_of_nonneg_left hθ_norm hLa_nn))
          ((hb_lip_r₀ θ.1 (hSx_sub_r₀ θ.2) x₀ (hSx_sub_r₀ hx₀_Sx) i).trans
            (mul_le_mul_of_nonneg_left hθ_norm hLb_nn))
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
    have hball_strict : ∀ θ : Θ, ∀ u ∈ Metric.closedBall u₀ r_u,
        u ∈ strictPolyhedralSet (fun i ↦ a i θ.1) (fun i ↦ b i θ.1) := fun θ u hu ↦
      mem_strictPolyhedralSet.mpr fun i ↦
        sub_pos.mp ((half_pos hs₀_pos).trans_le (hslack_bounds θ u hu i).1)
    let σ : ℝ := (α₀ / 2) / M ^ 2
    have hσ_pos : 0 < σ := div_pos (half_pos hα₀_pos) (sq_pos_of_pos hM_pos)
    have hstrong : ∀ θ ∈ Metric.closedBall θ₀ r_x,
        GameTheory.IsStronglyMonotoneOperatorOn (Metric.closedBall u₀ r_u) σ (G θ) :=
      fun θ _ ↦ strong_mono_logBarrierGrad_on_ball hM_pos
        (quad_coercivity_perturbation hp hLa_nn hrx_le_r₀ hA₀_bound
          (fun i ↦ ha_lip_r₀ θ.1 (hSx_sub_r₀ θ.2) x₀ (hSx_sub_r₀ hx₀_Sx) i)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using θ.2.1) hcoerc₀ hC₂_rx hrx_pos)
        (hball_strict θ) (fun u hu i ↦ (hslack_bounds θ u hu i).2)
    let L_u : ℝ := (p : ℝ) * (Amax ^ 2 / (s₀ / 2) ^ 2)
    have hlip_u : ∀ θ ∈ Metric.closedBall θ₀ r_x,
        ∀ u₁ ∈ Metric.closedBall u₀ r_u, ∀ u₂ ∈ Metric.closedBall u₀ r_u,
          ‖G θ u₁ - G θ u₂‖ ≤ L_u * ‖u₁ - u₂‖ := fun θ _ u₁ hu₁ u₂ hu₂ ↦
      lipschitz_u_logBarrierGrad (half_pos hs₀_pos) hAmax_pos.le (hnorm_a θ)
        (fun i ↦ (hslack_bounds θ u₁ hu₁ i).1) (fun i ↦ (hslack_bounds θ u₂ hu₂ i).1)
    let L_θ : ℝ :=
      (p : ℝ) * (Amax * (L_b + L_a * (‖u₀‖ + r_u)) / (s₀ / 2) ^ 2 + L_a / (s₀ / 2))
    have hLθ_nn : 0 ≤ L_θ := by dsimp [L_θ]; positivity
    have hlip_θ : ∀ θ₁ ∈ Metric.closedBall θ₀ r_x, ∀ θ₂ ∈ Metric.closedBall θ₀ r_x,
        ∀ u ∈ Metric.closedBall u₀ r_u, ‖G θ₁ u - G θ₂ u‖ ≤ L_θ * dist θ₁ θ₂ := by
      intro θ₁ _ θ₂ _ u hu
      have hu_norm : ‖u - u₀‖ ≤ r_u := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hu_bound : ‖u‖ ≤ ‖u₀‖ + r_u := by
        have htri := norm_le_insert' u u₀; linarith
      have hd_θ : dist θ₁ θ₂ = ‖θ₁.1 - θ₂.1‖ := dist_eq_norm θ₁.1 θ₂.1
      exact lipschitz_param_logBarrierGrad (half_pos hs₀_pos) hLa_nn hLb_nn
        (by positivity) dist_nonneg hu_bound (hnorm_a θ₁)
        (fun i ↦ by rw [hd_θ]; exact ha_lip_r₀ θ₁.1 (hSx_sub_r₀ θ₁.2) θ₂.1 (hSx_sub_r₀ θ₂.2) i)
        (fun i ↦ by rw [hd_θ]; exact hb_lip_r₀ θ₁.1 (hSx_sub_r₀ θ₁.2) θ₂.1 (hSx_sub_r₀ θ₂.2) i)
        (fun i ↦ (hslack_bounds θ₁ u hu i).1) (fun i ↦ (hslack_bounds θ₂ u hu i).1)
    obtain ⟨δ, hδ_pos, hδ_le, uStar, _, huStar_spec, _, _, huStar_lip⟩ :=
      Optimization.exists_implicit_root_of_stronglyMonotone (G := G) (θ₀ := θ₀) hrx_pos hru_pos
        hσ_pos hLθ_nn hu₀_grad hstrong hlip_u hlip_θ
    let Bδ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ δ ∩ 𝒳
    have hBδ_nhds : Bδ ∈ nhdsWithin x₀ 𝒳 :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ hδ_pos))
        self_mem_nhdsWithin
    refine ⟨Bδ, hBδ_nhds, L_θ / σ, div_nonneg hLθ_nn hσ_pos.le, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    let θ₁ : Θ := ⟨x₁, Metric.closedBall_subset_closedBall hδ_le hx₁.1, hx₁.2⟩
    let θ₂ : Θ := ⟨x₂, Metric.closedBall_subset_closedBall hδ_le hx₂.1, hx₂.2⟩
    have hθ₁_δ : θ₁ ∈ Metric.closedBall θ₀ δ := hx₁.1
    have hθ₂_δ : θ₂ ∈ Metric.closedBall θ₀ δ := hx₂.1
    have h_eq : ∀ θ : Θ, θ ∈ Metric.closedBall θ₀ δ →
        uStar θ = analyticCenter (fun i ↦ a i θ.1) (fun i ↦ b i θ.1) := fun θ hθ ↦ by
      obtain ⟨hu_ball, hu_zero⟩ := huStar_spec θ hθ
      exact (eq_analyticCenter_iff_logBarrierGrad_eq_zero (hcpt θ.1 θ.2.2)
        (hslater θ.1 θ.2.2)).mpr ⟨hball_strict θ (uStar θ) hu_ball, hu_zero⟩
    change ‖analyticCenter (fun i ↦ a i θ₁.1) (fun i ↦ b i θ₁.1) -
      analyticCenter (fun i ↦ a i θ₂.1) (fun i ↦ b i θ₂.1)‖ ≤ _
    rw [← h_eq θ₁ hθ₁_δ, ← h_eq θ₂ hθ₂_δ]
    have hd_θ : dist θ₁ θ₂ = ‖x₁ - x₂‖ := dist_eq_norm x₁ x₂
    have hlip_bound := huStar_lip θ₁ hθ₁_δ θ₂ hθ₂_δ
    rwa [hd_θ] at hlip_bound

/-- Smooth specialization: if $a_i, b_i \in C^2$ on $\mathbb{R}^n$, and at every
$x \in \mathcal{X}$ the polyhedral set $K(x)$ is compact and satisfies Slater's condition, then
$x \mapsto \mathrm{Ac}(K(x))$ is locally Lipschitz on $\mathcal{X}$ and satisfies
$\mathrm{Ac}(K(x)) \in K(x)$ for all $x \in \mathcal{X}$. -/
theorem locallyLipschitzOn_analyticCenter_of_contDiff {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_c2 : ∀ i : Fin p, ContDiff ℝ 2 (a i))
    (hb_c2 : ∀ i : Fin p, ContDiff ℝ 2 (b i))
    (hcpt : ∀ x ∈ 𝒳, IsCompact (polyhedralSet (fun i ↦ a i x) (fun i ↦ b i x)))
    (hslater : ∀ x ∈ 𝒳, HoldsSlaterAt (fun i ↦ a i x) (fun i ↦ b i x)) :
    LocallyLipschitzOn 𝒳 (fun x ↦ analyticCenter (fun i ↦ a i x) (fun i ↦ b i x)) ∧
      ∀ x ∈ 𝒳, analyticCenter (fun i ↦ a i x) (fun i ↦ b i x) ∈ paramPolyhedralSet a b x :=
  locallyLipschitzOn_analyticCenter
    (fun i ↦ ((ha_c2 i).of_le one_le_two).locallyLipschitz.locallyLipschitzOn)
    (fun i ↦ ((hb_c2 i).of_le one_le_two).locallyLipschitz.locallyLipschitzOn)
    hcpt hslater

end ParametricLipschitz

end Papers.arxiv_2508_18530
