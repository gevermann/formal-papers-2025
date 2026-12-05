module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 11", arXiv:2512.15975, https://arxiv.org/abs/2512.15975v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15975.DineshEtal

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Critiques of Okwegye–Ayih–Ali's and Saluja–Jhade's Digital Fixed Point Assertions

This module formalizes Section 4 (`\cite{OAA}`'s assertions) and Section 5 (`\cite{SalJah}`'s
assertion) of Laurence Boxer, *"Remarks on Fixed Point Assertions in Digital Topology, 11"*
(`arXiv:2512.15975v1`), under standard Lean axioms.

## Main declarations

- **Subsection 4.1 (Digital Banach Principle & `[OAA]`'s first assertion)**:
  - Erratum disproofs for the printed strict contraction inequality:
    `not_exists_strict_digitalContraction`,
    `not_exists_strict_digitalContraction_digitalMetricSpace`,
    `const_satisfies_linear_le_not_strict_digitalContraction`.
  - Digital contraction maps and the Digital Banach Contraction Principle:
    `IsDigitalContraction`, `isDigitalContraction_const`,
    `existsUnique_fixedPt_of_isDigitalContraction_complete`,
    `existsUnique_fixedPt_of_isDigitalContraction`.
  - Finite diameter and minimum distinct-point distance:
    `finiteDiam`, `isGreatest_finiteDiam`, `finiteDiam_eq_sSup`, `dist_le_finiteDiam`,
    `finiteDiam_nonneg`, `finiteDiam_eq_diam`, `minDistinctDist`, `isLeast_minDistinctDist`,
    `minDistinctDist_eq_sInf`, `minDistinctDist_le_dist_of_ne`, `minDistinctDist_pos`,
    `minDistinctDist_le_finiteDiam`, `finiteDiam_pos`, `minDistinctDist_div_finiteDiam_pos`,
    `minDistinctDist_div_finiteDiam_le_one`.
  - Finite-space triviality reduction:
    `eq_const_of_dist_le_lt_minDistinctDist_div_finiteDiam`, `oaa31_finite_triviality`.
  - Concrete 2D intended-domain and sharpness witnesses on $\{(0,0), (1,0), (4,0)\} \subseteq
    \mathbb{Z}^2$: `threePointPlaneSet`, `threePointPlaneDMS`, `finiteDiam_threePointPlaneDMS`,
    `minDistinctDist_threePointPlaneDMS`, `threePointPlaneDMS_oaa31_witness`,
    `threePointContraction`, `isKappaContinuous_threePointContraction`,
    `isDigitalContraction_threePointContraction`, `threePointContraction_nonconstant_witness`.
  - Structural critique of `[OAA]`'s first assertion:
    `IsOAA31TripleMap`, `oaa31MaxTerm`, `eq_const_of_forall_oaa31_G1`,
    `oaa31_universal_triviality`, `not_strict_oaa31MaxTerm_of_isFixedPt`,
    `not_forall_strict_oaa31MaxTerm_of_nonpos`, `not_oaa31_full_hypotheses`.
- **Subsection 4.2 (`[OAA]`'s second assertion)**:
  - Two-step inequality and ratio refutation: `IsOAA32TwoStepMap`, `oaa32_ratio_lt_one_iff`,
    `exists_oaa32_params_ratio_ge_one`.
  - Universal vs. existential quantifier analysis and non-uniformly-discrete counterexample
    (reusing `raySuccMap` from `DineshEtal`):
    `comp_self_const_of_forall_isOAA32TwoStepMap`, `oaa32_universal_existsUnique_commonFixedPt`,
    `isDigitalContraction_raySuccMap_no_fixedPt`, `isOAA32TwoStepMap_raySuccMap`,
    `exists_counterexample_oaa32_existential`.
- **Section 5 (`[SalJah]`'s assertion & counterexample on $[0, 1]_{\mathbb{Z}}$)**:
  - Saluja–Jhade contraction predicate: `IsSalJahContraction`.
  - Unit-interval counterexample: `unitIntervalDMS`, `unitIntervalZero`,
    `unitIntervalOne`, `unitIntervalDMS_eq_zero_or_one`, `unitIntervalDMS_finite`,
    `unitIntervalDMS_isUniformlyDiscrete`, `unitIntervalDMS_completeSpace`,
    `unitIntervalDMS_connected`, `unitIntervalFlip`, `isKappaContinuous_unitIntervalFlip`,
    `not_isFixedPt_unitIntervalFlip`, `salJah_counterexample_params_sum_sq`,
    `isSalJahContraction_unitIntervalFlip`, `exists_counterexample_salJah_assertion`,
    `not_forall_salJah_assertion`.

## Source correspondence

- Subsection 4.1 (lines 785–889): `not_exists_strict_digitalContraction`,
  `not_exists_strict_digitalContraction_digitalMetricSpace`,
  `const_satisfies_linear_le_not_strict_digitalContraction`, `IsDigitalContraction`,
  `isDigitalContraction_def`, `isDigitalContraction_iff`,
  `existsUnique_fixedPt_of_isDigitalContraction_complete`,
  `existsUnique_fixedPt_of_isDigitalContraction`, `finiteDiam`, `finiteDiam_def`,
  `isGreatest_finiteDiam`, `finiteDiam_eq_sSup`, `dist_le_finiteDiam`, `finiteDiam_nonneg`,
  `finiteDiam_eq_diam`, `minDistinctDist`, `minDistinctDist_def`, `isLeast_minDistinctDist`,
  `minDistinctDist_eq_sInf`, `minDistinctDist_le_dist_of_ne`, `minDistinctDist_pos`,
  `minDistinctDist_le_finiteDiam`, `finiteDiam_pos`, `minDistinctDist_div_finiteDiam_pos`,
  `minDistinctDist_div_finiteDiam_le_one`, `oaa31_finite_triviality`, `threePointPlaneDMS`,
  `threePointContraction`, `isKappaContinuous_threePointContraction`,
  `threePointContraction_nonconstant_witness`, `IsOAA31TripleMap`, `isOAA31TripleMap_def`,
  `isOAA31TripleMap_iff`, `oaa31MaxTerm`, `oaa31MaxTerm_def`, `oaa31MaxTerm_apply`,
  `eq_const_of_forall_oaa31_G1`, `oaa31_universal_triviality`,
  `not_strict_oaa31MaxTerm_of_isFixedPt`, `not_forall_strict_oaa31MaxTerm_of_nonpos`,
  `not_oaa31_full_hypotheses`.
- Subsection 4.2 (lines 891–940): `IsOAA32TwoStepMap`, `isOAA32TwoStepMap_def`,
  `isOAA32TwoStepMap_iff`, `oaa32_ratio_lt_one_iff`, `exists_oaa32_params_ratio_ge_one`,
  `comp_self_const_of_forall_isOAA32TwoStepMap`, `oaa32_universal_existsUnique_commonFixedPt`,
  `isDigitalContraction_raySuccMap_no_fixedPt`, `isOAA32TwoStepMap_raySuccMap`,
  `exists_counterexample_oaa32_existential`.
- Section 5 (lines 941–1001):
  `IsSalJahContraction`, `isSalJahContraction_def`, `isSalJahContraction_iff`, `unitIntervalDMS`,
  `unitIntervalDMS_def`, `unitIntervalDMS_carrier`, `unitIntervalDMS_adj`, `unitIntervalDMS_dist`,
  `unitIntervalFlip`, `unitIntervalFlip_def`, `unitIntervalFlip_apply_coe`,
  `isKappaContinuous_unitIntervalFlip`, `not_isFixedPt_unitIntervalFlip`,
  `salJah_counterexample_params_sum_sq`, `isSalJahContraction_unitIntervalFlip`,
  `exists_counterexample_salJah_assertion`, `not_forall_salJah_assertion`.

## Formalization Notes

- Subsection 4.1 (`arXiv:2512.15975v1`, lines 788–796): the definition of a digital contraction map
  is printed with strict inequality $d(fx, fy) < \alpha \, d(x, y)$ for all $x, y \in X$. Evaluating
  at $x = y$ yields $0 < 0$, so no self-map on any nonempty metric space or `DigitalMetricSpace`
  satisfies the strict inequality (`not_exists_strict_digitalContraction`,
  `not_exists_strict_digitalContraction_digitalMetricSpace`), whereas the cited definition in Ege
  and Karaca (`[EgeKaraca-Ban]`) and the proof on line 873 (which deduces that a map satisfying
  $d(Gx, Gy) \le a \, d(x, y)$ with $0 \le a < 1$ is a digital contraction map; cf.
  `const_satisfies_linear_le_not_strict_digitalContraction`) use the non-strict inequality
  $d(fx, fy) \le \alpha \, d(x, y)$, formalized in `IsDigitalContraction`.
-/

@[expose] public section

namespace Papers.arxiv_2512_15975

/-! ### 1. Digital Contraction Maps and the Digital Banach Contraction Principle -/

/-- No self-map on a nonempty pseudometric space satisfies the strict inequality
$d(f(x), f(y)) < \alpha \, d(x, y)$ for all $x, y \in X$, since $x = y$ forces $0 < 0$. -/
theorem not_exists_strict_digitalContraction {X : Type*} [PseudoMetricSpace X] [Nonempty X] :
    ¬ ∃ (f : X → X) (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) < α * dist x y := by
  rintro ⟨f, α, _, _, hstrict⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h0 := hstrict x₀ x₀
  simp only [dist_self, mul_zero, lt_self_iff_false] at h0

/-- On every `DigitalMetricSpace`, no self-map satisfies the strict inequality
$d(f(x), f(y)) < \alpha \, d(x, y)$ for all $x, y \in X$. -/
theorem not_exists_strict_digitalContraction_digitalMetricSpace {n : ℕ}
    (X : DigitalMetricSpace n) :
    ¬ ∃ (f : X → X) (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) < α * dist x y :=
  not_exists_strict_digitalContraction

/-- On $[0, 1]_{\mathbb{Z}}$ with the standard Manhattan metric, a constant self-map satisfies the
non-strict linear bound $d(f(x), f(y)) \le 0 \cdot d(x, y)$ for all $x, y$ yet fails the strict
inequality $d(f(x), f(y)) < \alpha \, d(x, y)$ for every $\alpha \in [0, 1)$. -/
theorem const_satisfies_linear_le_not_strict_digitalContraction :
    let X : DigitalMetricSpace 1 :=
      manhattanDigitalMetricSpace (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one)
    ∃ (f : X → X),
      (∀ x y : X, dist (f x) (f y) ≤ 0 * dist x y) ∧
        ¬ ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) < α * dist x y := by
  intro X; obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨fun _ ↦ x₀, fun _ _ ↦ by simp, fun ⟨α, hα0, hα1, hstrict⟩ ↦ ?_⟩
  exact not_exists_strict_digitalContraction ⟨fun _ : X ↦ x₀, α, hα0, hα1, hstrict⟩

/-- A self-map $f : X \to X$ on a (pseudo)metric space is a *digital contraction map* if there
exists $\alpha \in [0, 1)$ such that $d(f(x), f(y)) \le \alpha \, d(x, y)$ for all $x, y \in X$. -/
def IsDigitalContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y

lemma isDigitalContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsDigitalContraction f =
      (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) := rfl

@[simp, grind =] lemma isDigitalContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y := Iff.rfl

/-- Every constant self-map on a pseudometric space is a digital contraction map (with
contraction factor $\alpha = 0$). -/
theorem isDigitalContraction_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    IsDigitalContraction (fun _ : X ↦ c) :=
  ⟨0, le_rfl, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Banach contraction principle for `IsDigitalContraction` on any nonempty complete metric space:
every digital contraction map admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_isDigitalContraction_complete {X : Type*} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] {f : X → X} (hf : IsDigitalContraction f) :
    ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨α, hα0, hα1, hdist⟩ := isDigitalContraction_iff.mp hf
  let K : NNReal := ⟨α, hα0⟩
  have hK1 : K < 1 := by exact_mod_cast hα1
  have hc : ContractingWith K f := ⟨hK1, LipschitzWith.of_dist_le_mul hdist⟩
  exact ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun y hy ↦ hc.fixedPoint_unique hy⟩

/-- Digital Banach contraction principle: on a uniformly discrete `DigitalMetricSpace`, every
digital contraction map $f : X \to X$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_isDigitalContraction {n : ℕ}
    (X : DigitalMetricSpace n) (hd : IsUniformlyDiscrete X) {f : X → X}
    (hf : IsDigitalContraction f) :
    ∃! x : X, Function.IsFixedPt f x := by
  have _ : CompleteSpace X := hd.completeSpace
  exact existsUnique_fixedPt_of_isDigitalContraction_complete hf

/-! ### 2. Finite Diameter, Minimum Distinct Separation, and Finite Triviality Reduction -/

/-- Diameter of a nonempty finite metric space $(X, d)$, defined as the maximum of
$\{d(x, y) \mid x, y \in X\}$. -/
noncomputable def finiteDiam (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] : ℝ :=
  let hfin : {r : ℝ | ∃ x y : X, dist x y = r}.Finite :=
    (Set.finite_range fun p : X × X ↦ dist p.1 p.2).subset fun _ ⟨x, y, hr⟩ ↦ ⟨(x, y), hr⟩
  hfin.toFinset.max' (by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact hfin.toFinset_nonempty.mpr ⟨dist x₀ x₀, x₀, x₀, rfl⟩)

lemma finiteDiam_def (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] :
    finiteDiam X =
      let hfin : {r : ℝ | ∃ x y : X, dist x y = r}.Finite :=
        (Set.finite_range fun p : X × X ↦ dist p.1 p.2).subset fun _ ⟨x, y, hr⟩ ↦ ⟨(x, y), hr⟩
      hfin.toFinset.max' (by
        obtain ⟨x₀⟩ := ‹Nonempty X›
        exact hfin.toFinset_nonempty.mpr ⟨dist x₀ x₀, x₀, x₀, rfl⟩) := rfl

/-- In a nonempty finite metric space $X$, `finiteDiam X` is the greatest element of
$\{d(x, y) \mid x, y \in X\}$. -/
theorem isGreatest_finiteDiam (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] :
    IsGreatest {r : ℝ | ∃ x y : X, dist x y = r} (finiteDiam X) := by
  dsimp only [finiteDiam]
  exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.max'_mem _ _),
    fun r hr ↦ Finset.le_max' _ r ((Set.Finite.mem_toFinset _).mpr hr)⟩

/-- `finiteDiam X` coincides with `sSup {r : ℝ | ∃ x y : X, dist x y = r}`. -/
theorem finiteDiam_eq_sSup (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] :
    finiteDiam X = sSup {r : ℝ | ∃ x y : X, dist x y = r} :=
  (isGreatest_finiteDiam X).csSup_eq.symm

/-- Every pairwise distance in a nonempty finite metric space is bounded above by `finiteDiam X`. -/
theorem dist_le_finiteDiam {X : Type*} [MetricSpace X] [Finite X] [Nonempty X] (x y : X) :
    dist x y ≤ finiteDiam X :=
  (isGreatest_finiteDiam X).2 ⟨x, y, rfl⟩

/-- Nonnegativity of `finiteDiam X`. -/
theorem finiteDiam_nonneg (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] :
    0 ≤ finiteDiam X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  exact dist_nonneg.trans (dist_le_finiteDiam x₀ x₀)

/-- `finiteDiam X` agrees with `Metric.diam (Set.univ : Set X)`. -/
theorem finiteDiam_eq_diam (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] :
    finiteDiam X = Metric.diam (Set.univ : Set X) := by
  apply le_antisymm
  · obtain ⟨⟨x, y, hxy⟩, _⟩ := isGreatest_finiteDiam X; rw [← hxy]
    exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
  · exact Metric.diam_le_of_forall_dist_le (finiteDiam_nonneg X)
      fun x _ y _ ↦ dist_le_finiteDiam x y

/-- Minimum distance between distinct points of a nontrivial finite metric space $(X, d)$,
defined as the minimum of $\{d(u, v) \mid u, v \in X,\, u \neq v\}$. -/
noncomputable def minDistinctDist (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] : ℝ :=
  let hfin : {r : ℝ | ∃ u v : X, u ≠ v ∧ dist u v = r}.Finite :=
    (Set.finite_range fun p : X × X ↦ dist p.1 p.2).subset fun _ ⟨u, v, _, hr⟩ ↦ ⟨(u, v), hr⟩
  hfin.toFinset.min' (by
    obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne X
    exact hfin.toFinset_nonempty.mpr ⟨dist u₀ v₀, u₀, v₀, huv₀, rfl⟩)

lemma minDistinctDist_def (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    minDistinctDist X =
      let hfin : {r : ℝ | ∃ u v : X, u ≠ v ∧ dist u v = r}.Finite :=
        (Set.finite_range fun p : X × X ↦ dist p.1 p.2).subset fun _ ⟨u, v, _, hr⟩ ↦ ⟨(u, v), hr⟩
      hfin.toFinset.min' (by
        obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne X
        exact hfin.toFinset_nonempty.mpr ⟨dist u₀ v₀, u₀, v₀, huv₀, rfl⟩) := rfl

/-- In a nontrivial finite metric space $X$, `minDistinctDist X` is the least element of
$\{d(u, v) \mid u, v \in X,\, u \neq v\}$. -/
theorem isLeast_minDistinctDist (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    IsLeast {r : ℝ | ∃ u v : X, u ≠ v ∧ dist u v = r} (minDistinctDist X) := by
  dsimp only [minDistinctDist]
  exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ _),
    fun r hr ↦ Finset.min'_le _ r ((Set.Finite.mem_toFinset _).mpr hr)⟩

/-- `minDistinctDist X` coincides with `sInf {r : ℝ | ∃ u v : X, u ≠ v ∧ dist u v = r}`. -/
theorem minDistinctDist_eq_sInf (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    minDistinctDist X = sInf {r : ℝ | ∃ u v : X, u ≠ v ∧ dist u v = r} :=
  (isLeast_minDistinctDist X).csInf_eq.symm

/-- Distinct points $u \neq v$ in a nontrivial finite metric space satisfy
`minDistinctDist X ≤ dist u v`. -/
theorem minDistinctDist_le_dist_of_ne {X : Type*} [MetricSpace X] [Finite X] [Nontrivial X]
    {u v : X} (huv : u ≠ v) : minDistinctDist X ≤ dist u v :=
  (isLeast_minDistinctDist X).2 ⟨u, v, huv, rfl⟩

/-- Strict positivity of `minDistinctDist X` on any nontrivial finite metric space. -/
theorem minDistinctDist_pos (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    0 < minDistinctDist X := by
  obtain ⟨⟨u, v, huv, hdist⟩, _⟩ := isLeast_minDistinctDist X
  exact hdist ▸ dist_pos.mpr huv

/-- On a nontrivial finite metric space, `minDistinctDist X ≤ finiteDiam X`. -/
theorem minDistinctDist_le_finiteDiam (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    minDistinctDist X ≤ finiteDiam X := by
  obtain ⟨⟨u, v, _, hdist⟩, _⟩ := isLeast_minDistinctDist X
  exact hdist ▸ dist_le_finiteDiam u v

/-- Strict positivity of `finiteDiam X` on any nontrivial finite metric space. -/
theorem finiteDiam_pos (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    0 < finiteDiam X :=
  (minDistinctDist_pos X).trans_le (minDistinctDist_le_finiteDiam X)

/-- The critical contraction ratio `minDistinctDist X / finiteDiam X` is strictly positive. -/
theorem minDistinctDist_div_finiteDiam_pos (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] :
    0 < minDistinctDist X / finiteDiam X :=
  div_pos (minDistinctDist_pos X) (finiteDiam_pos X)

/-- The critical contraction ratio `minDistinctDist X / finiteDiam X` is at most $1$. -/
theorem minDistinctDist_div_finiteDiam_le_one (X : Type*) [MetricSpace X] [Finite X]
    [Nontrivial X] : minDistinctDist X / finiteDiam X ≤ 1 :=
  (div_le_one (finiteDiam_pos X)).mpr (minDistinctDist_le_finiteDiam X)

/-- Any self-map $G : X \to X$ on a nontrivial finite metric space satisfying
$d(G(x), G(y)) \le a \, d(x, y)$ with $a < \mathrm{minDistinctDist}(X) / \mathrm{finiteDiam}(X)$
is constant. -/
theorem eq_const_of_dist_le_lt_minDistinctDist_div_finiteDiam {X : Type*} [MetricSpace X]
    [Finite X] [Nontrivial X] {G : X → X} {a : ℝ}
    (ha : a < minDistinctDist X / finiteDiam X)
    (hG : ∀ x y : X, dist (G x) (G y) ≤ a * dist x y) (x y : X) :
    G x = G y := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hlt : dist (G x) (G y) < minDistinctDist X :=
      calc
        dist (G x) (G y) ≤ a * dist x y := hG x y
        _ < (minDistinctDist X / finiteDiam X) * dist x y :=
          mul_lt_mul_of_pos_right ha (dist_pos.mpr hxy)
        _ = minDistinctDist X * (dist x y / finiteDiam X) := by ring
        _ ≤ minDistinctDist X * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (finiteDiam_pos X)).mpr (dist_le_finiteDiam x y))
            (minDistinctDist_pos X).le
        _ = minDistinctDist X := mul_one _
    by_contra hne
    exact not_le_of_gt hlt (minDistinctDist_le_dist_of_ne hne)

/-- Finite-space reduction of Okwegye–Ayih–Ali's first assertion: on a nontrivial finite
`DigitalMetricSpace`, if $G, P : X \to X$ satisfy $d(G(x), G(y)) \le a \, d(x, y)$ and
$d(P(x), P(y)) \le a \, d(x, y)$ for some $0 \le a < \mathrm{minDistinctDist}(X) /
\mathrm{finiteDiam}(X)$, then $G$ and $P$ each have a unique fixed point, $G$ and $P$ are constant
functions, and if $G$ and $P$ commute then $G = P$ are equal constant functions sharing a unique
common fixed point. -/
theorem oaa31_finite_triviality {n : ℕ} (X : DigitalMetricSpace n) [Finite X] [Nontrivial X]
    {G P : X → X} {a : ℝ} (ha0 : 0 ≤ a) (ha : a < minDistinctDist X / finiteDiam X)
    (hG : ∀ x y : X, dist (G x) (G y) ≤ a * dist x y)
    (hP : ∀ x y : X, dist (P x) (P y) ≤ a * dist x y) :
    ((∃! uG : X, Function.IsFixedPt G uG) ∧ (∃! uP : X, Function.IsFixedPt P uP)) ∧
      ((∀ x y : X, G x = G y) ∧ (∀ x y : X, P x = P y)) ∧
      (Function.Commute G P →
        G = P ∧ (∀ x y : X, G x = G y) ∧
          ∃! u : X, Function.IsFixedPt G u ∧ Function.IsFixedPt P u) := by
  have ha1 : a < 1 := ha.trans_le (minDistinctDist_div_finiteDiam_le_one X)
  have hd : IsUniformlyDiscrete X := isUniformlyDiscrete_of_finite X
  have huG : ∃! uG : X, Function.IsFixedPt G uG :=
    existsUnique_fixedPt_of_isDigitalContraction X hd ⟨a, ha0, ha1, hG⟩
  have huP : ∃! uP : X, Function.IsFixedPt P uP :=
    existsUnique_fixedPt_of_isDigitalContraction X hd ⟨a, ha0, ha1, hP⟩
  have hGconst : ∀ x y : X, G x = G y :=
    eq_const_of_dist_le_lt_minDistinctDist_div_finiteDiam ha hG
  have hPconst : ∀ x y : X, P x = P y :=
    eq_const_of_dist_le_lt_minDistinctDist_div_finiteDiam ha hP
  refine ⟨⟨huG, huP⟩, ⟨hGconst, hPconst⟩, fun hcomm ↦ ?_⟩
  obtain ⟨uG, hGuG, hGuG_uniq⟩ := huG
  obtain ⟨uP, hPuP, _⟩ := huP
  have huG_eq_uP : uG = uP :=
    calc
      uG = G uG := hGuG.symm
      _ = G (P uG) := hGconst uG (P uG)
      _ = P (G uG) := hcomm uG
      _ = P uP := hPconst (G uG) uP
      _ = uP := hPuP
  have hGP : G = P := funext fun x ↦
    calc
      G x = G uG := hGconst x uG
      _ = uP := hGuG.trans huG_eq_uP
      _ = P x := hPuP.symm.trans (hPconst uP x)
  exact ⟨hGP, hGconst, uG, ⟨hGuG, hGP ▸ hGuG⟩, fun y hy ↦ hGuG_uniq y hy.1⟩

/-! ### 3. Concrete 2D Intended-Domain and Sharpness Witnesses -/

/-- Three-point subset $\{(0, 0), (1, 0), (4, 0)\} \subseteq \mathbb{Z}^2$. -/
def threePointPlaneSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![4, 0]}

lemma threePointPlaneSet_def :
    threePointPlaneSet = ({![0, 0], ![1, 0], ![4, 0]} : Set (Fin 2 → ℤ)) := rfl

@[simp, grind =] lemma mem_threePointPlaneSet_iff {x : Fin 2 → ℤ} :
    x ∈ threePointPlaneSet ↔ x = ![0, 0] ∨ x = ![1, 0] ∨ x = ![4, 0] := by
  simp [threePointPlaneSet]

/-- Concrete 2D finite `DigitalMetricSpace` on $\{(0, 0), (1, 0), (4, 0)\} \subseteq \mathbb{Z}^2$
equipped with $c_1$-adjacency and the Manhattan ($\ell_1$) metric. -/
noncomputable def threePointPlaneDMS : DigitalMetricSpace 2 :=
  manhattanDigitalMetricSpace
    (SimpleGraph.cuDigitalImage 2 1 (by decide) threePointPlaneSet ⟨![0, 0], by simp⟩)

lemma threePointPlaneDMS_def : threePointPlaneDMS = manhattanDigitalMetricSpace
    (SimpleGraph.cuDigitalImage 2 1 (by decide) threePointPlaneSet ⟨![0, 0], by simp⟩) := rfl

@[simp, grind =] lemma threePointPlaneDMS_carrier :
    threePointPlaneDMS.carrier = threePointPlaneSet := rfl

/-- The point $(0, 0)$ in `threePointPlaneDMS`. -/
def threePointZero : threePointPlaneDMS := ⟨![0, 0], by simp⟩

/-- The point $(1, 0)$ in `threePointPlaneDMS`. -/
def threePointOne : threePointPlaneDMS := ⟨![1, 0], by simp⟩

/-- The point $(4, 0)$ in `threePointPlaneDMS`. -/
def threePointFour : threePointPlaneDMS := ⟨![4, 0], by simp⟩

private lemma threePointPlaneDMS_cases (x : threePointPlaneDMS) :
    x = threePointZero ∨ x = threePointOne ∨ x = threePointFour := by
  rcases mem_threePointPlaneSet_iff.mp x.2 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma threePointPlaneDMS_ne :
    threePointZero ≠ threePointOne ∧ threePointZero ≠ threePointFour ∧
      threePointOne ≠ threePointFour := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have h0 := congrFun (congrArg Subtype.val h) 0
      simp [threePointZero, threePointOne, threePointFour] at h0

instance instFiniteThreePointPlaneDMS : Finite threePointPlaneDMS := by
  change Finite threePointPlaneSet
  have hfin : threePointPlaneSet.Finite := by
    rw [threePointPlaneSet_def]
    exact ((Set.finite_singleton _).insert _).insert _
  exact hfin.to_subtype

instance instNontrivialThreePointPlaneDMS : Nontrivial threePointPlaneDMS :=
  ⟨⟨threePointZero, threePointOne, threePointPlaneDMS_ne.1⟩⟩

private lemma threePointPlaneDMS_dists :
    dist threePointZero threePointOne = 1 ∧
      dist threePointZero threePointFour = 4 ∧
      dist threePointOne threePointFour = 3 := by
  have hd : ∀ x y : threePointPlaneDMS, dist x y = |(x.1 0 - y.1 0 : ℝ)| + |(x.1 1 - y.1 1 : ℝ)| :=
    fun x y ↦ (manhattanDigitalMetricSpace_dist _ x y).trans (Fin.sum_univ_two _)
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hd]; norm_num [threePointZero, threePointOne, threePointFour]

/-- `threePointPlaneDMS` has diameter $4$. -/
theorem finiteDiam_threePointPlaneDMS : finiteDiam threePointPlaneDMS = 4 := by
  obtain ⟨hd01, hd04, hd14⟩ := threePointPlaneDMS_dists
  apply le_antisymm
  · obtain ⟨⟨x, y, hxy⟩, _⟩ := isGreatest_finiteDiam threePointPlaneDMS; rw [← hxy]
    rcases threePointPlaneDMS_cases x with rfl | rfl | rfl <;>
      rcases threePointPlaneDMS_cases y with rfl | rfl | rfl <;>
      simp only [dist_self, hd01, hd04, hd14, dist_comm threePointOne threePointZero,
        dist_comm threePointFour threePointZero, dist_comm threePointFour threePointOne] <;>
      norm_num
  · exact hd04 ▸ dist_le_finiteDiam threePointZero threePointFour

/-- `threePointPlaneDMS` has minimum distinct-point separation $1$. -/
theorem minDistinctDist_threePointPlaneDMS : minDistinctDist threePointPlaneDMS = 1 := by
  obtain ⟨hd01, hd04, hd14⟩ := threePointPlaneDMS_dists
  apply le_antisymm
  · exact hd01 ▸ minDistinctDist_le_dist_of_ne threePointPlaneDMS_ne.1
  · obtain ⟨⟨u, v, huv, hdist⟩, _⟩ := isLeast_minDistinctDist threePointPlaneDMS; rw [← hdist]
    rcases threePointPlaneDMS_cases u with rfl | rfl | rfl <;>
      rcases threePointPlaneDMS_cases v with rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · linarith
    · linarith
    · rw [dist_comm]; linarith
    · exact False.elim (huv rfl)
    · linarith
    · rw [dist_comm]; linarith
    · rw [dist_comm]; linarith
    · exact False.elim (huv rfl)

/-- Non-degenerate 2D witness inhabiting the hypotheses of `oaa31_finite_triviality` on
`threePointPlaneDMS` ($\mathrm{minDistinctDist} = 1$, $\mathrm{finiteDiam} = 4$) with
$a = 1 / 8 < 1 / 4$. -/
theorem threePointPlaneDMS_oaa31_witness :
    ∃ (G P : threePointPlaneDMS → threePointPlaneDMS) (a : ℝ),
      0 ≤ a ∧ a < minDistinctDist threePointPlaneDMS / finiteDiam threePointPlaneDMS ∧
      (∀ x y, dist (G x) (G y) ≤ a * dist x y) ∧
      (∀ x y, dist (P x) (P y) ≤ a * dist x y) ∧
      Function.Commute G P ∧ G = P ∧
      ∃! u : threePointPlaneDMS, Function.IsFixedPt G u ∧ Function.IsFixedPt P u := by
  let G : threePointPlaneDMS → threePointPlaneDMS := fun _ ↦ threePointOne
  have ha0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have ha : (1 / 8 : ℝ) <
      minDistinctDist threePointPlaneDMS / finiteDiam threePointPlaneDMS := by
    rw [minDistinctDist_threePointPlaneDMS, finiteDiam_threePointPlaneDMS]; norm_num
  have hG : ∀ x y : threePointPlaneDMS, dist (G x) (G y) ≤ (1 / 8) * dist x y := fun x y ↦ by
    simp only [G, dist_self]; positivity
  obtain ⟨_, _, hcomm_imp⟩ := oaa31_finite_triviality threePointPlaneDMS ha0 ha hG hG
  obtain ⟨hGP, _, hu⟩ := hcomm_imp (Function.Commute.refl G)
  exact ⟨G, G, 1 / 8, ha0, ha, hG, hG, Function.Commute.refl G, hGP, hu⟩

/-- Non-constant contraction map on `threePointPlaneDMS` sending $(0, 0) \mapsto (0, 0)$,
$(1, 0) \mapsto (0, 0)$, and $(4, 0) \mapsto (1, 0)$. -/
def threePointContraction (x : threePointPlaneDMS) : threePointPlaneDMS :=
  if x.1 0 = 4 then threePointOne else threePointZero

lemma threePointContraction_def (x : threePointPlaneDMS) :
    threePointContraction x = if x.1 0 = 4 then threePointOne else threePointZero := rfl

private lemma threePointContraction_eval :
    threePointContraction threePointZero = threePointZero ∧
      threePointContraction threePointOne = threePointZero ∧
      threePointContraction threePointFour = threePointOne := by
  refine ⟨?_, ?_, ?_⟩
  · rw [threePointContraction_def]; have h0 : threePointZero.1 0 = 0 := rfl; rw [h0]; simp
  · rw [threePointContraction_def]; have h1 : threePointOne.1 0 = 1 := rfl; rw [h1]; simp
  · rw [threePointContraction_def]; have h4 : threePointFour.1 0 = 4 := rfl; rw [h4]; simp

/-- `threePointContraction` is $c_1$-continuous on `threePointPlaneDMS`. -/
theorem isKappaContinuous_threePointContraction :
    IsKappaContinuous threePointPlaneDMS.adj threePointPlaneDMS.adj threePointContraction := by
  obtain ⟨hf0, hf1, _⟩ := threePointContraction_eval
  refine isKappaContinuous_iff_adjOrEq.mpr fun x y hadj ↦ ?_
  have hnot4 : ∀ z : threePointPlaneDMS,
      threePointPlaneDMS.adj.Adj z threePointFour → False := fun z hz ↦ by
    change (Combinatorics.Grid.cuAdjGraph 2 1).Adj z.1 threePointFour.1 at hz
    rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff] at hz
    rcases threePointPlaneDMS_cases z with rfl | rfl | rfl
    · have := hz.2.2 0 (by decide); simp [threePointZero, threePointFour] at this
    · have := hz.2.2 0 (by decide); simp [threePointOne, threePointFour] at this
    · exact hz.1 rfl
  rcases threePointPlaneDMS_cases x with rfl | rfl | rfl <;>
    rcases threePointPlaneDMS_cases y with rfl | rfl | rfl
  · exact SimpleGraph.adjOrEq_refl _ _
  · rw [hf0, hf1]; exact SimpleGraph.adjOrEq_refl _ _
  · exact False.elim (hnot4 _ hadj)
  · rw [hf1, hf0]; exact SimpleGraph.adjOrEq_refl _ _
  · exact SimpleGraph.adjOrEq_refl _ _
  · exact False.elim (hnot4 _ hadj)
  · exact False.elim (hnot4 _ hadj.symm)
  · exact False.elim (hnot4 _ hadj.symm)
  · exact SimpleGraph.adjOrEq_refl _ _

/-- `threePointContraction` satisfies $d(f(x), f(y)) \le \frac{1}{3} \, d(x, y)$ for all $x, y$,
hence is a genuine non-constant `IsDigitalContraction` on `threePointPlaneDMS`. -/
theorem isDigitalContraction_threePointContraction :
    IsDigitalContraction threePointContraction ∧
      ∀ x y : threePointPlaneDMS,
        dist (threePointContraction x) (threePointContraction y) ≤ (1 / 3) * dist x y := by
  obtain ⟨hd01, hd04, hd14⟩ := threePointPlaneDMS_dists
  obtain ⟨hf0, hf1, hf4⟩ := threePointContraction_eval
  have hbound : ∀ x y : threePointPlaneDMS,
      dist (threePointContraction x) (threePointContraction y) ≤ (1 / 3) * dist x y := by
    intro x y
    rcases threePointPlaneDMS_cases x with rfl | rfl | rfl <;>
      rcases threePointPlaneDMS_cases y with rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf4, dist_self, hd01, hd04, hd14,
        dist_comm threePointOne threePointZero, dist_comm threePointFour threePointZero,
        dist_comm threePointFour threePointOne] <;>
      norm_num
  exact ⟨⟨1 / 3, by norm_num, by norm_num, hbound⟩, hbound⟩

/-- Sharpness of the ratio threshold $\mathrm{minDistinctDist}(X) / \mathrm{finiteDiam}(X)$ in
`oaa31_finite_triviality`: on `threePointPlaneDMS`, `threePointContraction` is $c_1$-continuous,
commutes with itself, is a digital contraction with factor $\alpha = 1 / 3 > 1 / 4 =
\mathrm{minDistinctDist} / \mathrm{finiteDiam}$, and has a unique fixed point, yet is *not*
constant. -/
theorem threePointContraction_nonconstant_witness :
    IsDigitalContraction threePointContraction ∧
      IsKappaContinuous threePointPlaneDMS.adj threePointPlaneDMS.adj threePointContraction ∧
      (∃! u : threePointPlaneDMS, Function.IsFixedPt threePointContraction u) ∧
      minDistinctDist threePointPlaneDMS / finiteDiam threePointPlaneDMS < 1 / 3 ∧
      (∀ x y : threePointPlaneDMS,
        dist (threePointContraction x) (threePointContraction y) ≤ (1 / 3) * dist x y) ∧
      ∃ x y : threePointPlaneDMS, threePointContraction x ≠ threePointContraction y := by
  obtain ⟨hcontr, hbound⟩ := isDigitalContraction_threePointContraction
  obtain ⟨hf0, _, hf4⟩ := threePointContraction_eval
  refine ⟨hcontr, isKappaContinuous_threePointContraction,
    existsUnique_fixedPt_of_isDigitalContraction threePointPlaneDMS
      (isUniformlyDiscrete_of_finite _) hcontr,
    by rw [minDistinctDist_threePointPlaneDMS, finiteDiam_threePointPlaneDMS]; norm_num,
    hbound, threePointZero, threePointFour, ?_⟩
  rw [hf0, hf4]; exact threePointPlaneDMS_ne.1

/-! ### 4. Structural Critique of Okwegye–Ayih–Ali's First Assertion -/

/-- The three non-strict distance inequalities $(G_1)$–$(G_3)$ from Okwegye–Ayih–Ali's first
assertion with non-negative parameters $a, b, c$. -/
def IsOAA31TripleMap {X : Type*} [Dist X] (a b c : ℝ) (G : X → X) : Prop :=
  ∀ x y : X,
    dist (G x) (G y) ≤ a * dist x y ∧
      dist (G x) (G y) ≤ b * (dist x (G x) + dist y (G y)) ∧
      dist (G x) (G y) ≤ c * (dist x (G y) + dist y (G x))

lemma isOAA31TripleMap_def {X : Type*} [Dist X] (a b c : ℝ) (G : X → X) :
    IsOAA31TripleMap a b c G = (∀ x y : X,
      dist (G x) (G y) ≤ a * dist x y ∧
        dist (G x) (G y) ≤ b * (dist x (G x) + dist y (G y)) ∧
        dist (G x) (G y) ≤ c * (dist x (G y) + dist y (G x))) := rfl

@[simp, grind =] lemma isOAA31TripleMap_iff {X : Type*} [Dist X] {a b c : ℝ} {G : X → X} :
    IsOAA31TripleMap a b c G ↔ ∀ x y : X,
      dist (G x) (G y) ≤ a * dist x y ∧
        dist (G x) (G y) ≤ b * (dist x (G x) + dist y (G y)) ∧
        dist (G x) (G y) ≤ c * (dist x (G y) + dist y (G x)) := Iff.rfl

/-- The three-term maximum $\max\{d(x, y), \frac{d(x, Gx) + d(y, Gy)}{2},
\frac{d(x, Gy) + d(y, Gx)}{2}\}$ from Okwegye–Ayih–Ali's first assertion. -/
noncomputable def oaa31MaxTerm {X : Type*} [Dist X] (G : X → X) (x y : X) : ℝ :=
  max (dist x y)
    (max ((dist x (G x) + dist y (G y)) / 2) ((dist x (G y) + dist y (G x)) / 2))

lemma oaa31MaxTerm_def {X : Type*} [Dist X] (G : X → X) (x y : X) :
    oaa31MaxTerm G x y = max (dist x y)
      (max ((dist x (G x) + dist y (G y)) / 2) ((dist x (G y) + dist y (G x)) / 2)) := rfl

@[simp, grind =] lemma oaa31MaxTerm_apply {X : Type*} [Dist X] (G : X → X) (x y : X) :
    oaa31MaxTerm G x y = max (dist x y)
      (max ((dist x (G x) + dist y (G y)) / 2) ((dist x (G y) + dist y (G x)) / 2)) := rfl

/-- If $G : X \to X$ on any metric space satisfies $d(G(x), G(y)) \le a \, d(x, y)$ universally for
all $a, b, c \ge 0$ with $a + b + c < 1$, specializing to $a = b = c = 0$ immediately forces $G$ to
be constant. -/
theorem eq_const_of_forall_oaa31_G1 {X : Type*} [MetricSpace X] {G : X → X}
    (hG : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 →
      ∀ x y : X, dist (G x) (G y) ≤ a * dist x y) (x y : X) :
    G x = G y := by
  have h0 := hG 0 0 0 le_rfl le_rfl le_rfl (by norm_num) x y
  rw [zero_mul] at h0; exact dist_le_zero.mp h0

/-- Under the literal universal quantification over $a, b, c \ge 0$ with $a + b + c < 1$ in
Okwegye–Ayih–Ali's first assertion, $G$ and $P$ are already forced to be constant on any nonempty
metric space, and if they commute then $G = P$ share a unique common fixed point. -/
theorem oaa31_universal_triviality {X : Type*} [MetricSpace X] [Nonempty X] {G P : X → X}
    (hG : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → IsOAA31TripleMap a b c G)
    (hP : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → IsOAA31TripleMap a b c P) :
    (∀ x y : X, G x = G y) ∧ (∀ x y : X, P x = P y) ∧
      (Function.Commute G P →
        G = P ∧ ∃! u : X, Function.IsFixedPt G u ∧ Function.IsFixedPt P u) := by
  have hGc : ∀ x y : X, G x = G y :=
    eq_const_of_forall_oaa31_G1 (fun a b c ha hb hc habc x y ↦ (hG a b c ha hb hc habc x y).1)
  have hPc : ∀ x y : X, P x = P y :=
    eq_const_of_forall_oaa31_G1 (fun a b c ha hb hc habc x y ↦ (hP a b c ha hb hc habc x y).1)
  refine ⟨hGc, hPc, fun hcomm ↦ ?_⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let u : X := G x₀
  have hGu : Function.IsFixedPt G u := hGc u x₀
  have hGP : G = P := funext fun x ↦ (hGc x (P x₀)).trans ((hcomm x₀).trans (hPc (G x₀) x))
  exact ⟨hGP, u, ⟨hGu, hGP ▸ hGu⟩, fun y hy ↦ hy.1.symm.trans (hGc y x₀)⟩

/-- Whenever $G : X \to X$ admits a fixed point $u$, the strict inequality
$d(G(x), G(y)) < \beta \cdot \mathrm{oaa31MaxTerm}(G, x, y)$ fails at $x = y = u$ for *every*
$\beta \in \mathbb{R}$. -/
theorem not_strict_oaa31MaxTerm_of_isFixedPt {X : Type*} [PseudoMetricSpace X] {G : X → X}
    {u : X} (hu : Function.IsFixedPt G u) (β : ℝ) :
    ¬ ∀ x y : X, dist (G x) (G y) < β * oaa31MaxTerm G x y := by
  intro hall
  have h := hall u u; have hfu : G u = u := hu
  simp only [oaa31MaxTerm_apply, hfu, dist_self, add_zero, zero_div, max_self, mul_zero,
    lt_self_iff_false] at h

/-- When $\beta \le 0$ (no sign restriction on $\beta$ is stated in Okwegye–Ayih–Ali's first
assertion), no self-map $G : X \to X$ on a nonempty pseudometric space satisfies
$d(G(x), G(y)) < \beta \cdot \mathrm{oaa31MaxTerm}(G, x, y)$ for all $x, y \in X$. -/
theorem not_forall_strict_oaa31MaxTerm_of_nonpos {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (G : X → X) {β : ℝ} (hβ : β ≤ 0) :
    ¬ ∀ x y : X, dist (G x) (G y) < β * oaa31MaxTerm G x y := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X); intro hall
  have h0 : 0 ≤ oaa31MaxTerm G x₀ x₀ := dist_nonneg.trans (le_max_left _ _)
  exact not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hβ h0).trans dist_nonneg) (hall x₀ x₀)

/-- Combining the universal $(G_1)$–$(G_3)$ hypothesis (which forces $G$ to be constant and hence
have a fixed point) with the strict $\beta$-inequality makes the full hypothesis bundle of
Okwegye–Ayih–Ali's first assertion unsatisfiable on every nonempty metric space for every
$\beta \in \mathbb{R}$. -/
theorem not_oaa31_full_hypotheses {X : Type*} [MetricSpace X] [Nonempty X] (G : X → X) (β : ℝ) :
    ¬ ((∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → IsOAA31TripleMap a b c G) ∧
        ∀ x y : X, dist (G x) (G y) < β * oaa31MaxTerm G x y) := by
  rintro ⟨hG, hstrict⟩; obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hGc : ∀ x y : X, G x = G y :=
    eq_const_of_forall_oaa31_G1 (fun a b c ha hb hc habc x y ↦ (hG a b c ha hb hc habc x y).1)
  exact not_strict_oaa31MaxTerm_of_isFixedPt (hGc (G x₀) x₀) β hstrict

/-! ### 5. Critique of Okwegye–Ayih–Ali's Second Assertion -/

/-- The two-step contraction-type inequality from Okwegye–Ayih–Ali's second assertion:
$d(G(Gx), G(Gy)) \le e \, d(Gx, Gy) + f \, d(Gx, G(Gx)) + g \, d(Gy, G(Gy))
+ h \, d(Gx, G(Gy)) + i \, d(Gy, G(Gx))$ for all $x, y \in X$. -/
def IsOAA32TwoStepMap {X : Type*} [Dist X] (e f g h i : ℝ) (G : X → X) : Prop :=
  ∀ x y : X,
    dist (G (G x)) (G (G y)) ≤
      e * dist (G x) (G y) + f * dist (G x) (G (G x)) + g * dist (G y) (G (G y)) +
        h * dist (G x) (G (G y)) + i * dist (G y) (G (G x))

lemma isOAA32TwoStepMap_def {X : Type*} [Dist X] (e f g h i : ℝ) (G : X → X) :
    IsOAA32TwoStepMap e f g h i G = (∀ x y : X,
      dist (G (G x)) (G (G y)) ≤
        e * dist (G x) (G y) + f * dist (G x) (G (G x)) + g * dist (G y) (G (G y)) +
          h * dist (G x) (G (G y)) + i * dist (G y) (G (G x))) := rfl

@[simp, grind =] lemma isOAA32TwoStepMap_iff {X : Type*} [Dist X] {e f g h i : ℝ} {G : X → X} :
    IsOAA32TwoStepMap e f g h i G ↔ ∀ x y : X,
      dist (G (G x)) (G (G y)) ≤
        e * dist (G x) (G y) + f * dist (G x) (G (G x)) + g * dist (G y) (G (G y)) +
          h * dist (G x) (G (G y)) + i * dist (G y) (G (G x)) := Iff.rfl

/-- Algebraic characterization of the ratio inequality $r = \frac{e + f + h}{1 - g - h} < 1$
claimed in Okwegye–Ayih–Ali's proof: when $1 - g - h > 0$, it holds iff $e + f + g + 2h < 1$. -/
theorem oaa32_ratio_lt_one_iff {e f g h : ℝ} (hpos : 0 < 1 - g - h) :
    (e + f + h) / (1 - g - h) < 1 ↔ e + f + g + 2 * h < 1 := by
  rw [div_lt_one hpos]; constructor <;> intro H <;> linarith

/-- Explicit counterexample to Okwegye–Ayih–Ali's proof step claiming that $e, f, g, h, i \ge 0$
with $e + f + g + h + i < 1$ implies $r = \frac{e + f + h}{1 - g - h} < 1$: for
$(e, f, g, h, i) = (\frac{1}{20}, \frac{1}{20}, \frac{1}{20}, \frac{3}{5}, \frac{1}{20})$, all five
parameters are strictly positive with sum $\frac{4}{5} < 1$ and $1 - g - h = \frac{7}{20} > 0$,
yet $r = 2 > 1$. -/
theorem exists_oaa32_params_ratio_ge_one :
    ∃ e f g h i : ℝ,
      0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧ 0 < i ∧
        e + f + g + h + i < 1 ∧ 0 < 1 - g - h ∧ 1 < (e + f + h) / (1 - g - h) :=
  ⟨1 / 20, 1 / 20, 1 / 20, 3 / 5, 1 / 20, by norm_num⟩

/-- Under literal universal quantification over all $e, f, g, h, i \ge 0$ with
$e + f + g + h + i < 1$, specializing `IsOAA32TwoStepMap` to $e = f = g = h = i = 0$ forces
$G \circ G$ to be constant. -/
theorem comp_self_const_of_forall_isOAA32TwoStepMap {X : Type*} [MetricSpace X] {G : X → X}
    (hG : ∀ e f g h i : ℝ, 0 ≤ e → 0 ≤ f → 0 ≤ g → 0 ≤ h → 0 ≤ i →
      e + f + g + h + i < 1 → IsOAA32TwoStepMap e f g h i G) (x y : X) :
    G (G x) = G (G y) := by
  have h0 := hG 0 0 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num) x y
  simp only [zero_mul, add_zero] at h0; exact dist_le_zero.mp h0

/-- Under literal universal quantification over $e, f, g, h, i \ge 0$ with
$e + f + g + h + i < 1$, `G ∘ G` and `P ∘ P` are constant on any nonempty metric space, so
commuting $G$ and $P$ trivially share a unique common fixed point. -/
theorem oaa32_universal_existsUnique_commonFixedPt {X : Type*} [MetricSpace X] [Nonempty X]
    {G P : X → X}
    (hG : ∀ e f g h i : ℝ, 0 ≤ e → 0 ≤ f → 0 ≤ g → 0 ≤ h → 0 ≤ i →
      e + f + g + h + i < 1 → IsOAA32TwoStepMap e f g h i G)
    (hP : ∀ e f g h i : ℝ, 0 ≤ e → 0 ≤ f → 0 ≤ g → 0 ≤ h → 0 ≤ i →
      e + f + g + h + i < 1 → IsOAA32TwoStepMap e f g h i P)
    (hcomm : Function.Commute G P) :
    (∀ x y : X, G (G x) = G (G y)) ∧ (∀ x y : X, P (P x) = P (P y)) ∧
      ∃! u : X, Function.IsFixedPt G u ∧ Function.IsFixedPt P u := by
  have hGG : ∀ x y : X, G (G x) = G (G y) := comp_self_const_of_forall_isOAA32TwoStepMap hG
  have hPP : ∀ x y : X, P (P x) = P (P y) := comp_self_const_of_forall_isOAA32TwoStepMap hP
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let u : X := G (G x₀)
  have hGu : Function.IsFixedPt G u := hGG (G x₀) x₀
  have hG_uniq : ∀ v : X, Function.IsFixedPt G v → v = u := fun v hv ↦ by
    calc v = G (G v) := by rw [hv.eq, hv.eq]
      _ = u := hGG v x₀
  have hPu : Function.IsFixedPt P u :=
    hG_uniq (P u) (by change G (P u) = P u; rw [hcomm u, hGu.eq])
  exact ⟨hGG, hPP, u, ⟨hGu, hPu⟩, fun v hv ↦ hG_uniq v hv.1⟩

/-- Sharpness of `IsUniformlyDiscrete` in `existsUnique_fixedPt_of_isDigitalContraction`: on the
non-uniformly-discrete space `nonUniformlyDiscreteRay`, `raySuccMap` is a $c_1$-continuous digital
contraction map (with $\alpha = 1 / 10$) yet has no fixed point. -/
theorem isDigitalContraction_raySuccMap_no_fixedPt :
    IsDigitalContraction raySuccMap ∧
      IsKappaContinuous nonUniformlyDiscreteRay.adj nonUniformlyDiscreteRay.adj raySuccMap ∧
      ∀ x : nonUniformlyDiscreteRay, ¬ Function.IsFixedPt raySuccMap x :=
  ⟨⟨1 / 10, by norm_num, by norm_num, fun x y ↦ (dist_raySuccMap x y).le⟩,
    isKappaContinuous_raySuccMap, not_isFixedPt_raySuccMap⟩

/-- `raySuccMap` satisfies `IsOAA32TwoStepMap (1 / 2) 0 0 0 0` on `nonUniformlyDiscreteRay`. -/
theorem isOAA32TwoStepMap_raySuccMap :
    IsOAA32TwoStepMap (1 / 2) 0 0 0 0 raySuccMap := by
  intro x y; rw [dist_raySuccMap (raySuccMap x) (raySuccMap y)]
  have hd : 0 ≤ dist (raySuccMap x) (raySuccMap y) := dist_nonneg
  linarith

/-- Under existential quantification over $e, f, g, h, i \ge 0$ with $e + f + g + h + i < 1$ on a
general `DigitalMetricSpace` (no completeness or uniform discreteness is assumed in
Okwegye–Ayih–Ali's second assertion), commuting maps $G = P = \mathrm{raySuccMap}$ satisfy
`IsOAA32TwoStepMap` with $(e, f, g, h, i) = (1/2, 0, 0, 0, 0)$ yet admit no fixed point. -/
theorem exists_counterexample_oaa32_existential :
    ∃ (X : DigitalMetricSpace 1) (G P : X → X) (e f g h i : ℝ),
      0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧ 0 ≤ i ∧ e + f + g + h + i < 1 ∧
        IsOAA32TwoStepMap e f g h i G ∧ IsOAA32TwoStepMap e f g h i P ∧
        Function.Commute G P ∧ ∀ u : X, ¬ Function.IsFixedPt G u :=
  ⟨nonUniformlyDiscreteRay, raySuccMap, raySuccMap, 1 / 2, 0, 0, 0, 0,
    by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num,
    isOAA32TwoStepMap_raySuccMap, isOAA32TwoStepMap_raySuccMap,
    Function.Commute.refl raySuccMap, not_isFixedPt_raySuccMap⟩

/-! ### 6. Refutation of Saluja–Jhade's Assertion on $[0, 1]_{\mathbb{Z}}$ -/

/-- Saluja–Jhade's nonlinear contraction-type inequality: for all $a, b \in X$,
$d(Ta, Tb) \le k_1^2 \, d(a, b) + k_2^2 \, (d(a, Ta) + d(b, Tb))
+ k_3^2 \sqrt{d(a, b) \cdot \min\{d(a, Ta), d(b, Tb)\}}$. -/
def IsSalJahContraction {X : Type*} [PseudoMetricSpace X] (k₁ k₂ k₃ : ℝ) (T : X → X) : Prop :=
  ∀ a b : X, dist (T a) (T b) ≤
    k₁ ^ 2 * dist a b + k₂ ^ 2 * (dist a (T a) + dist b (T b)) +
      k₃ ^ 2 * Real.sqrt (dist a b * min (dist a (T a)) (dist b (T b)))

lemma isSalJahContraction_def {X : Type*} [PseudoMetricSpace X] (k₁ k₂ k₃ : ℝ) (T : X → X) :
    IsSalJahContraction k₁ k₂ k₃ T = (∀ a b : X, dist (T a) (T b) ≤
      k₁ ^ 2 * dist a b + k₂ ^ 2 * (dist a (T a) + dist b (T b)) +
        k₃ ^ 2 * Real.sqrt (dist a b * min (dist a (T a)) (dist b (T b)))) := rfl

@[simp, grind =] lemma isSalJahContraction_iff {X : Type*} [PseudoMetricSpace X]
    {k₁ k₂ k₃ : ℝ} {T : X → X} :
    IsSalJahContraction k₁ k₂ k₃ T ↔ ∀ a b : X, dist (T a) (T b) ≤
      k₁ ^ 2 * dist a b + k₂ ^ 2 * (dist a (T a) + dist b (T b)) +
        k₃ ^ 2 * Real.sqrt (dist a b * min (dist a (T a)) (dist b (T b))) := Iff.rfl

/-- The 1D digital metric space $[0, 1]_{\mathbb{Z}}$ equipped with $c_1$-adjacency and the
standard integer metric $d(x, y) = |x - y|$. -/
noncomputable def unitIntervalDMS : DigitalMetricSpace 1 :=
  manhattanDigitalMetricSpace (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one)

lemma unitIntervalDMS_def : unitIntervalDMS =
    manhattanDigitalMetricSpace (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one) := rfl

@[simp, grind =] lemma unitIntervalDMS_carrier :
    unitIntervalDMS.carrier = Combinatorics.Grid.intInterval 0 1 := rfl

@[simp, grind =] lemma unitIntervalDMS_adj :
    unitIntervalDMS.adj =
      (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1) := rfl

/-- Distance formula $d(x, y) = |x_0 - y_0|$ on `unitIntervalDMS`. -/
@[simp] theorem unitIntervalDMS_dist (x y : unitIntervalDMS) :
    dist x y = |(x.1 0 - y.1 0 : ℝ)| :=
  (manhattanDigitalMetricSpace_dist _ x y).trans (Fin.sum_univ_one _)

/-- The point $0 \in [0, 1]_{\mathbb{Z}}$ in `unitIntervalDMS`. -/
def unitIntervalZero : unitIntervalDMS :=
  ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, zero_le_one⟩⟩

/-- The point $1 \in [0, 1]_{\mathbb{Z}}$ in `unitIntervalDMS`. -/
def unitIntervalOne : unitIntervalDMS :=
  ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨zero_le_one, le_rfl⟩⟩

/-- Every element of `unitIntervalDMS` is either `unitIntervalZero` or `unitIntervalOne`. -/
theorem unitIntervalDMS_eq_zero_or_one (x : unitIntervalDMS) :
    x = unitIntervalZero ∨ x = unitIntervalOne := by
  obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp x.2
  have hcases : x.1 0 = 0 ∨ x.1 0 = 1 := by omega
  rcases hcases with hx | hx
  · exact Or.inl (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hx))
  · exact Or.inr (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hx))

/-- `unitIntervalDMS` is finite. -/
theorem unitIntervalDMS_finite : Finite unitIntervalDMS :=
  (Combinatorics.Grid.intInterval_finite 0 1).to_subtype

instance instFiniteUnitIntervalDMS : Finite unitIntervalDMS := unitIntervalDMS_finite

/-- `unitIntervalDMS` is uniformly discrete. -/
theorem unitIntervalDMS_isUniformlyDiscrete : IsUniformlyDiscrete unitIntervalDMS :=
  isUniformlyDiscrete_of_finite unitIntervalDMS

/-- `unitIntervalDMS` is a complete metric space. -/
theorem unitIntervalDMS_completeSpace : CompleteSpace unitIntervalDMS :=
  unitIntervalDMS_isUniformlyDiscrete.completeSpace

instance instCompleteSpaceUnitIntervalDMS : CompleteSpace unitIntervalDMS :=
  unitIntervalDMS_completeSpace

/-- `unitIntervalDMS` is $c_1$-connected. -/
theorem unitIntervalDMS_connected : unitIntervalDMS.adj.Connected :=
  SimpleGraph.intIntervalDigitalImage_connected 0 1 zero_le_one

/-- The involution $T(x) = 1 - x$ on `unitIntervalDMS` ($[0, 1]_{\mathbb{Z}}$). -/
def unitIntervalFlip (x : unitIntervalDMS) : unitIntervalDMS :=
  ⟨fun _ ↦ 1 - x.1 0, Combinatorics.Grid.mem_intInterval.mpr <| by
    obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp x.2; exact ⟨by omega, by omega⟩⟩

lemma unitIntervalFlip_def (x : unitIntervalDMS) :
    unitIntervalFlip x = ⟨fun _ ↦ 1 - x.1 0, Combinatorics.Grid.mem_intInterval.mpr <| by
      obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp x.2
      exact ⟨by omega, by omega⟩⟩ := rfl

@[simp, grind =] lemma unitIntervalFlip_apply_coe (x : unitIntervalDMS) (i : Fin 1) :
    (unitIntervalFlip x).1 i = 1 - x.1 0 := rfl

private lemma unitIntervalFlip_endpoints :
    unitIntervalFlip unitIntervalZero = unitIntervalOne ∧
      unitIntervalFlip unitIntervalOne = unitIntervalZero := by
  constructor <;> apply Subtype.ext <;> funext i <;> rw [Fin.eq_zero i] <;> rfl

/-- `unitIntervalFlip` is $c_1$-continuous on `unitIntervalDMS`. -/
theorem isKappaContinuous_unitIntervalFlip :
    IsKappaContinuous unitIntervalDMS.adj unitIntervalDMS.adj unitIntervalFlip := by
  obtain ⟨hf0, hf1⟩ := unitIntervalFlip_endpoints
  refine isKappaContinuous_iff_adjOrEq.mpr fun x y hadj ↦ ?_
  rcases unitIntervalDMS_eq_zero_or_one x with rfl | rfl <;>
    rcases unitIntervalDMS_eq_zero_or_one y with rfl | rfl
  · exact False.elim (unitIntervalDMS.adj.loopless.irrefl _ hadj)
  · rw [hf0, hf1]; exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj.symm)
  · rw [hf1, hf0]; exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj.symm)
  · exact False.elim (unitIntervalDMS.adj.loopless.irrefl _ hadj)

/-- `unitIntervalFlip` has no fixed point in `unitIntervalDMS`. -/
theorem not_isFixedPt_unitIntervalFlip (x : unitIntervalDMS) :
    ¬ Function.IsFixedPt unitIntervalFlip x := by
  intro hfix
  have h0 := congrFun (congrArg Subtype.val hfix) 0
  simp only [unitIntervalFlip_apply_coe] at h0; omega

/-- Parameter verification for $k_1 = 0$, $k_2 = \sqrt{9 / 10}$, $k_3 = 3 / 10$: all three
constants are non-negative and satisfy $k_1^2 + k_2^2 + k_3^2 = 99 / 100 < 1$. -/
theorem salJah_counterexample_params_sum_sq :
    (0 : ℝ) ≤ 0 ∧ 0 ≤ Real.sqrt (9 / 10) ∧ (0 : ℝ) ≤ 3 / 10 ∧
      (0 : ℝ) ^ 2 + Real.sqrt (9 / 10) ^ 2 + (3 / 10 : ℝ) ^ 2 = 99 / 100 ∧
      (0 : ℝ) ^ 2 + Real.sqrt (9 / 10) ^ 2 + (3 / 10 : ℝ) ^ 2 < 1 := by
  have hsq : Real.sqrt (9 / 10 : ℝ) ^ 2 = 9 / 10 := Real.sq_sqrt (by norm_num)
  refine ⟨le_rfl, Real.sqrt_nonneg _, by norm_num, ?_, ?_⟩ <;> rw [hsq] <;> norm_num

/-- `unitIntervalFlip` satisfies `IsSalJahContraction 0 (Real.sqrt (9 / 10)) (3 / 10)` on
`unitIntervalDMS` ($1 \le 189 / 100$ on distinct endpoints and $0 \le 9 / 5$ on equal points). -/
theorem isSalJahContraction_unitIntervalFlip :
    IsSalJahContraction 0 (Real.sqrt (9 / 10)) (3 / 10) unitIntervalFlip := by
  obtain ⟨hf0, hf1⟩ := unitIntervalFlip_endpoints
  have hsq : Real.sqrt (9 / 10 : ℝ) ^ 2 = 9 / 10 := Real.sq_sqrt (by norm_num)
  have hd01 : dist unitIntervalZero unitIntervalOne = 1 := by
    rw [unitIntervalDMS_dist]; norm_num [unitIntervalZero, unitIntervalOne]
  have hd10 : dist unitIntervalOne unitIntervalZero = 1 := by rw [dist_comm]; exact hd01
  intro a b; rw [hsq]
  rcases unitIntervalDMS_eq_zero_or_one a with rfl | rfl <;>
    rcases unitIntervalDMS_eq_zero_or_one b with rfl | rfl <;>
    simp only [hf0, hf1, dist_self, hd01, hd10, min_self, mul_one, mul_zero, Real.sqrt_zero,
      Real.sqrt_one] <;>
    norm_num

/-- Counterexample refuting Saluja–Jhade's fixed point assertion: there exists a finite, uniformly
discrete, complete, $c_1$-connected `DigitalMetricSpace 1`, a $c_1$-continuous map $T : X \to X$,
and non-negative constants $k_1, k_2, k_3$ with $k_1^2 + k_2^2 + k_3^2 < 1$ satisfying
`IsSalJahContraction k₁ k₂ k₃ T` such that $T$ has no fixed point in $X$. -/
theorem exists_counterexample_salJah_assertion :
    ∃ (X : DigitalMetricSpace 1) (T : X → X) (k₁ k₂ k₃ : ℝ),
      Finite X ∧ CompleteSpace X ∧ IsUniformlyDiscrete X ∧ X.adj.Connected ∧
        IsKappaContinuous X.adj X.adj T ∧
        0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧ k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 < 1 ∧
        IsSalJahContraction k₁ k₂ k₃ T ∧ ∀ x : X, ¬ Function.IsFixedPt T x := by
  obtain ⟨hk1, hk2, hk3, _, hsum⟩ := salJah_counterexample_params_sum_sq
  exact ⟨unitIntervalDMS, unitIntervalFlip, 0, Real.sqrt (9 / 10), 3 / 10,
    unitIntervalDMS_finite, unitIntervalDMS_completeSpace,
    unitIntervalDMS_isUniformlyDiscrete, unitIntervalDMS_connected,
    isKappaContinuous_unitIntervalFlip, hk1, hk2, hk3, hsum,
    isSalJahContraction_unitIntervalFlip, not_isFixedPt_unitIntervalFlip⟩

/-- Direct negation of Saluja–Jhade's fixed point assertion over complete `DigitalMetricSpace`s. -/
theorem not_forall_salJah_assertion :
    ¬ ∀ (n : ℕ) (X : DigitalMetricSpace n), CompleteSpace X →
        ∀ (T : X → X) (k₁ k₂ k₃ : ℝ),
          0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ → k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 < 1 →
            IsSalJahContraction k₁ k₂ k₃ T → ∃! x : X, Function.IsFixedPt T x := by
  intro hall
  obtain ⟨X, T, k₁, k₂, k₃, _, hcomp, _, _, _, hk1, hk2, hk3, hsum, hcontr, hnofix⟩ :=
    exists_counterexample_salJah_assertion
  obtain ⟨x, hx, _⟩ := hall 1 X hcomp T k₁ k₂ k₃ hk1 hk2 hk3 hsum hcontr
  exact hnofix x hx

end Papers.arxiv_2512_15975
