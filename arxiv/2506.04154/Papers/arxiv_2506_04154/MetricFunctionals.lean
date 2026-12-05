module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Metric functionals and weak convergence", arXiv:2506.04154 (v1),
   https://arxiv.org/abs/2506.04154, DOI: https://doi.org/10.4171/zaa/1828. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Normed
public import PaperLib.Geometry.Metric.ConicalBicombing.Basic
public import Papers.arxiv_2506_04154.Defs

/-!
# General Theory of Metric Functionals and Takahashi $W$-Convexity

Formalization of the general properties of metric functionals, Takahashi $W$-convexity, and the
affine scaling decomposition lemma from Sections 2.1--2.3 and Section 4 of Armando W. Gutiérrez and
Olavi Nevanlinna, *Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- **Net characterization, range-factorization properties, and distance maximization**:
  `continuous_rangeFactorization_metricInternalMap`,
  `injective_rangeFactorization_metricInternalMap`,
  `exists_tendsto_metricInternalMap_of_mem_closure`,
  `mem_closure_range_metricInternalMap_of_tendsto`,
  `mem_closure_range_metricInternalMap_iff_exists_tendsto`,
  `abs_sub_le_of_mem_closure_range_metricInternalMap`,
  `isGreatest_eval_closure_range_metricInternalMap`,
  `dist_eq_sSup_closure_range_metricInternalMap`.
- **Takahashi $W$-convexity, conical bicombings, and convexity of metric functionals**:
  `isTakahashiConvexSet_sublevel`, `isTakahashiConvexSet_sInter`, `isTakahashiConvexSet_iInter`,
  `isTakahashiConvex_convexCombo`, `isWConvex_convex`, `isTakahashiConvex_linear`,
  `isWConvex_seminormed`, `isTakahashiConvex_of_conicalBicombing`,
  `isWConvex_of_conicalBicombing`, `isTakahashiConvexFun_of_mem_closure_range_metricInternalMap`.
- **Affine combination decomposition lemma**:
  `exists_mem_closure_range_metricInternalMap_linear_combo`.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Proposition 2.1 (`\cite[Chapter~3]{GutierrezThesis}`):
  - (1) `injective_rangeFactorization_metricInternalMap`,
    `continuous_rangeFactorization_metricInternalMap`.
  - (2) `exists_tendsto_metricInternalMap_of_mem_closure`,
    `mem_closure_range_metricInternalMap_of_tendsto`,
    `mem_closure_range_metricInternalMap_iff_exists_tendsto`.
  - (3) `abs_sub_le_of_mem_closure_range_metricInternalMap`.
- Proposition 2.5 (lines 331--336): `isGreatest_eval_closure_range_metricInternalMap`,
  `dist_eq_sSup_closure_range_metricInternalMap`.
- Section 2.3 (lines 367--380): `isTakahashiConvex_convexCombo`, `isWConvex_convex`,
  `isTakahashiConvex_linear`, `isWConvex_seminormed`, `isTakahashiConvex_of_conicalBicombing`,
  `isWConvex_of_conicalBicombing`, `isTakahashiConvexSet_sublevel`.
- Proposition 2.8:
  `isTakahashiConvexFun_of_mem_closure_range_metricInternalMap`.
- Lemma 4.1:
  `exists_mem_closure_range_metricInternalMap_linear_combo`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped unitInterval

namespace Papers.arxiv_2506_04154

/-! ### Net characterization, basic properties, and distance maximization -/

section MetricFunctionals

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- Continuity of the canonical map $w \mapsto \mathbf{h}_w$ from $X$ into its range
`Set.range (Metric.metricInternalMap o)`. -/
@[continuity, fun_prop]
theorem continuous_rangeFactorization_metricInternalMap (o : X) :
    Continuous (Set.rangeFactorization (Metric.metricInternalMap o)) :=
  (Metric.continuous_metricInternalMap o).subtype_mk _

/-- Injectivity of the canonical map $w \mapsto \mathbf{h}_w$ from a metric space $X$ into
`Set.range (Metric.metricInternalMap o)`. -/
theorem injective_rangeFactorization_metricInternalMap {Y : Type*} [MetricSpace Y] (o : Y) :
    Function.Injective (Set.rangeFactorization (Metric.metricInternalMap o)) :=
  fun _ _ h ↦ Metric.injective_metricInternalMap o (congrArg Subtype.val h)

/-- Every metric functional $h \in \overline{\mathrm{range}(\mathrm{metricInternalMap}\ o)}$
is the pointwise limit of internal maps along a nontrivial filter on $X$. -/
theorem exists_tendsto_metricInternalMap_of_mem_closure {o : X} {h : X → ℝ}
    (hh : h ∈ closure (Set.range (Metric.metricInternalMap o))) :
    ∃ l : Filter X, l.NeBot ∧
      ∀ x : X, Tendsto (fun w ↦ Metric.metricInternalMap o w x) l (𝓝 (h x)) := by
  have hne : (comap (Metric.metricInternalMap o) (𝓝 h)).NeBot :=
    comap_neBot_iff.mpr fun U hU ↦ by
      obtain ⟨_, hU', w, rfl⟩ := mem_closure_iff_nhds.mp hh U hU
      exact ⟨w, hU'⟩
  have htc : Tendsto (Metric.metricInternalMap o) (comap (Metric.metricInternalMap o) (𝓝 h))
      (𝓝 h) :=
    tendsto_comap
  exact ⟨comap (Metric.metricInternalMap o) (𝓝 h), hne, fun x ↦
    (continuous_apply x).continuousAt.tendsto.comp htc⟩

/-- Any pointwise limit of internal distance maps along a nontrivial filter belongs to
`closure (Set.range (Metric.metricInternalMap o))`. -/
theorem mem_closure_range_metricInternalMap_of_tendsto {Y : Type*} [PseudoMetricSpace Y]
    {ι : Type*} {l : Filter ι} [l.NeBot] {o : Y} {w : ι → Y} {h : Y → ℝ}
    (hlim : ∀ x : Y, Tendsto (fun i ↦ Metric.metricInternalMap o (w i) x) l (𝓝 (h x))) :
    h ∈ closure (Set.range (Metric.metricInternalMap o)) :=
  mem_closure_of_tendsto (tendsto_pi_nhds.mpr hlim) (Eventually.of_forall fun i ↦ ⟨w i, rfl⟩)

/-- Characterization of metric functionals in `closure (Set.range (Metric.metricInternalMap o))`
as pointwise limits of internal maps along nontrivial filters (nets). -/
theorem mem_closure_range_metricInternalMap_iff_exists_tendsto {o : X} {h : X → ℝ} :
    h ∈ closure (Set.range (Metric.metricInternalMap o)) ↔
      ∃ (ι : Type u) (l : Filter ι) (_ : l.NeBot) (w : ι → X),
        ∀ x : X, Tendsto (fun i ↦ Metric.metricInternalMap o (w i) x) l (𝓝 (h x)) := by
  refine ⟨fun hh ↦ ?_, fun ⟨_, l, hl, w, hlim⟩ ↦ ?_⟩
  · obtain ⟨l, hl, hlim⟩ := exists_tendsto_metricInternalMap_of_mem_closure hh
    exact ⟨X, l, hl, id, hlim⟩
  · exact mem_closure_range_metricInternalMap_of_tendsto hlim

/-- Explicit $1$-Lipschitz inequality $|h(x) - h(y)| \le d(x, y)$ for every metric functional
$h \in \overline{\mathrm{range}(\mathrm{metricInternalMap}\ o)}$. -/
theorem abs_sub_le_of_mem_closure_range_metricInternalMap {o : X} {h : X → ℝ}
    (hh : h ∈ closure (Set.range (Metric.metricInternalMap o))) (x y : X) :
    |h x - h y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (Metric.lipschitzWith_one_of_mem_closure_range_metricInternalMap hh).dist_le_mul x y

/-- The distance $d(o, w)$ is the greatest value of $h(w)$ as $h$ ranges over the metric
compactification `closure (Set.range (Metric.metricInternalMap o))`. -/
theorem isGreatest_eval_closure_range_metricInternalMap (o w : X) :
    IsGreatest ((fun h : closure (Set.range (Metric.metricInternalMap o)) ↦ h.1 w) '' Set.univ)
      (dist o w) := by
  refine ⟨⟨⟨Metric.metricInternalMap o o, subset_closure ⟨o, rfl⟩⟩, Set.mem_univ _, ?_⟩, ?_⟩
  · simp [Metric.metricInternalMap_apply, dist_comm]
  · rintro _ ⟨⟨h, hh⟩, -, rfl⟩
    simpa only [dist_comm w o] using
      (le_abs_self (h w)).trans (Metric.abs_le_of_mem_closure_range_metricInternalMap hh w)

/-- Variational supremum identity $d(o, w) = \sup_{h \in X^\diamondsuit} h(w)$. -/
theorem dist_eq_sSup_closure_range_metricInternalMap (o w : X) :
    dist o w =
      sSup ((fun h : X → ℝ ↦ h w) '' closure (Set.range (Metric.metricInternalMap o))) := by
  have himg : (fun h : X → ℝ ↦ h w) '' closure (Set.range (Metric.metricInternalMap o)) =
      (fun h : closure (Set.range (Metric.metricInternalMap o)) ↦ h.1 w) '' Set.univ := by
    ext r
    exact ⟨fun ⟨h, hh, hw⟩ ↦ ⟨⟨h, hh⟩, Set.mem_univ _, hw⟩,
      fun ⟨h, _, hw⟩ ↦ ⟨h.1, h.2, hw⟩⟩
  rw [himg]
  exact (isGreatest_eval_closure_range_metricInternalMap o w).csSup_eq.symm

end MetricFunctionals

/-! ### Takahashi $W$-convexity, conical bicombings, and convexity of metric functionals -/

section TakahashiConvexity

/-- Sublevel sets $\{x \mid f(x) \le c\}$ of a $W$-convex functional are $W$-convex. -/
theorem isTakahashiConvexSet_sublevel {X : Type*} {W : X → X → unitInterval → X}
    {f : X → ℝ} (hf : IsTakahashiConvexFun W f) (c : ℝ) :
    IsTakahashiConvexSet W {x : X | f x ≤ c} := by
  rw [isTakahashiConvexSet_iff]
  intro x hx y hy t
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  calc f (W x y t) ≤ (1 - (t : ℝ)) * f x + (t : ℝ) * f y := isTakahashiConvexFun_iff.mp hf x y t
    _ ≤ (1 - (t : ℝ)) * c + (t : ℝ) * c := by gcongr
    _ = c := by ring

/-- Arbitrary intersections of $W$-convex sets are $W$-convex. -/
theorem isTakahashiConvexSet_sInter {X : Type*} {W : X → X → unitInterval → X}
    {S : Set (Set X)} (hS : ∀ s ∈ S, IsTakahashiConvexSet W s) :
    IsTakahashiConvexSet W (⋂₀ S) := by
  rw [isTakahashiConvexSet_iff]
  exact fun _ hx _ hy t s hs ↦ isTakahashiConvexSet_iff.mp (hS s hs) (hx s hs) (hy s hs) t

/-- Indexed intersections of $W$-convex sets are $W$-convex. -/
theorem isTakahashiConvexSet_iInter {X : Type*} {W : X → X → unitInterval → X}
    {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsTakahashiConvexSet W (s i)) :
    IsTakahashiConvexSet W (⋂ i, s i) := by
  rw [isTakahashiConvexSet_iff]
  exact fun _ hx _ hy t ↦ Set.mem_iInter.mpr fun i ↦
    isTakahashiConvexSet_iff.mp (hs i) (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) t

/-- Every convex subset of a real seminormed space satisfies `IsTakahashiConvex` under
`convexCombo`. -/
theorem isTakahashiConvex_convexCombo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : IsTakahashiConvex (convexCombo hs) := by
  rw [isTakahashiConvex_iff]
  intro x y z t
  simp only [Subtype.dist_eq, dist_eq_norm, convexCombo_coe]
  have hrewrite : z.1 - ((1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1) =
      (1 - (t : ℝ)) • (z.1 - x.1) + (t : ℝ) • (z.1 - y.1) := by
    module
  rw [hrewrite]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1]

/-- Every convex subset of a real seminormed space is $W$-convex as a pseudometric space. -/
theorem isWConvex_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : IsWConvex s :=
  isWConvex_iff.mpr ⟨convexCombo hs, isTakahashiConvex_convexCombo hs⟩

/-- The canonical affine combination `(x, y, t) ↦ (1 - t) • x + t • y` satisfies
`IsTakahashiConvex` on any real seminormed space. -/
theorem isTakahashiConvex_linear (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTakahashiConvex (fun (x y : E) (t : unitInterval) ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y) := by
  rw [isTakahashiConvex_iff]
  intro x y z t
  simp only [dist_eq_norm]
  have hrewrite : z - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
      (1 - (t : ℝ)) • (z - x) + (t : ℝ) • (z - y) := by
    module
  rw [hrewrite]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1]

/-- Every real seminormed space is $W$-convex. -/
theorem isWConvex_seminormed (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsWConvex E :=
  isWConvex_iff.mpr ⟨_, isTakahashiConvex_linear E⟩

/-- Every pseudometric space admitting a conical geodesic bicombing $\sigma$ satisfies
`IsTakahashiConvex` via `(x, y, t) ↦ σ x y t`. -/
theorem isTakahashiConvex_of_conicalBicombing {X : Type*} [PseudoMetricSpace X]
    (γ : Metric.ConicalBicombing X) :
    IsTakahashiConvex (fun x y (t : unitInterval) ↦ γ x y t) := by
  rw [isTakahashiConvex_iff]
  intro x y z t
  have hz0 : dist z (γ z z t) = 0 := by
    have h0 := γ.dist_apply_eq (x := z) (y := z)
      (left_mem_Icc.mpr zero_le_one) t.2
    rw [γ.apply_zero z z, dist_self, mul_zero] at h0
    exact h0
  have hcon := γ.dist_conical (x := z) (y := z) (x' := x) (y' := y) t.2
  calc
    dist z (γ x y t) ≤ dist z (γ z z t) + dist (γ z z t) (γ x y t) := dist_triangle _ _ _
    _ ≤ 0 + ((1 - (t : ℝ)) * dist z x + (t : ℝ) * dist z y) := add_le_add hz0.le hcon
    _ = (1 - (t : ℝ)) * dist z x + (t : ℝ) * dist z y := zero_add _

/-- Every pseudometric space admitting a conical geodesic bicombing is $W$-convex. -/
theorem isWConvex_of_conicalBicombing {X : Type*} [PseudoMetricSpace X]
    (γ : Metric.ConicalBicombing X) : IsWConvex X :=
  isWConvex_iff.mpr ⟨_, isTakahashiConvex_of_conicalBicombing γ⟩

/-- Every metric functional on a $W$-convex pseudometric space is $W$-convex. -/
theorem isTakahashiConvexFun_of_mem_closure_range_metricInternalMap {X : Type*}
    [PseudoMetricSpace X] {W : X → X → unitInterval → X} (hW : IsTakahashiConvex W)
    {o : X} {h : X → ℝ} (hh : h ∈ closure (Set.range (Metric.metricInternalMap o))) :
    IsTakahashiConvexFun W h := by
  rw [isTakahashiConvexFun_iff]
  intro x y t
  let S : Set (X → ℝ) :=
    {f : X → ℝ | f (W x y t) ≤ (1 - (t : ℝ)) * f x + (t : ℝ) * f y}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_apply (W x y t))
      ((continuous_const.mul (continuous_apply x)).add
        (continuous_const.mul (continuous_apply y)))
  have hrange_sub : Set.range (Metric.metricInternalMap o) ⊆ S := by
    rintro _ ⟨w, rfl⟩
    simp only [S, Set.mem_ofPred_eq, Metric.metricInternalMap_apply]
    have hdist : dist w (W x y t) ≤ (1 - (t : ℝ)) * dist w x + (t : ℝ) * dist w y :=
      isTakahashiConvex_iff.mp hW x y w t
    rw [dist_comm w (W x y t), dist_comm w x, dist_comm w y] at hdist
    linarith
  exact closure_minimal hrange_sub hS_closed hh

end TakahashiConvexity

/-! ### Affine combination decomposition for metric functionals on normed spaces -/

section AffineCombo

universe u

/-- For any real seminormed space `E`, scalars `s, t : ℝ`, vector `v : E`, and metric functional
`h ∈ E^◇`, there exists a metric functional `η ∈ E^◇` satisfying
`h (s • x + t • v) = |s| * η x + h (t • v)` for all `x : E`. -/
theorem exists_mem_closure_range_metricInternalMap_linear_combo {E : Type u}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (s t : ℝ) (v : E) {h : E → ℝ}
    (hh : h ∈ closure (Set.range (Metric.metricInternalMap (0 : E)))) :
    ∃ η ∈ closure (Set.range (Metric.metricInternalMap (0 : E))),
      ∀ x : E, h (s • x + t • v) = |s| * η x + h (t • v) := by
  by_cases hs : s = 0
  · refine ⟨Metric.metricInternalMap (0 : E) (0 : E), subset_closure ⟨0, rfl⟩, fun x ↦ ?_⟩
    simp [hs]
  · obtain ⟨l, hl, hlim⟩ := exists_tendsto_metricInternalMap_of_mem_closure hh
    let w : E → E := fun y ↦ s⁻¹ • (y - t • v)
    let η : E → ℝ := fun x ↦ |s|⁻¹ * (h (s • x + t • v) - h (t • v))
    have hlim_η : ∀ x : E,
        Tendsto (fun y ↦ Metric.metricInternalMap (0 : E) (w y) x) l (𝓝 (η x)) := fun x ↦ by
      have hid (y : E) : Metric.metricInternalMap (0 : E) (w y) x =
          |s|⁻¹ * (Metric.metricInternalMap (0 : E) y (s • x + t • v) -
            Metric.metricInternalMap (0 : E) y (t • v)) := by
        have hdiff1 : s • x + t • v - y = s • (x - w y) := by
          dsimp [w]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul]
          abel
        have hdiff2 : t • v - y = -(s • w y) := by
          dsimp [w]
          rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
          abel
        have h1 : ‖s • x + t • v - y‖ = |s| * ‖x - w y‖ := by
          rw [hdiff1, norm_smul, Real.norm_eq_abs]
        have h2 : ‖t • v - y‖ = |s| * ‖w y‖ := by
          rw [hdiff2, norm_neg, norm_smul, Real.norm_eq_abs]
        simp only [Metric.metricInternalMap_apply, dist_eq_norm, zero_sub, norm_neg, h1, h2]
        have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
        field_simp [habs]
        ring
      have htend :
          Tendsto (fun y ↦ |s|⁻¹ * (Metric.metricInternalMap (0 : E) y (s • x + t • v) -
            Metric.metricInternalMap (0 : E) y (t • v))) l (𝓝 (η x)) :=
        ((hlim (s • x + t • v)).sub (hlim (t • v))).const_mul |s|⁻¹
      exact htend.congr fun y ↦ (hid y).symm
    refine ⟨η, mem_closure_range_metricInternalMap_of_tendsto hlim_η, fun x ↦ ?_⟩
    have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
    dsimp [η]
    rw [← mul_assoc, mul_inv_cancel₀ habs, one_mul, sub_add_cancel]

end AffineCombo

end Papers.arxiv_2506_04154
