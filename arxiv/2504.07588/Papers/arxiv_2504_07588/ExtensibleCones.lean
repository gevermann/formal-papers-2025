module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Jordan Decomposition for
   WBV-functions in Ordered Normed Spaces", arXiv:2504.07588, https://arxiv.org/abs/2504.07588.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07588.OrderedSpaces
public import Papers.arxiv_2504_07588.WeakRelation
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Extensible Cones and Weak-Type Jordan Decomposition for WBV-Functions

This module formalizes Section 4 of Amit Kumar,
*Jordan Decomposition for WBV-functions in Ordered Normed Spaces* (`arXiv:2504.07588`),
developing extensible cones in normed spaces, their dual functional characterization, cones
induced by a nonzero vector, and a weak-type Jordan decomposition for functions of weakly
bounded variation.

## Main declarations
- `IsExtensibleCone`: extensible pointed cones in normed spaces (Definition 4.1).
- `counterexampleCone`, `isExtensibleCone_counterexampleCone`, `not_isClosed_counterexampleCone`,
  `IsExtensibleCone.closure`, and `isClosed_functionalCone`: counterexample and sharp repairs for
  Remark 4.2.
- `isExtensibleCone_iff`: dual functional characterization of extensible cones (Theorem 4.3).
- `inducedFunctional`, `inducedExtensibleCone`, and `exists_extensibleCone_mem`: construction of a
  norm-closed proper extensible cone containing a given nonzero vector `x₀` (Proposition 4.4).
- `rayCone`, `isProperCone_rayCone`, `isClosed_rayCone`, and
  `norm_le_of_coneLe_inducedExtensibleCone`: closedness and order properties of ray cones and the
  canonical induced extensible cone at `α = ‖x₀‖` (Corollary 4.5).
- `InducedWeakRel` and `ConeMonotoneOn`: weak equivalence induced by `x₀ ≠ 0` and cone-monotonicity
  on subsets of `ℝ`.
- `jordan_decomposition_wbv`: weak-type Jordan decomposition for WBV-functions into differences of
  cone-monotone WBV-functions (Theorem 4.6).
- `monotoneOn_inducedFunctional_and_inducedWeakRel` and
  `monotoneOn_inducedFunctional_and_inducedWeakRel_of_norm_eq_one`: scalarization and weak
  representation of cone-monotone functions (Lemma 4.7 `\label{001}` and Corollary 4.8
  `\label{002}`).
- `exists_isWBV_weakRel_of_one_lt_rank`: existence of a WBV-function in spaces of dimension `> 1`
  whose cone-monotone decompositions are weakly related (Theorem 4.9).

## Source correspondence
- `main.tex`, Section 4: Definition 4.1, Remark 4.2,
  Theorem 4.3, Proposition 4.4, Corollary 4.5,
  Theorem 4.6, Lemma 4.7, Corollary 4.8,
  Theorem 4.9.

## Formalization Notes
- **Remark 4.2** (`main.tex`, lines 378–380): Remark 4.2 claims that
  every extensible cone $\mathbb{X}^+$ in a normed space $(\mathbb{X}, \|\cdot\|)$ is norm-closed,
  arguing that $x^*(x_n) \ge \alpha \|x_n\|$ passes to the limit and forces $y \in \mathbb{X}^+$.
  However, the characterization $x^*(x) \ge \alpha \|x\|$ defines a *larger* closed cone containing
  $\mathbb{X}^+$, not $\mathbb{X}^+$ itself: any proper open-interior subcone of a closed proper
  cone—such as `counterexampleCone` ($\{0\} \cup \{(x_0, x_1) \in \mathbb{R}^2 : 2|x_1| < x_0\}$)—is
  extensible (`isExtensibleCone_counterexampleCone`) without being norm-closed
  (`not_isClosed_counterexampleCone`). The sharp repairs are that the norm-closure `C.closure` of
  any extensible cone is extensible (`IsExtensibleCone.closure`) and every functional-level cone
  $\{x \in \mathbb{X} : \alpha \|x\| \le x^*(x)\}$ is norm-closed (`isClosed_functionalCone`).
-/

public section

namespace Papers.arxiv_2504_07588

section ExtensibleCones

/-- Definition 4.1: a pointed cone `C` in a normed space `X` is an extensible cone if there exist a
proper pointed cone `C'` and `α > 0` such that `Metric.ball x (α * ‖x‖) ⊆ C'` for every `x ∈ C`. -/
def IsExtensibleCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : PointedCone ℝ X) : Prop :=
  ∃ (C' : PointedCone ℝ X) (α : ℝ),
    IsProperCone C' ∧ 0 < α ∧ ∀ x ∈ C, Metric.ball x (α * ‖x‖) ⊆ (C' : Set X)

theorem isExtensibleCone_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : PointedCone ℝ X) :
    IsExtensibleCone C =
      ∃ (C' : PointedCone ℝ X) (α : ℝ),
        IsProperCone C' ∧ 0 < α ∧ ∀ x ∈ C, Metric.ball x (α * ‖x‖) ⊆ (C' : Set X) := by
  unfold IsExtensibleCone
  rfl

private theorem subset_of_isExtensibleCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C C' : PointedCone ℝ X} {α : ℝ} (hα : 0 < α)
    (hball : ∀ x ∈ C, Metric.ball x (α * ‖x‖) ⊆ (C' : Set X)) :
    (C : Set X) ⊆ (C' : Set X) := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx_ne
  · exact C'.zero_mem
  · exact hball x hx (Metric.mem_ball.mpr (by simpa using mul_pos hα (norm_pos_iff.mpr hx_ne)))

/-- Any extensible cone is proper. -/
theorem IsExtensibleCone.isProperCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : PointedCone ℝ X} (hC : IsExtensibleCone C) : IsProperCone C := by
  obtain ⟨C', α, hC'_proper, hα, hball⟩ := hC
  have hsub := subset_of_isExtensibleCone hα hball
  exact isProperCone_iff.mpr fun x hx hnx ↦
    (isProperCone_iff.mp hC'_proper) x (hsub hx) (hsub hnx)

/-- Counterexample cone to Remark 4.2 in `EuclideanSpace ℝ (Fin 2)`:
`{0} ∪ {x | 2 * |x 1| < x 0}`, which has open interior but misses its boundary rays `x 0 = 2 |x 1|`
for `x ≠ 0`. -/
def counterexampleCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PointedCone.ofConeComb
    {x : EuclideanSpace ℝ (Fin 2) | x = 0 ∨ 2 * |x 1| < x 0}
    ⟨0, Or.inl rfl⟩
    (by
      intro x hx y hy a ha b hb
      have hscale : ∀ (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
          0 ≤ c → (z = 0 ∨ 2 * |z 1| < z 0) →
            c • z = 0 ∨ 2 * |(c • z) 1| < (c • z) 0 := by
        intro c z hc hz
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · exact Or.inl (zero_smul ℝ z)
        · rcases hz with rfl | hz_lt
          · exact Or.inl (smul_zero c)
          · right
            simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos]
            nlinarith
      rcases hscale a x ha hx with hax | hax <;> rcases hscale b y hb hy with hby | hby
      · exact Or.inl (by rw [hax, hby, add_zero])
      · exact Or.inr (by rw [hax, zero_add]; exact hby)
      · exact Or.inr (by rw [hby, add_zero]; exact hax)
      · right
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hax hby ⊢
        have habs : |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        linarith)

@[simp]
theorem mem_counterexampleCone_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ counterexampleCone ↔ x = 0 ∨ 2 * |x 1| < x 0 :=
  Iff.rfl

private def counterexampleEnvelopeCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PointedCone.ofConeComb
    {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ x 0}
    ⟨0, by simp⟩
    (by
      intro x hx y hy a ha b hb
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc
        |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * x 0 + b * y 0 := by nlinarith)

private theorem isProperCone_counterexampleEnvelopeCone :
    IsProperCone counterexampleEnvelopeCone := by
  rw [isProperCone_iff]
  intro x hx hnx
  change |x 1| ≤ x 0 at hx
  change |(-x) 1| ≤ (-x) 0 at hnx
  simp only [PiLp.neg_apply, abs_neg] at hnx
  have habs0 : 0 ≤ |x 1| := abs_nonneg _
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := abs_nonpos_iff.mp (by linarith)
  ext i
  fin_cases i <;> simp [hx0, hx1]

private theorem norm_euclidean2_le_abs_sum (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hnonneg : 0 ≤ 2 * |x.ofLp 0| * |x.ofLp 1| := by positivity
    have hexp : (|x.ofLp 0| + |x.ofLp 1|) ^ 2 =
        x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 2 * |x.ofLp 0| * |x.ofLp 1| := by
      rw [← sq_abs (x.ofLp 0), ← sq_abs (x.ofLp 1)]
      ring
    linarith
  have hnonneg : 0 ≤ |x 0| + |x 1| := by positivity
  nlinarith [norm_nonneg x]

/-- Remark 4.2 counterexample (part 1): `counterexampleCone` is an extensible cone. -/
theorem isExtensibleCone_counterexampleCone : IsExtensibleCone counterexampleCone := by
  refine ⟨counterexampleEnvelopeCone, 1 / 8, isProperCone_counterexampleEnvelopeCone,
    by norm_num, ?_⟩
  intro x hx y hy
  rcases hx with rfl | hx_lt
  · simp at hy
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    have hx0_pos : 0 < x 0 := by linarith [abs_nonneg (x 1)]
    have hnorm : ‖x‖ ≤ x 0 + |x 1| := by
      have h := norm_euclidean2_le_abs_sum x
      rwa [abs_of_pos hx0_pos] at h
    have hd0 : |y 0 - x 0| < (1 / 8) * (x 0 + |x 1|) := by
      have h0 : ‖(y - x) 0‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h0
      linarith
    have hd1 : |y 1 - x 1| < (1 / 8) * (x 0 + |x 1|) := by
      have h1 : ‖(y - x) 1‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 1
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      linarith
    have hy0_lo : (7 / 8) * x 0 - (1 / 8) * |x 1| < y 0 := by linarith [(abs_lt.mp hd0).1]
    have hy1_hi : |y 1| < (9 / 8) * |x 1| + (1 / 8) * x 0 := by
      have htri : |y 1| ≤ |x 1| + |y 1 - x 1| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le (x 1) (y 1 - x 1)
      linarith [(abs_lt.mp hd1).2]
    change |y 1| ≤ y 0
    linarith

/-- Remark 4.2 counterexample (part 2): `counterexampleCone` is not norm-closed. -/
theorem not_isClosed_counterexampleCone :
    ¬ IsClosed (counterexampleCone : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hclosed
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![2 + 1 / (n + 1 : ℝ), 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hu_mem : ∀ n : ℕ, u n ∈ (counterexampleCone : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro n
    right
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, abs_one]
    linarith
  have htend : Filter.Tendsto u Filter.atTop (nhds y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_eq_norm]
    have h0 : (u n - y) 0 = 1 / (n + 1 : ℝ) := by simp [u, y]
    have h1 : (u n - y) 1 = 0 := by simp [u, y]
    have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    calc
      ‖u n - y‖ ≤ |(u n - y) 0| + |(u n - y) 1| := norm_euclidean2_le_abs_sum (u n - y)
      _ = 1 / (n + 1 : ℝ) := by rw [h0, h1, abs_of_nonneg hpos, abs_zero, add_zero]
  have hy_mem : y ∈ counterexampleCone :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hu_mem)
  rcases hy_mem with hy0 | hy_lt
  · have h0 : y 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) hy0
    simp [y] at h0
  · simp [y] at hy_lt

/-- Sharp repair (a) for Remark 4.2: the norm-closure of any extensible cone is extensible. -/
theorem IsExtensibleCone.closure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : PointedCone ℝ X} (hC : IsExtensibleCone C) : IsExtensibleCone C.closure := by
  obtain ⟨C', α, hC'_proper, hα_pos, hball⟩ := hC
  refine ⟨C', α / 2, hC'_proper, half_pos hα_pos, ?_⟩
  intro y hy z hz
  rw [PointedCone.mem_closure] at hy
  rw [Metric.mem_ball] at hz
  have hy_pos : 0 < (α / 2) * ‖y‖ := lt_of_le_of_lt dist_nonneg hz
  have hδ_pos : 0 < ((α / 2) * ‖y‖) / (1 + α) := by positivity
  obtain ⟨x, hxC, hxy⟩ := Metric.mem_closure_iff.mp hy (((α / 2) * ‖y‖) / (1 + α)) hδ_pos
  rw [dist_comm] at hxy
  have hxy_mul : (1 + α) * dist x y < (α / 2) * ‖y‖ := (lt_div_iff₀' (by linarith)).mp hxy
  have hnorm_diff : ‖y‖ - dist x y ≤ ‖x‖ := by
    rw [dist_eq_norm', sub_le_iff_le_add]
    simpa [sub_add_cancel] using norm_add_le x (y - x)
  have hzx : dist z x < α * ‖x‖ := by
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ = dist z y + dist x y := by rw [dist_comm y x]
      _ < (α / 2) * ‖y‖ + dist x y := by linarith
      _ < α * ‖y‖ - α * dist x y := by linarith
      _ = α * (‖y‖ - dist x y) := by ring
      _ ≤ α * ‖x‖ := mul_le_mul_of_nonneg_left hnorm_diff hα_pos.le
  exact hball x hxC (Metric.mem_ball.mpr hzx)

/-- Sharp repair (b) for Remark 4.2: any functional-level cone `{x | α * ‖x‖ ≤ xstar x}` is
norm-closed. -/
theorem isClosed_functionalCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xstar : StrongDual ℝ X) (α : ℝ) :
    IsClosed {x : X | α * ‖x‖ ≤ xstar x} :=
  isClosed_le (continuous_const.mul continuous_norm) xstar.continuous

private def functionalLevelCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xstar : StrongDual ℝ X) (α : ℝ) (hα : 0 ≤ α) : PointedCone ℝ X :=
  PointedCone.ofConeComb
    {x : X | α * ‖x‖ ≤ xstar x}
    ⟨0, by simp⟩
    (by
      intro x hx y hy a ha b hb
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      calc
        α * ‖a • x + b • y‖ ≤ α * (‖a • x‖ + ‖b • y‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hα
        _ = a * (α * ‖x‖) + b * (α * ‖y‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          ring
        _ ≤ a * xstar x + b * xstar y := by nlinarith)

private theorem isProperCone_functionalLevelCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (xstar : StrongDual ℝ X) {α : ℝ} (hα : 0 < α) :
    IsProperCone (functionalLevelCone xstar α hα.le) := by
  rw [isProperCone_iff]
  intro x hx hnx
  change α * ‖x‖ ≤ xstar x at hx
  change α * ‖-x‖ ≤ xstar (-x) at hnx
  rw [norm_neg, map_neg] at hnx
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])

private theorem isExtensibleCone_of_functional_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : PointedCone ℝ X} {xstar : StrongDual ℝ X} {α : ℝ} (hα : 0 < α)
    (hbound : ∀ x ∈ C, α * ‖x‖ ≤ xstar x) :
    IsExtensibleCone C := by
  by_cases hxstar : xstar = 0
  · refine ⟨⊥, 1, by simp [isProperCone_iff], zero_lt_one, ?_⟩
    intro x hx
    have hle : α * ‖x‖ ≤ 0 := by simpa [hxstar] using hbound x hx
    have hx0 : x = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])
    simp [hx0]
  · have hxstar_pos : 0 < ‖xstar‖ := norm_pos_iff.mpr hxstar
    let β : ℝ := min (1 / 2) (α / (4 * ‖xstar‖))
    have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
    refine ⟨functionalLevelCone xstar (α / 4) (by linarith), β,
      isProperCone_functionalLevelCone xstar (by linarith), hβ_pos, ?_⟩
    intro x hx y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff_le1 : ‖y - x‖ ≤ (1 / 2) * ‖x‖ :=
      le_trans hy.le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x))
    have hy_norm : ‖y‖ ≤ (3 / 2) * ‖x‖ := by
      have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa [sub_add_cancel] using norm_add_le x (y - x)
      linarith
    have hdiff_le2 : ‖y - x‖ ≤ (α / (4 * ‖xstar‖)) * ‖x‖ :=
      le_trans hy.le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x))
    have hxstar_diff : |xstar (y - x)| ≤ (α / 4) * ‖x‖ := by
      have h1 : |xstar (y - x)| ≤ ‖xstar‖ * ‖y - x‖ := xstar.le_opNorm (y - x)
      have h2 : ‖xstar‖ * ‖y - x‖ ≤ ‖xstar‖ * ((α / (4 * ‖xstar‖)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hdiff_le2 hxstar_pos.le
      have h3 : ‖xstar‖ * ((α / (4 * ‖xstar‖)) * ‖x‖) = (α / 4) * ‖x‖ := by
        field_simp [hxstar_pos.ne']
      linarith
    have hy_scaled : (α / 4) * ‖y‖ ≤ (3 / 8) * (α * ‖x‖) := by
      have h := mul_le_mul_of_nonneg_left hy_norm (show (0 : ℝ) ≤ α / 4 by linarith)
      linarith
    have hx_nonneg : 0 ≤ α * ‖x‖ := mul_nonneg hα.le (norm_nonneg x)
    have hx_lb : α * ‖x‖ ≤ xstar x := hbound x hx
    have hsub : xstar (y - x) = xstar y - xstar x := map_sub xstar y x
    have hdiff_lb : -((α / 4) * ‖x‖) ≤ xstar (y - x) := (abs_le.mp hxstar_diff).1
    change (α / 4) * ‖y‖ ≤ xstar y
    linarith

/-- Theorem 4.3: a pointed cone `C` in a normed space `X` is extensible if and
only if there exist `x* ∈ StrongDual ℝ X` and `α > 0` such that `α * ‖x‖ ≤ x* x` for all
`x ∈ C`. -/
theorem isExtensibleCone_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : PointedCone ℝ X) :
    IsExtensibleCone C ↔
      ∃ (xstar : StrongDual ℝ X) (α : ℝ), 0 < α ∧ ∀ x ∈ C, α * ‖x‖ ≤ xstar x := by
  classical
  refine ⟨?_, fun ⟨xstar, α, hα, hbound⟩ ↦ isExtensibleCone_of_functional_bound hα hbound⟩
  rintro ⟨C', α, hC'_proper, hα_pos, hball⟩
  by_cases htriv : ∀ x ∈ C, x = 0
  · refine ⟨0, 1, zero_lt_one, fun x hx ↦ by simp [htriv x hx]⟩
  · push Not at htriv
    obtain ⟨x₀, hx₀C, hx₀_ne⟩ := htriv
    have hsubC : (C : Set X) ⊆ (C' : Set X) := subset_of_isExtensibleCone hα_pos hball
    let S : Set X := ⋃ (x ∈ (C : Set X)) (_ : ‖x‖ = 1), Metric.ball x α
    let V : Set X := convexHull ℝ S
    have hS_open : IsOpen S :=
      isOpen_biUnion fun x _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hV_open : IsOpen V := hS_open.convexHull
    have hV_conv : Convex ℝ V := convex_convexHull ℝ S
    have hS_sub : S ⊆ (C' : Set X) := by
      intro y hy
      simp only [S, Set.mem_iUnion] at hy
      obtain ⟨x, hxC, hx_norm, hy_ball⟩ := hy
      exact hball x hxC (by simpa [hx_norm] using hy_ball)
    have hV_sub : V ⊆ (C' : Set X) := convexHull_min hS_sub C'.convex
    have h0_not_S : (0 : X) ∉ S := by
      intro h0S
      simp only [S, Set.mem_iUnion, Metric.mem_ball, dist_zero_left] at h0S
      obtain ⟨x, hxC, hx_norm, h1_lt⟩ := h0S
      rw [hx_norm] at h1_lt
      let ε : ℝ := (α - 1) / 2
      have hε_def : ε = (α - 1) / 2 := rfl
      have hε_pos : 0 < ε := by linarith
      have hεx_mem : ε • x ∈ (C' : Set X) := hsubC (C.smul_mem hε_pos.le hxC)
      have hneg_ball : -(ε • x) ∈ Metric.ball x (α * ‖x‖) := by
        rw [Metric.mem_ball, dist_eq_norm, hx_norm, mul_one]
        have heq : -(ε • x) - x = (-(ε + 1)) • x := by
          rw [neg_smul, add_smul, one_smul]
          abel
        rw [heq, norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith)]
        linarith
      have hεx0 : ε • x = 0 :=
        (isProperCone_iff.mp hC'_proper) (ε • x) hεx_mem (hball x hxC hneg_ball)
      have hnorm0 : ‖ε • x‖ = 0 := by rw [hεx0, norm_zero]
      rw [norm_smul, hx_norm, mul_one, Real.norm_of_nonneg hε_pos.le] at hnorm0
      linarith
    have h0_not_V : (0 : X) ∉ V := by
      intro h0V
      rw [mem_convexHull_iff_exists_fintype] at h0V
      obtain ⟨ι, _inst, w, z, hw_nonneg, hw_sum, hzS, hz_sum⟩ := h0V
      have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ i : ι, w i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw_nonneg i)
        linarith
      obtain ⟨i₀, hi₀_pos⟩ := hex_pos
      have hterm_mem : w i₀ • z i₀ ∈ (C' : Set X) :=
        C'.smul_mem (hw_nonneg i₀) (hS_sub (hzS i₀))
      have hrest_mem : ∑ i ∈ Finset.univ.erase i₀, w i • z i ∈ (C' : Set X) :=
        sum_mem fun i _ ↦ C'.smul_mem (hw_nonneg i) (hS_sub (hzS i))
      have hneg_eq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
        rw [hz_sum] at hsplit
        exact (eq_neg_of_add_eq_zero_right hsplit).symm
      have hprod0 : w i₀ • z i₀ = 0 :=
        (isProperCone_iff.mp hC'_proper) (w i₀ • z i₀) hterm_mem (hneg_eq ▸ hrest_mem)
      have hzi0 : z i₀ = 0 := (smul_eq_zero.mp hprod0).resolve_left hi₀_pos.ne'
      exact h0_not_S (hzi0 ▸ hzS i₀)
    obtain ⟨xstar, hxstar_sep⟩ := geometric_hahn_banach_point_open hV_conv hV_open h0_not_V
    have hxstar_pos : ∀ y ∈ V, 0 < xstar y := fun y hy ↦ by simpa using hxstar_sep y hy
    let u₀ : X := ‖x₀‖⁻¹ • x₀
    have hu₀C : u₀ ∈ C := C.smul_mem (inv_nonneg.mpr (norm_nonneg x₀)) hx₀C
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]
    have hu₀V : u₀ ∈ V := subset_convexHull ℝ S (by
      simp only [S, Set.mem_iUnion, Metric.mem_ball]
      exact ⟨u₀, hu₀C, hu₀_norm, by rw [dist_self]; exact hα_pos⟩)
    have hxstar_ne : xstar ≠ 0 := fun h0 ↦ by
      have hpos := hxstar_pos u₀ hu₀V
      simp [h0] at hpos
    let β : ℝ := (α / 2) * ‖xstar‖
    have hβ_pos : 0 < β := mul_pos (half_pos hα_pos) (norm_pos_iff.mpr hxstar_ne)
    refine ⟨xstar, β, hβ_pos, ?_⟩
    intro x hxC
    rcases eq_or_ne x 0 with rfl | hx_ne
    · simp
    · let u : X := ‖x‖⁻¹ • x
      have huC : u ∈ C := C.smul_mem (inv_nonneg.mpr (norm_nonneg x)) hxC
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
      have hball_u : ∀ z : X, ‖z‖ < α → xstar z < xstar u := by
        intro z hz
        have hmemV : u - z ∈ V := subset_convexHull ℝ S (by
          simp only [S, Set.mem_iUnion, Metric.mem_ball]
          exact ⟨u, huC, hu_norm, by simpa [dist_eq_norm] using hz⟩)
        have hpos := hxstar_pos (u - z) hmemV
        rw [map_sub, sub_pos] at hpos
        exact hpos
      have hop : ‖xstar‖ ≤ xstar u / (α / 2) := by
        have hxstar_u_pos : 0 < xstar u := by
          have h0 := hball_u 0 (by rw [norm_zero]; exact hα_pos)
          simpa using h0
        refine ContinuousLinearMap.opNorm_le_bound xstar
          (div_nonneg hxstar_u_pos.le (half_pos hα_pos).le) ?_
        intro w
        rcases eq_or_ne w 0 with rfl | hw_ne
        · simp
        · let v : X := ((α / 2) / ‖w‖) • w
          have hv_norm : ‖v‖ < α := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
            linarith
          have hpos_v : xstar v < xstar u := hball_u v hv_norm
          have hneg_v : -xstar v < xstar u := by simpa using hball_u (-v) (by simpa using hv_norm)
          have habs_v : |xstar v| ≤ xstar u := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
            ← Real.norm_eq_abs] at habs_v
          rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hw_ne)] at habs_v
          rw [div_mul_eq_mul_div, le_div_iff₀' (half_pos hα_pos)]
          exact habs_v
      have hu_bound : β ≤ xstar u := by
        have h := (le_div_iff₀' (half_pos hα_pos)).mp hop
        simpa [β] using h
      have hsm : xstar u * ‖x‖ = xstar x := by
        rw [map_smul, smul_eq_mul, mul_comm, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_mul]
      calc
        β * ‖x‖ ≤ xstar u * ‖x‖ := mul_le_mul_of_nonneg_right hu_bound (norm_nonneg x)
        _ = xstar x := hsm

/-- Bounded linear functional `x* ∈ StrongDual ℝ X` induced by a nonzero vector `x₀` in
Proposition 4.4, satisfying `x* x₀ = ‖x₀‖ ^ 2` and `‖x*‖ = ‖x₀‖`. -/
noncomputable def inducedFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) : StrongDual ℝ X :=
  ‖x₀‖ • (exists_dual_vector (𝕜 := ℝ) x₀ (norm_ne_zero_iff.mpr hx₀)).choose

@[simp]
theorem inducedFunctional_apply_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    inducedFunctional hx₀ x₀ = ‖x₀‖ ^ 2 := by
  have hspec := (exists_dual_vector (𝕜 := ℝ) x₀ (norm_ne_zero_iff.mpr hx₀)).choose_spec.2
  simp only [inducedFunctional, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hspec, RCLike.ofReal_real_eq_id, id_eq, sq]

@[simp]
theorem norm_inducedFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ‖inducedFunctional hx₀‖ = ‖x₀‖ := by
  have hspec := (exists_dual_vector (𝕜 := ℝ) x₀ (norm_ne_zero_iff.mpr hx₀)).choose_spec.1
  simp only [inducedFunctional, norm_smul, Real.norm_of_nonneg (norm_nonneg x₀), hspec, mul_one]

theorem inducedFunctional_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    inducedFunctional hx₀ ≠ 0 := by
  intro h0
  have hnorm := norm_inducedFunctional hx₀
  rw [h0, norm_zero] at hnorm
  exact hx₀ (norm_eq_zero.mp hnorm.symm)

/-- The canonical extensible cone `{x ∈ X | α * ‖x‖ ≤ inducedFunctional hx₀ x}` induced by a
nonzero vector `x₀` and `α > 0` in Proposition 4.4. -/
noncomputable def inducedExtensibleCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) : PointedCone ℝ X :=
  functionalLevelCone (inducedFunctional hx₀) α hα.le

@[simp]
theorem mem_inducedExtensibleCone_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) (x : X) :
    x ∈ inducedExtensibleCone hx₀ hα ↔ α * ‖x‖ ≤ inducedFunctional hx₀ x :=
  Iff.rfl

theorem mem_inducedExtensibleCone_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) (hα_le : α ≤ ‖x₀‖) :
    x₀ ∈ inducedExtensibleCone hx₀ hα := by
  rw [mem_inducedExtensibleCone_iff, inducedFunctional_apply_self, sq]
  exact mul_le_mul_of_nonneg_right hα_le (norm_nonneg x₀)

theorem isExtensibleCone_inducedExtensibleCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) :
    IsExtensibleCone (inducedExtensibleCone hx₀ hα) :=
  (isExtensibleCone_iff _).mpr ⟨inducedFunctional hx₀, α, hα, fun _ hx ↦ hx⟩

theorem isProperCone_inducedExtensibleCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) :
    IsProperCone (inducedExtensibleCone hx₀ hα) :=
  isProperCone_functionalLevelCone (inducedFunctional hx₀) hα

theorem isClosed_inducedExtensibleCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) :
    IsClosed (inducedExtensibleCone hx₀ hα : Set X) :=
  isClosed_functionalCone (inducedFunctional hx₀) α

/-- Proposition 4.4: for every nonzero vector `x₀` in a normed space `X`, there
exists a proper extensible cone `C` containing `x₀`. -/
theorem exists_extensibleCone_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ∃ C : PointedCone ℝ X, IsExtensibleCone C ∧ x₀ ∈ C ∧ IsProperCone C :=
  let hα : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  ⟨inducedExtensibleCone hx₀ hα,
    isExtensibleCone_inducedExtensibleCone hx₀ hα,
    mem_inducedExtensibleCone_self hx₀ hα le_rfl,
    isProperCone_inducedExtensibleCone hx₀ hα⟩

/-- The nonnegative ray cone `{δ • x₀ | 0 ≤ δ}` generated by `x₀`. -/
def rayCone {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ : X) : PointedCone ℝ X :=
  ℝ ∙₊ x₀

@[simp]
theorem mem_rayCone_iff {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ x : X) :
    x ∈ rayCone x₀ ↔ ∃ δ : ℝ, 0 ≤ δ ∧ x = δ • x₀ := by
  rw [rayCone, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, h.symm⟩, fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, h.symm⟩⟩

private theorem rayCone_le_inducedExtensibleCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) (hα_le : α ≤ ‖x₀‖) :
    rayCone x₀ ≤ inducedExtensibleCone hx₀ hα := by
  intro x hx
  rcases (mem_rayCone_iff x₀ x).mp hx with ⟨δ, hδ, rfl⟩
  exact (inducedExtensibleCone hx₀ hα).smul_mem hδ
    (mem_inducedExtensibleCone_self hx₀ hα hα_le)

/-- Corollary 4.5(1), part 1: for `x₀ ≠ 0`, `rayCone x₀` is a proper cone. -/
theorem isProperCone_rayCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    IsProperCone (rayCone x₀) := by
  let hα : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hsub := rayCone_le_inducedExtensibleCone hx₀ hα le_rfl
  exact isProperCone_iff.mpr fun x hx hnx ↦
    (isProperCone_iff.mp (isProperCone_inducedExtensibleCone hx₀ hα)) x (hsub hx) (hsub hnx)

/-- Corollary 4.5(1), part 2: for `x₀ ≠ 0`, `rayCone x₀` is norm-closed. -/
theorem isClosed_rayCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) :
    IsClosed (rayCone x₀ : Set X) := by
  refine IsSeqClosed.isClosed fun u y hu htend ↦ ?_
  choose δ hδ_nonneg hu_eq using fun n ↦ (mem_rayCone_iff x₀ (u n)).mp (hu n)
  have hnorm_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hδ_formula : ∀ n : ℕ, δ n = inducedFunctional hx₀ (u n) / ‖x₀‖ ^ 2 := by
    intro n
    rw [hu_eq n, map_smul, smul_eq_mul, inducedFunctional_apply_self,
      mul_div_cancel_right₀ _ hnorm_sq.ne']
  let δ₀ : ℝ := inducedFunctional hx₀ y / ‖x₀‖ ^ 2
  have hδ_tend : Filter.Tendsto δ Filter.atTop (nhds δ₀) := by
    have h1 : Filter.Tendsto (fun n ↦ inducedFunctional hx₀ (u n) / ‖x₀‖ ^ 2)
        Filter.atTop (nhds δ₀) :=
      (((inducedFunctional hx₀).continuous.tendsto y).comp htend).div_const (‖x₀‖ ^ 2)
    simpa only [← hδ_formula] using h1
  have hδ₀_nonneg : 0 ≤ δ₀ := ge_of_tendsto' hδ_tend hδ_nonneg
  have hu_tend_smul : Filter.Tendsto u Filter.atTop (nhds (δ₀ • x₀)) := by
    have hsmul : Filter.Tendsto (fun n ↦ δ n • x₀) Filter.atTop (nhds (δ₀ • x₀)) :=
      hδ_tend.smul_const x₀
    simpa only [← hu_eq] using hsmul
  have hy_eq : y = δ₀ • x₀ := tendsto_nhds_unique htend hu_tend_smul
  exact (mem_rayCone_iff x₀ y).mpr ⟨δ₀, hδ₀_nonneg, hy_eq⟩

/-- Corollary 4.5(2): when `α = ‖x₀‖`, `0 ≤ x ≤ y` in `inducedExtensibleCone` implies
`‖x‖ ≤ ‖y‖`. -/
theorem norm_le_of_coneLe_inducedExtensibleCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {x y : X}
    (hx : ConeLe (inducedExtensibleCone hx₀ (norm_pos_iff.mpr hx₀)) 0 x)
    (hxy : ConeLe (inducedExtensibleCone hx₀ (norm_pos_iff.mpr hx₀)) x y) :
    ‖x‖ ≤ ‖y‖ := by
  let hα : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hx_mem : ‖x₀‖ * ‖x‖ ≤ inducedFunctional hx₀ x :=
    (mem_inducedExtensibleCone_iff hx₀ hα x).mp (coneLe_zero_iff.mp hx)
  have hyx_mem : ‖x₀‖ * ‖y - x‖ ≤ inducedFunctional hx₀ (y - x) :=
    (mem_inducedExtensibleCone_iff hx₀ hα (y - x)).mp (coneLe_iff.mp hxy)
  have hyx_nonneg : 0 ≤ inducedFunctional hx₀ (y - x) :=
    le_trans (mul_nonneg hα.le (norm_nonneg _)) hyx_mem
  rw [map_sub, sub_nonneg] at hyx_nonneg
  have hy_ub : inducedFunctional hx₀ y ≤ ‖x₀‖ * ‖y‖ := by
    have h := le_trans (le_abs_self (inducedFunctional hx₀ y)) ((inducedFunctional hx₀).le_opNorm y)
    rwa [norm_inducedFunctional] at h
  have hmul : ‖x₀‖ * ‖x‖ ≤ ‖x₀‖ * ‖y‖ := le_trans hx_mem (le_trans hyx_nonneg hy_ub)
  exact le_of_mul_le_mul_left hmul hα

/-- The weak equivalence relation `f₁ ~_{x₀} f₂` on `[a, b]` induced by a nonzero vector `x₀` via
`inducedFunctional hx₀` (Section 4, line 418). -/
def InducedWeakRel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) (a b : ℝ) (f₁ f₂ : ℝ → X) : Prop :=
  WeakRel (inducedFunctional hx₀) (inducedFunctional_ne_zero hx₀) a b f₁ f₂

theorem inducedWeakRel_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} (hx₀ : x₀ ≠ 0) (a b : ℝ) (f₁ f₂ : ℝ → X) :
    InducedWeakRel hx₀ a b f₁ f₂ =
      WeakRel (inducedFunctional hx₀) (inducedFunctional_ne_zero hx₀) a b f₁ f₂ := by
  unfold InducedWeakRel
  rfl

/-- `f : ℝ → X` is increasing (cone-monotone) on `s ⊆ ℝ` with respect to `C` if
`ConeLe C (f t₁) (f t₂)` whenever `t₁, t₂ ∈ s` and `t₁ ≤ t₂`. -/
def ConeMonotoneOn {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : PointedCone ℝ X) (s : Set ℝ) (f : ℝ → X) : Prop :=
  ∀ ⦃t₁⦄, t₁ ∈ s → ∀ ⦃t₂⦄, t₂ ∈ s → t₁ ≤ t₂ → ConeLe C (f t₁) (f t₂)

theorem coneMonotoneOn_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : PointedCone ℝ X) (s : Set ℝ) (f : ℝ → X) :
    ConeMonotoneOn C s f =
      ∀ ⦃t₁⦄, t₁ ∈ s → ∀ ⦃t₂⦄, t₂ ∈ s → t₁ ≤ t₂ → ConeLe C (f t₁) (f t₂) := by
  unfold ConeMonotoneOn
  rfl

private theorem coneMonotoneOn_smul_of_monotoneOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) (hα_le : α ≤ ‖x₀‖)
    {s : Set ℝ} {g : ℝ → ℝ} (hg : MonotoneOn g s) :
    ConeMonotoneOn (inducedExtensibleCone hx₀ hα) s (fun t ↦ g t • x₀) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [coneLe_iff, ← sub_smul]
  exact rayCone_le_inducedExtensibleCone hx₀ hα hα_le
    ((mem_rayCone_iff x₀ _).mpr ⟨g t₂ - g t₁, sub_nonneg.mpr (hg ht₁ ht₂ ht₁₂), rfl⟩)

private theorem isWBV_smul_of_monotoneOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : ℝ) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc a b)) (y : X) :
    IsWBV a b (fun t ↦ g t • y) := by
  rw [isWBV_iff]
  intro ystar
  let c : ℝ := ystar y
  have hcomp : ∀ t : ℝ, ystar (g t • y) = g t * c := fun t ↦ by
    simp [c, map_smul, smul_eq_mul]
  simp only [hcomp]
  have hbv_nonneg : ∀ d : ℝ, 0 ≤ d → BoundedVariationOn (fun t ↦ g t * d) (Set.Icc a b) := by
    intro d hd
    have hmono : MonotoneOn (fun t ↦ g t * d) (Set.Icc a b) :=
      fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ mul_le_mul_of_nonneg_right (hg ht₁ ht₂ ht₁₂) hd
    refine hmono.boundedVariationOn (C := max |g a * d| |g b * d|) ?_
    intro t ht
    have hlo : g a * d ≤ g t * d := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    have hhi : g t * d ≤ g b * d := hmono ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hlo),
      le_trans hhi ((le_abs_self _).trans (le_max_right _ _))⟩
  rcases le_total 0 c with hc | hc
  · exact hbv_nonneg c hc
  · have hbv := hbv_nonneg (-c) (neg_nonneg.mpr hc)
    rw [BoundedVariationOn, eVariationOn] at hbv ⊢
    have hed : ∀ u : ℕ → ℝ, ∀ i : ℕ,
        edist (g (u (i + 1)) * c) (g (u i) * c) =
          edist (g (u (i + 1)) * (-c)) (g (u i) * (-c)) := by
      intro u i
      rw [← edist_neg_neg]
      simp only [mul_neg]
    simpa only [hed] using hbv

/-- Theorem 4.6 (`\label{12}`, Jordan Decomposition for WBV-functions): for any WBV-function
`f : ℝ → X` on `[a, b]` and nonzero `x₀ : X`, there exist a proper extensible cone `C` and
`C`-increasing WBV-functions `f₁, f₂ : ℝ → X` such that `f ~_{x₀} f₁ - f₂`. -/
theorem jordan_decomposition_wbv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : ℝ) (f : ℝ → X) (hf : IsWBV a b f) {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ∃ (C : PointedCone ℝ X) (f₁ f₂ : ℝ → X),
      IsExtensibleCone C ∧ IsProperCone C ∧
      ConeMonotoneOn C (Set.Icc a b) f₁ ∧ ConeMonotoneOn C (Set.Icc a b) f₂ ∧
      IsWBV a b f₁ ∧ IsWBV a b f₂ ∧ InducedWeakRel hx₀ a b f (f₁ - f₂) := by
  let hα : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let C : PointedCone ℝ X := inducedExtensibleCone hx₀ hα
  have hbv_x0 : BoundedVariationOn (fun t ↦ inducedFunctional hx₀ (f t)) (Set.Icc a b) :=
    (isWBV_iff a b f).mp hf (inducedFunctional hx₀)
  obtain ⟨g₁, g₂, hg₁_mono, hg₂_mono, hdecomp⟩ :=
    hbv_x0.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hnorm_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos hα
  let h₁ : ℝ → ℝ := fun t ↦ g₁ t / ‖x₀‖ ^ 2
  let h₂ : ℝ → ℝ := fun t ↦ g₂ t / ‖x₀‖ ^ 2
  have hh₁_mono : MonotoneOn h₁ (Set.Icc a b) :=
    fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ div_le_div_of_nonneg_right (hg₁_mono ht₁ ht₂ ht₁₂) hnorm_sq.le
  have hh₂_mono : MonotoneOn h₂ (Set.Icc a b) :=
    fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ div_le_div_of_nonneg_right (hg₂_mono ht₁ ht₂ ht₁₂) hnorm_sq.le
  let f₁ : ℝ → X := fun t ↦ h₁ t • x₀
  let f₂ : ℝ → X := fun t ↦ h₂ t • x₀
  refine ⟨C, f₁, f₂,
    isExtensibleCone_inducedExtensibleCone hx₀ hα,
    isProperCone_inducedExtensibleCone hx₀ hα,
    coneMonotoneOn_smul_of_monotoneOn hx₀ hα le_rfl hh₁_mono,
    coneMonotoneOn_smul_of_monotoneOn hx₀ hα le_rfl hh₂_mono,
    isWBV_smul_of_monotoneOn a b hh₁_mono x₀,
    isWBV_smul_of_monotoneOn a b hh₂_mono x₀, ?_⟩
  rw [inducedWeakRel_def, weakRel_def]
  intro t _
  have hval : inducedFunctional hx₀ (f t) = g₁ t - g₂ t := congrFun hdecomp t
  simp only [f₁, f₂, h₁, h₂, Pi.sub_apply, map_sub, map_smul, smul_eq_mul,
    inducedFunctional_apply_self, div_mul_cancel₀ _ hnorm_sq.ne', hval]
  ring

/-- Lemma 4.7: if `f : ℝ → X` is increasing on `[a, b]` with respect to
`inducedExtensibleCone hx₀ hα`, then `t ↦ inducedFunctional hx₀ (f t)` is monotone on `[a, b]`
and `f ~_{x₀} (fun t ↦ (inducedFunctional hx₀ (f t) / ‖x₀‖ ^ 2) • x₀)`. -/
theorem monotoneOn_inducedFunctional_and_inducedWeakRel {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) (a b : ℝ) (f : ℝ → X)
    (hf : ConeMonotoneOn (inducedExtensibleCone hx₀ hα) (Set.Icc a b) f) :
    MonotoneOn (fun t ↦ inducedFunctional hx₀ (f t)) (Set.Icc a b) ∧
      InducedWeakRel hx₀ a b f (fun t ↦ (inducedFunctional hx₀ (f t) / ‖x₀‖ ^ 2) • x₀) := by
  refine ⟨?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hmem : α * ‖f t₂ - f t₁‖ ≤ inducedFunctional hx₀ (f t₂ - f t₁) :=
      (mem_inducedExtensibleCone_iff hx₀ hα (f t₂ - f t₁)).mp (coneLe_iff.mp (hf ht₁ ht₂ ht₁₂))
    have hnonneg : 0 ≤ inducedFunctional hx₀ (f t₂ - f t₁) :=
      le_trans (mul_nonneg hα.le (norm_nonneg _)) hmem
    rw [map_sub, sub_nonneg] at hnonneg
    exact hnonneg
  · rw [inducedWeakRel_def, weakRel_def]
    intro t _
    have hnorm_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    simp only [map_sub, map_smul, smul_eq_mul, inducedFunctional_apply_self,
      div_mul_cancel₀ _ hnorm_sq.ne', sub_self]

/-- Corollary 4.8: specialization of Lemma 4.7 when `‖x₀‖ = 1`. -/
theorem monotoneOn_inducedFunctional_and_inducedWeakRel_of_norm_eq_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) (hx₀_norm : ‖x₀‖ = 1)
    {α : ℝ} (hα : 0 < α) (a b : ℝ) (f : ℝ → X)
    (hf : ConeMonotoneOn (inducedExtensibleCone hx₀ hα) (Set.Icc a b) f) :
    MonotoneOn (fun t ↦ inducedFunctional hx₀ (f t)) (Set.Icc a b) ∧
      InducedWeakRel hx₀ a b f (fun t ↦ inducedFunctional hx₀ (f t) • x₀) := by
  obtain ⟨hmono, hrel⟩ := monotoneOn_inducedFunctional_and_inducedWeakRel hx₀ hα a b f hf
  refine ⟨hmono, ?_⟩
  simpa [hx₀_norm] using hrel

/-- Theorem 4.9: in any normed space `X` of dimension `> 1`, for every nonzero
`x₀ : X` there exists a WBV-function `f : ℝ → X` on `[a, b]` such that any cone-monotone
decomposition `f ~_{x₀} f₁ - f₂` must satisfy `f₁ ~_{x₀} f₂`. -/
theorem exists_isWBV_weakRel_of_one_lt_rank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrank : 1 < Module.rank ℝ X) (a b : ℝ) {x₀ : X} (hx₀ : x₀ ≠ 0) {α : ℝ} (hα : 0 < α) :
    ∃ f : ℝ → X,
      IsWBV a b f ∧
      ∀ (f₁ f₂ : ℝ → X),
        ConeMonotoneOn (inducedExtensibleCone hx₀ hα) (Set.Icc a b) f₁ →
        ConeMonotoneOn (inducedExtensibleCone hx₀ hα) (Set.Icc a b) f₂ →
        InducedWeakRel hx₀ a b f (f₁ - f₂) →
        InducedWeakRel hx₀ a b f₁ f₂ := by
  let φ : X →ₗ[ℝ] ℝ := (inducedFunctional hx₀).toLinearMap
  have hnorm_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  let e : X := (‖x₀‖ ^ 2)⁻¹ • x₀
  have hφe : φ e = 1 := by
    simp only [φ, e, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul,
      inducedFunctional_apply_self, inv_mul_cancel₀ hnorm_sq.ne']
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := by
    intro hker_bot
    have htop : (⊤ : Submodule ℝ X) ≤ Submodule.span ℝ ({e} : Set X) := by
      intro x _
      have hsub_ker : x - (φ x) • e ∈ LinearMap.ker φ := by
        simp [LinearMap.mem_ker, hφe]
      rw [hker_bot, Submodule.mem_bot, sub_eq_zero] at hsub_ker
      rw [hsub_ker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hrank_le : Module.rank ℝ X ≤ 1 := by
      calc
        Module.rank ℝ X = Module.rank ℝ (⊤ : Submodule ℝ X) := (rank_top ℝ X).symm
        _ ≤ Module.rank ℝ (Submodule.span ℝ ({e} : Set X)) := Submodule.rank_mono htop
        _ ≤ 1 := by simpa using rank_span_le ({e} : Set X)
    exact not_lt_of_ge hrank_le hrank
  obtain ⟨y, hy_ker, hy_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  have hy_ker_val : inducedFunctional hx₀ y = 0 := hy_ker
  refine ⟨fun t ↦ t • y, isWBV_smul_of_monotoneOn a b (fun _ _ _ _ h ↦ h) y, ?_⟩
  intro f₁ f₂ _ _ hrel
  rw [inducedWeakRel_def, weakRel_def] at hrel ⊢
  intro t ht
  have h0 : inducedFunctional hx₀ (t • y - (f₁ - f₂) t) = 0 := hrel t ht
  rw [Pi.sub_apply, map_sub] at h0
  simp only [map_smul, smul_eq_mul, hy_ker_val, mul_zero, zero_sub, neg_eq_zero] at h0
  exact h0

end ExtensibleCones

end Papers.arxiv_2504_07588

end
