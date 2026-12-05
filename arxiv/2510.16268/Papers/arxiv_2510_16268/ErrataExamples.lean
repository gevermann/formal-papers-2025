module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples Documenting Source Statement Discrepancies (Examples & Best Approximation)

Formal counterexamples and boundary calculations accompanying the formalization of Babu, Ratna
Babu, and Negash (*Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying $(f, g)$-Weakly
Contractive Condition And Invariant Approximation Results*, `arXiv:2510.16268v1`,
`D_Ratna_Babu.tex`).

## Main declarations

- **Piecewise self-maps on $(0, 1]$**: `ex110LiteralT`, `ex110Literalf`, `ex110Literalg`,
  `range_ex110Literalg_union_ex110LiteralT_subset_ex110Literalf`, `dist_ex110Literal_g_T_one`,
  `not_azamShakeel_ineq_ex110Literal_of_map_zero`, `not_isAzamShakeelContractive_ex110Literal`,
  `dist_ex110LiteralT_two_thirds_five_sixths`,
  `dist_ex110LiteralT_two_thirds_five_sixths_ne_one_sixth`,
  `not_isFGWeaklyContractive_ex110Literal`.
- **Piecewise self-maps on $(1/4, 1]$**: `ex25LiteralT`, `ex25Literalf`, `ex25Literalg`,
  `mem_closure_range_ex25LiteralT_two_thirds`, `not_mem_range_ex25Literalf_two_thirds`,
  `not_closure_range_subset_range_ex25Literalf`.
- **Non-closed best-approximation set in $\mathbb{R}^2$**: `puncturedUnitCircle`,
  `metricProjSet_puncturedUnitCircle_zero`, `not_isClosed_metricProjSet_puncturedUnitCircle`.
- **Inconsistency of unguarded strict best-approximation inequalities**:
  `not_strict_bestApprox_ineq_all`, `not_strict_bestApprox_ineq_anchor`.

## Source correspondence

- `D_Ratna_Babu.tex` (`arXiv:2510.16268v1`):
  - Example 1.10 (lines 185–214): `ex110LiteralT`, `ex110Literalf`, `ex110Literalg`,
    `range_ex110Literalg_union_ex110LiteralT_subset_ex110Literalf`, `dist_ex110Literal_g_T_one`,
    `not_isAzamShakeelContractive_ex110Literal`, `dist_ex110LiteralT_two_thirds_five_sixths`,
    `not_isFGWeaklyContractive_ex110Literal`.
  - Example 2.5 (lines 578–649): `ex25LiteralT`, `ex25Literalf`, `ex25Literalg`,
    `mem_closure_range_ex25LiteralT_two_thirds`, `not_mem_range_ex25Literalf_two_thirds`,
    `not_closure_range_subset_range_ex25Literalf`.
  - Lemma 3.3 (lines 767–769): `puncturedUnitCircle`, `metricProjSet_puncturedUnitCircle_zero`,
    `not_isClosed_metricProjSet_puncturedUnitCircle`.
  - Theorem 3.5 (lines 806–839): `not_strict_bestApprox_ineq_all`,
    `not_strict_bestApprox_ineq_anchor`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Metric Set
open scoped Topology

/-! ### Discrepancy 1: Literal maps on $(0, 1]$ -/

section Discrepancy1

/-- Literal self-map $T$ on $(0, 1]$ given by $T(x) = 1/2$ on $(0, 2/3)$, $T(x) = 1 - x/2$ on
$[2/3, 1)$, and $T(1) = 2/3$. -/
noncomputable def ex110LiteralT (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 2 / 3, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1 h2
    · constructor <;> norm_num
    · constructor <;> linarith
    · constructor <;> norm_num⟩

/-- Unfolding identity for `ex110LiteralT`. -/
lemma ex110LiteralT_def (x : Ioc (0 : ℝ) 1) :
    ex110LiteralT x =
      ⟨if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 2 / 3, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1 h2
        · constructor <;> norm_num
        · constructor <;> linarith
        · constructor <;> norm_num⟩ := by
  rfl

/-- Underlying real value of `ex110LiteralT x`. -/
@[simp, grind =]
lemma coe_ex110LiteralT (x : Ioc (0 : ℝ) 1) :
    (ex110LiteralT x : ℝ) =
      if x.1 < 2 / 3 then 1 / 2 else if x.1 < 1 then 1 - x.1 / 2 else 2 / 3 := by
  rfl

/-- Literal companion self-map $f$ on $(0, 1]$ given by $f(x) = 1/3$ on $(0, 2/3)$,
$f(x) = 4/3 - x$ on $[2/3, 1)$, and $f(1) = 1$. -/
noncomputable def ex110Literalf (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1 h2
    · constructor <;> norm_num
    · constructor <;> linarith
    · constructor <;> norm_num⟩

/-- Unfolding identity for `ex110Literalf`. -/
lemma ex110Literalf_def (x : Ioc (0 : ℝ) 1) :
    ex110Literalf x =
      ⟨if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1 h2
        · constructor <;> norm_num
        · constructor <;> linarith
        · constructor <;> norm_num⟩ := by
  rfl

/-- Underlying real value of `ex110Literalf x`. -/
@[simp, grind =]
lemma coe_ex110Literalf (x : Ioc (0 : ℝ) 1) :
    (ex110Literalf x : ℝ) =
      if x.1 < 2 / 3 then 1 / 3 else if x.1 < 1 then 4 / 3 - x.1 else 1 := by
  rfl

/-- Literal companion self-map $g$ on $(0, 1]$ given by $g(x) = 1/2$ on $(0, 2/3)$ and
$g(x) = 1 - x/2$ on $[2/3, 1]$. -/
noncomputable def ex110Literalg (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1
    · constructor <;> norm_num
    · constructor <;> linarith⟩

/-- Unfolding identity for `ex110Literalg`. -/
lemma ex110Literalg_def (x : Ioc (0 : ℝ) 1) :
    ex110Literalg x =
      ⟨if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1
        · constructor <;> norm_num
        · constructor <;> linarith⟩ := by
  rfl

/-- Underlying real value of `ex110Literalg x`. -/
@[simp, grind =]
lemma coe_ex110Literalg (x : Ioc (0 : ℝ) 1) :
    (ex110Literalg x : ℝ) = if x.1 < 2 / 3 then 1 / 2 else 1 - x.1 / 2 := by
  rfl

/-- The piecewise maps `(ex110LiteralT, ex110Literalf, ex110Literalg)` satisfy
`range ex110Literalg ∪ range ex110LiteralT ⊆ range ex110Literalf` on $(0, 1]$. -/
theorem range_ex110Literalg_union_ex110LiteralT_subset_ex110Literalf :
    range ex110Literalg ∪ range ex110LiteralT ⊆ range ex110Literalf := by
  have hsubG : range ex110Literalg ⊆ range ex110Literalf := by
    rintro _ ⟨x, rfl⟩
    rcases lt_or_ge x.1 (2 / 3) with hx | hx
    · refine ⟨⟨5 / 6, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
      simp only [coe_ex110Literalf, coe_ex110Literalg, hx, ↓reduceIte]
      norm_num
    · have hx1 : x.1 ≤ 1 := x.2.2
      refine ⟨⟨1 / 3 + x.1 / 2, mem_Ioc.mpr ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
      have hnot_lt : ¬ (1 / 3 + x.1 / 2 : ℝ) < 2 / 3 := by linarith
      have hlt1 : (1 / 3 + x.1 / 2 : ℝ) < 1 := by linarith
      simp only [coe_ex110Literalf, coe_ex110Literalg, hnot_lt, hlt1, not_lt.mpr hx, ↓reduceIte]
      ring
  refine union_subset hsubG ?_
  rintro _ ⟨x, rfl⟩
  rcases lt_or_eq_of_le x.2.2 with hx1 | hx1
  · have hEq : ex110LiteralT x = ex110Literalg x := by
      apply Subtype.ext
      simp only [coe_ex110LiteralT, coe_ex110Literalg, hx1, ↓reduceIte]
    rw [hEq]
    exact hsubG ⟨x, rfl⟩
  · refine ⟨⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
    have hnot_lt : ¬ (x.1 < 2 / 3) := by linarith
    have hnot_lt1 : ¬ (x.1 < 1) := by linarith
    simp only [coe_ex110Literalf, coe_ex110LiteralT, hnot_lt, hnot_lt1, ↓reduceIte]
    norm_num

/-- At the right endpoint $1 \in (0, 1]$, `ex110Literalg` evaluates to $1/2$ while `ex110LiteralT`
evaluates to $2/3$, giving $d(g(1), T(1)) = 1/6$. -/
theorem dist_ex110Literal_g_T_one :
    dist (ex110Literalg ⟨1, by norm_num⟩) (ex110LiteralT ⟨1, by norm_num⟩) = 1 / 6 := by
  rw [Subtype.dist_eq, coe_ex110Literalg, coe_ex110LiteralT, Real.dist_eq]
  norm_num

/-- For every $\psi : \mathbb{R} \to \mathbb{R}$ satisfying $\psi(0) = 0$, the Azam–Shakeel
distance bound fails for `(ex110LiteralT, ex110Literalf, ex110Literalg)` at $x = y = 1$. -/
theorem not_azamShakeel_ineq_ex110Literal_of_map_zero {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) :
    ¬ (∀ x y : Ioc (0 : ℝ) 1,
      dist (ex110Literalg x) (ex110LiteralT y) ≤
        dist (ex110Literalf x) (ex110Literalf y) -
          ψ (dist (ex110Literalf x) (ex110Literalf y))) := by
  intro h
  have h1 := h ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  rw [dist_ex110Literal_g_T_one, dist_self, hψ0, sub_zero] at h1
  norm_num at h1

/-- The literal triple `(ex110LiteralT, ex110Literalf, ex110Literalg)` on $(0, 1]$ does not satisfy
`IsAzamShakeelContractive`. -/
theorem not_isAzamShakeelContractive_ex110Literal :
    ¬ IsAzamShakeelContractive ex110LiteralT ex110Literalf ex110Literalg := by
  rw [isAzamShakeelContractive_iff]
  rintro ⟨ψ, hψ, hdist⟩
  exact not_azamShakeel_ineq_ex110Literal_of_map_zero hψ.map_zero hdist

/-- At $x = 2/3$ and $y = 5/6$, `ex110LiteralT` takes values $2/3$ and $7/12$, so
$d(T(2/3), T(5/6)) = 1/12$. -/
theorem dist_ex110LiteralT_two_thirds_five_sixths :
    dist (ex110LiteralT ⟨2 / 3, by norm_num⟩) (ex110LiteralT ⟨5 / 6, by norm_num⟩) = 1 / 12 := by
  rw [Subtype.dist_eq, coe_ex110LiteralT, coe_ex110LiteralT, Real.dist_eq]
  norm_num

/-- Consequently, $d(T(2/3), T(5/6))$ for `ex110LiteralT` is distinct from $1/6$. -/
theorem dist_ex110LiteralT_two_thirds_five_sixths_ne_one_sixth :
    dist (ex110LiteralT ⟨2 / 3, by norm_num⟩) (ex110LiteralT ⟨5 / 6, by norm_num⟩) ≠ 1 / 6 := by
  rw [dist_ex110LiteralT_two_thirds_five_sixths]
  norm_num

/-- The literal triple `(ex110LiteralT, ex110Literalf, ex110Literalg)` also fails
`IsFGWeaklyContractive` at $x = 2/3$ and $y = 5/6$. -/
theorem not_isFGWeaklyContractive_ex110Literal :
    ¬ IsFGWeaklyContractive ex110LiteralT ex110Literalf ex110Literalg := by
  rw [isFGWeaklyContractive_iff]
  rintro ⟨ψ, hψ, hdist⟩
  let x : Ioc (0 : ℝ) 1 := ⟨2 / 3, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  let y : Ioc (0 : ℝ) 1 := ⟨5 / 6, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hle := (hdist x y).trans (min_le_left _ _)
  have hT : dist (ex110LiteralT x) (ex110LiteralT y) = 1 / 12 := by
    simp only [Subtype.dist_eq, coe_ex110LiteralT, Real.dist_eq, x, y]
    norm_num
  have hfg : dist (ex110Literalf x) (ex110Literalg y) = 1 / 12 := by
    simp only [Subtype.dist_eq, coe_ex110Literalf, coe_ex110Literalg, Real.dist_eq, x, y]
    norm_num
  rw [hT, hfg] at hle
  linarith [hψ.map_pos (by norm_num : (0 : ℝ) < 1 / 12)]

end Discrepancy1

/-! ### Discrepancy 2: Closure-range failure on $(1/4, 1]$ -/

section Discrepancy2

/-- Self-map $T$ on $(1/4, 1]$ given by $T(x) = 1/2$ on $(1/4, 2/3]$ and $T(x) = 1 - x/2$ on
$(2/3, 1]$. -/
noncomputable def ex25LiteralT (x : Ioc (1 / 4 : ℝ) 1) : Ioc (1 / 4 : ℝ) 1 :=
  ⟨if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1
    · constructor <;> norm_num
    · constructor <;> linarith⟩

/-- Unfolding identity for `ex25LiteralT`. -/
lemma ex25LiteralT_def (x : Ioc (1 / 4 : ℝ) 1) :
    ex25LiteralT x =
      ⟨if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1
        · constructor <;> norm_num
        · constructor <;> linarith⟩ := by
  rfl

/-- Underlying real value of `ex25LiteralT x`. -/
@[simp, grind =]
lemma coe_ex25LiteralT (x : Ioc (1 / 4 : ℝ) 1) :
    (ex25LiteralT x : ℝ) = if x.1 ≤ 2 / 3 then 1 / 2 else 1 - x.1 / 2 := by
  rfl

/-- Companion self-map $f$ on $(1/4, 1]$ (with lower endpoint $1/4$ restored) given by $f(x) = 1$
on $(1/4, 2/3]$ and $f(x) = 4/3 - x$ on $(2/3, 1]$. -/
noncomputable def ex25Literalf (x : Ioc (1 / 4 : ℝ) 1) : Ioc (1 / 4 : ℝ) 1 :=
  ⟨if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1
    · constructor <;> norm_num
    · constructor <;> linarith⟩

/-- Unfolding identity for `ex25Literalf`. -/
lemma ex25Literalf_def (x : Ioc (1 / 4 : ℝ) 1) :
    ex25Literalf x =
      ⟨if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1
        · constructor <;> norm_num
        · constructor <;> linarith⟩ := by
  rfl

/-- Underlying real value of `ex25Literalf x`. -/
@[simp, grind =]
lemma coe_ex25Literalf (x : Ioc (1 / 4 : ℝ) 1) :
    (ex25Literalf x : ℝ) = if x.1 ≤ 2 / 3 then 1 else 4 / 3 - x.1 := by
  rfl

/-- Companion self-map $g$ on $(1/4, 1]$ (with lower endpoint $1/4$ restored) given by
$g(x) = 1/3$ on $(1/4, 2/3)$ and $g(x) = 4/3 - x$ on $[2/3, 1]$. -/
noncomputable def ex25Literalg (x : Ioc (1 / 4 : ℝ) 1) : Ioc (1 / 4 : ℝ) 1 :=
  ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
    rcases x with ⟨v, hv0, hv1⟩
    split_ifs with h1
    · constructor <;> norm_num
    · constructor <;> linarith⟩

/-- Unfolding identity for `ex25Literalg`. -/
lemma ex25Literalg_def (x : Ioc (1 / 4 : ℝ) 1) :
    ex25Literalg x =
      ⟨if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1, by
        rcases x with ⟨v, hv0, hv1⟩
        split_ifs with h1
        · constructor <;> norm_num
        · constructor <;> linarith⟩ := by
  rfl

/-- Underlying real value of `ex25Literalg x`. -/
@[simp, grind =]
lemma coe_ex25Literalg (x : Ioc (1 / 4 : ℝ) 1) :
    (ex25Literalg x : ℝ) = if x.1 < 2 / 3 then 1 / 3 else 4 / 3 - x.1 := by
  rfl

/-- The point $2/3 \in (1/4, 1]$ belongs to the closure of `Set.range ex25LiteralT`, approached by
$T(2/3 + \delta) = 2/3 - \delta / 2$ for small $\delta > 0$. -/
theorem mem_closure_range_ex25LiteralT_two_thirds :
    (⟨2 / 3, by norm_num⟩ : Ioc (1 / 4 : ℝ) 1) ∈ closure (range ex25LiteralT) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε (1 / 3)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
  let x : Ioc (1 / 4 : ℝ) 1 := ⟨2 / 3 + δ, by constructor <;> linarith⟩
  refine ⟨ex25LiteralT x, ⟨x, rfl⟩, ?_⟩
  have hnot_le : ¬ (x.1 ≤ 2 / 3) := by
    change ¬ (2 / 3 + δ ≤ 2 / 3)
    linarith
  simp only [Subtype.dist_eq, coe_ex25LiteralT, hnot_le, ↓reduceIte, Real.dist_eq]
  change |2 / 3 - (1 - (2 / 3 + δ) / 2)| < ε
  have heq : 2 / 3 - (1 - (2 / 3 + δ) / 2) = δ / 2 := by ring
  rw [heq, abs_of_pos (half_pos hδ_pos)]
  linarith

/-- The point $2/3 \in (1/4, 1]$ does not lie in `Set.range ex25Literalf`. -/
theorem not_mem_range_ex25Literalf_two_thirds :
    (⟨2 / 3, by norm_num⟩ : Ioc (1 / 4 : ℝ) 1) ∉ range ex25Literalf := by
  rintro ⟨⟨v, hv0, hv1⟩, hv⟩
  have hval : (ex25Literalf ⟨v, hv0, hv1⟩ : ℝ) = 2 / 3 := congr_arg Subtype.val hv
  rw [coe_ex25Literalf] at hval
  split_ifs at hval with hle <;> linarith

/-- Consequently, `closure (Set.range ex25LiteralT)` is not contained in
`Set.range ex25Literalf`. -/
theorem not_closure_range_subset_range_ex25Literalf :
    ¬ (closure (range ex25LiteralT) ⊆ range ex25Literalf) :=
  fun h ↦ not_mem_range_ex25Literalf_two_thirds (h mem_closure_range_ex25LiteralT_two_thirds)

end Discrepancy2

/-! ### Discrepancy 4: Non-closed metric projection set onto the punctured unit circle -/

section Discrepancy4

/-- The punctured unit circle $S^1 \setminus \{e_0\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def puncturedUnitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  sphere 0 1 \ {EuclideanSpace.single 0 1}

/-- Unfolding identity for `puncturedUnitCircle`. -/
lemma puncturedUnitCircle_def :
    puncturedUnitCircle =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {EuclideanSpace.single 0 1} := by
  rfl

/-- Membership characterization for `puncturedUnitCircle`. -/
@[simp, grind =]
lemma mem_puncturedUnitCircle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ puncturedUnitCircle ↔
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ x ≠ EuclideanSpace.single 0 1 := by
  exact Iff.rfl

private lemma single_one_mem_puncturedUnitCircle :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ puncturedUnitCircle := by
  rw [mem_puncturedUnitCircle_iff, mem_sphere_zero_iff_norm]
  refine ⟨by simp, fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- The best-approximation set `NormedSpace.metricProjSet puncturedUnitCircle 0` coincides with
`puncturedUnitCircle` itself, since `Metric.infDist 0 puncturedUnitCircle = 1`. -/
theorem metricProjSet_puncturedUnitCircle_zero :
    NormedSpace.metricProjSet puncturedUnitCircle 0 = puncturedUnitCircle := by
  have hne : puncturedUnitCircle.Nonempty := ⟨_, single_one_mem_puncturedUnitCircle⟩
  have hdist_one : ∀ y ∈ puncturedUnitCircle, dist (0 : EuclideanSpace ℝ (Fin 2)) y = 1 := by
    intro y hy
    rw [dist_zero_left]
    exact mem_sphere_zero_iff_norm.mp hy.1
  have hinf : infDist (0 : EuclideanSpace ℝ (Fin 2)) puncturedUnitCircle = 1 := by
    refine le_antisymm ?_ ((le_infDist hne).mpr fun y hy ↦ (hdist_one y hy).ge)
    calc infDist (0 : EuclideanSpace ℝ (Fin 2)) puncturedUnitCircle
        ≤ dist 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
          infDist_le_dist_of_mem single_one_mem_puncturedUnitCircle
      _ = 1 := hdist_one _ single_one_mem_puncturedUnitCircle
  ext y
  rw [NormedSpace.mem_metricProjSet_iff, hinf]
  exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, hdist_one y hy⟩⟩

/-- The best-approximation set `NormedSpace.metricProjSet puncturedUnitCircle 0` is not closed in
`EuclideanSpace ℝ (Fin 2)`, as witnessed by $(\cos(1/(n+1)), \sin(1/(n+1))) \to (1, 0)$. -/
theorem not_isClosed_metricProjSet_puncturedUnitCircle :
    ¬ IsClosed (NormedSpace.metricProjSet puncturedUnitCircle 0) := by
  rw [metricProjSet_puncturedUnitCircle_zero]
  intro hcl
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    Real.cos (θ n) • e₀ + Real.sin (θ n) • e₁
  have hu_mem : ∀ n, u n ∈ puncturedUnitCircle := by
    intro n
    rw [mem_puncturedUnitCircle_iff, mem_sphere_zero_iff_norm]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (u n) 0 = Real.cos (θ n) := by simp [u, e₀, e₁]
      have h1 : (u n) 1 = Real.sin (θ n) := by simp [u, e₀, e₁]
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq,
        Real.sqrt_one]
    · have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      have hu1 : (u n) 1 = Real.sin (θ n) := by simp [u, e₀, e₁]
      have he1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
      rw [hu1, he1] at hc1
      have hpos : 0 < θ n := by positivity
      have hlt_pi : θ n < Real.pi := by
        have hle1 : θ n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith [Real.two_le_pi]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' hc1
  have hθ_tend : Tendsto θ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Continuous (fun t : ℝ ↦ Real.cos t • e₀ + Real.sin t • e₁) :=
    (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hu_tend : Tendsto u atTop (𝓝 e₀) := by
    have hlim := (hcont.tendsto 0).comp hθ_tend
    simpa [u, Function.comp_def] using hlim
  have hmem := hcl.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  exact hmem.2 rfl

end Discrepancy4

/-! ### Discrepancy 6: Inconsistency of unguarded strict best-approximation inequalities -/

section Discrepancy6

variable {X : Type*} [MetricSpace X]

/-- Whenever `NormedSpace.metricProjSet M u` is nonempty, the universally quantified strict
inequality $\forall a \in P_M(u),\, \forall x \in X,\, d(x, Ta) < d(x, fa) \land d(x, Ta) <
d(x, ga)$ is false (evaluating at $x = fa$ yields $d(fa, Ta) < 0$). -/
theorem not_strict_bestApprox_ineq_all (T f g : X → X) (M : Set X) (u : X)
    (hne : (NormedSpace.metricProjSet M u).Nonempty) :
    ¬ (∀ a ∈ NormedSpace.metricProjSet M u, ∀ x : X,
      dist x (T a) < dist x (f a) ∧ dist x (T a) < dist x (g a)) := by
  intro h
  obtain ⟨a, ha⟩ := hne
  have hlt := (h a ha (f a)).1
  rw [dist_self] at hlt
  exact not_lt_of_ge dist_nonneg hlt

/-- Even at the single anchor point $u$, if `NormedSpace.metricProjSet M u` is nonempty,
$T(M) \subseteq M$, and $f(P_M(u)) \subseteq P_M(u)$, then $\forall a \in P_M(u),\, d(u, Ta) <
d(u, fa)$ is false because $d(u, fa) = \mathrm{infDist}(u, M) \le d(u, Ta)$. -/
theorem not_strict_bestApprox_ineq_anchor {T f : X → X} {M : Set X} {u : X}
    (hne : (NormedSpace.metricProjSet M u).Nonempty)
    (hT : MapsTo T M M)
    (hf : MapsTo f (NormedSpace.metricProjSet M u) (NormedSpace.metricProjSet M u)) :
    ¬ (∀ a ∈ NormedSpace.metricProjSet M u, dist u (T a) < dist u (f a)) := by
  intro h
  obtain ⟨a, ha⟩ := hne
  have haM : a ∈ M := (NormedSpace.mem_metricProjSet_iff.mp ha).1
  have hTa_ge : infDist u M ≤ dist u (T a) := infDist_le_dist_of_mem (hT haM)
  have hfa_eq : dist u (f a) = infDist u M := (NormedSpace.mem_metricProjSet_iff.mp (hf ha)).2
  linarith [h a ha]

end Discrepancy6

end Papers.arxiv_2510_16268
