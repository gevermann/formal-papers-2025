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
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Busemann Functionals in Normed Linear Spaces

This module formalizes Section 2.3 (*Busemann functionals in normed linear spaces*) of
Armando W. Gutiérrez and Olavi Nevanlinna, *"Metric functionals and weak convergence"*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`), building on the
horofunction and directional-tangent foundations in `PaperLib.Geometry.Horofunction.Normed`.

In any real seminormed space $E$, a unit vector $u$ ($\|u\| = 1$) determines the Busemann
functional $h^u(x) := \lim_{t \to +\infty} (\|x - t u\| - t)$, which lies in the pointwise metric
compactification $\overline{\mathrm{range}(\mathrm{metricInternalMap}\ 0)}$ and is $1$-Lipschitz
with $h^u(0) = 0$. When $E$ is normed and nontrivial, every vector $v$ admits unit directions
$u_1, u_2$ with $h^{u_1}(v) = \|v\| = -h^{u_2}(v)$, recovering the norm as the supremum over all
Busemann functionals. Every Busemann functional is subadditive and positively homogeneous, separates
distinct points in any normed space, and satisfies the subdifferential representation
$h^u(x) = \max_{f \in \partial \|u\|} f(-x)$ over the nonempty convex norm-closed support set
$\partial \|u\| = \{f \in E^* \mid f(u) = 1,\ \|f\| = 1\}$. An explicit infinite-dimensional
witness is instantiated on $\ell^1(\mathbb{N}, \mathbb{R})$.

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- **Busemann functionals and metric-functional properties**:
  `busemannFunctional`, `busemannFunctional_def`, `antitoneOn_norm_sub_smul_sub`,
  `neg_norm_le_norm_sub_smul_sub`, `tendsto_norm_sub_smul_sub_busemannFunctional`,
  `busemannFunctional_eq_sInf`, `busemannFunctional_le_norm_sub_smul_sub`,
  `busemannFunctional_mem_closure_range`, `busemannFunctional_zero`, `busemannFunctional_smul_self`,
  `busemannFunctional_self`, `busemannFunctional_neg_self`,
  `lipschitzWith_one_busemannFunctional`, `continuous_busemannFunctional`,
  `abs_busemannFunctional_le`, `busemannFunctional_le_norm`.
- **Norm attainment, supremum formula, sublinearity, and separation**:
  `exists_busemannFunctional_eq_norm`, `isGreatest_busemannFunctional_sphere`,
  `norm_eq_sSup_busemannFunctional`, `busemannFunctional_add_le`,
  `busemannFunctional_smul_of_nonneg`, `convexOn_busemannFunctional`,
  `exists_busemannFunctional_eq_neg_norm_sub_add`, `exists_busemannFunctional_ne`.
- **Subdifferential formula and $\ell^1(\mathbb{N}, \mathbb{R})$ witness**:
  `normSubdifferential`, `normSubdifferential_def`, `mem_normSubdifferential_iff`,
  `nonempty_normSubdifferential`, `convex_normSubdifferential`, `isClosed_normSubdifferential`,
  `busemannFunctional_eq_normTangentPos`, `isGreatest_busemannFunctional_normSubdifferential`,
  `busemannFunctional_eq_sSup_normSubdifferential`, `linearIndependent_lp_one_single`,
  `not_finite_lp_one_nat`, `busemannFunctional_lp_one_single_zero`,
  `busemannFunctional_lp_one_single_zero_one`, `nontrivial_normSubdifferential_lp_one_single_zero`,
  `lp_one_busemannFunctional_normSubdifferential_witness`.

## Source correspondence

In `dWeakConvergence.tex` (Section 2.3, lines 399--538):
- Definition 2.9: `busemannFunctional`, `busemannFunctional_def`,
  `antitoneOn_norm_sub_smul_sub`, `neg_norm_le_norm_sub_smul_sub`,
  `tendsto_norm_sub_smul_sub_busemannFunctional`, `busemannFunctional_eq_sInf`.
- Remark 2.10 (lines 415--417): `busemannFunctional_mem_closure_range`,
  `busemannFunctional_zero`, `lipschitzWith_one_busemannFunctional`,
  `abs_busemannFunctional_le`.
- Proposition 2.11: `exists_busemannFunctional_eq_norm`.
- Proposition 2.12: `isGreatest_busemannFunctional_sphere`,
  `norm_eq_sSup_busemannFunctional`.
- Proposition 2.14 (lines 466--488): `busemannFunctional_add_le`,
  `busemannFunctional_smul_of_nonneg`, `convexOn_busemannFunctional`.
- Theorem 2.15 (lines 501--517): `exists_busemannFunctional_eq_neg_norm_sub_add`,
  `exists_busemannFunctional_ne`.
- Theorem 2.16 (`[GN24, Proposition 4.12]`, lines 519--537):
  `normSubdifferential`, `mem_normSubdifferential_iff`, `nonempty_normSubdifferential`,
  `convex_normSubdifferential`, `isClosed_normSubdifferential`,
  `isGreatest_busemannFunctional_normSubdifferential`,
  `busemannFunctional_eq_sSup_normSubdifferential`.
-/

public section

open Filter Metric NormedSpace Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_04154

/-! ### Busemann functionals and metric-functional properties -/

section Basic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Busemann functional** associated with a direction $u \in E$, defined as the Busemann
function along the linear ray $t \mapsto t \cdot u$:
$h^u(x) = \lim_{t \to +\infty} (\|x - t \cdot u\| - t)$. -/
noncomputable def busemannFunctional (u x : E) : ℝ :=
  Metric.busemannRay (fun t : ℝ ↦ t • u) x

/-- Definitional unfolding of `busemannFunctional`. -/
theorem busemannFunctional_def (u x : E) :
    busemannFunctional u x = Metric.busemannRay (fun t : ℝ ↦ t • u) x :=
  (rfl)

/-- For a unit vector $u$, the map $t \mapsto \|x - t \cdot u\| - t$ is antitone on
$[0, \infty)$. -/
theorem antitoneOn_norm_sub_smul_sub {u : E} (hu : ‖u‖ = 1) (x : E) :
    AntitoneOn (fun t : ℝ ↦ ‖x - t • u‖ - t) (Set.Ici 0) := by
  simpa only [dist_eq_norm] using
    Metric.antitoneOn_dist_sub (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x

/-- For a unit vector $u$ and $t \ge 0$, $-\|x\| \le \|x - t \cdot u\| - t$. -/
theorem neg_norm_le_norm_sub_smul_sub {u : E} (hu : ‖u‖ = 1) (x : E) :
    ∀ t ≥ 0, -‖x‖ ≤ ‖x - t • u‖ - t := by
  intro t ht
  simpa only [zero_smul, dist_eq_norm, sub_zero] using
    Metric.neg_dist_le_dist_sub (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x ht

/-- For a unit vector $u$, $\|x - t \cdot u\| - t$ converges to `busemannFunctional u x` as
$t \to +\infty$. -/
theorem tendsto_norm_sub_smul_sub_busemannFunctional {u : E} (hu : ‖u‖ = 1) (x : E) :
    Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop (𝓝 (busemannFunctional u x)) := by
  simpa only [dist_eq_norm, busemannFunctional_def] using
    Metric.tendsto_dist_sub_busemannRay (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x

/-- Representation of `busemannFunctional u x` as $\inf_{t \ge 0} (\|x - t \cdot u\| - t)$ for
any unit vector $u$. -/
theorem busemannFunctional_eq_sInf {u : E} (hu : ‖u‖ = 1) (x : E) :
    busemannFunctional u x = sInf ((fun t : ℝ ↦ ‖x - t • u‖ - t) '' Set.Ici 0) := by
  simpa only [dist_eq_norm, busemannFunctional_def] using
    Metric.busemannRay_eq_sInf (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x

/-- For any unit vector $u$ and $t \ge 0$, `busemannFunctional u x ≤ ‖x - t • u‖ - t`. -/
theorem busemannFunctional_le_norm_sub_smul_sub {u : E} (hu : ‖u‖ = 1) (x : E) {t : ℝ}
    (ht : 0 ≤ t) :
    busemannFunctional u x ≤ ‖x - t • u‖ - t := by
  simpa only [dist_eq_norm, busemannFunctional_def] using
    Metric.busemannRay_le_dist_sub (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x ht

/-- Every Busemann functional associated with a unit vector lies in the pointwise metric
compactification `closure (Set.range (Metric.metricInternalMap (0 : E)))`. -/
theorem busemannFunctional_mem_closure_range {u : E} (hu : ‖u‖ = 1) :
    busemannFunctional u ∈ closure (Set.range (Metric.metricInternalMap (0 : E))) := by
  rw [show busemannFunctional u = fun x ↦ Metric.busemannRay (fun t : ℝ ↦ t • u) x from
    funext (busemannFunctional_def u)]
  exact busemannRay_smul_mem_closure_range_metricInternalMap hu

/-- Calibration along the line $s \mapsto s \cdot u$: `busemannFunctional u (s • u) = -s` for
every unit vector $u$ and every $s \in \mathbb{R}$. -/
@[simp]
theorem busemannFunctional_smul_self {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    busemannFunctional u (s • u) = -s := by
  rw [busemannFunctional_def, ← Metric.busemannPos_def]
  exact Metric.busemannPos_apply_line (isIsometricLine_smul_of_norm_eq_one hu) s

/-- Every Busemann functional associated with a unit vector vanishes at $0$. -/
@[simp]
theorem busemannFunctional_zero {u : E} (hu : ‖u‖ = 1) :
    busemannFunctional u (0 : E) = 0 := by
  simpa using busemannFunctional_smul_self hu 0

/-- At its defining unit vector $u$, `busemannFunctional u u = -1`. -/
@[simp]
theorem busemannFunctional_self {u : E} (hu : ‖u‖ = 1) :
    busemannFunctional u u = -1 := by
  simpa using busemannFunctional_smul_self hu 1

/-- At the negated unit vector $-u$, `busemannFunctional u (-u) = 1`. -/
@[simp]
theorem busemannFunctional_neg_self {u : E} (hu : ‖u‖ = 1) :
    busemannFunctional u (-u) = 1 := by
  simpa using busemannFunctional_smul_self hu (-1)

/-- Every Busemann functional associated with a unit vector is $1$-Lipschitz. -/
theorem lipschitzWith_one_busemannFunctional {u : E} (hu : ‖u‖ = 1) :
    LipschitzWith 1 (busemannFunctional u) := by
  rw [show busemannFunctional u = Metric.busemannRay (fun t : ℝ ↦ t • u) from
    funext (busemannFunctional_def u)]
  exact Metric.lipschitzWith_one_busemannRay (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay

/-- Every Busemann functional associated with a unit vector is continuous. -/
@[continuity, fun_prop]
theorem continuous_busemannFunctional {u : E} (hu : ‖u‖ = 1) :
    Continuous (busemannFunctional u) :=
  (lipschitzWith_one_busemannFunctional hu).continuous

/-- Pointwise norm bound $|h^u(x)| \le \|x\|$ for every unit vector $u$ and $x \in E$. -/
theorem abs_busemannFunctional_le {u : E} (hu : ‖u‖ = 1) (x : E) :
    |busemannFunctional u x| ≤ ‖x‖ := by
  simpa only [dist_zero_right] using
    Metric.abs_le_of_mem_closure_range_metricInternalMap
      (busemannFunctional_mem_closure_range hu) x

/-- Pointwise upper bound $h^u(x) \le \|x\|$ for every unit vector $u$ and $x \in E$. -/
theorem busemannFunctional_le_norm {u : E} (hu : ‖u‖ = 1) (x : E) :
    busemannFunctional u x ≤ ‖x‖ :=
  (le_abs_self _).trans (abs_busemannFunctional_le hu x)

end Basic

/-! ### Norm attainment and supremum representation -/

section NormAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space, every vector $v \in E$ admits unit vectors $u_1, u_2$
with $h^{u_1}(v) = \|v\| = -h^{u_2}(v)$. The nontriviality assumption ensures a unit vector
exists even when $v = 0$. -/
theorem exists_busemannFunctional_eq_norm (v : E) :
    ∃ u₁ u₂ : E, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      busemannFunctional u₁ v = ‖v‖ ∧ -busemannFunctional u₂ v = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let u : E := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hwn]
    exact ⟨u, u, hu, hu, by simp [hu], by simp [hu]⟩
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u₁ : E := (-‖v‖⁻¹) • v
    let u₂ : E := ‖v‖⁻¹ • v
    have hu₁ : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hvn]
    have hu₂ : ‖u₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hvn]
    have hv₁ : v = (-‖v‖) • u₁ := by
      rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hvn, one_smul]
    have hv₂ : v = ‖v‖ • u₂ := by
      rw [smul_smul, mul_inv_cancel₀ hvn, one_smul]
    refine ⟨u₁, u₂, hu₁, hu₂, ?_, ?_⟩
    · conv_lhs => rw [hv₁]
      rw [busemannFunctional_smul_self hu₁, neg_neg]
    · conv_lhs => rw [hv₂]
      rw [busemannFunctional_smul_self hu₂, neg_neg]

/-- In a nontrivial real normed space, $\|v\|$ is the greatest value of $h^u(v)$ as $u$ ranges
over the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem isGreatest_busemannFunctional_sphere (v : E) :
    IsGreatest ((fun u : Metric.sphere (0 : E) 1 ↦ busemannFunctional u.1 v) '' Set.univ) ‖v‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u₁, -, hu₁, -, hval, -⟩ := exists_busemannFunctional_eq_norm v
    exact ⟨⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁⟩, Set.mem_univ _, hval⟩
  · rintro _ ⟨u, -, rfl⟩
    exact busemannFunctional_le_norm (mem_sphere_zero_iff_norm.mp u.2) v

/-- In a nontrivial real normed space, $\|v\|$ equals the supremum of $h^u(v)$ over all
unit vectors $u \in E$. -/
theorem norm_eq_sSup_busemannFunctional (v : E) :
    ‖v‖ = sSup {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ busemannFunctional u v = r} := by
  have hset :
      {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ busemannFunctional u v = r} =
        (fun u : Metric.sphere (0 : E) 1 ↦ busemannFunctional u.1 v) '' Set.univ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, mem_sphere_zero_iff_norm.mp u.2, rfl⟩
  rw [hset]
  exact (isGreatest_busemannFunctional_sphere v).csSup_eq.symm

end NormAttainment

/-! ### Sublinearity and point separation -/

section Sublinear

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Busemann functional associated with a unit vector is subadditive:
$h^u(x + y) \le h^u(x) + h^u(y)$. -/
theorem busemannFunctional_add_le {u : E} (hu : ‖u‖ = 1) (x y : E) :
    busemannFunctional u (x + y) ≤ busemannFunctional u x + busemannFunctional u y := by
  refine ge_of_tendsto ((tendsto_norm_sub_smul_sub_busemannFunctional hu x).add
    (tendsto_norm_sub_smul_sub_busemannFunctional hu y)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h2t : 0 ≤ 2 * t := by positivity
  have hle := busemannFunctional_le_norm_sub_smul_sub hu (x + y) h2t
  have hcomb : x + y - (2 * t) • u = (x - t • u) + (y - t • u) := by
    rw [two_mul, add_smul]
    abel
  have htri : ‖x + y - (2 * t) • u‖ ≤ ‖x - t • u‖ + ‖y - t • u‖ := by
    rw [hcomb]
    exact norm_add_le _ _
  linarith

/-- Every Busemann functional associated with a unit vector is positively homogeneous:
$h^u(s \cdot x) = s \cdot h^u(x)$ for all $s \ge 0$. -/
theorem busemannFunctional_smul_of_nonneg {u : E} (hu : ‖u‖ = 1) (x : E) {s : ℝ}
    (hs : 0 ≤ s) :
    busemannFunctional u (s • x) = s * busemannFunctional u x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hu]
  · have hdiv : Tendsto (fun t : ℝ ↦ t / s) atTop atTop :=
      Filter.tendsto_id.atTop_div_const hs_pos
    have hlim :
        Tendsto (fun t : ℝ ↦ s * (‖x - (t / s) • u‖ - t / s)) atTop
          (𝓝 (s * busemannFunctional u x)) :=
      ((tendsto_norm_sub_smul_sub_busemannFunctional hu x).comp hdiv).const_mul s
    have heq :
        (fun t : ℝ ↦ s * (‖x - (t / s) • u‖ - t / s)) =
          fun t : ℝ ↦ ‖s • x - t • u‖ - t := by
      ext t
      have hsm : s • x - t • u = s • (x - (t / s) • u) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [hsm, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_sub, mul_div_cancel₀ _ hs_pos.ne']
    rw [heq] at hlim
    exact tendsto_nhds_unique (tendsto_norm_sub_smul_sub_busemannFunctional hu (s • x)) hlim

/-- Every Busemann functional associated with a unit vector is convex on $E$. -/
theorem convexOn_busemannFunctional {u : E} (hu : ‖u‖ = 1) :
    ConvexOn ℝ Set.univ (busemannFunctional u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    busemannFunctional u (a • x + b • y)
        ≤ busemannFunctional u (a • x) + busemannFunctional u (b • y) :=
          busemannFunctional_add_le hu _ _
    _ = a * busemannFunctional u x + b * busemannFunctional u y := by
          rw [busemannFunctional_smul_of_nonneg hu x ha,
            busemannFunctional_smul_of_nonneg hu y hb]

end Sublinear

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative separation by a Busemann functional: for $x \ne y$ in a real normed space,
the unit vector $u = \|x - y\|^{-1} (x - y)$ satisfies
$h^u(x) = -\|x - y\| + h^u(y)$. -/
theorem exists_busemannFunctional_eq_neg_norm_sub_add {x y : E} (hxy : x ≠ y) :
    ∃ u : E, ‖u‖ = 1 ∧ busemannFunctional u x = -‖x - y‖ + busemannFunctional u y := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u : E := ‖x - y‖⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hxy_u : x - y = ‖x - y‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hsub : busemannFunctional u (x - y) = -‖x - y‖ := by
    conv_lhs => rw [hxy_u]
    rw [busemannFunctional_smul_self hu]
  have hle : busemannFunctional u x ≤ -‖x - y‖ + busemannFunctional u y := by
    calc
      busemannFunctional u x = busemannFunctional u ((x - y) + y) := by
        rw [sub_add_cancel]
      _ ≤ busemannFunctional u (x - y) + busemannFunctional u y :=
        busemannFunctional_add_le hu (x - y) y
      _ = -‖x - y‖ + busemannFunctional u y := by rw [hsub]
  have hge : -‖x - y‖ + busemannFunctional u y ≤ busemannFunctional u x := by
    have hlip := (lipschitzWith_one_busemannFunctional hu).dist_le_mul y x
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, norm_sub_rev] at hlip
    linarith [(abs_le.mp hlip).1]
  exact ⟨u, hu, le_antisymm hle hge⟩

/-- Busemann functionals separate distinct points in every real normed space. -/
theorem exists_busemannFunctional_ne {x y : E} (hxy : x ≠ y) :
    ∃ u : E, ‖u‖ = 1 ∧ busemannFunctional u x ≠ busemannFunctional u y := by
  obtain ⟨u, hu, heq⟩ := exists_busemannFunctional_eq_neg_norm_sub_add hxy
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  exact ⟨u, hu, fun h ↦ by linarith⟩

end Separation

/-! ### Subdifferential representation -/

section Subdifferential

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **norm subdifferential** $\partial \|u\| = \{f \in E^* \mid f(u) = 1,\ \|f\| = 1\}$
associated with a vector $u \in E$ (the supporting unit functionals when $\|u\| = 1$). -/
def normSubdifferential (u : E) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | f u = 1 ∧ ‖f‖ = 1}

/-- Definitional unfolding of `normSubdifferential`. -/
theorem normSubdifferential_def (u : E) :
    normSubdifferential u = {f : StrongDual ℝ E | f u = 1 ∧ ‖f‖ = 1} :=
  (rfl)

/-- Membership characterization for `normSubdifferential`. -/
@[simp, grind =]
theorem mem_normSubdifferential_iff {u : E} {f : StrongDual ℝ E} :
    f ∈ normSubdifferential u ↔ f u = 1 ∧ ‖f‖ = 1 :=
  Iff.rfl

/-- For every unit vector $u$, `normSubdifferential u` is nonempty. -/
theorem nonempty_normSubdifferential {u : E} (hu : ‖u‖ = 1) :
    (normSubdifferential u).Nonempty := by
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ u
  rw [TauCeti.mem_dualitySet_iff, hu] at hf
  exact ⟨f, mem_normSubdifferential_iff.mpr ⟨by simpa using hf.1, hf.2⟩⟩

/-- For every unit vector $u$, `normSubdifferential u` is convex in `StrongDual ℝ E`. -/
theorem convex_normSubdifferential {u : E} (hu : ‖u‖ = 1) :
    Convex ℝ (normSubdifferential u) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_normSubdifferential_iff] at hf₁ hf₂ ⊢
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, hf₁.1, hf₂.1, mul_one, hab]
  · calc
      ‖a • f₁ + b • f₂‖ ≤ ‖a • f₁‖ + ‖b • f₂‖ := norm_add_le _ _
      _ = a * ‖f₁‖ + b * ‖f₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hf₁.2, hf₂.2, mul_one, mul_one, hab]
  · have hle := (a • f₁ + b • f₂).le_opNorm u
    have happ : (a • f₁ + b • f₂) u = 1 := by
      simp only [add_apply, smul_apply, smul_eq_mul, hf₁.1, hf₂.1, mul_one, hab]
    rw [happ, norm_one, hu, mul_one] at hle
    exact hle

/-- For every $u \in E$, `normSubdifferential u` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_normSubdifferential (u : E) : IsClosed (normSubdifferential u) := by
  have heq :
      normSubdifferential u =
        {f : StrongDual ℝ E | f u = 1} ∩ {f : StrongDual ℝ E | ‖f‖ = 1} := by
    ext f
    simp
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_eq continuous_norm continuous_const)
  exact isClosed_eq (ContinuousLinearMap.apply ℝ ℝ u).continuous continuous_const

/-- For any unit vector $u$, `busemannFunctional u x` coincides with the upper directional
norm tangent `NormedSpace.normTangentPos u (-x)`. -/
theorem busemannFunctional_eq_normTangentPos {u : E} (hu : ‖u‖ = 1) (x : E) :
    busemannFunctional u x = normTangentPos u (-x) := by
  rw [busemannFunctional_def]
  exact busemannRay_smul_eq_normTangentPos hu x

/-- For any unit vector $u$, `busemannFunctional u x` is the greatest value of $f(-x)$ as $f$
ranges over `normSubdifferential u`. -/
theorem isGreatest_busemannFunctional_normSubdifferential {u : E} (hu : ‖u‖ = 1) (x : E) :
    IsGreatest ((fun f : StrongDual ℝ E ↦ f (-x)) '' normSubdifferential u)
      (busemannFunctional u x) := by
  rw [busemannFunctional_def, normSubdifferential_def]
  exact isGreatest_busemannRay_smul hu x

/-- Subdifferential supremum formula for Busemann functionals: for any unit vector $u$ and
$x \in E$, $h^u(x) = \sup_{f \in \partial \|u\|} f(-x)$. -/
theorem busemannFunctional_eq_sSup_normSubdifferential {u : E} (hu : ‖u‖ = 1) (x : E) :
    busemannFunctional u x =
      sSup ((fun f : StrongDual ℝ E ↦ f (-x)) '' normSubdifferential u) :=
  (isGreatest_busemannFunctional_normSubdifferential hu x).csSup_eq.symm

end Subdifferential

/-! ### Concrete infinite-dimensional witness on $\ell^1(\mathbb{N}, \mathbb{R})$ -/

section LpOneWitness

/-- The standard coordinate vectors `lp.single 1 n 1` in $\ell^1(\mathbb{N}, \mathbb{R})$ are
$\mathbb{R}$-linearly independent. -/
theorem linearIndependent_lp_one_single :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) := by
  rw [linearIndependent_iff]
  intro l hl
  ext k
  have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f k) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, lp.coeFn_smul,
    lp.coeFn_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero,
    Pi.zero_apply] at hk
  have hsingle : ∀ n : ℕ, l n * (Pi.single n (1 : ℝ) : ℕ → ℝ) k = if n = k then l k else 0 := by
    intro n
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]
  simp only [hsingle, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq] at hk
  by_cases hlk : l k = 0
  · exact hlk
  · simp [hlk] at hk

/-- $\ell^1(\mathbb{N}, \mathbb{R})$ is not finite-dimensional over $\mathbb{R}$. -/
theorem not_finite_lp_one_nat : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hfin
  exact (Module.Finite.not_linearIndependent_of_infinite
    (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))) linearIndependent_lp_one_single

/-- Explicit closed-form evaluation of the Busemann functional on $\ell^1(\mathbb{N}, \mathbb{R})$
along the first standard basis vector $e_0$:
$h^{e_0}(x) = \|x\|_1 - |x_0| - x_0$. -/
theorem busemannFunctional_lp_one_single_zero (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    busemannFunctional (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) x = ‖x‖ - |x 0| - x 0 := by
  let u₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have hx_sum : Summable fun i : ℕ ↦ |x i| := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
      (lp.memℓp x).summable hp1
  have hx_norm : ‖x‖ = |x 0| + ∑' n : ℕ, |x (n + 1)| := by
    have hnorm : ‖x‖ = ∑' i : ℕ, |x i| := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs] using
        lp.norm_eq_tsum_rpow hp1 x
    rw [hnorm]
    exact hx_sum.tsum_eq_zero_add
  have hev : (fun t : ℝ ↦ ‖x - t • u₀‖ - t) =ᶠ[atTop] fun _ ↦ ‖x‖ - |x 0| - x 0 := by
    filter_upwards [eventually_ge_atTop |x 0|] with t ht
    have hsub_sum : Summable fun i : ℕ ↦ |(x - t • u₀) i| := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
        (lp.memℓp (x - t • u₀)).summable hp1
    have hsub_norm : ‖x - t • u₀‖ = |(x - t • u₀) 0| + ∑' n : ℕ, |(x - t • u₀) (n + 1)| := by
      have hnorm : ‖x - t • u₀‖ = ∑' i : ℕ, |(x - t • u₀) i| := by
        simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs] using
          lp.norm_eq_tsum_rpow hp1 (x - t • u₀)
      rw [hnorm]
      exact hsub_sum.tsum_eq_zero_add
    have h0 : |(x - t • u₀) 0| = t - x 0 := by
      simp only [u₀, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_single, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      rw [abs_of_nonpos (sub_nonpos.mpr ((le_abs_self (x 0)).trans ht))]
      ring
    have htail : (∑' n : ℕ, |(x - t • u₀) (n + 1)|) = ∑' n : ℕ, |x (n + 1)| := by
      refine tsum_congr fun n ↦ ?_
      simp only [u₀, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_single, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero, sub_zero]
    rw [hsub_norm, h0, htail, hx_norm]
    ring
  exact tendsto_nhds_unique (tendsto_norm_sub_smul_sub_busemannFunctional hu₀ x)
    (tendsto_const_nhds.congr' hev.symm)

/-- Concrete norm attainment on the infinite-dimensional Banach space
$\ell^1(\mathbb{N}, \mathbb{R})$: $h^{e_0}(e_1) = 1 = \|e_1\|_1$. -/
theorem busemannFunctional_lp_one_single_zero_one :
    busemannFunctional (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))
        (lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)) =
      ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)‖ := by
  rw [busemannFunctional_lp_one_single_zero,
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) zero_lt_one 1 (1 : ℝ)]
  simp

private lemma lp_evalCLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i x = x i :=
  rfl

private lemma evalCLM_zero_mem_normSubdifferential :
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 ∈
      normSubdifferential (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let f₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hf₀_e₀ : f₀ e₀ = 1 := by simp [f₀, e₀, lp_evalCLM_apply]
  refine mem_normSubdifferential_iff.mpr ⟨hf₀_e₀, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact lp.norm_apply_le_norm (p := 1) one_ne_zero x 0
  · have hle := f₀.le_opNorm e₀
    rw [hf₀_e₀, he₀, norm_one, mul_one] at hle
    exact hle

private lemma evalCLM_sub_mem_normSubdifferential :
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 - lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1 ∈
      normSubdifferential (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let f₁ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 - lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hf₁_e₀ : f₁ e₀ = 1 := by
    simp [f₁, e₀, lp_evalCLM_apply]
  refine mem_normSubdifferential_iff.mpr ⟨hf₁_e₀, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    have hx_sum : Summable fun i : ℕ ↦ |x i| := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
        (lp.memℓp x).summable hp1
    have hx_norm : ‖x‖ = ∑' i : ℕ, |x i| := by
      simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs] using
        lp.norm_eq_tsum_rpow hp1 x
    have hfin : ∑ i ∈ ({0, 1} : Finset ℕ), |x i| ≤ ∑' i : ℕ, |x i| :=
      hx_sum.sum_le_tsum _ fun i _ ↦ abs_nonneg _
    have hsum01 : ∑ i ∈ ({0, 1} : Finset ℕ), |x i| = |x 0| + |x 1| := by
      simp [Finset.sum_pair (zero_ne_one' ℕ)]
    have hval : ‖f₁ x‖ = |x 0 - x 1| := by
      simp [f₁, lp_evalCLM_apply, Real.norm_eq_abs]
    rw [hval, hx_norm]
    exact (abs_sub (x 0) (x 1)).trans (hsum01 ▸ hfin)
  · have hle := f₁.le_opNorm e₀
    rw [hf₁_e₀, he₀, norm_one, mul_one] at hle
    exact hle

/-- On $\ell^1(\mathbb{N}, \mathbb{R})$, the norm subdifferential $\partial \|e_0\|$ at the
first basis vector is nontrivial, containing both $x \mapsto x_0$ and $x \mapsto x_0 - x_1$. -/
theorem nontrivial_normSubdifferential_lp_one_single_zero :
    (normSubdifferential (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))).Nontrivial := by
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  let f₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0
  let f₁ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 - lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1
  refine ⟨f₀, evalCLM_zero_mem_normSubdifferential,
    f₁, evalCLM_sub_mem_normSubdifferential, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h e₁
  simp [f₀, f₁, e₁, lp_evalCLM_apply] at h1

/-- Concrete attainment of the subdifferential supremum in $\ell^1(\mathbb{N}, \mathbb{R})$:
there exist distinct $f_0, f_1 \in \partial \|e_0\|$ with $f_0(-e_1) = 0 < 1 = f_1(-e_1) =
h^{e_0}(e_1) = \|e_1\|_1$. -/
theorem lp_one_busemannFunctional_normSubdifferential_witness :
    ∃ f₀ f₁ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      f₀ ∈ normSubdifferential (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) ∧
      f₁ ∈ normSubdifferential (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) ∧
      f₀ ≠ f₁ ∧
      f₀ (-lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)) <
        f₁ (-lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)) ∧
      f₁ (-lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)) =
        busemannFunctional (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))
          (lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  let f₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0
  let f₁ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 - lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1
  have hf₀_val : f₀ (-e₁) = 0 := by simp [f₀, e₁, lp_evalCLM_apply]
  have hf₁_val : f₁ (-e₁) = 1 := by simp [f₁, e₁, lp_evalCLM_apply]
  have hbus_val : busemannFunctional e₀ e₁ = 1 := by
    rw [busemannFunctional_lp_one_single_zero_one]
    simp
  refine ⟨f₀, f₁, evalCLM_zero_mem_normSubdifferential, evalCLM_sub_mem_normSubdifferential,
    fun h ↦ ?_, ?_, ?_⟩
  · have hval := DFunLike.congr_fun h (-e₁)
    linarith [hf₀_val, hf₁_val]
  · linarith [hf₀_val, hf₁_val]
  · exact hf₁_val.trans hbus_val.symm

end LpOneWitness

end Papers.arxiv_2506_04154
