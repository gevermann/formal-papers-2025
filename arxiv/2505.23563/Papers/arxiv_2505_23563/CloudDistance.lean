module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Nesterov, "On the Gromov-Hausdorff
   distance between the cloud of bounded metric spaces and a cloud with nontrivial stabilizer",
   arXiv:2505.23563, https://arxiv.org/abs/2505.23563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23563.CenterImage
public import Papers.arxiv_2505_23563.RealCloud

/-!
# Gromov–Hausdorff Distance Between Clouds

This module formalizes Section 6 of B. A. Nesterov's paper under standard Lean axioms: positive
scaling isometries and homogeneity of Gromov–Hausdorff distances between clouds, the
$0$-or-$\infty$ dichotomy for clouds whose stabilizers have nontrivial intersection, the
quantitative distortion lower bound and infinite-distance theorem from the cloud $[\Delta_1]$ of
bounded metric spaces to a cloud with nontrivial stabilizer failing the basepoint ultrametric
inequality, and the concrete realization $|[\Delta_1], [\mathbb{R}]| = \infty$.

## Main declarations

- `Papers.arxiv_2505_23563.scaleIsometryEquiv`,
  `Papers.arxiv_2505_23563.stabilizerActIsometryEquiv`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_ghCloud_scaledMetric`: cloud scaling
  isometries and homogeneity of extended Gromov–Hausdorff distance between clouds.
- `Papers.arxiv_2505_23563.correspondenceEGHDist_ghCloud_eq_zero_of_lt_top`,
  `Papers.arxiv_2505_23563.lemmaDist`, `Papers.arxiv_2505_23563.lemmaDist_realization`:
  $0$-or-$\infty$ dichotomy for clouds with intersecting stabilizers and realization of the $0$
  branch for coinciding clouds.
- `Papers.arxiv_2505_23563.div_four_le_distortion_of_max_dist_le`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_eq_top_of_max_dist_lt`,
  `Papers.arxiv_2505_23563.thrmDist_of_isCenter`, `Papers.arxiv_2505_23563.thrmDist`,
  `Papers.arxiv_2505_23563.thrmDist_comm`, `Papers.arxiv_2505_23563.thrmDist_realization`:
  quantitative distortion lower bound and infinite-distance theorem between $[\Delta_1]$ and $[Z]$.
- `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_realCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_realCloud_boundedGHCloud`,
  `Papers.arxiv_2505_23563.realizationEGHDist_boundedGHCloud_realCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_uliftRealCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_uliftRealCloud_boundedGHCloud`,
  `Papers.arxiv_2505_23563.realizationEGHDist_boundedGHCloud_uliftRealCloud`: infinite
  Gromov–Hausdorff distance between $[\Delta_1]$ and $[\mathbb{R}]$ (and its universe-polymorphic
  lift).

## Source correspondence

- Positive scaling homogeneity (`\big|\lambda[X], \lambda[Y]\big| = \lambda\big|[X], [Y]\big|`):
  `Papers.arxiv_2505_23563.scaleIsometryEquiv`,
  `Papers.arxiv_2505_23563.stabilizerActIsometryEquiv`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_ghCloud_scaledMetric`,
  `Papers.arxiv_2505_23563.realizationEGHDist_ghCloud_scaledMetric`
- `\label{lemmaDist}`:
  `Papers.arxiv_2505_23563.correspondenceEGHDist_ghCloud_eq_zero_of_lt_top`,
  `Papers.arxiv_2505_23563.realizationEGHDist_ghCloud_eq_zero_of_lt_top`,
  `Papers.arxiv_2505_23563.lemmaDist`,
  `Papers.arxiv_2505_23563.lemmaDist_realization`
- `\label{thrmDist}`:
  `Papers.arxiv_2505_23563.div_four_le_distortion_of_max_dist_le`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_eq_top_of_max_dist_lt`,
  `Papers.arxiv_2505_23563.thrmDist_of_isCenter`,
  `Papers.arxiv_2505_23563.thrmDist`,
  `Papers.arxiv_2505_23563.thrmDist_comm`,
  `Papers.arxiv_2505_23563.thrmDist_realization`
- Corollary ($|[\Delta_1], [\mathbb{R}]| = \infty$):
  `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_realCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_realCloud_boundedGHCloud`,
  `Papers.arxiv_2505_23563.realizationEGHDist_boundedGHCloud_realCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_boundedGHCloud_uliftRealCloud`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_uliftRealCloud_boundedGHCloud`,
  `Papers.arxiv_2505_23563.realizationEGHDist_boundedGHCloud_uliftRealCloud`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2505_23563

/-! ### Cloud Scaling Isometries and Homogeneity -/

section CloudScaling

/-- Isometric equivalence between the $r$-rescaled cloud $r \cdot [X_0]$ and the cloud $[r X_0]$
induced by `Metric.GHCloud.scale r`. -/
def scaleIsometryEquiv (r : ℝ≥0ˣ) (X₀ : Type u) [MetricSpace X₀] :
    Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀) ≃ᵢ
      Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) X₀) where
  toEquiv := (Metric.ScaledMetric.equivVal (r : ℝ≥0) (Metric.GHCloud.{u} X₀)).trans
    (Equiv.ofBijective (Metric.GHCloud.scale r) (Metric.GHCloud.scale_bijective r))
  isometry_toFun := Isometry.of_dist_eq fun A B ↦ by
    change dist (Metric.GHCloud.scale r A.val) (Metric.GHCloud.scale r B.val) = dist A B
    rw [Metric.GHCloud.dist_scale, Metric.ScaledMetric.dist_eq]

@[simp, grind =]
theorem scaleIsometryEquiv_apply (r : ℝ≥0ˣ) (X₀ : Type u) [MetricSpace X₀]
    (A : Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀)) :
    scaleIsometryEquiv r X₀ A = Metric.GHCloud.scale r A.val := rfl

@[simp]
theorem scale_val_scaleIsometryEquiv_symm (r : ℝ≥0ˣ) (X₀ : Type u) [MetricSpace X₀]
    (B : Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) X₀)) :
    Metric.GHCloud.scale r ((scaleIsometryEquiv r X₀).symm B).val = B :=
  (scaleIsometryEquiv r X₀).apply_symm_apply B

/-- For any stabilizer element $r \in \mathrm{St}([X_0])$, the stabilizer self-action induces an
isometric equivalence `ScaledMetric (r : ℝ≥0) (GHCloud.{u} X₀) ≃ᵢ GHCloud.{u} X₀`. -/
def stabilizerActIsometryEquiv {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ Metric.GHCloud.stabilizer X₀) :
    Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀) ≃ᵢ Metric.GHCloud.{u} X₀ where
  toFun A := Metric.GHCloud.stabilizerAct hr A.val
  invFun B := ⟨Metric.GHCloud.stabilizerAct (inv_mem hr) B⟩
  left_inv A := Metric.ScaledMetric.ext (Metric.GHCloud.stabilizerAct_inv_left hr A.val)
  right_inv B := Metric.GHCloud.stabilizerAct_inv_right hr B
  isometry_toFun := Isometry.of_dist_eq fun A₁ A₂ ↦ by
    change dist (Metric.GHCloud.stabilizerAct hr A₁.val)
        (Metric.GHCloud.stabilizerAct hr A₂.val) = dist A₁ A₂
    rw [Metric.GHCloud.dist_stabilizerAct, Metric.ScaledMetric.dist_eq]

@[simp, grind =]
theorem stabilizerActIsometryEquiv_apply {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ Metric.GHCloud.stabilizer X₀)
    (A : Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀)) :
    stabilizerActIsometryEquiv hr A = Metric.GHCloud.stabilizerAct hr A.val := rfl

@[simp, grind =]
theorem stabilizerActIsometryEquiv_symm_apply {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ Metric.GHCloud.stabilizer X₀) (B : Metric.GHCloud.{u} X₀) :
    (stabilizerActIsometryEquiv hr).symm B = ⟨Metric.GHCloud.stabilizerAct (inv_mem hr) B⟩ := rfl

/-- Positive homogeneity of the extended correspondence Gromov–Hausdorff distance between clouds:
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}([r X_0], [r Y_0]) =
r \cdot \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}([X_0], [Y_0])$. -/
theorem correspondenceEGHDist_ghCloud_scaledMetric {X₀ Y₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    [MetricSpace Y₀] [Nonempty Y₀] (r : ℝ≥0ˣ) :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) X₀))
        (Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) Y₀)) =
      (r : ℝ≥0∞) *
        Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) := by
  rw [← Metric.correspondenceEGHDist_isometryEquiv_left (scaleIsometryEquiv r X₀),
    ← Metric.correspondenceEGHDist_isometryEquiv_right (scaleIsometryEquiv r Y₀),
    Metric.correspondenceEGHDist_scaledMetric]

/-- Realization-distance form of positive homogeneity between rescaled clouds. -/
theorem realizationEGHDist_ghCloud_scaledMetric {X₀ Y₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    [MetricSpace Y₀] [Nonempty Y₀] (r : ℝ≥0ˣ) :
    Metric.realizationEGHDist (Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) X₀))
        (Metric.GHCloud.{u} (Metric.ScaledMetric (r : ℝ≥0) Y₀)) =
      (r : ℝ≥0∞) *
        Metric.realizationEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) := by
  simpa only [Metric.realizationEGHDist_eq_correspondenceEGHDist] using
    correspondenceEGHDist_ghCloud_scaledMetric r

end CloudScaling

/-! ### Stabilizer Intersection Dichotomy -/

section StabilizerDichotomy

/-- Whenever `X₀` and `Y₀` lie at finite Gromov–Hausdorff distance (so `[X₀] = [Y₀]`), the two
cloud spaces are isometric via `Metric.GHCloud.castIsometryEquiv` and therefore at zero
Gromov–Hausdorff distance, realizing the $0$-branch of the stabilizer dichotomy. -/
theorem correspondenceEGHDist_ghCloud_eq_zero_of_lt_top {X₀ Y₀ : Type u} [MetricSpace X₀]
    [MetricSpace Y₀] (hXY : Metric.correspondenceEGHDist X₀ Y₀ < ⊤) :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = 0 :=
  Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv (Metric.GHCloud.castIsometryEquiv hXY)

/-- Realization-distance form of `correspondenceEGHDist_ghCloud_eq_zero_of_lt_top`. -/
theorem realizationEGHDist_ghCloud_eq_zero_of_lt_top {X₀ Y₀ : Type u} [MetricSpace X₀]
    [MetricSpace Y₀] (hXY : Metric.correspondenceEGHDist X₀ Y₀ < ⊤) :
    Metric.realizationEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = 0 := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_ghCloud_eq_zero_of_lt_top hXY

/-- If two nonempty clouds have a nontrivial intersection of their stabilizers, then the extended
correspondence Gromov–Hausdorff distance between them is either $0$ or $\infty$. -/
theorem lemmaDist {X₀ Y₀ : Type u} [MetricSpace X₀] [Nonempty X₀] [MetricSpace Y₀] [Nonempty Y₀]
    (hSt : Metric.GHCloud.stabilizer X₀ ⊓ Metric.GHCloud.stabilizer Y₀ ≠ ⊥) :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = 0 ∨
      Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = ⊤ := by
  obtain ⟨r, hr, hr1⟩ := Metric.GHCloud.exists_mem_gt_of_ne_bot hSt 1
  obtain ⟨hrX, hrY⟩ := Subgroup.mem_inf.mp hr
  set d : ℝ≥0∞ := Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀)
  have hscale :
      Metric.correspondenceEGHDist
          (Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀))
          (Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} Y₀)) = d := by
    rw [Metric.correspondenceEGHDist_isometryEquiv_left (stabilizerActIsometryEquiv hrX),
      Metric.correspondenceEGHDist_isometryEquiv_right (stabilizerActIsometryEquiv hrY)]
  have heq : d = (r : ℝ≥0∞) * d := by
    calc
      d = Metric.correspondenceEGHDist
            (Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} X₀))
            (Metric.ScaledMetric (r : ℝ≥0) (Metric.GHCloud.{u} Y₀)) := hscale.symm
      _ = (r : ℝ≥0∞) * d := Metric.correspondenceEGHDist_scaledMetric (r : ℝ≥0)
  by_cases htop : d = ⊤
  · exact Or.inr htop
  · refine Or.inl ?_
    have hreal : d.toReal = ((r : ℝ≥0) : ℝ) * d.toReal := by
      have h := congrArg ENNReal.toReal heq
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    have hfac : (((r : ℝ≥0) : ℝ) - 1) * d.toReal = 0 := by linarith
    have hd0 : d.toReal = 0 := (mul_eq_zero.mp hfac).resolve_left (by linarith)
    exact ((ENNReal.toReal_eq_zero_iff d).mp hd0).resolve_right htop

/-- Realization-distance form of `lemmaDist`. -/
theorem lemmaDist_realization {X₀ Y₀ : Type u} [MetricSpace X₀] [Nonempty X₀] [MetricSpace Y₀]
    [Nonempty Y₀] (hSt : Metric.GHCloud.stabilizer X₀ ⊓ Metric.GHCloud.stabilizer Y₀ ≠ ⊥) :
    Metric.realizationEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = 0 ∨
      Metric.realizationEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = ⊤ := by
  simpa only [Metric.realizationEGHDist_eq_correspondenceEGHDist] using lemmaDist hSt

end StabilizerDichotomy

/-! ### Quantitative Distortion Lower Bound and Infinite Distance to $[\Delta_1]$ -/

section InfiniteDistance

/-- Quantitative distortion lower bound: for any finite-distortion correspondence $R$ between
$[\Delta_1]$ and $[Z]$ (with nontrivial stabilizer and center $C$) and any $Y_1, Y_2 \in [Z]$
satisfying $\max\{|Y_1, C|, |Y_2, C|\} \le r$, we have $(|Y_1, Y_2| - r) / 4 \le \mathrm{dis}(R)$.
-/
theorem div_four_le_distortion_of_max_dist_le {Z : Type u} [MetricSpace Z]
    (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥) {C Y₁ Y₂ : Metric.GHCloud.{u} Z}
    (hC : Metric.GHCloud.IsCenter C) {r : ℝ} (hmax : max (dist Y₁ C) (dist Y₂ C) ≤ r)
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} Z)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤) :
    (dist Y₁ Y₂ - r) / 4 ≤ Metric.distortion R := by
  set ε : ℝ := Metric.distortion R
  obtain ⟨Y, hY⟩ := hR.exists_right (Metric.GHCloud.basepoint : Metric.BoundedGHCloud.{u})
  have hYC : dist Y C ≤ 2 * ε := thrmCenterImage hSt hC hR hfin hY
  obtain ⟨X₁, hX₁⟩ := hR.exists_left Y₁
  obtain ⟨X₂, hX₂⟩ := hR.exists_left Y₂
  have hX_ub : ∀ {X : Metric.BoundedGHCloud.{u}} {W : Metric.GHCloud.{u} Z},
      (X, W) ∈ R → dist W C ≤ r → dist X Metric.GHCloud.basepoint ≤ r + 3 * ε :=
    fun {X W} hXW hWC ↦ by
      have habs := (abs_le.mp (Metric.abs_dist_sub_le_distortion hfin hY hXW)).2
      change dist (Metric.GHCloud.basepoint : Metric.BoundedGHCloud.{u}) X - dist Y W ≤ ε at habs
      rw [dist_comm Metric.GHCloud.basepoint X, dist_comm Y W] at habs
      have htri : dist W Y ≤ dist W C + dist C Y := dist_triangle W C Y
      rw [dist_comm C Y] at htri
      linarith
  have hX₁_ub : dist X₁ Metric.GHCloud.basepoint ≤ r + 3 * ε :=
    hX_ub hX₁ ((le_max_left _ _).trans hmax)
  have hX₂_ub : dist X₂ Metric.GHCloud.basepoint ≤ r + 3 * ε :=
    hX_ub hX₂ ((le_max_right _ _).trans hmax)
  have hX₁₂_ub : dist X₁ X₂ ≤ r + 3 * ε :=
    (Metric.BoundedGHCloud.dist_le_max_dist_basepoint X₁ X₂).trans (max_le hX₁_ub hX₂_ub)
  have hX₁₂_lb : dist Y₁ Y₂ - ε ≤ dist X₁ X₂ := by
    have habs := (abs_le.mp (Metric.abs_dist_sub_le_distortion hfin hX₁ hX₂)).1
    change -ε ≤ dist X₁ X₂ - dist Y₁ Y₂ at habs
    linarith
  linarith

/-- General center version matching the source hypotheses: if $[Z]$ has nontrivial stabilizer and
center $C$, and $Y_1, Y_2 \in [Z]$ satisfy $\max\{|Y_1, C|, |Y_2, C|\} = r > 0$ and
$|Y_1, Y_2| > r$, then $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}([\Delta_1], [Z]) = \infty$. -/
theorem thrmDist_of_isCenter {Z : Type u} [MetricSpace Z] [Nonempty Z]
    (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥) {C Y₁ Y₂ : Metric.GHCloud.{u} Z}
    (hC : Metric.GHCloud.IsCenter C) {r : ℝ} (hr_pos : 0 < r)
    (hmax : max (dist Y₁ C) (dist Y₂ C) = r) (hlt : r < dist Y₁ Y₂) :
    Metric.correspondenceEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} Z) = ⊤ := by
  have hSt_inf : Metric.GHCloud.stabilizer (ULift.{u} PUnit) ⊓ Metric.GHCloud.stabilizer Z ≠ ⊥ := by
    rw [Metric.GHCloud.stabilizer_ulift_punit, top_inf_eq]
    exact hSt
  rcases lemmaDist hSt_inf with hzero | htop
  · exfalso
    set c : ℝ := (dist Y₁ Y₂ - r) / r
    have hc : 0 < c := div_pos (sub_pos.mpr hlt) hr_pos
    have hcr : c * r = dist Y₁ Y₂ - r := div_mul_cancel₀ _ hr_pos.ne'
    set δ : ℝ := c * r / 4
    have hδ : 0 < δ := by positivity
    rw [Metric.correspondenceEGHDist_def] at hzero
    have hinf_zero :
        (⨅ (R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} Z))
          (_ : Metric.IsCorrespondence R), Metric.edistortion R) = 0 :=
      (ENNReal.div_eq_zero_iff.mp hzero).resolve_right (by norm_num)
    have hinf_lt :
        (⨅ (R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} Z))
          (_ : Metric.IsCorrespondence R), Metric.edistortion R) < ENNReal.ofReal δ := by
      rw [hinf_zero]
      exact ENNReal.ofReal_pos.mpr hδ
    obtain ⟨R, hR⟩ := iInf_lt_iff.mp hinf_lt
    obtain ⟨hR_corr, hR_lt⟩ := iInf_lt_iff.mp hR
    have hfin : Metric.edistortion R ≠ ⊤ :=
      ne_top_of_lt (hR_lt.trans_le le_top)
    have hdis_lt : Metric.distortion R < δ := by
      rw [← Metric.ofReal_distortion hfin, ENNReal.ofReal_lt_ofReal_iff hδ] at hR_lt
      exact hR_lt
    have hdis_ge : δ ≤ Metric.distortion R := by
      have hdiv := div_four_le_distortion_of_max_dist_le hSt hC hmax.le hR_corr hfin
      rwa [← hcr] at hdiv
    linarith
  · exact htop

/-- General center version of the infinite-distance theorem: if $[Z]$ has nontrivial stabilizer and
center $C$, and there exist $Y_1, Y_2 \in [Z]$ with $\max\{|Y_1, C|, |Y_2, C|\} < |Y_1, Y_2|$, then
the extended correspondence Gromov–Hausdorff distance between $[\Delta_1]$ and $[Z]$ is $\infty$.
-/
theorem correspondenceEGHDist_boundedGHCloud_eq_top_of_max_dist_lt {Z : Type u} [MetricSpace Z]
    [Nonempty Z] (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥) {C Y₁ Y₂ : Metric.GHCloud.{u} Z}
    (hC : Metric.GHCloud.IsCenter C) (hlt : max (dist Y₁ C) (dist Y₂ C) < dist Y₁ Y₂) :
    Metric.correspondenceEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} Z) = ⊤ := by
  have hr_pos : 0 < max (dist Y₁ C) (dist Y₂ C) := by
    by_contra! hle
    have h1 : Y₁ = C := eq_of_dist_eq_zero
      (le_antisymm ((le_max_left _ _).trans hle) dist_nonneg)
    have h2 : Y₂ = C := eq_of_dist_eq_zero
      (le_antisymm ((le_max_right _ _).trans hle) dist_nonneg)
    simp [h1, h2] at hlt
  exact thrmDist_of_isCenter hSt hC hr_pos rfl hlt

/-- Infinite-distance theorem when $[Z]$ has nontrivial stabilizer, $Z$ itself is the cloud center
of $[Z]$, and $Y_1, Y_2 \in [Z]$ satisfy $\max\{|Y_1, Z|, |Y_2, Z|\} = r > 0$ and $|Y_1, Y_2| > r$:
the Gromov–Hausdorff distance between $[\Delta_1]$ and $[Z]$ is $\infty$. -/
theorem thrmDist {Z : Type u} [MetricSpace Z] [Nonempty Z]
    (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥)
    (hZ : Metric.GHCloud.IsCenter (Metric.GHCloud.basepoint : Metric.GHCloud.{u} Z))
    {Y₁ Y₂ : Metric.GHCloud.{u} Z} {r : ℝ} (hr_pos : 0 < r)
    (hmax : max (dist Y₁ Metric.GHCloud.basepoint) (dist Y₂ Metric.GHCloud.basepoint) = r)
    (hlt : r < dist Y₁ Y₂) :
    Metric.correspondenceEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} Z) = ⊤ :=
  thrmDist_of_isCenter hSt hZ hr_pos hmax hlt

/-- Symmetric form of `thrmDist`. -/
theorem thrmDist_comm {Z : Type u} [MetricSpace Z] [Nonempty Z]
    (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥)
    (hZ : Metric.GHCloud.IsCenter (Metric.GHCloud.basepoint : Metric.GHCloud.{u} Z))
    {Y₁ Y₂ : Metric.GHCloud.{u} Z} {r : ℝ} (hr_pos : 0 < r)
    (hmax : max (dist Y₁ Metric.GHCloud.basepoint) (dist Y₂ Metric.GHCloud.basepoint) = r)
    (hlt : r < dist Y₁ Y₂) :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} Z) Metric.BoundedGHCloud.{u} = ⊤ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact thrmDist hSt hZ hr_pos hmax hlt

/-- Realization-distance form of `thrmDist`. -/
theorem thrmDist_realization {Z : Type u} [MetricSpace Z] [Nonempty Z]
    (hSt : Metric.GHCloud.stabilizer Z ≠ ⊥)
    (hZ : Metric.GHCloud.IsCenter (Metric.GHCloud.basepoint : Metric.GHCloud.{u} Z))
    {Y₁ Y₂ : Metric.GHCloud.{u} Z} {r : ℝ} (hr_pos : 0 < r)
    (hmax : max (dist Y₁ Metric.GHCloud.basepoint) (dist Y₂ Metric.GHCloud.basepoint) = r)
    (hlt : r < dist Y₁ Y₂) :
    Metric.realizationEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} Z) = ⊤ := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact thrmDist hSt hZ hr_pos hmax hlt

end InfiniteDistance

/-! ### Infinite Distance Between $[\Delta_1]$ and $[\mathbb{R}]$ -/

section RealCloudDistance

/-- The extended correspondence Gromov–Hausdorff distance between the cloud of bounded metric
spaces $[\Delta_1]$ and the real-line cloud $[\mathbb{R}]$ equals $\infty$. -/
theorem correspondenceEGHDist_boundedGHCloud_realCloud :
    Metric.correspondenceEGHDist Metric.BoundedGHCloud.{0} (Metric.GHCloud.{0} ℝ) = ⊤ :=
  thrmDist.{0} Metric.GHCloud.stabilizer_real_ne_bot Metric.GHCloud.isCenter_real_basepoint
    (r := 1 / 2) (by norm_num) max_dist_intCloud_tildeRealCloud_basepoint
    half_lt_dist_intCloud_tildeRealCloud

/-- Symmetric form of `correspondenceEGHDist_boundedGHCloud_realCloud`. -/
theorem correspondenceEGHDist_realCloud_boundedGHCloud :
    Metric.correspondenceEGHDist (Metric.GHCloud.{0} ℝ) Metric.BoundedGHCloud.{0} = ⊤ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact correspondenceEGHDist_boundedGHCloud_realCloud

/-- Realization-distance form of `correspondenceEGHDist_boundedGHCloud_realCloud`. -/
theorem realizationEGHDist_boundedGHCloud_realCloud :
    Metric.realizationEGHDist Metric.BoundedGHCloud.{0} (Metric.GHCloud.{0} ℝ) = ⊤ := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_boundedGHCloud_realCloud

/-- Universe-polymorphic form of $|[\Delta_1], [\mathbb{R}]| = \infty$ in `Type (u + 1)`. -/
theorem correspondenceEGHDist_boundedGHCloud_uliftRealCloud :
    Metric.correspondenceEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} (ULift.{u} ℝ)) = ⊤ :=
  thrmDist.{u} Metric.GHCloud.stabilizer_ulift_real_ne_bot
    Metric.GHCloud.isCenter_ulift_real_basepoint
    (r := 1 / 2) (by norm_num) max_dist_intULiftCloud_tildeRealULiftCloud_basepoint
    half_lt_dist_intULiftCloud_tildeRealULiftCloud

/-- Symmetric form of `correspondenceEGHDist_boundedGHCloud_uliftRealCloud`. -/
theorem correspondenceEGHDist_uliftRealCloud_boundedGHCloud :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} (ULift.{u} ℝ))
      Metric.BoundedGHCloud.{u} = ⊤ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact correspondenceEGHDist_boundedGHCloud_uliftRealCloud

/-- Realization-distance form of `correspondenceEGHDist_boundedGHCloud_uliftRealCloud`. -/
theorem realizationEGHDist_boundedGHCloud_uliftRealCloud :
    Metric.realizationEGHDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} (ULift.{u} ℝ)) = ⊤ := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_boundedGHCloud_uliftRealCloud

end RealCloudDistance

end Papers.arxiv_2505_23563
