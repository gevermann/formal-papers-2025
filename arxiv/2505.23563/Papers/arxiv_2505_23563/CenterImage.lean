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

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.StabilizerCenter

/-!
# Center Image Theorem for Gromov–Hausdorff Clouds

This module formalizes Section 4 of B. A. Nesterov's paper under standard Lean axioms: fiber
diameter bounds for finite-distortion relations (in particular, correspondences) between
pseudometric spaces and Gromov–Hausdorff clouds, the impossibility of colliding distant targets
into a single preimage, the quantitative single-parameter stabilizer estimate, and the center image
theorem bounding the distance from any image of $[\Delta_1]$ to the center of a cloud with
nontrivial stabilizer by twice the correspondence distortion.

## Main declarations

- `Papers.arxiv_2505_23563.edist_image_le_edistortion`,
  `Papers.arxiv_2505_23563.ediam_image_le_edistortion`,
  `Papers.arxiv_2505_23563.dist_image_le_distortion`,
  `Papers.arxiv_2505_23563.diam_image_le_distortion`: general fiber distance and diameter
  bounds for relations on pseudometric spaces.
- `Papers.arxiv_2505_23563.lemDiamImage`,
  `Papers.arxiv_2505_23563.lemDiamImage_diam`,
  `Papers.arxiv_2505_23563.lemDiamImage_of_eq`,
  `Papers.arxiv_2505_23563.lemDiamImage_of_edistortion_le`: fiber diameter bounds specialized to
  relations (in particular, correspondences) between Gromov–Hausdorff clouds.
- `Papers.arxiv_2505_23563.not_exists_mem_image_of_distortion_lt_dist`,
  `Papers.arxiv_2505_23563.corDiamImage`,
  `Papers.arxiv_2505_23563.corDiamImage_of_eq`,
  `Papers.arxiv_2505_23563.corDiamImage_of_edistortion_le`: non-coincidence in a single fiber
  when the distance exceeds the distortion.
- `Papers.arxiv_2505_23563.dist_center_le_mul_distortion_of_mem_stabilizer`,
  `Papers.arxiv_2505_23563.thrmCenterImage`,
  `Papers.arxiv_2505_23563.thrmCenterImage_comm`,
  `Papers.arxiv_2505_23563.thrmCenterImage_center`,
  `Papers.arxiv_2505_23563.thrmCenterImage_center_comm`,
  `Papers.arxiv_2505_23563.thrmCenterImage_basepoint`,
  `Papers.arxiv_2505_23563.thrmCenterImage_basepoint_comm`,
  `Papers.arxiv_2505_23563.edist_center_le_two_mul_edistortion`: quantitative stabilizer bound
  and the center image theorem for `Metric.GHCloud`.

## Source correspondence

- `\label{lemDiamImage}`:
  `Papers.arxiv_2505_23563.edist_image_le_edistortion`,
  `Papers.arxiv_2505_23563.ediam_image_le_edistortion`,
  `Papers.arxiv_2505_23563.dist_image_le_distortion`,
  `Papers.arxiv_2505_23563.diam_image_le_distortion`,
  `Papers.arxiv_2505_23563.lemDiamImage`,
  `Papers.arxiv_2505_23563.lemDiamImage_diam`,
  `Papers.arxiv_2505_23563.lemDiamImage_of_eq`,
  `Papers.arxiv_2505_23563.lemDiamImage_of_edistortion_le`
- Corollary of `\label{lemDiamImage}`:
  `Papers.arxiv_2505_23563.not_exists_mem_image_of_distortion_lt_dist`,
  `Papers.arxiv_2505_23563.corDiamImage`,
  `Papers.arxiv_2505_23563.corDiamImage_of_eq`,
  `Papers.arxiv_2505_23563.corDiamImage_of_edistortion_le`
- `\label{thrmCenterImage}`:
  `Papers.arxiv_2505_23563.dist_center_le_mul_distortion_of_mem_stabilizer`,
  `Papers.arxiv_2505_23563.thrmCenterImage`,
  `Papers.arxiv_2505_23563.thrmCenterImage_comm`,
  `Papers.arxiv_2505_23563.thrmCenterImage_center`,
  `Papers.arxiv_2505_23563.thrmCenterImage_center_comm`,
  `Papers.arxiv_2505_23563.thrmCenterImage_basepoint`,
  `Papers.arxiv_2505_23563.thrmCenterImage_basepoint_comm`,
  `Papers.arxiv_2505_23563.edist_center_le_two_mul_edistortion`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2505_23563

/-! ### Fiber Diameter Bounds for Correspondences -/

section FiberDiameter

/-- For any relation $R \subseteq C_1 \times C_2$ between pseudometric spaces, any two points
$y_1, y_2 \in C_2$ paired with the same $x \in C_1$ satisfy
$\mathrm{edist}(y_1, y_2) \le \mathrm{edis}(R)$. -/
theorem edist_image_le_edistortion {C₁ C₂ : Type*} [PseudoMetricSpace C₁]
    [PseudoMetricSpace C₂] {R : Set (C₁ × C₂)} {x : C₁} {y₁ y₂ : C₂}
    (hy₁ : (x, y₁) ∈ R) (hy₂ : (x, y₂) ∈ R) :
    edist y₁ y₂ ≤ Metric.edistortion R := by
  have h := Metric.edist_dist_le_edistortion hy₁ hy₂
  rw [dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
    ← edist_dist] at h
  exact h

/-- For any relation $R \subseteq C_1 \times C_2$ between pseudometric spaces and any $x \in C_1$,
the extended diameter of the fiber $\{y \in C_2 \mid (x, y) \in R\}$ is at most $\mathrm{edis}(R)$.
-/
theorem ediam_image_le_edistortion {C₁ C₂ : Type*} [PseudoMetricSpace C₁]
    [PseudoMetricSpace C₂] (R : Set (C₁ × C₂)) (x : C₁) :
    Metric.ediam {y : C₂ | (x, y) ∈ R} ≤ Metric.edistortion R :=
  Metric.ediam_le fun _ hy₁ _ hy₂ ↦ edist_image_le_edistortion hy₁ hy₂

/-- For any finite-distortion relation $R \subseteq C_1 \times C_2$ between pseudometric spaces,
any two points $y_1, y_2 \in C_2$ paired with the same $x \in C_1$ satisfy
$\mathrm{dist}(y_1, y_2) \le \mathrm{dis}(R)$. -/
theorem dist_image_le_distortion {C₁ C₂ : Type*} [PseudoMetricSpace C₁]
    [PseudoMetricSpace C₂] {R : Set (C₁ × C₂)} (hfin : Metric.edistortion R ≠ ⊤)
    {x : C₁} {y₁ y₂ : C₂} (hy₁ : (x, y₁) ∈ R) (hy₂ : (x, y₂) ∈ R) :
    dist y₁ y₂ ≤ Metric.distortion R := by
  have h := Metric.abs_dist_sub_le_distortion hfin hy₁ hy₂
  rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
  exact h

/-- For any finite-distortion relation $R \subseteq C_1 \times C_2$ between pseudometric spaces and
any $x \in C_1$, the diameter of the fiber $\{y \in C_2 \mid (x, y) \in R\}$ is at most
$\mathrm{dis}(R)$. -/
theorem diam_image_le_distortion {C₁ C₂ : Type*} [PseudoMetricSpace C₁]
    [PseudoMetricSpace C₂] {R : Set (C₁ × C₂)} (hfin : Metric.edistortion R ≠ ⊤)
    (x : C₁) :
    Metric.diam {y : C₂ | (x, y) ∈ R} ≤ Metric.distortion R :=
  Metric.diam_le_of_forall_dist_le (Metric.distortion_nonneg R) fun _ hy₁ _ hy₂ ↦
    dist_image_le_distortion hfin hy₁ hy₂

/-- Any two cloud elements $Y_1, Y_2 \in R(X)$ in the image of a single element $X$ under a
finite-distortion relation $R$ (in particular, a correspondence) between Gromov–Hausdorff clouds
satisfy $|Y_1, Y_2| \le \mathrm{dis}(R)$. -/
theorem lemDiamImage {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤)
    {X : Metric.GHCloud.{u} X₀} {Y₁ Y₂ : Metric.GHCloud.{u} Y₀}
    (hY₁ : (X, Y₁) ∈ R) (hY₂ : (X, Y₂) ∈ R) :
    dist Y₁ Y₂ ≤ Metric.distortion R :=
  dist_image_le_distortion hfin hY₁ hY₂

/-- Diameter bound for the fiber $R(X)$ of a finite-distortion relation $R$ (in particular, a
correspondence) between Gromov–Hausdorff clouds: $\mathrm{diam}(R(X)) \le \mathrm{dis}(R)$. -/
theorem lemDiamImage_diam {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤) (X : Metric.GHCloud.{u} X₀) :
    Metric.diam {Y : Metric.GHCloud.{u} Y₀ | (X, Y) ∈ R} ≤ Metric.distortion R :=
  diam_image_le_distortion hfin X

/-- Parameterized fiber distance bound: if a finite-distortion relation $R$ (in particular, a
correspondence) between clouds has distortion $r$, then any $Y_1, Y_2 \in R(X)$ satisfy
$|Y_1, Y_2| \le r$. -/
theorem lemDiamImage_of_eq {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤) {r : ℝ}
    (hr : Metric.distortion R = r) {X : Metric.GHCloud.{u} X₀} {Y₁ Y₂ : Metric.GHCloud.{u} Y₀}
    (hY₁ : (X, Y₁) ∈ R) (hY₂ : (X, Y₂) ∈ R) :
    dist Y₁ Y₂ ≤ r :=
  hr ▸ lemDiamImage hfin hY₁ hY₂

/-- Extended-distortion fiber distance bound: if $0 \le r$ and $\mathrm{edis}(R) \le r$, then any
$Y_1, Y_2 \in R(X)$ satisfy $|Y_1, Y_2| \le r$. -/
theorem lemDiamImage_of_edistortion_le {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Metric.edistortion R ≤ ENNReal.ofReal r)
    {X : Metric.GHCloud.{u} X₀} {Y₁ Y₂ : Metric.GHCloud.{u} Y₀}
    (hY₁ : (X, Y₁) ∈ R) (hY₂ : (X, Y₂) ∈ R) :
    dist Y₁ Y₂ ≤ r := by
  have hfin : Metric.edistortion R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  have hdis : Metric.distortion R ≤ r := by
    rw [Metric.distortion_def]
    simpa only [ENNReal.toReal_ofReal hr0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  exact (lemDiamImage hfin hY₁ hY₂).trans hdis

/-- If $R$ is a finite-distortion relation (in particular, a correspondence) between clouds and
$\mathrm{dis}(R) < |Y_1, Y_2|$, then $Y_1$ and $Y_2$ cannot both lie in the image $R(X)$ of a
single cloud element $X$. -/
theorem not_exists_mem_image_of_distortion_lt_dist {X₀ Y₀ : Type u} [MetricSpace X₀]
    [MetricSpace Y₀] {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤)
    {Y₁ Y₂ : Metric.GHCloud.{u} Y₀} (hgt : Metric.distortion R < dist Y₁ Y₂) :
    ¬ ∃ X : Metric.GHCloud.{u} X₀, (X, Y₁) ∈ R ∧ (X, Y₂) ∈ R := by
  rintro ⟨X, hY₁, hY₂⟩
  exact hgt.not_ge (lemDiamImage hfin hY₁ hY₂)

/-- If $R$ is a finite-distortion relation (in particular, a correspondence) between clouds and
$\mathrm{dis}(R) < |Y_1, Y_2|$, then $Y_1$ and $Y_2$ cannot both lie in the image of a single
space $X$. -/
theorem corDiamImage {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤)
    {Y₁ Y₂ : Metric.GHCloud.{u} Y₀} (hgt : Metric.distortion R < dist Y₁ Y₂) :
    ¬ ∃ X : Metric.GHCloud.{u} X₀, (X, Y₁) ∈ R ∧ (X, Y₂) ∈ R :=
  not_exists_mem_image_of_distortion_lt_dist hfin hgt

/-- Parameterized non-coincidence corollary: if a finite-distortion relation $R$ (in particular, a
correspondence) between clouds has distortion $r < |Y_1, Y_2|$, then $Y_1$ and $Y_2$ cannot lie
in the same fiber $R(X)$. -/
theorem corDiamImage_of_eq {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)}
    (hfin : Metric.edistortion R ≠ ⊤) {r : ℝ}
    (hr : Metric.distortion R = r) {Y₁ Y₂ : Metric.GHCloud.{u} Y₀} (hgt : r < dist Y₁ Y₂) :
    ¬ ∃ X : Metric.GHCloud.{u} X₀, (X, Y₁) ∈ R ∧ (X, Y₂) ∈ R :=
  not_exists_mem_image_of_distortion_lt_dist hfin (hr ▸ hgt)

/-- Extended-distortion non-coincidence corollary: if $0 \le r$, $\mathrm{edis}(R) \le r$, and
$r < |Y_1, Y_2|$, then $Y_1$ and $Y_2$ cannot lie in the same fiber $R(X)$. -/
theorem corDiamImage_of_edistortion_le {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀)} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Metric.edistortion R ≤ ENNReal.ofReal r)
    {Y₁ Y₂ : Metric.GHCloud.{u} Y₀} (hgt : r < dist Y₁ Y₂) :
    ¬ ∃ X : Metric.GHCloud.{u} X₀, (X, Y₁) ∈ R ∧ (X, Y₂) ∈ R := by
  rintro ⟨X, hY₁, hY₂⟩
  exact hgt.not_ge (lemDiamImage_of_edistortion_le hr0 hr hY₁ hY₂)

end FiberDiameter

/-! ### Quantitative Stabilizer Estimate and Center Image Theorem -/

section CenterImage

private lemma scaled_preimage_dist_basepoint_le {M : Type u} [MetricSpace M]
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    {Y : Metric.GHCloud.{u} M} (hY : (Metric.GHCloud.basepoint, Y) ∈ R)
    {k : ℝ≥0ˣ} (hk : k ∈ Metric.GHCloud.stabilizer M)
    {X : Metric.BoundedGHCloud.{u}}
    (hXYk : (X, Metric.GHCloud.stabilizerAct hk Y) ∈ R)
    (hX_ub : dist X Metric.GHCloud.basepoint ≤
      dist Y (Metric.GHCloud.stabilizerAct hk Y) + Metric.distortion R)
    {s : ℝ≥0} {t : ℝ} (ht0 : 0 ≤ t) (hs : |(1 : ℝ) - (s : ℝ)| = t) :
    ∃ (Z Ys : Metric.GHCloud.{u} M) (Ws : Metric.BoundedGHCloud.{u}),
      (Metric.BoundedGHCloud.homothety (X, s), Z) ∈ R ∧
      Metric.GHCloud.stabilizerAct hk Ys = Z ∧
      (Ws, Ys) ∈ R ∧
      dist Ws Metric.GHCloud.basepoint ≤
        (t / ((k : ℝ≥0) : ℝ)) * dist Y (Metric.GHCloud.stabilizerAct hk Y) +
          ((t + 1) / ((k : ℝ≥0) : ℝ) + 1) * Metric.distortion R := by
  set k_real : ℝ := ((k : ℝ≥0) : ℝ)
  have hk_pos : 0 < k_real := NNReal.coe_pos.mpr (pos_of_ne_zero (Units.ne_zero k))
  set ε : ℝ := Metric.distortion R
  set Y_k : Metric.GHCloud.{u} M := Metric.GHCloud.stabilizerAct hk Y
  set ρ : ℝ := dist Y Y_k
  let X_s : Metric.BoundedGHCloud.{u} := Metric.BoundedGHCloud.homothety (X, s)
  have hX_s : dist X X_s ≤ t * ρ + t * ε := by
    have heq : dist X X_s = t * dist X Metric.GHCloud.basepoint := by
      calc
        dist X X_s
          = dist (Metric.BoundedGHCloud.homothety (X, 1))
              (Metric.BoundedGHCloud.homothety (X, s)) := by
              rw [Metric.BoundedGHCloud.homothety_one]
        _ = |((1 : ℝ≥0) : ℝ) - (s : ℝ)| * dist X Metric.GHCloud.basepoint :=
              Metric.BoundedGHCloud.dist_homothety_eq X 1 s
        _ = t * dist X Metric.GHCloud.basepoint := by rw [NNReal.coe_one, hs]
    rw [heq]
    nlinarith [hX_ub]
  obtain ⟨Z, hZ⟩ := hR.exists_right X_s
  let Ys : Metric.GHCloud.{u} M := Metric.GHCloud.stabilizerAct (inv_mem hk) Z
  have hZ_eq : Metric.GHCloud.stabilizerAct hk Ys = Z :=
    Metric.GHCloud.stabilizerAct_inv_right hk Z
  have hYYs : dist Y Ys ≤ (t / k_real) * ρ + ((t + 1) / k_real) * ε := by
    have habs := Metric.abs_dist_sub_le_distortion hfin hXYk hZ
    dsimp only at habs
    change |dist X X_s - dist Y_k Z| ≤ ε at habs
    have h1 : dist Y_k Z ≤ dist X X_s + ε := by linarith [(abs_le.mp habs).1]
    have h2 : dist Y_k Z = k_real * dist Y Ys := by
      dsimp only [Y_k, k_real]
      rw [← hZ_eq, Metric.GHCloud.dist_stabilizerAct]
    have h3 : k_real * dist Y Ys ≤ t * ρ + (t + 1) * ε := by linarith
    rw [← le_div_iff₀' hk_pos] at h3
    calc
      dist Y Ys ≤ (t * ρ + (t + 1) * ε) / k_real := h3
      _ = (t / k_real) * ρ + ((t + 1) / k_real) * ε := by ring
  obtain ⟨Ws, hWs⟩ := hR.exists_left Ys
  have hWs_ub : dist Ws Metric.GHCloud.basepoint ≤
      (t / k_real) * ρ + ((t + 1) / k_real + 1) * ε := by
    have habs := Metric.abs_dist_sub_le_distortion hfin hY hWs
    dsimp only at habs
    rw [dist_comm Metric.GHCloud.basepoint Ws] at habs
    change |dist Ws Metric.GHCloud.basepoint - dist Y Ys| ≤ ε at habs
    linarith [(abs_le.mp habs).2, hYYs,
      show ((t + 1) / k_real + 1) * ε = (t + 1) / k_real * ε + ε by ring]
  exact ⟨Z, Ys, Ws, hZ, hZ_eq, hWs, hWs_ub⟩

/-- Quantitative single-parameter stabilizer bound: if $C$ is a center of `Metric.GHCloud.{u} M`,
$R$ is a finite-distortion correspondence from `BoundedGHCloud.{u}` to `Metric.GHCloud.{u} M` with
$([\Delta_1], Y) \in R$, then for every stabilizer element $k > 1$ and parameters $\alpha > 0$,
$\beta \in (0, 1)$ with $\beta \le \alpha$,
$|Y, C| \le \left(\frac{1}{k - 1} + \frac{2\alpha + 2}{\beta(k - 1)} +
\frac{2k}{\beta(k - 1)}\right) \mathrm{dis}(R)$. -/
theorem dist_center_le_mul_distortion_of_mem_stabilizer {M : Type u} [MetricSpace M]
    {C Y : Metric.GHCloud.{u} M} (hC : Metric.GHCloud.IsCenter C)
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R)
    {k : ℝ≥0ˣ} (hk : k ∈ Metric.GHCloud.stabilizer M) (hk1 : 1 < ((k : ℝ≥0) : ℝ))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) :
    dist Y C ≤
      (1 / (((k : ℝ≥0) : ℝ) - 1) + (2 * α + 2) / (β * (((k : ℝ≥0) : ℝ) - 1)) +
        2 * ((k : ℝ≥0) : ℝ) / (β * (((k : ℝ≥0) : ℝ) - 1))) * Metric.distortion R := by
  set k_real : ℝ := ((k : ℝ≥0) : ℝ)
  have hk_pos : 0 < k_real := by linarith
  have hk1_sub : 0 < k_real - 1 := sub_pos.mpr hk1
  set d : ℝ := dist Y C
  set ε : ℝ := Metric.distortion R
  have hε0 : 0 ≤ ε := Metric.distortion_nonneg R
  set Y_k : Metric.GHCloud.{u} M := Metric.GHCloud.stabilizerAct hk Y
  set ρ : ℝ := dist Y Y_k
  have hρ0 : 0 ≤ ρ := dist_nonneg
  have hC_fix : Metric.GHCloud.stabilizerAct hk C = C :=
    Metric.GHCloud.isCenter_iff.mp hC hk
  have hdist_YkC : dist Y_k C = k_real * d := by
    dsimp only [Y_k, k_real, d]
    calc
      dist (Metric.GHCloud.stabilizerAct hk Y) C
        = dist (Metric.GHCloud.stabilizerAct hk Y) (Metric.GHCloud.stabilizerAct hk C) := by
            rw [hC_fix]
      _ = ((k : ℝ≥0) : ℝ) * dist Y C := Metric.GHCloud.dist_stabilizerAct hk Y C
  have hkd : (k_real - 1) * d ≤ ρ := by
    have htri : dist C Y_k ≤ dist C Y + dist Y Y_k := dist_triangle C Y Y_k
    rw [dist_comm C Y_k, dist_comm C Y] at htri
    change dist Y_k C ≤ d + ρ at htri
    linarith [hdist_YkC]
  obtain ⟨X, hXYk⟩ := hR.exists_left Y_k
  have hX_bounds : ρ - ε ≤ dist X Metric.GHCloud.basepoint ∧
      dist X Metric.GHCloud.basepoint ≤ ρ + ε := by
    have habs := Metric.abs_dist_sub_le_distortion hfin hY hXYk
    dsimp only at habs
    rw [dist_comm Metric.GHCloud.basepoint X] at habs
    change |dist X Metric.GHCloud.basepoint - ρ| ≤ ε at habs
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  let a : ℝ≥0 := ⟨1 + α, by linarith⟩
  let b : ℝ≥0 := ⟨1 - β, by linarith⟩
  let X_pos : Metric.BoundedGHCloud.{u} := Metric.BoundedGHCloud.homothety (X, a)
  let X_neg : Metric.BoundedGHCloud.{u} := Metric.BoundedGHCloud.homothety (X, b)
  have ha_abs : |(1 : ℝ) - (a : ℝ)| = α := by
    change |(1 : ℝ) - (1 + α)| = α
    rw [show (1 : ℝ) - (1 + α) = -α by ring, abs_neg, abs_of_pos hα]
  have hb_abs : |(1 : ℝ) - (b : ℝ)| = β := by
    change |(1 : ℝ) - (1 - β)| = β
    rw [show (1 : ℝ) - (1 - β) = β by ring, abs_of_pos hβ0]
  obtain ⟨Z_α, Y_α, W_α, hZα, hZα_eq, hWα, hWα_ub⟩ :=
    scaled_preimage_dist_basepoint_le hR hfin hY hk hXYk hX_bounds.2 hα.le ha_abs
  obtain ⟨Z_β, Y_β, W_β, hZβ, hZβ_eq, hWβ, hWβ_ub⟩ :=
    scaled_preimage_dist_basepoint_le hR hfin hY hk hXYk hX_bounds.2 hβ0.le hb_abs
  have hX_pos_neg : (α + β) * ρ - (α + β) * ε ≤ dist X_pos X_neg := by
    have heq : dist X_pos X_neg = (α + β) * dist X Metric.GHCloud.basepoint := by
      calc
        dist X_pos X_neg
          = |(a : ℝ) - (b : ℝ)| * dist X Metric.GHCloud.basepoint :=
              Metric.BoundedGHCloud.dist_homothety_eq X a b
        _ = (α + β) * dist X Metric.GHCloud.basepoint := by
              have hab_abs : |(a : ℝ) - (b : ℝ)| = α + β := by
                change |(1 + α) - (1 - β)| = α + β
                rw [show (1 + α) - (1 - β) = α + β by ring, abs_of_pos (add_pos hα hβ0)]
              rw [hab_abs]
    nlinarith [hX_bounds.1]
  have hYαYβ : ((α + β) / k_real) * ρ - ((α + β + 1) / k_real) * ε ≤ dist Y_α Y_β := by
    have habs := Metric.abs_dist_sub_le_distortion hfin hZα hZβ
    dsimp only at habs
    change |dist X_pos X_neg - dist Z_α Z_β| ≤ ε at habs
    have h1 : dist X_pos X_neg - ε ≤ dist Z_α Z_β := by linarith [(abs_le.mp habs).2]
    have h2 : dist Z_α Z_β = k_real * dist Y_α Y_β := by
      dsimp only [k_real]
      rw [← hZα_eq, ← hZβ_eq, Metric.GHCloud.dist_stabilizerAct]
    have h3 : (α + β) * ρ - (α + β + 1) * ε ≤ k_real * dist Y_α Y_β := by linarith
    rw [← div_le_iff₀' hk_pos] at h3
    calc
      ((α + β) / k_real) * ρ - ((α + β + 1) / k_real) * ε
        = ((α + β) * ρ - (α + β + 1) * ε) / k_real := by ring
      _ ≤ dist Y_α Y_β := h3
  have hWαβ_lb : ((α + β) / k_real) * ρ - ((α + β + 1) / k_real + 1) * ε ≤ dist W_α W_β := by
    have habs := Metric.abs_dist_sub_le_distortion hfin hWα hWβ
    dsimp only at habs
    change |dist W_α W_β - dist Y_α Y_β| ≤ ε at habs
    linarith [(abs_le.mp habs).1, hYαYβ,
      show ((α + β + 1) / k_real + 1) * ε = (α + β + 1) / k_real * ε + ε by ring]
  have hWβ_le_Wα_bound : (β / k_real) * ρ + ((β + 1) / k_real + 1) * ε ≤
      (α / k_real) * ρ + ((α + 1) / k_real + 1) * ε := by
    have hdiff : ((α / k_real) * ρ + ((α + 1) / k_real + 1) * ε) -
        ((β / k_real) * ρ + ((β + 1) / k_real + 1) * ε) =
        (α - β) * (ρ + ε) / k_real := by ring
    rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hβα) (add_nonneg hρ0 hε0)) hk_pos.le
  have hW_max : dist W_α W_β ≤ (α / k_real) * ρ + ((α + 1) / k_real + 1) * ε :=
    (Metric.BoundedGHCloud.dist_le_max_dist_basepoint W_α W_β).trans
      (max_le hWα_ub (hWβ_ub.trans hWβ_le_Wα_bound))
  have hβρ : (β / k_real) * ρ ≤ ((2 * α + β + 2) / k_real + 2) * ε := by
    have hcomb : ((α + β) / k_real) * ρ - ((α + β + 1) / k_real + 1) * ε ≤
        (α / k_real) * ρ + ((α + 1) / k_real + 1) * ε := hWαβ_lb.trans hW_max
    have hid : ((2 * α + β + 2) / k_real + 2) * ε - (β / k_real) * ρ =
        ((α / k_real) * ρ + ((α + 1) / k_real + 1) * ε) -
          (((α + β) / k_real) * ρ - ((α + β + 1) / k_real + 1) * ε) := by ring
    linarith [hcomb, hid]
  have hρ_ub : ρ ≤ (1 + (2 * α + 2) / β + 2 * k_real / β) * ε := by
    have hmul : (β / k_real) * ((1 + (2 * α + 2) / β + 2 * k_real / β) * ε) =
        ((2 * α + β + 2) / k_real + 2) * ε := by
      field_simp
      ring
    rw [← hmul] at hβρ
    exact le_of_mul_le_mul_left hβρ (div_pos hβ0 hk_pos)
  have hmul : (k_real - 1) * ((1 / (k_real - 1) + (2 * α + 2) / (β * (k_real - 1)) +
      2 * k_real / (β * (k_real - 1))) * ε) =
      (1 + (2 * α + 2) / β + 2 * k_real / β) * ε := by
    field_simp
  have hle : (k_real - 1) * d ≤ (k_real - 1) * ((1 / (k_real - 1) +
      (2 * α + 2) / (β * (k_real - 1)) + 2 * k_real / (β * (k_real - 1))) * ε) := by
    linarith [hkd, hρ_ub, hmul]
  exact le_of_mul_le_mul_left hle hk1_sub

/-- Center image theorem: if $M$ is a metric space whose cloud $[M]$ has nontrivial stabilizer
and center $C$, and $R$ is a correspondence between $[\Delta_1]$ and $[M]$ with finite distortion,
then any space $Y \in R([\Delta_1])$ satisfies $|Y, C| \le 2 \mathrm{dis}(R)$. -/
theorem thrmCenterImage {M : Type u} [MetricSpace M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥) {C Y : Metric.GHCloud.{u} M}
    (hC : Metric.GHCloud.IsCenter C)
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist Y C ≤ 2 * Metric.distortion R := by
  set ε : ℝ := Metric.distortion R
  have hε0 : 0 ≤ ε := Metric.distortion_nonneg R
  rcases eq_or_lt_of_le hε0 with hε_zero | hε_pos
  · obtain ⟨k, hk, hk2⟩ := Metric.GHCloud.exists_mem_stabilizer_gt hSt 2
    have hk1 : 1 < ((k : ℝ≥0) : ℝ) := by linarith
    have hle := dist_center_le_mul_distortion_of_mem_stabilizer hC hR hfin hY hk hk1
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hε_eq : Metric.distortion R = 0 := hε_zero.symm
    rw [hε_eq, mul_zero] at hle
    rw [← hε_zero, mul_zero]
    exact hle
  · by_contra hgt
    push Not at hgt
    set δ : ℝ := dist Y C - 2 * ε
    have hδ : 0 < δ := sub_pos.mpr hgt
    set β : ℝ := (2 * ε) / (2 * ε + δ / 2)
    have hβ0 : 0 < β := div_pos (by positivity) (by positivity)
    have hβ1 : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set A : ℝ := (1 + 6 / β) * ε
    have hA : 0 < A := by positivity
    obtain ⟨k, hk, hk_gt⟩ := Metric.GHCloud.exists_mem_stabilizer_gt hSt (1 + 2 * A / δ)
    set k_real : ℝ := ((k : ℝ≥0) : ℝ)
    have hk1 : 1 < k_real := by
      have : 0 < 2 * A / δ := by positivity
      linarith
    have hk1_pos : 0 < k_real - 1 := sub_pos.mpr hk1
    have hbound := dist_center_le_mul_distortion_of_mem_stabilizer hC hR hfin hY hk hk1
      zero_lt_one hβ0 hβ1 hβ1.le
    have hsplit : (1 / (k_real - 1) + (2 * 1 + 2) / (β * (k_real - 1)) +
        2 * k_real / (β * (k_real - 1))) * ε =
        (2 / β) * ε + A / (k_real - 1) := by
      dsimp only [A]
      field_simp
      ring
    have hfirst : (2 / β) * ε = 2 * ε + δ / 2 := by
      dsimp only [β]
      field_simp
    have hsecond : A / (k_real - 1) < δ / 2 := by
      rw [div_lt_iff₀ hk1_pos]
      have h1 : 2 * A / δ < k_real - 1 := by linarith [hk_gt]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    have hcontra : dist Y C < 2 * ε + δ := by
      calc
        dist Y C ≤ (1 / (k_real - 1) + (2 * 1 + 2) / (β * (k_real - 1)) +
            2 * k_real / (β * (k_real - 1))) * ε := hbound
        _ = (2 / β) * ε + A / (k_real - 1) := hsplit
        _ < (2 * ε + δ / 2) + δ / 2 := by linarith [hfirst, hsecond]
        _ = 2 * ε + δ := by ring
    dsimp only [δ] at hcontra
    linarith

/-- Symmetric distance bound in the center image theorem: $|C, Y| \le 2 \mathrm{dis}(R)$. -/
theorem thrmCenterImage_comm {M : Type u} [MetricSpace M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥) {C Y : Metric.GHCloud.{u} M}
    (hC : Metric.GHCloud.IsCenter C)
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist C Y ≤ 2 * Metric.distortion R := by
  rw [dist_comm]
  exact thrmCenterImage hSt hC hR hfin hY

/-- Center image theorem specialized to the canonical cloud center `Metric.GHCloud.center hSt`. -/
theorem thrmCenterImage_center {M : Type u} [MetricSpace M] [Nonempty M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥) {Y : Metric.GHCloud.{u} M}
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist Y (Metric.GHCloud.center hSt) ≤ 2 * Metric.distortion R :=
  thrmCenterImage hSt (Metric.GHCloud.isCenter_center hSt) hR hfin hY

/-- Symmetric form of `thrmCenterImage_center`:
`dist (Metric.GHCloud.center hSt) Y ≤ 2 * Metric.distortion R`. -/
theorem thrmCenterImage_center_comm {M : Type u} [MetricSpace M] [Nonempty M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥) {Y : Metric.GHCloud.{u} M}
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist (Metric.GHCloud.center hSt) Y ≤ 2 * Metric.distortion R :=
  thrmCenterImage_comm hSt (Metric.GHCloud.isCenter_center hSt) hR hfin hY

/-- Center image theorem specialized to the case where the basepoint `[M]` itself is the center of
`Metric.GHCloud.{u} M`. -/
theorem thrmCenterImage_basepoint {M : Type u} [MetricSpace M] [Nonempty M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥)
    (hM : Metric.GHCloud.IsCenter (Metric.GHCloud.basepoint : Metric.GHCloud.{u} M))
    {Y : Metric.GHCloud.{u} M}
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist Y Metric.GHCloud.basepoint ≤ 2 * Metric.distortion R :=
  thrmCenterImage hSt hM hR hfin hY

/-- Symmetric form of `thrmCenterImage_basepoint`:
`dist Metric.GHCloud.basepoint Y ≤ 2 * Metric.distortion R`. -/
theorem thrmCenterImage_basepoint_comm {M : Type u} [MetricSpace M] [Nonempty M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥)
    (hM : Metric.GHCloud.IsCenter (Metric.GHCloud.basepoint : Metric.GHCloud.{u} M))
    {Y : Metric.GHCloud.{u} M}
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤)
    (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    dist Metric.GHCloud.basepoint Y ≤ 2 * Metric.distortion R :=
  thrmCenterImage_comm hSt hM hR hfin hY

/-- Extended-distance formulation of the center image theorem:
$\mathrm{edist}(Y, C) \le 2 \mathrm{edis}(R)$ without requiring finite distortion. -/
theorem edist_center_le_two_mul_edistortion {M : Type u} [MetricSpace M]
    (hSt : Metric.GHCloud.stabilizer M ≠ ⊥) {C Y : Metric.GHCloud.{u} M}
    (hC : Metric.GHCloud.IsCenter C)
    {R : Set (Metric.BoundedGHCloud.{u} × Metric.GHCloud.{u} M)}
    (hR : Metric.IsCorrespondence R) (hY : (Metric.GHCloud.basepoint, Y) ∈ R) :
    edist Y C ≤ 2 * Metric.edistortion R := by
  by_cases hfin : Metric.edistortion R = ⊤
  · rw [hfin, ENNReal.mul_top two_ne_zero]
    exact le_top
  · rw [edist_dist, ← Metric.ofReal_distortion hfin, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (thrmCenterImage hSt hC hR hfin hY)

end CenterImage

end Papers.arxiv_2505_23563
