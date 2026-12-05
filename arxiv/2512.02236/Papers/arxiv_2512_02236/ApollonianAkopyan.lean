module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold and Jaewoo Park,
   "Snell meets Fagnano. Path optimization through an imperfect mirror.", arXiv:2512.02236,
   https://arxiv.org/abs/2512.02236. Original paper copyright (c) 2025 Maxim Arnold and
   Jaewoo Park, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02236.IsogonalTrilinear
public import Papers.arxiv_2512_02236.TripolarBarycentric
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import PaperLib.Geometry.Euclidean.PlanarCurve
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Apollonian Circles and Akopyan's Similarity Lemma

Formalization of Apollonian circles, their diameter and perpendicular-bisector characterizations,
orthogonality to and inversion invariance in the circumcircle, concurrence of the three Apollonian
circles, Akopyan's direct similarity proof, and the inverse-pair /
unique-circumsphere-point characterization under standard Lean axioms, from Maxim Arnold and
Jaewoo Park, *Snell meets Fagnano. Path optimization through an imperfect mirror.*
(`arXiv:2512.02236`, `OBSOLETE.tex`).

## Main declarations

* `Papers.arxiv_2512_02236.apollonianCircle`,
  `Papers.arxiv_2512_02236.apollonianCircle_eq_sphere_of_ne_one`,
  `Papers.arxiv_2512_02236.apollonianCircle_eq_bisector_of_eq_one`: Apollonian circle locus
  $\odot_{A,B}(r) = \{P \mid d(P, A) = r\,d(P, B)\}$, its diameter sphere characterization
  ($r \ne 1$), and its perpendicular bisector degeneration ($r = 1$).
* `Papers.arxiv_2512_02236.apollonianCircle_orthogonal_circumsphere`,
  `Papers.arxiv_2512_02236.inversion_mem_apollonianCircle_iff`: orthogonality of Apollonian
  circles to the circumcircle and setwise invariance under circumcircle inversion.
* `Papers.arxiv_2512_02236.mem_third_apollonianCircle_of_mem_two`,
  `Papers.arxiv_2512_02236.hasTripolarCoords_of_mem_two_apollonianCircles`: concurrence of the
  third Apollonian circle and equivalence with homogeneous tripolar coordinates.
* `Papers.arxiv_2512_02236.akopyanSimilarity`,
  `Papers.arxiv_2512_02236.akopyanSimilarity_A`,
  `Papers.arxiv_2512_02236.akopyanSimilarity_C`,
  `Papers.arxiv_2512_02236.dist_akopyanSimilarity`,
  `Papers.arxiv_2512_02236.dist_akopyanSimilarity_self`,
  `Papers.arxiv_2512_02236.akopyan_triangle_side_ratios`: Akopyan's direct similarity mapping
  $AC \mapsto AB$ and the side-length ratios of triangle $PBP'$.
* `Papers.arxiv_2512_02236.triangle_ineq_scaled_of_apollonian_inter`,
  `Papers.arxiv_2512_02236.exists_triangle_scaled_sides_of_apollonian_inter`,
  `Papers.arxiv_2512_02236.apollonian_inter_points_of_scaled_triangle`: weak and strict triangle
  inequalities for $(\lambda_A a, \lambda_B b, \lambda_C c)$, construction of $\tilde{\triangle}$,
  and converse inverse-pair / unique-circumsphere-point characterization.
* `Papers.arxiv_2512_02236.akopyan_apollonian_witness`: concrete non-degenerate witness with
  distinct weights on a $3$-$4$-$5$ triangle.

## Source correspondence

* `OBSOLETE.tex` (Section 2, lines 412–550):
  - Apollonian circle definition and `\label{fig:Apollonian}`: `apollonianCircle`,
    `apollonianCircle_eq_sphere_of_ne_one`, `apollonianCircle_eq_bisector_of_eq_one`.
  - Equal-weight remark (lines 455–457): `apollonianCircle_eq_bisector_of_eq_one`,
    `apollonian_inter_points_of_scaled_triangle`.
  - `\label{lm:Akopyan}` and `\label{fig:Akopyan}`: `mem_third_apollonianCircle_of_mem_two`,
    `hasTripolarCoords_of_mem_two_apollonianCircles`, `akopyanSimilarity`,
    `akopyan_triangle_side_ratios`, `triangle_ineq_scaled_of_apollonian_inter`,
    `exists_triangle_scaled_sides_of_apollonian_inter`.
  - Circumcircle orthogonality and inversion remark (lines 547–549):
    `apollonianCircle_orthogonal_circumsphere`, `inversion_mem_apollonianCircle_iff`,
    `apollonian_inter_points_of_scaled_triangle`.
-/

@[expose] public section

open scoped Affine EuclideanGeometry EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

/-! ### Private Euclidean Helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

private lemma apollonian_denom_ne_zero {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r + 1 ≠ 0 ∧ r - 1 ≠ 0 ∧ r ^ 2 - 1 ≠ 0 := by
  have hrp : r + 1 ≠ 0 := by linarith
  have hrm : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hfac : (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
  exact ⟨hrp, hrm, hfac ▸ mul_ne_zero hrm hrp⟩

private lemma apollonian_midpoint_coord (A B : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≠ 1) (i : Fin 2) :
    let M := AffineMap.lineMap A B (r / (r + 1))
    let N := AffineMap.lineMap A B (r / (r - 1))
    midpoint ℝ M N i = A i + (r ^ 2 / (r ^ 2 - 1)) * (B i - A i) := by
  obtain ⟨hrp, hrm, hr2⟩ := apollonian_denom_ne_zero hr hr1
  simp only [midpoint_eq_smul_add, invOf_eq_inv, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hrp, hrm, hr2]
  ring

private lemma apollonian_half_dist_sq (A B : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≠ 1) :
    let M := AffineMap.lineMap A B (r / (r + 1))
    let N := AffineMap.lineMap A B (r / (r - 1))
    (dist M N / 2) ^ 2 = (r ^ 2 / (r ^ 2 - 1) ^ 2) * dist A B ^ 2 := by
  obtain ⟨hrp, hrm, hr2⟩ := apollonian_denom_ne_zero hr hr1
  intro M N
  rw [div_pow, fin2_dist_sq_eq, fin2_dist_sq_eq]
  simp only [M, N, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hrp, hrm, hr2]
  ring

private lemma akopyan_rot_norm_sq (u v w : EuclideanSpace ℝ (Fin 2)) :
    ‖⟪u, v⟫ • w + planarCross u v • rot90 w‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [fin2_norm_sq_eq, fin2_norm_sq_eq, fin2_norm_sq_eq, fin2_norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
    rot90_apply_zero, rot90_apply_one]
  ring

private lemma akopyan_rot_apply_first (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ • u + planarCross u v • rot90 u = ‖u‖ ^ 2 • v := by
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
      rot90_apply_zero, fin2_norm_sq_eq, Fin.zero_eta]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
      rot90_apply_one, fin2_norm_sq_eq, Fin.mk_one]
    ring

private lemma heronPoly16_nonneg_of_weak_triangle_ineq {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : u ≤ v + w) (h2 : v ≤ w + u) (h3 : w ≤ u + v) :
    0 ≤ heronPoly16 u v w := by
  rw [heronPoly16_eq_factored]
  have ha : 0 < u + v + w := by linarith
  have hb : 0 ≤ -u + v + w := by linarith
  have hc : 0 ≤ u - v + w := by linarith
  have hd : 0 ≤ u + v - w := by linarith
  positivity

private lemma strict_triangle_ineq_of_heronPoly16_pos {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hh : 0 < heronPoly16 u v w) :
    u < v + w ∧ v < w + u ∧ w < u + v := by
  rw [heronPoly16_eq_factored] at hh
  have ha : 0 < u + v + w := by linarith
  have h1 : 0 < -u + v + w := by
    by_contra! hle
    have h2 : 0 < u - v + w := by linarith
    have h3 : 0 < u + v - w := by linarith
    have hpos : 0 < (u + v + w) * (u - v + w) * (u + v - w) := by positivity
    have hrew : (u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w) =
        (-u + v + w) * ((u + v + w) * (u - v + w) * (u + v - w)) := by ring
    nlinarith
  have h2 : 0 < u - v + w := by
    by_contra! hle
    have h3 : 0 < u + v - w := by linarith
    have hpos : 0 < (u + v + w) * (-u + v + w) * (u + v - w) := by positivity
    have hrew : (u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w) =
        (u - v + w) * ((u + v + w) * (-u + v + w) * (u + v - w)) := by ring
    nlinarith
  have h3 : 0 < u + v - w := by
    by_contra! hle
    have hpos : 0 < (u + v + w) * (-u + v + w) * (u - v + w) := by positivity
    nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Section 1: Apollonian Circles, Diameter Characterization, and Bisector Degeneration -/

section ApollonianCircle

/-- The Apollonian circle $\odot_{A,B}(r) = \{P \in \mathbb{R}^2 \mid d(P, A) = r \, d(P, B)\}$
with foci $A, B$ and ratio $r$. -/
def apollonianCircle (A B : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | dist P A = r * dist P B}

/-- Definitional unfolding of `apollonianCircle`. -/
theorem apollonianCircle_def (A B : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    apollonianCircle A B r = {P | dist P A = r * dist P B} :=
  rfl

/-- Membership characterization for `apollonianCircle`. -/
@[simp, grind =]
theorem mem_apollonianCircle_iff (A B P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    P ∈ apollonianCircle A B r ↔ dist P A = r * dist P B :=
  Iff.rfl

/-- For $r > 0$ with $r \ne 1$ and $A \ne B$, the Apollonian circle $\odot_{A,B}(r)$ is the
Euclidean sphere having diameter $MN$, where $M$ and $N$ are the internal and external division
points of $AB$ in ratio $r : 1$. -/
theorem apollonianCircle_eq_sphere_of_ne_one
    {A B : EuclideanSpace ℝ (Fin 2)} (_hAB : A ≠ B) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    let M := AffineMap.lineMap A B (r / (r + 1))
    let N := AffineMap.lineMap A B (r / (r - 1))
    apollonianCircle A B r = Metric.sphere (midpoint ℝ M N) (dist M N / 2) := by
  obtain ⟨_, _, hr2⟩ := apollonian_denom_ne_zero hr hr1
  intro M N
  ext P
  rw [mem_apollonianCircle_iff, Metric.mem_sphere,
    ← sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg),
    ← sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num)),
    apollonian_half_dist_sq A B hr hr1, fin2_dist_sq_eq]
  rw [fin2_dist_sq_eq]
  dsimp only [M, N]
  rw [apollonian_midpoint_coord A B hr hr1 0, apollonian_midpoint_coord A B hr hr1 1,
    mul_pow, fin2_dist_sq_eq, fin2_dist_sq_eq]
  have hid :
      ((P 0 - (A 0 + r ^ 2 / (r ^ 2 - 1) * (B 0 - A 0))) ^ 2 +
        (P 1 - (A 1 + r ^ 2 / (r ^ 2 - 1) * (B 1 - A 1))) ^ 2) -
        (r ^ 2 / (r ^ 2 - 1) ^ 2) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) =
      (r ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) -
        ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2)) / (r ^ 2 - 1) := by
    field_simp [hr2]
    ring
  constructor
  · intro h
    have hnum : r ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) -
        ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) = 0 := by linarith
    have hzero : (r ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) -
        ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2)) / (r ^ 2 - 1) = 0 := by
      rw [hnum, zero_div]
    linarith [hid]
  · intro h
    have hzero : (r ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) -
        ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2)) / (r ^ 2 - 1) = 0 := by linarith
    have hnum : r ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) -
        ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hr2
    linarith

/-- For $r = 1$, the Apollonian circle $\odot_{A,B}(1)$ degenerates to the perpendicular
bisector of segment $AB$. -/
theorem apollonianCircle_eq_bisector_of_eq_one
    (A B : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r = 1) :
    apollonianCircle A B r =
      (AffineSubspace.perpBisector A B : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext P
  simp [hr, AffineSubspace.mem_perpBisector_iff_dist_eq]

end ApollonianCircle

/-! ### Section 2: Orthogonality to Circumcircle and Inversion Invariance -/

section OrthogonalityAndInversion

/-- Any Apollonian circle $\odot_{A,B}(r)$ ($r > 0$, $r \ne 1$) with foci $A \ne B$ on the
circumcircle of $T$ cuts $T.\mathrm{circumsphere}$ orthogonally: the squared center distance
equals $R^2 + R_{\odot}^2$, and the radii to any intersection point are orthogonal. -/
theorem apollonianCircle_orthogonal_circumsphere
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hA : A ∈ T.circumsphere) (hB : B ∈ T.circumsphere)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    let M := AffineMap.lineMap A B (r / (r + 1))
    let N := AffineMap.lineMap A B (r / (r - 1))
    dist T.circumcenter (midpoint ℝ M N) ^ 2 =
      T.circumradius ^ 2 + (dist M N / 2) ^ 2 ∧
    ∀ P ∈ apollonianCircle A B r ∩ T.circumsphere,
      ⟪P - T.circumcenter, P - midpoint ℝ M N⟫ = 0 := by
  obtain ⟨_, _, hr2⟩ := apollonian_denom_ne_zero hr hr1
  intro M N
  set O := T.circumcenter
  set R := T.circumradius
  have hAO : dist A O ^ 2 = R ^ 2 := by
    have h := Metric.mem_sphere.mp hA; change dist A O = R at h; rw [h]
  have hBO : dist B O ^ 2 = R ^ 2 := by
    have h := Metric.mem_sphere.mp hB; change dist B O = R at h; rw [h]
  rw [fin2_dist_sq_eq] at hAO hBO
  have horth_centers : dist O (midpoint ℝ M N) ^ 2 = R ^ 2 + (dist M N / 2) ^ 2 := by
    rw [apollonian_half_dist_sq A B hr hr1, fin2_dist_sq_eq, fin2_dist_sq_eq,
      apollonian_midpoint_coord A B hr hr1 0, apollonian_midpoint_coord A B hr hr1 1]
    have hdot : 2 * ((A 0 - O 0) * (B 0 - A 0) + (A 1 - O 1) * (B 1 - A 1)) =
        -((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) := by
      linarith [show (B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2 =
        (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 + ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) +
          2 * ((A 0 - O 0) * (B 0 - A 0) + (A 1 - O 1) * (B 1 - A 1)) by ring]
    have hdiff :
        ((O 0 - (A 0 + r ^ 2 / (r ^ 2 - 1) * (B 0 - A 0))) ^ 2 +
          (O 1 - (A 1 + r ^ 2 / (r ^ 2 - 1) * (B 1 - A 1))) ^ 2) -
          (R ^ 2 + (r ^ 2 / (r ^ 2 - 1) ^ 2) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)) =
        ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 - R ^ 2) +
          (r ^ 2 / (r ^ 2 - 1)) *
            (2 * ((A 0 - O 0) * (B 0 - A 0) + (A 1 - O 1) * (B 1 - A 1)) +
              ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)) := by
      field_simp [hr2]
      ring
    rw [hAO, hdot] at hdiff
    linarith
  refine ⟨horth_centers, fun P ⟨hP_apo, hP_circ⟩ ↦ ?_⟩
  rw [apollonianCircle_eq_sphere_of_ne_one hAB hr hr1, Metric.mem_sphere] at hP_apo
  rw [Metric.mem_sphere] at hP_circ
  change dist P (midpoint ℝ M N) = dist M N / 2 at hP_apo
  change dist P O = R at hP_circ
  have hsq : dist O (midpoint ℝ M N) ^ 2 =
      dist P O ^ 2 + dist P (midpoint ℝ M N) ^ 2 - 2 * ⟪P - O, P - midpoint ℝ M N⟫ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show O - midpoint ℝ M N = (P - midpoint ℝ M N) - (P - O) by abel,
      norm_sub_sq_real, real_inner_comm]
    ring
  rw [hP_apo, hP_circ, horth_centers] at hsq
  linarith

/-- Every Apollonian circle with foci $A, B$ on $T.\mathrm{circumsphere}$ is mapped to itself
under inversion in $T.\mathrm{circumsphere}$. -/
theorem inversion_mem_apollonianCircle_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {A B : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ T.circumsphere) (hB : B ∈ T.circumsphere)
    (r : ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.inversion T.circumcenter T.circumradius P ∈ apollonianCircle A B r ↔
      P ∈ apollonianCircle A B r := by
  set O := T.circumcenter
  set R := T.circumradius
  have hR : 0 < R := T.circumradius_pos
  have hA' : A ∈ Metric.sphere O R := hA
  have hB' : B ∈ Metric.sphere O R := hB
  have hdA : dist A O = R := Metric.mem_sphere.mp hA'
  have hdB : dist B O = R := Metric.mem_sphere.mp hB'
  have hAO : A ≠ O := dist_pos.mp (hdA.symm ▸ hR)
  have hBO : B ≠ O := dist_pos.mp (hdB.symm ▸ hR)
  by_cases hPO : P = O
  · subst hPO; simp
  · have hdP : 0 < dist P O := dist_pos.mpr hPO
    have hinvA : dist (EuclideanGeometry.inversion O R P) A * dist P O = dist P A * R := by
      have h := dist_inversion_mul_dist_center_eq (R := R) hPO hAO
      rwa [inversion_of_mem_sphere hA', hdA] at h
    have hinvB : dist (EuclideanGeometry.inversion O R P) B * dist P O = dist P B * R := by
      have h := dist_inversion_mul_dist_center_eq (R := R) hPO hBO
      rwa [inversion_of_mem_sphere hB', hdB] at h
    simp only [mem_apollonianCircle_iff]
    constructor
    · intro h
      have h1 : (dist (EuclideanGeometry.inversion O R P) A) * dist P O =
          (r * dist (EuclideanGeometry.inversion O R P) B) * dist P O := by rw [h]
      rw [hinvA, show (r * dist (EuclideanGeometry.inversion O R P) B) * dist P O =
        r * (dist (EuclideanGeometry.inversion O R P) B * dist P O) by ring, hinvB] at h1
      exact mul_right_cancel₀ hR.ne' (by linarith)
    · intro h
      have h1 : dist (EuclideanGeometry.inversion O R P) A * dist P O =
          (r * dist (EuclideanGeometry.inversion O R P) B) * dist P O := by
        rw [hinvA, show (r * dist (EuclideanGeometry.inversion O R P) B) * dist P O =
          r * (dist (EuclideanGeometry.inversion O R P) B * dist P O) by ring, hinvB, h]
        ring
      exact mul_right_cancel₀ hdP.ne' h1

end OrthogonalityAndInversion

/-! ### Section 3: Concurrence of the Third Apollonian Circle and Tripolar Coordinates -/

section Concurrence

/-- Any point common to $\odot_{A,B}(\lambda_A/\lambda_B)$ and $\odot_{B,C}(\lambda_B/\lambda_C)$
with $\lambda_A, \lambda_B, \lambda_C > 0$ also lies on $\odot_{C,A}(\lambda_C/\lambda_A)$. -/
theorem mem_third_apollonianCircle_of_mem_two
    {A B C P : EuclideanSpace ℝ (Fin 2)} {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hAB : P ∈ apollonianCircle A B (lamA / lamB))
    (hBC : P ∈ apollonianCircle B C (lamB / lamC)) :
    P ∈ apollonianCircle C A (lamC / lamA) := by
  rw [mem_apollonianCircle_iff] at hAB hBC ⊢
  rw [hAB, hBC]
  field_simp [hlamA.ne', hlamB.ne', hlamC.ne']

/-- A point $P \ne B$ lying on $\odot_{A,B}(\lambda_A/\lambda_B)$ and
$\odot_{B,C}(\lambda_B/\lambda_C)$ ($\lambda_A, \lambda_B, \lambda_C > 0$) has homogeneous
tripolar coordinates $(\lambda_A : \lambda_B : \lambda_C)$ relative to $(A, B, C)$. -/
theorem hasTripolarCoords_of_mem_two_apollonianCircles
    {A B C P : EuclideanSpace ℝ (Fin 2)} {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hAB : P ∈ apollonianCircle A B (lamA / lamB))
    (hBC : P ∈ apollonianCircle B C (lamB / lamC))
    (hPB : P ≠ B) :
    HasTripolarCoords A B C P lamA lamB lamC := by
  rw [mem_apollonianCircle_iff] at hAB hBC
  have hs : 0 < dist B P / lamB := div_pos (dist_pos.mpr hPB.symm) hlamB
  refine ⟨dist B P / lamB, hs, ?_, ?_, ?_⟩
  · rw [dist_comm A P, hAB, dist_comm P B]
    field_simp [hlamB.ne']
  · field_simp [hlamB.ne']
  · rw [dist_comm C P]
    have h1 : dist P B * lamC = lamB * dist P C := by
      rw [hBC]; field_simp [hlamC.ne']
    rw [dist_comm B P]
    field_simp [hlamB.ne']
    linarith

end Concurrence

/-! ### Section 4: Akopyan's Direct Similarity and Triangle Inequalities -/

section AkopyanSimilarity

/-- Akopyan's direct similarity fixing $A$ and mapping $C \mapsto B$, given by scaling by
$d(A, B) / d(A, C)$ composed with the rotation taking $C - A$ to the direction of $B - A$. -/
noncomputable def akopyanSimilarity (A B C X : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  A + (dist A B / dist A C) •
    ((⟪C - A, B - A⟫ / (dist A C * dist A B)) • (X - A) +
      (planarCross (C - A) (B - A) / (dist A C * dist A B)) • rot90 (X - A))

/-- Definitional unfolding of `akopyanSimilarity`. -/
theorem akopyanSimilarity_def (A B C X : EuclideanSpace ℝ (Fin 2)) :
    akopyanSimilarity A B C X =
      A + (dist A B / dist A C) •
        ((⟪C - A, B - A⟫ / (dist A C * dist A B)) • (X - A) +
          (planarCross (C - A) (B - A) / (dist A C * dist A B)) • rot90 (X - A)) :=
  rfl

/-- Pointwise evaluation formula for `akopyanSimilarity`. -/
@[simp, grind =]
theorem akopyanSimilarity_apply (A B C X : EuclideanSpace ℝ (Fin 2)) :
    akopyanSimilarity A B C X =
      A + (dist A B / dist A C) •
        ((⟪C - A, B - A⟫ / (dist A C * dist A B)) • (X - A) +
          (planarCross (C - A) (B - A) / (dist A C * dist A B)) • rot90 (X - A)) :=
  rfl

/-- Akopyan's similarity fixes $A$. -/
theorem akopyanSimilarity_A (A B C : EuclideanSpace ℝ (Fin 2)) :
    akopyanSimilarity A B C A = A := by
  simp

/-- Akopyan's similarity maps $C$ to $B$ whenever $A \ne B$ and $A \ne C$. -/
theorem akopyanSimilarity_C {A B C : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hAC : A ≠ C) :
    akopyanSimilarity A B C C = B := by
  have hdB : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
  have hdC : dist A C ≠ 0 := (dist_pos.mpr hAC).ne'
  have hnorm : ‖C - A‖ ^ 2 = dist A C ^ 2 := by rw [← dist_eq_norm, dist_comm]
  rw [akopyanSimilarity_apply]
  have hlin : (⟪C - A, B - A⟫ / (dist A C * dist A B)) • (C - A) +
      (planarCross (C - A) (B - A) / (dist A C * dist A B)) • rot90 (C - A) =
      (dist A C * dist A B)⁻¹ •
        (⟪C - A, B - A⟫ • (C - A) + planarCross (C - A) (B - A) • rot90 (C - A)) := by
    simp only [div_eq_inv_mul, smul_add, smul_smul]
  rw [hlin, akopyan_rot_apply_first, hnorm, smul_smul, smul_smul]
  have hcoeff : (dist A B / dist A C) * (dist A C * dist A B)⁻¹ * dist A C ^ 2 = 1 := by
    field_simp [hdB, hdC]
  rw [hcoeff, one_smul, add_sub_cancel]

/-- Akopyan's similarity scales all pairwise distances by $d(A, B) / d(A, C)$. -/
theorem dist_akopyanSimilarity {A B C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist (akopyanSimilarity A B C X) (akopyanSimilarity A B C Y) =
      (dist A B / dist A C) * dist X Y := by
  by_cases hAB : A = B
  · subst hAB; simp
  · have hdB : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
    have hdC : dist A C ≠ 0 := (dist_pos.mpr hAC).ne'
    have hnormC : ‖C - A‖ = dist A C := by rw [← dist_eq_norm, dist_comm]
    have hnormB : ‖B - A‖ = dist A B := by rw [← dist_eq_norm, dist_comm]
    have hdiff : akopyanSimilarity A B C X - akopyanSimilarity A B C Y =
        ((dist A B / dist A C) * (dist A C * dist A B)⁻¹) •
          (⟪C - A, B - A⟫ • (X - Y) + planarCross (C - A) (B - A) • rot90 (X - Y)) := by
      simp only [akopyanSimilarity_apply, div_eq_inv_mul]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rot90_apply_zero]
        ring
      · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          rot90_apply_one]
        ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖⟪C - A, B - A⟫ • (X - Y) + planarCross (C - A) (B - A) • rot90 (X - Y)‖ ^ 2 =
        (dist A C * dist A B * dist X Y) ^ 2 := by
      rw [akopyan_rot_norm_sq, hnormC, hnormB, ← dist_eq_norm]
      ring
    have hn : ‖⟪C - A, B - A⟫ • (X - Y) + planarCross (C - A) (B - A) • rot90 (X - Y)‖ =
        dist A C * dist A B * dist X Y :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hn]
    field_simp [hdB, hdC]

/-- Distance from any point $P$ to its image under Akopyan's similarity equals
$(d(B, C) / d(A, C)) \, d(A, P)$. -/
theorem dist_akopyanSimilarity_self {A B C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (P : EuclideanSpace ℝ (Fin 2)) :
    dist (akopyanSimilarity A B C P) P = (dist B C / dist A C) * dist A P := by
  have hdC : dist A C ≠ 0 := (dist_pos.mpr hAC).ne'
  by_cases hAB : A = B
  · subst hAB; simp [div_self hdC]
  · have hdB : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
    have hdiff0 : (akopyanSimilarity A B C P - P) 0 =
        (dist A C ^ 2)⁻¹ * ((⟪C - A, B - A⟫ - dist A C ^ 2) * (P 0 - A 0) -
          planarCross (C - A) (B - A) * (P 1 - A 1)) := by
      simp only [akopyanSimilarity_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, rot90_apply_zero]
      field_simp [hdB, hdC]
      ring
    have hdiff1 : (akopyanSimilarity A B C P - P) 1 =
        (dist A C ^ 2)⁻¹ * ((⟪C - A, B - A⟫ - dist A C ^ 2) * (P 1 - A 1) +
          planarCross (C - A) (B - A) * (P 0 - A 0)) := by
      simp only [akopyanSimilarity_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, rot90_apply_one]
      field_simp [hdB, hdC]
      ring
    have hC2 : dist A C ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
      rw [dist_comm, fin2_dist_sq_eq]
    have hBC2 : dist B C ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := fin2_dist_sq_eq B C
    have hAP2 : dist A P ^ 2 = (P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2 := by
      rw [dist_comm, fin2_dist_sq_eq]
    have hsq : dist (akopyanSimilarity A B C P) P ^ 2 = ((dist B C / dist A C) * dist A P) ^ 2 := by
      rw [dist_eq_norm, fin2_norm_sq_eq, hdiff0, hdiff1, fin2_inner_eq, planarCross_def,
        show ((dist B C / dist A C) * dist A P) ^ 2 =
          (dist B C ^ 2 / dist A C ^ 2) * dist A P ^ 2 by ring, hC2, hBC2, hAP2]
      simp only [PiLp.sub_apply]
      field_simp [show (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 ≠ 0 by
        rw [← hC2]; exact pow_ne_zero 2 hdC]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- Side-length proportionality identities for Akopyan's triangle $PBP'$ where
$C' = \mathrm{akopyanSimilarity}\ A\ B\ C\ B$ and $P' = \mathrm{akopyanSimilarity}\ A\ B\ C\ P$. -/
theorem akopyan_triangle_side_ratios {A B C : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (P : EuclideanSpace ℝ (Fin 2)) :
    let C' := akopyanSimilarity A B C B
    let P' := akopyanSimilarity A B C P
    dist A C * dist P' P = dist B C * dist P A ∧
    dist A C * dist P' C' = dist A B * dist P B ∧
    dist A C * dist P' B = dist A B * dist P C := by
  have hdC : dist A C ≠ 0 := (dist_pos.mpr hAC).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_akopyanSimilarity_self hAC P, dist_comm A P]
    field_simp [hdC]
  · rw [dist_akopyanSimilarity hAC P B]
    field_simp [hdC]
  · have hdist : dist (akopyanSimilarity A B C P) B =
        dist (akopyanSimilarity A B C P) (akopyanSimilarity A B C C) := by
      rw [akopyanSimilarity_C hAB hAC]
    rw [hdist, dist_akopyanSimilarity hAC P C]
    field_simp [hdC]

/-- If $P \in \odot_{A,B}(\lambda_A/\lambda_B) \cap \odot_{B,C}(\lambda_B/\lambda_C)$ with
$\lambda_A, \lambda_B, \lambda_C > 0$, then the scaled side lengths
$(\lambda_A a, \lambda_B b, \lambda_C c)$ satisfy the weak triangle inequalities. -/
theorem triangle_ineq_scaled_of_apollonian_inter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)} {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hAB : P ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB))
    (hBC : P ∈ apollonianCircle (T.points 1) (T.points 2) (lamB / lamC)) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    lamA * a ≤ lamB * b + lamC * c ∧
    lamB * b ≤ lamC * c + lamA * a ∧
    lamC * c ≤ lamA * a + lamB * b := by
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  have hAB_ne : A ≠ B := T.independent.injective.ne (by decide)
  have hAC_ne : A ≠ C := T.independent.injective.ne (by decide)
  have hb_pos : 0 < dist C A := dist_pos.mpr hAC_ne.symm
  have hPB : P ≠ B := by
    intro h
    rw [mem_apollonianCircle_iff, h, dist_self, mul_zero] at hAB
    exact hAB_ne (dist_eq_zero.mp hAB).symm
  obtain ⟨s, hs, hPA, hPB_eq, hPC⟩ :=
    hasTripolarCoords_of_mem_two_apollonianCircles hlamA hlamB hlamC hAB hBC hPB
  rw [dist_comm A P] at hPA
  rw [dist_comm B P] at hPB_eq
  rw [dist_comm C P] at hPC
  set P' := akopyanSimilarity A B C P
  obtain ⟨hr1, _, hr3⟩ := akopyan_triangle_side_ratios hAB_ne hAC_ne P
  rw [dist_comm A C] at hr1 hr3
  have hs_div_b : 0 < s / dist C A := div_pos hs hb_pos
  have hd1 : dist P' P = (s / dist C A) * (lamA * dist B C) := by
    rw [hPA] at hr1
    field_simp [hb_pos.ne'] at hr1 ⊢
    linarith
  have hd2 : dist P B = (s / dist C A) * (lamB * dist C A) := by
    rw [hPB_eq]
    field_simp [hb_pos.ne']
  have hd3 : dist P' B = (s / dist C A) * (lamC * dist A B) := by
    rw [hPC] at hr3
    field_simp [hb_pos.ne'] at hr3 ⊢
    linarith
  have ht1 : dist P' P ≤ dist P B + dist P' B := by
    linarith [dist_triangle P' B P, dist_comm B P]
  have ht2 : dist P B ≤ dist P' B + dist P' P := by
    linarith [dist_triangle P P' B, dist_comm P P']
  have ht3 : dist P' B ≤ dist P' P + dist P B :=
    dist_triangle P' P B
  rw [hd1, hd2, hd3, ← mul_add] at ht1 ht2 ht3
  exact ⟨le_of_mul_le_mul_left ht1 hs_div_b,
    le_of_mul_le_mul_left ht2 hs_div_b,
    le_of_mul_le_mul_left ht3 hs_div_b⟩

/-- When $P \in \odot_{A,B}(\lambda_A/\lambda_B) \cap \odot_{B,C}(\lambda_B/\lambda_C)$ lies
outside $T.\mathrm{circumsphere}$ ($\lambda_A, \lambda_B, \lambda_C > 0$), the scaled side lengths
$(\lambda_A a, \lambda_B b, \lambda_C c)$ satisfy the strict triangle inequalities,
`tripolarF` is strictly positive whenever the weights are not all equal, and there exists an
explicit Euclidean triangle $\tilde{\triangle}$ with side lengths
$(\lambda_A a, \lambda_B b, \lambda_C c)$. -/
theorem exists_triangle_scaled_sides_of_apollonian_inter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)} {lamA lamB lamC : ℝ}
    (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hAB : P ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB))
    (hBC : P ∈ apollonianCircle (T.points 1) (T.points 2) (lamB / lamC))
    (hP_circ : P ∉ T.circumsphere) :
    let a := dist (T.points 1) (T.points 2)
    let b := dist (T.points 2) (T.points 0)
    let c := dist (T.points 0) (T.points 1)
    lamA * a < lamB * b + lamC * c ∧
    lamB * b < lamC * c + lamA * a ∧
    lamC * c < lamA * a + lamB * b ∧
    0 ≤ tripolarF a b c lamA lamB lamC ∧
    (¬(lamA = lamB ∧ lamB = lamC) → 0 < tripolarF a b c lamA lamB lamC) ∧
    ∃ Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      dist (Ttilde.points 1) (Ttilde.points 2) = lamA * a ∧
      dist (Ttilde.points 2) (Ttilde.points 0) = lamB * b ∧
      dist (Ttilde.points 0) (Ttilde.points 1) = lamC * c := by
  set A := T.points 0
  set B := T.points 1
  set C := T.points 2
  set a := dist B C
  set b := dist C A
  set c := dist A B
  have ha : 0 < a := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hPB : P ≠ B := fun h ↦ hP_circ (h ▸ T.mem_circumsphere 1)
  obtain ⟨s, hs, hPA, hPB_eq, hPC⟩ :=
    hasTripolarCoords_of_mem_two_apollonianCircles hlamA hlamB hlamC hAB hBC hPB
  rw [dist_comm A P] at hPA
  rw [dist_comm B P] at hPB_eq
  rw [dist_comm C P] at hPC
  have hconv := tripolar_converse_planar T P hlamA hlamB hlamC hPA hPB_eq hPC
  obtain ⟨_, hhT_nn, hroot, hρ0, hρ1, hρ2⟩ := hconv
  set areaTilde := Real.sqrt (heronPoly16 (lamA * a) (lamB * b) (lamC * c)) / 4
  have hareaT0 : 0 ≤ areaTilde := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c) := by
    dsimp only [areaTilde]; rw [div_pow, Real.sq_sqrt hhT_nn]; ring
  have hP_bary : P = baryPoint A B C
      (tripolarCoordA a b c lamA lamB lamC T.volume (s ^ 2))
      (tripolarCoordB a b c lamA lamB lamC T.volume (s ^ 2))
      (tripolarCoordC a b c lamA lamB lamC T.volume (s ^ 2)) := by
    rw [← hρ0, ← hρ1, ← hρ2, baryPoint_orthBaryCoord_eq (triangle_affineIndependent T) P]
  have hheron : 16 * T.volume ^ 2 = heronPoly16 a b c :=
    (heronPoly16_eq_sixteen_mul_volume_sq T).symm
  have hheron_pos : 0 < heronPoly16 a b c := by
    rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply,
      fin2_dist_sq_eq, fin2_dist_sq_eq, fin2_dist_sq_eq]
    have hcross : planarCross (B - A) (C - A) ≠ 0 :=
      (planarCross_ne_zero_iff_affineIndependent A B C).mpr (triangle_affineIndependent T)
    simp only [planarCross_def, PiLp.sub_apply] at hcross
    have hsq_id :
        4 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) -
          (((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) + ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) -
            ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2)) ^ 2 =
        4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 := by ring
    rw [hsq_id]
    positivity
  have hvol_ne : T.volume ≠ 0 := by
    intro hv
    have h0 : 16 * T.volume ^ 2 = 0 := by rw [hv]; ring
    linarith
  have hhT_pos : 0 < heronPoly16 (lamA * a) (lamB * b) (lamC * c) := by
    by_contra! hle
    have hh0 : heronPoly16 (lamA * a) (lamB * b) (lamC * c) = 0 := le_antisymm hle hhT_nn
    have haT0 : areaTilde = 0 := by dsimp only [areaTilde]; rw [hh0, Real.sqrt_zero, zero_div]
    obtain ⟨h1, h2, h3⟩ := triangle_ineq_scaled_of_apollonian_inter T hlamA hlamB hlamC hAB hBC
    obtain ⟨ha_t, hb_t, hc_t⟩ := strict_triangle_ineq_of_heronPoly16_pos ha hb hc hheron_pos
    have hMpos := tripolarM_pos ha hb hc ha_t hb_t hc_t hlamA hlamB hlamC h1 h2 h3
    have hM_sq : tripolarM a b c lamA lamB lamC ^ 2 =
        (a * b * c) ^ 2 * tripolarF a b c lamA lamB lamC := by
      have hid := tripolarM_sq_sub_eq a b c lamA lamB lamC
      rw [hh0] at hid; linarith
    set sSqM := tripolarScaleSqMinus a b c lamA lamB lamC T.volume areaTilde
    have hs_eq : s ^ 2 = sSqM := by
      rcases hroot with hs_m | ⟨_, hs_p⟩
      · exact hs_m
      · dsimp only [sSqM]
        rw [hs_p, tripolarScaleSqPlus_apply, tripolarScaleSqMinus_apply, haT0,
          mul_zero, sub_zero, add_zero]
    have hMs : tripolarM a b c lamA lamB lamC * sSqM = (a * b * c) ^ 2 := by
      dsimp only [sSqM]
      rw [tripolarScaleSqMinus_apply, haT0, mul_zero, add_zero, mul_div_cancel₀ _ hMpos.ne']
    have hF_s : tripolarF a b c lamA lamB lamC * sSqM = tripolarM a b c lamA lamB lamC := by
      apply mul_left_cancel₀ (show (a * b * c) ^ 2 ≠ 0 by positivity)
      calc (a * b * c) ^ 2 * (tripolarF a b c lamA lamB lamC * sSqM)
          = ((a * b * c) ^ 2 * tripolarF a b c lamA lamB lamC) * sSqM := by ring
        _ = tripolarM a b c lamA lamB lamC ^ 2 * sSqM := by rw [← hM_sq]
        _ = tripolarM a b c lamA lamB lamC * (tripolarM a b c lamA lamB lamC * sSqM) := by ring
        _ = (a * b * c) ^ 2 * tripolarM a b c lamA lamB lamC := by rw [hMs]; ring
    obtain ⟨hsSqM_pos, hdMA, hdMB, hdMC, _, _⟩ :=
      tripolar_solution_minus T hlamA hlamB hlamC hareaT0 hareaT
    set ρa := tripolarCoordA a b c lamA lamB lamC T.volume sSqM
    set ρb := tripolarCoordB a b c lamA lamB lamC T.volume sSqM
    set ρc := tripolarCoordC a b c lamA lamB lamC T.volume sSqM
    have hsum : ρa + ρb + ρc = 1 :=
      tripolarCoord_sum_eq_one sSqM hvol_ne hheron
    have hw_sum : ρa * lamA ^ 2 + ρb * lamB ^ 2 + ρc * lamC ^ 2 = 0 := by
      have hden : 16 * T.volume ^ 2 ≠ 0 := by rw [hheron]; exact hheron_pos.ne'
      simp only [ρa, ρb, ρc, tripolarCoordA_apply, tripolarCoordB_apply, tripolarCoordC_apply]
      have hid :
          ((conwaySC a b c * lamB ^ 2 + conwaySB a b c * lamC ^ 2 - 2 * a ^ 2 * lamA ^ 2) * sSqM +
              a ^ 2 * conwaySA a b c) * lamA ^ 2 +
            ((conwaySA a b c * lamC ^ 2 + conwaySC a b c * lamA ^ 2 - 2 * b ^ 2 * lamB ^ 2) * sSqM +
              b ^ 2 * conwaySB a b c) * lamB ^ 2 +
            ((conwaySB a b c * lamA ^ 2 + conwaySA a b c * lamB ^ 2 - 2 * c ^ 2 * lamC ^ 2) * sSqM +
              c ^ 2 * conwaySC a b c) * lamC ^ 2 =
          2 * (tripolarM a b c lamA lamB lamC - tripolarF a b c lamA lamB lamC * sSqM) := by
        simp only [tripolarM_apply, tripolarF_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
        ring
      simp only [div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
      left
      linear_combination hid - 2 * hF_s
    have hR0 : dist A T.circumcenter ^ 2 = T.circumradius ^ 2 := by
      rw [T.dist_circumcenter_eq_circumradius 0]
    have hR1 : dist B T.circumcenter ^ 2 = T.circumradius ^ 2 := by
      rw [T.dist_circumcenter_eq_circumradius 1]
    have hR2 : dist C T.circumcenter ^ 2 = T.circumradius ^ 2 := by
      rw [T.dist_circumcenter_eq_circumradius 2]
    have hP' : P = baryPoint A B C ρa ρb ρc := by
      rw [hP_bary]; dsimp only [ρa, ρb, ρc, a, b, c, A, B, C]; rw [hs_eq]
    have hPO : P - T.circumcenter =
        ρa • (A - T.circumcenter) + ρb • (B - T.circumcenter) + ρc • (C - T.circumcenter) := by
      have hb := baryPoint_vsub_right A B C T.circumcenter (hsum ▸ one_ne_zero)
      simpa only [hP', hsum, inv_one, one_mul, vsub_eq_sub] using hb
    have hinner : ρa * ⟪P - T.circumcenter, A - T.circumcenter⟫ +
        ρb * ⟪P - T.circumcenter, B - T.circumcenter⟫ +
        ρc * ⟪P - T.circumcenter, C - T.circumcenter⟫ = ‖P - T.circumcenter‖ ^ 2 := by
      calc ρa * ⟪P - T.circumcenter, A - T.circumcenter⟫ +
            ρb * ⟪P - T.circumcenter, B - T.circumcenter⟫ +
            ρc * ⟪P - T.circumcenter, C - T.circumcenter⟫
          = ⟪P - T.circumcenter, ρa • (A - T.circumcenter) +
              ρb • (B - T.circumcenter) + ρc • (C - T.circumcenter)⟫ := by
            simp only [inner_add_right, real_inner_smul_right]
        _ = ⟪P - T.circumcenter, P - T.circumcenter⟫ := by rw [← hPO]
        _ = ‖P - T.circumcenter‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hd_expand (V_pt : EuclideanSpace ℝ (Fin 2))
        (hV : dist V_pt T.circumcenter ^ 2 = T.circumradius ^ 2) :
        dist P V_pt ^ 2 = ‖P - T.circumcenter‖ ^ 2 -
          2 * ⟪P - T.circumcenter, V_pt - T.circumcenter⟫ + T.circumradius ^ 2 := by
      rw [dist_eq_norm] at hV ⊢
      rw [show P - V_pt = (P - T.circumcenter) - (V_pt - T.circumcenter) by abel,
        norm_sub_sq_real, hV]
    have h_ident : T.circumradius ^ 2 - dist P T.circumcenter ^ 2 =
        ρa * dist P A ^ 2 + ρb * dist P B ^ 2 + ρc * dist P C ^ 2 := by
      rw [hd_expand A hR0, hd_expand B hR1, hd_expand C hR2, dist_eq_norm P T.circumcenter]
      linear_combination 2 * hinner - (‖P - T.circumcenter‖ ^ 2 + T.circumradius ^ 2) * hsum
    change dist (baryPoint A B C ρa ρb ρc) A = Real.sqrt sSqM * lamA at hdMA
    change dist (baryPoint A B C ρa ρb ρc) B = Real.sqrt sSqM * lamB at hdMB
    change dist (baryPoint A B C ρa ρb ρc) C = Real.sqrt sSqM * lamC at hdMC
    rw [← hP'] at hdMA hdMB hdMC
    rw [hdMA, hdMB, hdMC] at h_ident
    have hsSqM_pos' : 0 < sSqM := hsSqM_pos
    have hsq_zero : ρa * (Real.sqrt sSqM * lamA) ^ 2 +
        ρb * (Real.sqrt sSqM * lamB) ^ 2 + ρc * (Real.sqrt sSqM * lamC) ^ 2 = 0 := by
      have hfac : ρa * (Real.sqrt sSqM * lamA) ^ 2 +
          ρb * (Real.sqrt sSqM * lamB) ^ 2 + ρc * (Real.sqrt sSqM * lamC) ^ 2 =
          sSqM * (ρa * lamA ^ 2 + ρb * lamB ^ 2 + ρc * lamC ^ 2) := by
        simp_rw [mul_pow, Real.sq_sqrt hsSqM_pos'.le]; ring
      rw [hfac, hw_sum, mul_zero]
    have hRnn : 0 ≤ T.circumradius := by
      rw [← T.dist_circumcenter_eq_circumradius 0]; exact dist_nonneg
    have hmem : P ∈ T.circumsphere := by
      change P ∈ Metric.sphere T.circumcenter T.circumradius
      rw [Metric.mem_sphere]
      exact (sq_eq_sq₀ dist_nonneg hRnn).mp (by linarith)
    exact hP_circ hmem
  set u := lamA * a
  set v := lamB * b
  set w := lamC * c
  have hu : 0 < u := mul_pos hlamA ha
  have hv : 0 < v := mul_pos hlamB hb
  have hw : 0 < w := mul_pos hlamC hc
  obtain ⟨huvw, hvwu, hwuv⟩ := strict_triangle_ineq_of_heronPoly16_pos hu hv hw hhT_pos
  obtain ⟨ha_tri, hb_tri, hc_tri⟩ := strict_triangle_ineq_of_heronPoly16_pos ha hb hc hheron_pos
  refine ⟨huvw, hvwu, hwuv,
    tripolarF_nonneg ha hb hc ha_tri.le hb_tri.le hc_tri.le lamA lamB lamC,
    fun hne ↦ (tripolarF_pos_iff ha hb hc ha_tri hb_tri hc_tri hlamA.le hlamB.le hlamC.le).mpr hne,
    ?_⟩
  let A' : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B' : EuclideanSpace ℝ (Fin 2) := !₂[w, 0]
  let C' : EuclideanSpace ℝ (Fin 2) := circleInterPos A' B' v u
  have hA'B' : A' ≠ B' := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [A', B'] at h0
    linarith
  have hd_A'B' : dist A' B' = w := by
    have hsq : dist A' B' ^ 2 = w ^ 2 := by rw [fin2_dist_sq_eq]; simp [A', B']
    exact (sq_eq_sq₀ dist_nonneg hw.le).mp hsq
  have hlo : |v - u| ≤ dist A' B' := by
    rw [hd_A'B', abs_le]; constructor <;> linarith
  have hhi : dist A' B' ≤ v + u := by
    rw [hd_A'B']; linarith
  have hd_C'A' : dist C' A' = v := dist_circleInterPos_left hA'B' hv.le hu.le hlo hhi
  have hd_B'C' : dist B' C' = u := by
    rw [dist_comm]; exact dist_circleInterPos_right hA'B' hv.le hu.le hlo hhi
  have hind : AffineIndependent ℝ ![A', B', C'] := by
    rw [← planarCross_ne_zero_iff_affineIndependent]
    intro hcross
    have hheron_eq : heronPoly16 (dist B' C') (dist C' A') (dist A' B') = 0 := by
      rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply,
        fin2_dist_sq_eq, fin2_dist_sq_eq, fin2_dist_sq_eq]
      simp only [planarCross_def, PiLp.sub_apply] at hcross
      have hsq_id :
          4 * ((C' 0 - A' 0) ^ 2 + (C' 1 - A' 1) ^ 2) * ((A' 0 - B' 0) ^ 2 + (A' 1 - B' 1) ^ 2) -
            (((C' 0 - A' 0) ^ 2 + (C' 1 - A' 1) ^ 2) + ((A' 0 - B' 0) ^ 2 + (A' 1 - B' 1) ^ 2) -
              ((B' 0 - C' 0) ^ 2 + (B' 1 - C' 1) ^ 2)) ^ 2 =
          4 * ((B' 0 - A' 0) * (C' 1 - A' 1) - (B' 1 - A' 1) * (C' 0 - A' 0)) ^ 2 := by ring
      rw [hsq_id, hcross]
      ring
    rw [hd_B'C', hd_C'A', hd_A'B'] at hheron_eq
    linarith
  exact ⟨⟨![A', B', C'], hind⟩, hd_B'C', hd_C'A', hd_A'B'⟩

end AkopyanSimilarity

/-! ### Section 5: Converse Characterization and Inverse-Pair / Unique-Circumcircle Structure -/

section ConverseCharacterization

/-- Converse and intersection-structure theorem for the three Apollonian circles: whenever
$(\lambda_A a, \lambda_B b, \lambda_C c)$ ($\lambda_A, \lambda_B, \lambda_C > 0$) satisfies the
weak triangle inequalities, the common intersection of
$\odot_{A,B}(\lambda_A/\lambda_B)$, $\odot_{B,C}(\lambda_B/\lambda_C)$, and
$\odot_{C,A}(\lambda_C/\lambda_A)$ equals $\{T.\mathrm{circumcenter}\} = \{P_-\}$ when
$\lambda_A = \lambda_B = \lambda_C$, and equals $\{P_-, P_+\}$ otherwise, where $P_-$ and $P_+$
are mutual inverses in $T.\mathrm{circumsphere}$ when $\widetilde{\mathrm{area}} > 0$ and
coincide on $T.\mathrm{circumsphere}$ when $\widetilde{\mathrm{area}} = 0$. -/
theorem apollonian_inter_points_of_scaled_triangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lamA lamB lamC : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hXa : lamA * dist (T.points 1) (T.points 2) ≤
      lamB * dist (T.points 2) (T.points 0) + lamC * dist (T.points 0) (T.points 1))
    (hYb : lamB * dist (T.points 2) (T.points 0) ≤
      lamC * dist (T.points 0) (T.points 1) + lamA * dist (T.points 1) (T.points 2))
    (hZc : lamC * dist (T.points 0) (T.points 1) ≤
      lamA * dist (T.points 1) (T.points 2) + lamB * dist (T.points 2) (T.points 0)) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let area := T.volume
    let areaTilde := Real.sqrt (heronPoly16 (lamA * a) (lamB * b) (lamC * c)) / 4
    let sSqMinus := tripolarScaleSqMinus a b c lamA lamB lamC area areaTilde
    let P_minus := baryPoint A B C
      (tripolarCoordA a b c lamA lamB lamC area sSqMinus)
      (tripolarCoordB a b c lamA lamB lamC area sSqMinus)
      (tripolarCoordC a b c lamA lamB lamC area sSqMinus)
    let sSqPlus := tripolarScaleSqPlus a b c lamA lamB lamC area areaTilde
    let P_plus := baryPoint A B C
      (tripolarCoordA a b c lamA lamB lamC area sSqPlus)
      (tripolarCoordB a b c lamA lamB lamC area sSqPlus)
      (tripolarCoordC a b c lamA lamB lamC area sSqPlus)
    ((lamA = lamB ∧ lamB = lamC) →
      apollonianCircle A B (lamA / lamB) ∩
        apollonianCircle B C (lamB / lamC) ∩
        apollonianCircle C A (lamC / lamA) = {P_minus} ∧
      P_minus = T.circumcenter) ∧
    (¬(lamA = lamB ∧ lamB = lamC) →
      apollonianCircle A B (lamA / lamB) ∩
        apollonianCircle B C (lamB / lamC) ∩
        apollonianCircle C A (lamC / lamA) = {P_minus, P_plus} ∧
      (0 < areaTilde →
        P_plus ≠ P_minus ∧
        P_plus = EuclideanGeometry.inversion T.circumcenter T.circumradius P_minus) ∧
      (areaTilde = 0 →
        P_plus = P_minus ∧ P_minus ∈ T.circumsphere)) := by
  intro A B C a b c area areaTilde sSqMinus P_minus sSqPlus P_plus
  have ha : 0 < a := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hhT_nn : 0 ≤ heronPoly16 (lamA * a) (lamB * b) (lamC * c) :=
    heronPoly16_nonneg_of_weak_triangle_ineq
      (mul_pos hlamA ha) (mul_pos hlamB hb) (mul_pos hlamC hc) hXa hYb hZc
  have hareaT0 : 0 ≤ areaTilde := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hareaT : 16 * areaTilde ^ 2 = heronPoly16 (lamA * a) (lamB * b) (lamC * c) := by
    dsimp only [areaTilde]; rw [div_pow, Real.sq_sqrt hhT_nn]; ring
  have hsol_m := tripolar_solution_minus T hlamA hlamB hlamC hareaT0 hareaT
  obtain ⟨hsSqM_pos, hdMA, hdMB, hdMC, hM_le_R, hM_lt_R⟩ := hsol_m
  change dist P_minus A = Real.sqrt sSqMinus * lamA at hdMA
  change dist P_minus B = Real.sqrt sSqMinus * lamB at hdMB
  change dist P_minus C = Real.sqrt sSqMinus * lamC at hdMC
  change dist P_minus T.circumcenter ≤ T.circumradius at hM_le_R
  change 0 < areaTilde → dist P_minus T.circumcenter < T.circumradius at hM_lt_R
  have hP_minus_mem : P_minus ∈ apollonianCircle A B (lamA / lamB) ∩
      apollonianCircle B C (lamB / lamC) ∩ apollonianCircle C A (lamC / lamA) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_apollonianCircle_iff, hdMA, hdMB]; field_simp [hlamB.ne']
    · rw [mem_apollonianCircle_iff, hdMB, hdMC]; field_simp [hlamC.ne']
    · rw [mem_apollonianCircle_iff, hdMC, hdMA]; field_simp [hlamA.ne']
  have hmem_imp_minus_or_plus : ∀ Q ∈ apollonianCircle A B (lamA / lamB) ∩
      apollonianCircle B C (lamB / lamC) ∩ apollonianCircle C A (lamC / lamA),
      Q = P_minus ∨ (¬(lamA = lamB ∧ lamB = lamC) ∧ Q = P_plus) := by
    intro Q ⟨⟨hQ_AB, hQ_BC⟩, _⟩
    have hQB : Q ≠ B := by
      intro h
      rw [mem_apollonianCircle_iff, h, dist_self, mul_zero] at hQ_AB
      have hAB_eq : A = B := (dist_eq_zero.mp hQ_AB).symm
      exact hc.ne' (by dsimp only [c]; exact dist_eq_zero.mpr hAB_eq)
    obtain ⟨s, _, hQA, hQB_eq, hQC⟩ :=
      hasTripolarCoords_of_mem_two_apollonianCircles hlamA hlamB hlamC hQ_AB hQ_BC hQB
    rw [dist_comm A Q] at hQA
    rw [dist_comm B Q] at hQB_eq
    rw [dist_comm C Q] at hQC
    obtain ⟨_, _, hroot, hρ0, hρ1, hρ2⟩ :=
      tripolar_converse_planar T Q hlamA hlamB hlamC hQA hQB_eq hQC
    have hQ_bary : Q = baryPoint A B C
        (tripolarCoordA a b c lamA lamB lamC area (s ^ 2))
        (tripolarCoordB a b c lamA lamB lamC area (s ^ 2))
        (tripolarCoordC a b c lamA lamB lamC area (s ^ 2)) := by
      rw [← hρ0, ← hρ1, ← hρ2, baryPoint_orthBaryCoord_eq (triangle_affineIndependent T) Q]
    rcases hroot with hs_m | ⟨hne_w, hs_p⟩
    · left; rw [hQ_bary]; dsimp only [P_minus, sSqMinus, area, a, b, c, A, B, C]; rw [hs_m]
    · right; refine ⟨hne_w, ?_⟩
      rw [hQ_bary]; dsimp only [P_plus, sSqPlus, area, a, b, c, A, B, C]; rw [hs_p]
  refine ⟨?_, ?_⟩
  · rintro ⟨hAB_w, hBC_w⟩
    have hPm_O : P_minus = T.circumcenter := by
      have hdistA : dist T.circumcenter A = T.circumradius := by
        rw [dist_comm]; exact T.dist_circumcenter_eq_circumradius 0
      have hdistB : dist T.circumcenter B = T.circumradius := by
        rw [dist_comm]; exact T.dist_circumcenter_eq_circumradius 1
      have hdistC : dist T.circumcenter C = T.circumradius := by
        rw [dist_comm]; exact T.dist_circumcenter_eq_circumradius 2
      have hO_mem : T.circumcenter ∈ apollonianCircle A B (lamA / lamB) ∩
          apollonianCircle B C (lamB / lamC) ∩ apollonianCircle C A (lamC / lamA) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_apollonianCircle_iff, hAB_w, div_self hlamB.ne', one_mul, hdistA, hdistB]
        · rw [mem_apollonianCircle_iff, hBC_w, div_self hlamC.ne', one_mul, hdistB, hdistC]
        · rw [mem_apollonianCircle_iff, hAB_w, hBC_w, div_self hlamC.ne', one_mul, hdistC, hdistA]
      rcases hmem_imp_minus_or_plus T.circumcenter hO_mem with h | ⟨hne, _⟩
      · exact h.symm
      · exact absurd ⟨hAB_w, hBC_w⟩ hne
    refine ⟨?_, hPm_O⟩
    ext Q
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hQ ↦ ?_, fun hQ ↦ hQ ▸ hP_minus_mem⟩
    rcases hmem_imp_minus_or_plus Q hQ with h | ⟨hne, _⟩
    · exact h
    · exact absurd ⟨hAB_w, hBC_w⟩ hne
  · intro hne_w
    have hsol_p := tripolar_solution_plus T hlamA hlamB hlamC hareaT0 hareaT hne_w
    obtain ⟨hsSqP_pos, hsSqP_alt, hdPA, hdPB, hdPC, hP_ge_R, hP_gt_R⟩ := hsol_p
    change dist P_plus A = Real.sqrt sSqPlus * lamA at hdPA
    change dist P_plus B = Real.sqrt sSqPlus * lamB at hdPB
    change dist P_plus C = Real.sqrt sSqPlus * lamC at hdPC
    change T.circumradius ≤ dist P_plus T.circumcenter at hP_ge_R
    change 0 < areaTilde → T.circumradius < dist P_plus T.circumcenter at hP_gt_R
    have hP_plus_mem : P_plus ∈ apollonianCircle A B (lamA / lamB) ∩
        apollonianCircle B C (lamB / lamC) ∩ apollonianCircle C A (lamC / lamA) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_apollonianCircle_iff, hdPA, hdPB]; field_simp [hlamB.ne']
      · rw [mem_apollonianCircle_iff, hdPB, hdPC]; field_simp [hlamC.ne']
      · rw [mem_apollonianCircle_iff, hdPC, hdPA]; field_simp [hlamA.ne']
    refine ⟨?_, ?_, ?_⟩
    · ext Q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
      · rcases hmem_imp_minus_or_plus Q hQ with h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rcases hQ with rfl | rfl
        · exact hP_minus_mem
        · exact hP_plus_mem
    · intro haT_pos
      have hlt_R : dist P_minus T.circumcenter < T.circumradius := hM_lt_R haT_pos
      have hgt_R : T.circumradius < dist P_plus T.circumcenter := hP_gt_R haT_pos
      have hne_PP : P_plus ≠ P_minus := fun h ↦ by rw [h] at hgt_R; linarith
      refine ⟨hne_PP, ?_⟩
      set O := T.circumcenter
      set R := T.circumradius
      have hPmO : P_minus ≠ O := by
        intro hO
        have hO' : P_minus = T.circumcenter := hO
        have h0 : R = Real.sqrt sSqMinus * lamA := by
          dsimp only [R]
          rw [← T.dist_circumcenter_eq_circumradius 0, dist_comm, ← hO', hdMA]
        have h1 : R = Real.sqrt sSqMinus * lamB := by
          dsimp only [R]
          rw [← T.dist_circumcenter_eq_circumradius 1, dist_comm, ← hO', hdMB]
        have h2 : R = Real.sqrt sSqMinus * lamC := by
          dsimp only [R]
          rw [← T.dist_circumcenter_eq_circumradius 2, dist_comm, ← hO', hdMC]
        have hsM : Real.sqrt sSqMinus ≠ 0 := (Real.sqrt_pos.mpr hsSqM_pos).ne'
        exact hne_w ⟨mul_left_cancel₀ hsM (h0.symm.trans h1),
          mul_left_cancel₀ hsM (h1.symm.trans h2)⟩
      set Q := EuclideanGeometry.inversion O R P_minus
      have hQ_mem : Q ∈ apollonianCircle A B (lamA / lamB) ∩
          apollonianCircle B C (lamB / lamC) ∩ apollonianCircle C A (lamC / lamA) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (inversion_mem_apollonianCircle_iff T
            (T.mem_circumsphere 0) (T.mem_circumsphere 1) _ P_minus).mpr hP_minus_mem.1.1
        · exact (inversion_mem_apollonianCircle_iff T
            (T.mem_circumsphere 1) (T.mem_circumsphere 2) _ P_minus).mpr hP_minus_mem.1.2
        · exact (inversion_mem_apollonianCircle_iff T
            (T.mem_circumsphere 2) (T.mem_circumsphere 0) _ P_minus).mpr hP_minus_mem.2
      have hQO_gt : R < dist Q O := by
        rw [dist_inversion_center]
        have hdPO : 0 < dist P_minus O := dist_pos.mpr hPmO
        rw [lt_div_iff₀ hdPO]
        nlinarith
      rcases hmem_imp_minus_or_plus Q hQ_mem with hQ_m | ⟨_, hQ_p⟩
      · exfalso; rw [hQ_m] at hQO_gt; linarith
      · exact hQ_p.symm
    · intro haT_zero
      have hs_eq : sSqPlus = sSqMinus := by
        dsimp only [sSqPlus, sSqMinus]
        rw [tripolarScaleSqPlus_apply, tripolarScaleSqMinus_apply, haT_zero,
          mul_zero, sub_zero, add_zero]
      have hP_eq : P_plus = P_minus := by
        dsimp only [P_plus, P_minus]; rw [hs_eq]
      refine ⟨hP_eq, ?_⟩
      have hle_R : dist P_minus T.circumcenter ≤ T.circumradius := hM_le_R
      have hge_R : T.circumradius ≤ dist P_minus T.circumcenter := hP_eq ▸ hP_ge_R
      exact Metric.mem_sphere.mpr (le_antisymm hle_R hge_R)

end ConverseCharacterization

/-! ### Section 6: Concrete Non-Degenerate Witness -/

section Witness

/-- Concrete non-degenerate witness of Akopyan's similarity and Apollonian circle intersection
on the $3$-$4$-$5$ right triangle $A = (0, 0)$, $B = (4, 0)$, $C = (0, 3)$ with distinct weights
$(\lambda_A, \lambda_B, \lambda_C) = (13/5, 14/3, 15/4)$, yielding scaled triangle sides
$(13, 14, 15)$ of area $84$ and two distinct common Apollonian intersection points $P_-, P_+$
that are mutual inverses in $T.\mathrm{circumsphere}$. -/
theorem akopyan_apollonian_witness :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (lamA lamB lamC : ℝ)
      (P_minus P_plus : EuclideanSpace ℝ (Fin 2))
      (Ttilde : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      0 < lamA ∧ 0 < lamB ∧ 0 < lamC ∧
      ¬(lamA = lamB ∧ lamB = lamC) ∧
      P_minus ≠ P_plus ∧
      P_minus ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB) ∩
        apollonianCircle (T.points 1) (T.points 2) (lamB / lamC) ∩
        apollonianCircle (T.points 2) (T.points 0) (lamC / lamA) ∧
      P_plus ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB) ∩
        apollonianCircle (T.points 1) (T.points 2) (lamB / lamC) ∩
        apollonianCircle (T.points 2) (T.points 0) (lamC / lamA) ∧
      P_plus = EuclideanGeometry.inversion T.circumcenter T.circumradius P_minus ∧
      dist (Ttilde.points 1) (Ttilde.points 2) = lamA * dist (T.points 1) (T.points 2) ∧
      dist (Ttilde.points 2) (Ttilde.points 0) = lamB * dist (T.points 2) (T.points 0) ∧
      dist (Ttilde.points 0) (Ttilde.points 1) = lamC * dist (T.points 0) (T.points 1) ∧
      dist (T.points 0) (T.points 2) *
          dist (akopyanSimilarity (T.points 0) (T.points 1) (T.points 2) P_minus) P_minus =
        dist (T.points 1) (T.points 2) * dist P_minus (T.points 0) := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [← planarCross_ne_zero_iff_affineIndependent, planarCross_def]; norm_num [A, B, C]
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], hind⟩
  let lamA : ℝ := 13 / 5
  let lamB : ℝ := 14 / 3
  let lamC : ℝ := 15 / 4
  have ha : dist (T.points 1) (T.points 2) = 5 := by
    have hsq : dist B C ^ 2 = 5 ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [B, C]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hb : dist (T.points 2) (T.points 0) = 3 := by
    have hsq : dist C A ^ 2 = 3 ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [C, A]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hc : dist (T.points 0) (T.points 1) = 4 := by
    have hsq : dist A B ^ 2 = 4 ^ 2 := by rw [fin2_dist_sq_eq]; norm_num [A, B]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hlamA : 0 < lamA := by norm_num [lamA]
  have hlamB : 0 < lamB := by norm_num [lamB]
  have hlamC : 0 < lamC := by norm_num [lamC]
  have hne_w : ¬(lamA = lamB ∧ lamB = lamC) := by norm_num [lamA, lamB, lamC]
  have hXa : lamA * dist (T.points 1) (T.points 2) ≤
      lamB * dist (T.points 2) (T.points 0) + lamC * dist (T.points 0) (T.points 1) := by
    rw [ha, hb, hc]; norm_num [lamA, lamB, lamC]
  have hYb : lamB * dist (T.points 2) (T.points 0) ≤
      lamC * dist (T.points 0) (T.points 1) + lamA * dist (T.points 1) (T.points 2) := by
    rw [ha, hb, hc]; norm_num [lamA, lamB, lamC]
  have hZc : lamC * dist (T.points 0) (T.points 1) ≤
      lamA * dist (T.points 1) (T.points 2) + lamB * dist (T.points 2) (T.points 0) := by
    rw [ha, hb, hc]; norm_num [lamA, lamB, lamC]
  have hconv := apollonian_inter_points_of_scaled_triangle T hlamA hlamB hlamC hXa hYb hZc
  obtain ⟨_, hbranch⟩ := hconv
  obtain ⟨hset_eq, hpos_branch, _⟩ := hbranch hne_w
  set a := dist (T.points 1) (T.points 2)
  set b := dist (T.points 2) (T.points 0)
  set c := dist (T.points 0) (T.points 1)
  set area := T.volume
  set areaTilde := Real.sqrt (heronPoly16 (lamA * a) (lamB * b) (lamC * c)) / 4
  set sSqMinus := tripolarScaleSqMinus a b c lamA lamB lamC area areaTilde
  set P_minus := baryPoint (T.points 0) (T.points 1) (T.points 2)
    (tripolarCoordA a b c lamA lamB lamC area sSqMinus)
    (tripolarCoordB a b c lamA lamB lamC area sSqMinus)
    (tripolarCoordC a b c lamA lamB lamC area sSqMinus)
  set sSqPlus := tripolarScaleSqPlus a b c lamA lamB lamC area areaTilde
  set P_plus := baryPoint (T.points 0) (T.points 1) (T.points 2)
    (tripolarCoordA a b c lamA lamB lamC area sSqPlus)
    (tripolarCoordB a b c lamA lamB lamC area sSqPlus)
    (tripolarCoordC a b c lamA lamB lamC area sSqPlus)
  have haT_pos : 0 < areaTilde := by
    dsimp only [areaTilde]
    rw [ha, hb, hc, heronPoly16_apply]
    norm_num [lamA, lamB, lamC]
  obtain ⟨hne_PP, hinv_eq⟩ := hpos_branch haT_pos
  have hPm_mem : P_minus ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB) ∩
      apollonianCircle (T.points 1) (T.points 2) (lamB / lamC) ∩
      apollonianCircle (T.points 2) (T.points 0) (lamC / lamA) := by
    rw [hset_eq]; simp
  have hPp_mem : P_plus ∈ apollonianCircle (T.points 0) (T.points 1) (lamA / lamB) ∩
      apollonianCircle (T.points 1) (T.points 2) (lamB / lamC) ∩
      apollonianCircle (T.points 2) (T.points 0) (lamC / lamA) := by
    rw [hset_eq]; simp
  have hPm_not_circ : P_minus ∉ T.circumsphere := by
    have hsol := tripolar_solution_minus T hlamA hlamB hlamC haT_pos.le
      (by
        dsimp only [areaTilde]
        have hh_pos : 0 ≤ heronPoly16 (lamA * a) (lamB * b) (lamC * c) := by
          rw [ha, hb, hc, heronPoly16_apply]; norm_num [lamA, lamB, lamC]
        rw [div_pow, Real.sq_sqrt hh_pos]
        ring)
    obtain ⟨_, _, _, _, _, hlt⟩ := hsol
    intro hmem
    have hlt' : dist P_minus T.circumcenter < T.circumradius := hlt haT_pos
    have hmem' : dist P_minus T.circumcenter = T.circumradius := Metric.mem_sphere.mp hmem
    linarith
  obtain ⟨_, _, _, _, _, Ttilde, hs1, hs2, hs3⟩ :=
    exists_triangle_scaled_sides_of_apollonian_inter T hlamA hlamB hlamC
      hPm_mem.1.1 hPm_mem.1.2 hPm_not_circ
  have hAB_ne : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  have hAC_ne : T.points 0 ≠ T.points 2 := T.independent.injective.ne (by decide)
  obtain ⟨hrat, _, _⟩ := akopyan_triangle_side_ratios hAB_ne hAC_ne P_minus
  exact ⟨T, lamA, lamB, lamC, P_minus, P_plus, Ttilde,
    hlamA, hlamB, hlamC, hne_w, hne_PP.symm, hPm_mem, hPp_mem, hinv_eq, hs1, hs2, hs3, hrat⟩

end Witness

end Papers.arxiv_2512_02236
