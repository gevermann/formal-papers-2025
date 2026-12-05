module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.BarycentricLine
public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.Analysis.Complex.Basic

/-!
# Foundations for Eight-Point Conics Associated with a Cyclic Quadrilateral

Planar Euclidean--complex coordinate bridge, similarity normalization to the unit circle, planar
affine conics, rectangular hyperbolas and conic centers on symmetric $3 \times 3$ matrices,
unit-circle triangle formulas (including the exact algebraic bridge for
`EuclideanGeometry.isogonalConjugate`), cyclic quadrilateral sub-triangles, and Euler-line ratios.

## Main declarations
* Planar Euclidean--complex bridge and similarity normalization: `eucToComplex`, `complexToEuc`,
  `simNormalize`, `simDenormalize`, `simNormalizeAffine`, `simDenormalizeAffine`,
  `simNormalizeTriangle`, `circumcenter_simNormalizeTriangle`, `circumradius_simNormalizeTriangle`,
  `orthocenter_simNormalizeTriangle`, `simNormalize_isogonalConjugate`.
* Planar affine conics, rectangular hyperbolas, and centers: `IsAffineOnConic`,
  `IsRectangularHyperbolaMatrix`, `IsConicCenter`, `simNormalizeMatrix`, `simDenormalizeMatrix`,
  `conicPullbackSim`, `complexConicMatrix`, `isAffineOnConic_complexConicMatrix_iff`,
  `isRectangularHyperbolaMatrix_complexConicMatrix_iff`, `isConicCenter_complexConicMatrix_iff`.
* Unit-circle triangles and complex isogonal bridge: `unitCircleTriangle`,
  `circumcenter_unitCircleTriangle`, `circumradius_unitCircleTriangle`,
  `orthocenter_unitCircleTriangle`, `complexIsogonalConj`, `complexIsogonalConj_iff`,
  `isogonalConjugate_complexToEuc_eq`, `isogonalConjugate_unitCircle_iff`.
* Cyclic quadrilaterals and Euler-line ratios: `IsCyclicQuad`, `IsCyclicQuad.subTriangleA`,
  `IsCyclicQuad.subTriangleB`, `IsCyclicQuad.subTriangleC`, `IsCyclicQuad.subTriangleD`,
  `HasEulerLineParam`, `hasEulerLineParam_iff_sub_orthocenter`,
  `sub_orthocenter_eq_smul_iff_hasEulerLineParam`.

## Source correspondence
Foundational definitions and coordinate bridges supporting `arXiv:2511.13298v1`
(`A_Family_of_Eight-Point_Conics_arXiv.tex`), Sections 1--3.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Planar Euclidean--Complex Bridge -/

section EuclideanComplexBridge

/-- Canonical identification of a planar Euclidean point `(x, y)` with `x + y * I`. -/
def eucToComplex (p : P2) : ℂ := ⟨p 0, p 1⟩
theorem eucToComplex_def (p : P2) : eucToComplex p = ⟨p 0, p 1⟩ := by rfl
@[simp, grind =] theorem eucToComplex_re (p : P2) : (eucToComplex p).re = p 0 := by rfl
@[simp, grind =] theorem eucToComplex_im (p : P2) : (eucToComplex p).im = p 1 := by rfl

/-- Canonical identification of a complex number `z` with `!₂[z.re, z.im]`. -/
def complexToEuc (z : ℂ) : P2 := !₂[z.re, z.im]
theorem complexToEuc_def (z : ℂ) : complexToEuc z = !₂[z.re, z.im] := by rfl
@[simp, grind =] theorem complexToEuc_apply_zero (z : ℂ) : complexToEuc z 0 = z.re := by rfl
@[simp, grind =] theorem complexToEuc_apply_one (z : ℂ) : complexToEuc z 1 = z.im := by rfl

@[simp, grind =] theorem eucToComplex_complexToEuc (z : ℂ) :
    eucToComplex (complexToEuc z) = z := by apply Complex.ext <;> rfl
@[simp, grind =] theorem complexToEuc_eucToComplex (p : P2) :
    complexToEuc (eucToComplex p) = p := by ext i; fin_cases i <;> rfl
/-- `complexToEuc` is injective. -/
theorem complexToEuc_injective : Function.Injective complexToEuc :=
  Function.LeftInverse.injective eucToComplex_complexToEuc
/-- `eucToComplex` is injective. -/
theorem eucToComplex_injective : Function.Injective eucToComplex :=
  Function.LeftInverse.injective complexToEuc_eucToComplex

@[simp] theorem eucToComplex_zero : eucToComplex 0 = 0 := by apply Complex.ext <;> rfl
@[simp] theorem complexToEuc_zero : complexToEuc 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem eucToComplex_add (p q : P2) :
    eucToComplex (p + q) = eucToComplex p + eucToComplex q := by apply Complex.ext <;> rfl
@[simp] theorem eucToComplex_sub (p q : P2) :
    eucToComplex (p - q) = eucToComplex p - eucToComplex q := by apply Complex.ext <;> rfl
@[simp] theorem eucToComplex_neg (p : P2) :
    eucToComplex (-p) = -eucToComplex p := by apply Complex.ext <;> rfl
@[simp] theorem eucToComplex_smul (r : ℝ) (p : P2) :
    eucToComplex (r • p) = (r : ℂ) * eucToComplex p := by
  apply Complex.ext <;> simp [eucToComplex_def]
@[simp] theorem complexToEuc_add (z w : ℂ) :
    complexToEuc (z + w) = complexToEuc z + complexToEuc w := by ext i; fin_cases i <;> rfl
@[simp] theorem complexToEuc_sub (z w : ℂ) :
    complexToEuc (z - w) = complexToEuc z - complexToEuc w := by ext i; fin_cases i <;> rfl
@[simp] theorem complexToEuc_neg (z : ℂ) :
    complexToEuc (-z) = -complexToEuc z := by ext i; fin_cases i <;> rfl
@[simp] theorem complexToEuc_real_smul (r : ℝ) (z : ℂ) :
    complexToEuc ((r : ℂ) * z) = r • complexToEuc z := by
  ext i; fin_cases i <;> simp [complexToEuc_def]

@[simp] theorem norm_eucToComplex (p : P2) : ‖eucToComplex p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [eucToComplex_re, eucToComplex_im, Real.norm_eq_abs, sq_abs]; ring
@[simp] theorem norm_complexToEuc (z : ℂ) : ‖complexToEuc z‖ = ‖z‖ := by
  simpa using (norm_eucToComplex (complexToEuc z)).symm
@[simp] theorem dist_eucToComplex (p q : P2) : dist (eucToComplex p) (eucToComplex q) = dist p q :=
  by rw [dist_eq_norm, dist_eq_norm, ← eucToComplex_sub, norm_eucToComplex]
@[simp] theorem dist_complexToEuc (z w : ℂ) : dist (complexToEuc z) (complexToEuc w) = dist z w :=
  by rw [dist_eq_norm, dist_eq_norm, ← complexToEuc_sub, norm_complexToEuc]
@[simp] theorem inner_complexToEuc (z w : ℂ) :
    ⟪complexToEuc z, complexToEuc w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [complexToEuc_apply_zero, complexToEuc_apply_one, RCLike.inner_apply,
    conj_trivial, mul_comm]
/-- Real inner product on $\mathbb{R}^2$ expressed as $\mathrm{Re}(z \overline{w})$. -/
theorem inner_eq_re_eucToComplex_mul_star (p q : P2) :
    ⟪p, q⟫_ℝ = (eucToComplex p * star (eucToComplex q)).re := by
  rw [← complexToEuc_eucToComplex p, ← complexToEuc_eucToComplex q, inner_complexToEuc]
  simp [Complex.mul_re]
@[simp] theorem eucToComplex_midpoint (p q : P2) :
    eucToComplex (midpoint ℝ p q) = (eucToComplex p + eucToComplex q) / 2 := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, eucToComplex_smul, eucToComplex_add]; push_cast; ring
@[simp] theorem complexToEuc_midpoint (z w : ℂ) :
    midpoint ℝ (complexToEuc z) (complexToEuc w) = complexToEuc ((z + w) / 2) :=
  eucToComplex_injective (by simp)

end EuclideanComplexBridge

/-! ### Similarity Normalization -/

section SimilarityNormalization

/-- Similarity normalization $p \mapsto R^{-1}(p - O)$ sending the circle $(O, R)$ to the unit
circle. -/
noncomputable def simNormalize (O : P2) (R : ℝ) (p : P2) : P2 := R⁻¹ • (p - O)
theorem simNormalize_def (O : P2) (R : ℝ) (p : P2) : simNormalize O R p = R⁻¹ • (p - O) := by rfl

/-- Inverse similarity $q \mapsto R q + O$ sending the unit circle to the circle $(O, R)$. -/
def simDenormalize (O : P2) (R : ℝ) (q : P2) : P2 := R • q + O
theorem simDenormalize_def (O : P2) (R : ℝ) (q : P2) : simDenormalize O R q = R • q + O := by rfl

/-- `simNormalize O R` bundled as an $\mathbb{R}$-affine map. -/
noncomputable def simNormalizeAffine (O : P2) (R : ℝ) : P2 →ᵃ[ℝ] P2 where
  toFun := simNormalize O R; linear := R⁻¹ • LinearMap.id
  map_vadd' _ _ := by
    simp only [vadd_eq_add, simNormalize_def, LinearMap.smul_apply, LinearMap.id_apply]; module
@[simp, grind =] theorem simNormalizeAffine_apply (O : P2) (R : ℝ) (p : P2) :
    simNormalizeAffine O R p = simNormalize O R p := by rfl

/-- `simDenormalize O R` bundled as an $\mathbb{R}$-affine map. -/
def simDenormalizeAffine (O : P2) (R : ℝ) : P2 →ᵃ[ℝ] P2 where
  toFun := simDenormalize O R; linear := R • LinearMap.id
  map_vadd' _ _ := by
    simp only [vadd_eq_add, simDenormalize_def, LinearMap.smul_apply, LinearMap.id_apply]; module
@[simp, grind =] theorem simDenormalizeAffine_apply (O : P2) (R : ℝ) (q : P2) :
    simDenormalizeAffine O R q = simDenormalize O R q := by rfl

/-- `simDenormalize O R` is a left inverse to `simNormalize O R` for $R \ne 0$. -/
theorem simDenormalize_simNormalize (O : P2) {R : ℝ} (hR : R ≠ 0) (p : P2) :
    simDenormalize O R (simNormalize O R p) = p := by
  rw [simDenormalize_def, simNormalize_def, smul_smul, mul_inv_cancel₀ hR, one_smul, sub_add_cancel]
/-- `simNormalize O R` is a left inverse to `simDenormalize O R` for $R \ne 0$. -/
theorem simNormalize_simDenormalize (O : P2) {R : ℝ} (hR : R ≠ 0) (q : P2) :
    simNormalize O R (simDenormalize O R q) = q := by
  rw [simNormalize_def, simDenormalize_def, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR,
    one_smul]
/-- `simNormalize O R` is injective for $R \ne 0$. -/
theorem simNormalize_injective (O : P2) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (simNormalize O R) :=
  Function.LeftInverse.injective (simDenormalize_simNormalize O hR)
/-- `simDenormalize O R` is injective for $R \ne 0$. -/
theorem simDenormalize_injective (O : P2) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (simDenormalize O R) :=
  Function.LeftInverse.injective (simNormalize_simDenormalize O hR)
@[simp] theorem simNormalize_self (O : P2) (R : ℝ) : simNormalize O R O = 0 := by
  rw [simNormalize_def, sub_self, smul_zero]
/-- `simNormalize O R` scales differences by $R^{-1}$. -/
theorem simNormalize_sub (O : P2) (R : ℝ) (p q : P2) :
    simNormalize O R p - simNormalize O R q = R⁻¹ • (p - q) := by
  rw [simNormalize_def, simNormalize_def]; module
/-- `simNormalize O R` scales Euclidean distances by $R^{-1}$ when $R > 0$. -/
theorem dist_simNormalize (O : P2) {R : ℝ} (hR : 0 < R) (p q : P2) :
    dist (simNormalize O R p) (simNormalize O R q) = R⁻¹ * dist p q := by
  rw [dist_eq_norm, dist_eq_norm, simNormalize_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le]
/-- Norm of `simNormalize O R p` equals $R^{-1} d(p, O)$ when $R > 0$. -/
theorem norm_simNormalize (O : P2) {R : ℝ} (hR : 0 < R) (p : P2) :
    ‖simNormalize O R p‖ = R⁻¹ * dist p O := by
  rw [simNormalize_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, dist_eq_norm]
/-- Points at distance $R > 0$ from $O$ normalize to unit-norm vectors. -/
theorem norm_simNormalize_eq_one (O : P2) {R : ℝ} (hR : 0 < R) {p : P2} (hp : dist p O = R) :
    ‖simNormalize O R p‖ = 1 := by rw [norm_simNormalize O hR p, hp, inv_mul_cancel₀ hR.ne']
/-- `simNormalize O R` preserves midpoints. -/
theorem simNormalize_midpoint (O : P2) (R : ℝ) (p q : P2) :
    simNormalize O R (midpoint ℝ p q) = midpoint ℝ (simNormalize O R p) (simNormalize O R q) := by
  simpa only [simNormalizeAffine_apply] using (simNormalizeAffine O R).map_midpoint p q
/-- `simNormalize O R` commutes with `baryPoint` when $u + v + w \ne 0$. -/
theorem simNormalize_baryPoint (O : P2) (R : ℝ) (A B C : P2) {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    simNormalize O R (baryPoint A B C u v w) =
      baryPoint (simNormalize O R A) (simNormalize O R B) (simNormalize O R C) u v w := by
  simpa only [simNormalizeAffine_apply] using map_baryPoint (simNormalizeAffine O R) A B C huvw

/-- For $R \ne 0$, `simNormalize O R` preserves and reflects affine independence. -/
theorem affineIndependent_simNormalize_iff {O : P2} {R : ℝ} (hR : R ≠ 0) {ι : Type*} {p : ι → P2} :
    AffineIndependent ℝ (simNormalize O R ∘ p) ↔ AffineIndependent ℝ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map' (simNormalizeAffine O R) (simNormalize_injective O hR)⟩
  exact (show p = simDenormalizeAffine O R ∘ (simNormalize O R ∘ p) by
    ext i; simp [Function.comp_apply, simDenormalize_simNormalize O hR]) ▸
    h.map' (simDenormalizeAffine O R) (simDenormalize_injective O hR)

/-- For $R \ne 0$, `simNormalize O R` preserves and reflects affine independence of triples. -/
theorem affineIndependent_simNormalize_fin_three (O : P2) {R : ℝ} (hR : R ≠ 0) {A B C : P2} :
    AffineIndependent ℝ ![simNormalize O R A, simNormalize O R B, simNormalize O R C] ↔
      AffineIndependent ℝ ![A, B, C] :=
  (show simNormalize O R ∘ ![A, B, C] =
    ![simNormalize O R A, simNormalize O R B, simNormalize O R C] by ext i; fin_cases i <;> rfl) ▸
    affineIndependent_simNormalize_iff hR

/-- Image of a planar `Affine.Triangle` under `simNormalize O R` for $R \ne 0$. -/
noncomputable def simNormalizeTriangle (O : P2) {R : ℝ} (hR : R ≠ 0) (T : Affine.Triangle ℝ P2) :
    Affine.Triangle ℝ P2 :=
  ⟨simNormalize O R ∘ T.points, (affineIndependent_simNormalize_iff hR).mpr T.independent⟩
@[simp, grind =] theorem simNormalizeTriangle_points (O : P2) {R : ℝ} (hR : R ≠ 0)
    (T : Affine.Triangle ℝ P2) (i : Fin 3) :
    (simNormalizeTriangle O hR T).points i = simNormalize O R (T.points i) := by rfl

/-- Similarity normalization commutes with `circumcenter` for $R > 0$. -/
theorem circumcenter_simNormalizeTriangle (O : P2) {R : ℝ} (hR : 0 < R) (T : Affine.Triangle ℝ P2) :
    (simNormalizeTriangle O hR.ne' T).circumcenter = simNormalize O R T.circumcenter := by
  symm; have htop : affineSpan ℝ (Set.range (simNormalizeTriangle O hR.ne' T).points) = ⊤ :=
    ((simNormalizeTriangle O hR.ne' T).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one
      ).mpr (by simp)
  refine (simNormalizeTriangle O hR.ne' T).eq_circumcenter_of_dist_eq
    (htop ▸ AffineSubspace.mem_top ℝ _ _) (r := R⁻¹ * T.circumradius) fun i ↦ by
      rw [simNormalizeTriangle_points, dist_simNormalize O hR,
        T.dist_circumcenter_eq_circumradius i]

/-- Similarity normalization scales `circumradius` by $R^{-1}$ for $R > 0$. -/
theorem circumradius_simNormalizeTriangle (O : P2) {R : ℝ} (hR : 0 < R) (T : Affine.Triangle ℝ P2) :
    (simNormalizeTriangle O hR.ne' T).circumradius = R⁻¹ * T.circumradius := by
  rw [← (simNormalizeTriangle O hR.ne' T).dist_circumcenter_eq_circumradius 0,
    simNormalizeTriangle_points, circumcenter_simNormalizeTriangle O hR T,
    dist_simNormalize O hR, T.dist_circumcenter_eq_circumradius 0]

/-- Similarity normalization commutes with `orthocenter` for $R > 0$. -/
theorem orthocenter_simNormalizeTriangle (O : P2) {R : ℝ} (hR : 0 < R) (T : Affine.Triangle ℝ P2) :
    (simNormalizeTriangle O hR.ne' T).orthocenter = simNormalize O R T.orthocenter := by
  have hG : (simNormalizeTriangle O hR.ne' T).centroid = simNormalize O R T.centroid := by
    rw [← baryPoint_triangle_one_one_one, ← baryPoint_triangle_one_one_one,
      simNormalize_baryPoint O R _ _ _ (by norm_num)]; rfl
  have hH₁ : (simNormalizeTriangle O hR.ne' T).orthocenter -
      (simNormalizeTriangle O hR.ne' T).circumcenter = (3 : ℝ) •
      ((simNormalizeTriangle O hR.ne' T).centroid -
        (simNormalizeTriangle O hR.ne' T).circumcenter) := by
    simpa only [vsub_eq_sub] using orthocenter_vsub_circumcenter (simNormalizeTriangle O hR.ne' T)
  have hH₂ : T.orthocenter - T.circumcenter = (3 : ℝ) • (T.centroid - T.circumcenter) := by
    simpa only [vsub_eq_sub] using orthocenter_vsub_circumcenter T
  rw [circumcenter_simNormalizeTriangle O hR T, hG, simNormalize_sub] at hH₁
  exact sub_left_inj.mp (by rw [hH₁, simNormalize_sub, hH₂, smul_comm])

/-- On $\mathbb{R}^2$, any point $X$ equals the `baryPoint` of its orthogonal barycentric
coordinates with respect to an affinely independent triangle $(A, B, C)$. -/
theorem baryPoint_orthBaryCoord_eq_self {A B C : P2} (hABC : AffineIndependent ℝ ![A, B, C])
    (X : P2) :
    baryPoint A B C (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X) =
      X := by
  have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
    (hABC.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  rw [baryPoint_orthBaryCoord hABC X,
    triangleOrthProj_of_mem_affineSpan A B C (htop ▸ AffineSubspace.mem_top ℝ _ X)]

/-- Similarity normalization commutes with `isogonalConjugate` away from the circumcircle of
$(A, B, C)$ when $R > 0$. -/
theorem simNormalize_isogonalConjugate (O : P2) {R : ℝ} (hR : 0 < R)
    {A B C : P2} (hABC : AffineIndependent ℝ ![A, B, C]) {X : P2}
    (hcirc : dist X (Affine.Simplex.mk ![A, B, C] hABC).circumcenter ≠
      (Affine.Simplex.mk ![A, B, C] hABC).circumradius) :
    simNormalize O R (isogonalConjugate hABC X) =
      isogonalConjugate ((affineIndependent_simNormalize_fin_three O hR.ne').mpr hABC)
        (simNormalize O R X) := by
  set hABC' := (affineIndependent_simNormalize_fin_three O hR.ne').mpr hABC
  set u := orthBaryCoord hABC 0 X; set v := orthBaryCoord hABC 1 X; set w := orthBaryCoord hABC 2 X
  have hsum : u + v + w = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hABC X
  have hsum_ne : u + v + w ≠ 0 := hsum ▸ one_ne_zero
  have hX : X = baryPoint A B C u v w := (baryPoint_orthBaryCoord_eq_self hABC X).symm
  have hnorm_ne : ‖B -ᵥ C‖ ^ 2 * v * w + ‖C -ᵥ A‖ ^ 2 * u * w + ‖A -ᵥ B‖ ^ 2 * u * v ≠ 0 := by
    intro h0; apply hcirc; rw [hX]
    refine (dist_baryPoint_circumcenter_eq_circumradius_iff
      (Affine.Simplex.mk ![A, B, C] hABC) hsum_ne).mpr ?_
    simpa only [dist_eq_norm_vsub P2, Matrix.cons_val] using h0
  have hdist_sq (P Q : P2) :
      ‖simNormalize O R P -ᵥ simNormalize O R Q‖ ^ 2 = (R⁻¹ ^ 2) * ‖P -ᵥ Q‖ ^ 2 := by
    rw [vsub_eq_sub, vsub_eq_sub, simNormalize_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le, mul_pow]
  rw [show simNormalize O R (isogonalConjugate hABC X) = baryPoint (simNormalize O R A)
        (simNormalize O R B) (simNormalize O R C)
        (‖B -ᵥ C‖ ^ 2 * v * w) (‖C -ᵥ A‖ ^ 2 * u * w) (‖A -ᵥ B‖ ^ 2 * u * v) by
      rw [hX, isogonalConjugate_baryPoint hABC hsum_ne, simNormalize_baryPoint O R A B C hnorm_ne],
    show simNormalize O R X = baryPoint (simNormalize O R A) (simNormalize O R B)
        (simNormalize O R C) u v w by rw [hX, simNormalize_baryPoint O R A B C hsum_ne],
    isogonalConjugate_baryPoint hABC' hsum_ne, hdist_sq B C, hdist_sq C A, hdist_sq A B,
    ← baryPoint_smul _ _ _ (pow_ne_zero 2 (inv_ne_zero hR.ne'))]; congr 1 <;> ring

end SimilarityNormalization

/-! ### Planar Affine Conics, Rectangular Hyperbolas, and Centers -/

section PlanarAffineConics

/-- Planar affine point incidence on a conic represented by a $3 \times 3$ real matrix `M`. -/
def IsAffineOnConic (M : M3) (p : P2) : Prop := IsOnConic M (affineToProj p)
theorem isAffineOnConic_def (M : M3) (p : P2) :
    IsAffineOnConic M p = IsOnConic M (affineToProj p) := by rfl
@[simp, grind =] theorem isAffineOnConic_iff {M : M3} {p : P2} :
    IsAffineOnConic M p ↔ IsOnConic M (affineToProj p) := by rfl

/-- Coordinate quadratic expansion of `IsAffineOnConic M p` for a symmetric matrix `M`. -/
theorem isAffineOnConic_iff_of_isSymm {M : M3} (hM : M.IsSymm) (p : P2) :
    IsAffineOnConic M p ↔ M 0 0 * p 0 ^ 2 + 2 * M 0 1 * p 0 * p 1 + M 1 1 * p 1 ^ 2 +
      2 * M 0 2 * p 0 + 2 * M 1 2 * p 1 + M 2 2 = 0 := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hM i) j
  rw [isAffineOnConic_iff, isOnConic_iff]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_zero, affineToProj_one,
    affineToProj_two, hs 0 1, hs 0 2, hs 1 2]
  constructor <;> intro h <;> linear_combination h

/-- Symmetric $3 \times 3$ matrix of a rectangular hyperbola ($M_{00} + M_{11} = 0$, nonzero
quadratic part). -/
def IsRectangularHyperbolaMatrix (M : M3) : Prop :=
  M.IsSymm ∧ M 0 0 + M 1 1 = 0 ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0)
theorem isRectangularHyperbolaMatrix_def (M : M3) :
    IsRectangularHyperbolaMatrix M = (M.IsSymm ∧ M 0 0 + M 1 1 = 0 ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0)) := by
  rfl
@[simp, grind =] theorem isRectangularHyperbolaMatrix_iff {M : M3} :
    IsRectangularHyperbolaMatrix M ↔ M.IsSymm ∧ M 0 0 + M 1 1 = 0 ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0) := by
  rfl

/-- Every rectangular hyperbola matrix is nonzero. -/
theorem IsRectangularHyperbolaMatrix.ne_zero {M : M3} (hM : IsRectangularHyperbolaMatrix M) :
    M ≠ 0 := fun h0 ↦ hM.2.2.elim (fun h ↦ h (by simp [h0])) (fun h ↦ h (by simp [h0]))

/-- Leading $2 \times 2$ determinant $M_{00} M_{11} - M_{01}^2 < 0$ of a rectangular hyperbola. -/
theorem IsRectangularHyperbolaMatrix.disc_neg {M : M3} (hM : IsRectangularHyperbolaMatrix M) :
    M 0 0 * M 1 1 - M 0 1 ^ 2 < 0 := by
  have h11 : M 1 1 = -M 0 0 := by linarith [hM.2.1]
  have hpos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := hM.2.2.elim
    (fun h ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
    (fun h ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
  rw [h11]; nlinarith

/-- Center predicate for a planar conic `M` (vanishing gradient of its affine quadratic form). -/
def IsConicCenter (M : M3) (c : P2) : Prop :=
  M 0 0 * c 0 + M 0 1 * c 1 + M 0 2 = 0 ∧ M 0 1 * c 0 + M 1 1 * c 1 + M 1 2 = 0
theorem isConicCenter_def (M : M3) (c : P2) :
    IsConicCenter M c =
      (M 0 0 * c 0 + M 0 1 * c 1 + M 0 2 = 0 ∧ M 0 1 * c 0 + M 1 1 * c 1 + M 1 2 = 0) := by rfl
@[simp, grind =] theorem isConicCenter_iff {M : M3} {c : P2} :
    IsConicCenter M c ↔
      M 0 0 * c 0 + M 0 1 * c 1 + M 0 2 = 0 ∧ M 0 1 * c 0 + M 1 1 * c 1 + M 1 2 = 0 := by rfl

/-- A rectangular hyperbola matrix has at most one center. -/
theorem IsConicCenter.unique_of_isRectangularHyperbolaMatrix {M : M3}
    (hM : IsRectangularHyperbolaMatrix M) {c₁ c₂ : P2}
    (hc₁ : IsConicCenter M c₁) (hc₂ : IsConicCenter M c₂) : c₁ = c₂ := by
  have h11 : M 1 1 = -M 0 0 := by linarith [hM.2.1]
  have hpos : M 0 0 ^ 2 + M 0 1 ^ 2 ≠ 0 := by have h := hM.disc_neg; rw [h11] at h; linarith
  have h1 := hc₁.1; have h2 := hc₁.2; have h3 := hc₂.1; have h4 := hc₂.2; rw [h11] at h2 h4
  have heq0 : (M 0 0 ^ 2 + M 0 1 ^ 2) * (c₁ 0 - c₂ 0) = 0 := by
    linear_combination M 0 0 * (h1 - h3) + M 0 1 * (h2 - h4)
  have heq1 : (M 0 0 ^ 2 + M 0 1 ^ 2) * (c₁ 1 - c₂ 1) = 0 := by
    linear_combination M 0 1 * (h1 - h3) - M 0 0 * (h2 - h4)
  ext i; fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hpos)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp heq1).resolve_left hpos)

/-- Point reflection across a conic center preserves incidence on a symmetric conic. -/
theorem isAffineOnConic_pointReflection_iff {M : M3} (hM : M.IsSymm) {c : P2}
    (hc : IsConicCenter M c) (p : P2) :
    IsAffineOnConic M ((2 : ℝ) • c - p) ↔ IsAffineOnConic M p := by
  rw [isAffineOnConic_iff_of_isSymm hM, isAffineOnConic_iff_of_isSymm hM]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show M 0 0 * (2 * c 0 - p 0) ^ 2 + 2 * M 0 1 * (2 * c 0 - p 0) * (2 * c 1 - p 1) +
        M 1 1 * (2 * c 1 - p 1) ^ 2 + 2 * M 0 2 * (2 * c 0 - p 0) +
        2 * M 1 2 * (2 * c 1 - p 1) + M 2 2 =
      M 0 0 * p 0 ^ 2 + 2 * M 0 1 * p 0 * p 1 + M 1 1 * p 1 ^ 2 +
        2 * M 0 2 * p 0 + 2 * M 1 2 * p 1 + M 2 2 by
    linear_combination 4 * (c 0 - p 0) * hc.1 + 4 * (c 1 - p 1) * hc.2]

/-- Projective $3 \times 3$ matrix representing `simNormalize O R` on homogeneous coordinates. -/
noncomputable def simNormalizeMatrix (O : P2) (R : ℝ) : M3 :=
  Matrix.of ![![R⁻¹, 0, -R⁻¹ * O 0], ![0, R⁻¹, -R⁻¹ * O 1], ![0, 0, 1]]
/-- Projective $3 \times 3$ matrix representing `simDenormalize O R` on homogeneous coordinates. -/
def simDenormalizeMatrix (O : P2) (R : ℝ) : M3 :=
  Matrix.of ![![R, 0, O 0], ![0, R, O 1], ![0, 0, 1]]
/-- `simNormalizeMatrix O R` acts on `affineToProj p` as `simNormalize O R`. -/
theorem simNormalizeMatrix_mulVec_affineToProj (O : P2) (R : ℝ) (p : P2) :
    (simNormalizeMatrix O R).mulVec (affineToProj p) = affineToProj (simNormalize O R p) := by
  ext i; fin_cases i <;>
    simp [simNormalizeMatrix, simNormalize_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
/-- `simDenormalizeMatrix O R` acts on `affineToProj q` as `simDenormalize O R`. -/
theorem simDenormalizeMatrix_mulVec_affineToProj (O : P2) (R : ℝ) (q : P2) :
    (simDenormalizeMatrix O R).mulVec (affineToProj q) = affineToProj (simDenormalize O R q) := by
  ext i; fin_cases i <;>
    simp [simDenormalizeMatrix, simDenormalize_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Pullback of a conic matrix `M` along `simNormalize O R`. -/
noncomputable def conicPullbackSim (O : P2) (R : ℝ) (M : M3) : M3 :=
  (simNormalizeMatrix O R)ᵀ * M * simNormalizeMatrix O R
theorem conicPullbackSim_def (O : P2) (R : ℝ) (M : M3) :
    conicPullbackSim O R M = (simNormalizeMatrix O R)ᵀ * M * simNormalizeMatrix O R := by rfl
/-- `conicPullbackSim` preserves matrix symmetry. -/
theorem conicPullbackSim_isSymm (O : P2) (R : ℝ) {M : M3} (hM : M.IsSymm) :
    (conicPullbackSim O R M).IsSymm := by
  rw [conicPullbackSim_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_transpose, hM.eq, Matrix.mul_assoc]
/-- Affine incidence on `conicPullbackSim O R M` reduces to incidence of the normalized point. -/
theorem isAffineOnConic_conicPullbackSim_iff (O : P2) (R : ℝ) (M : M3) (p : P2) :
    IsAffineOnConic (conicPullbackSim O R M) p ↔ IsAffineOnConic M (simNormalize O R p) := by
  rw [isAffineOnConic_iff, isAffineOnConic_iff, conicPullbackSim_def, ← isOnConic_mulVec,
    simNormalizeMatrix_mulVec_affineToProj]

/-- For $R \ne 0$, `conicPullbackSim O R` preserves nonzero conic matrices. -/
theorem conicPullbackSim_ne_zero (O : P2) {R : ℝ} (hR : R ≠ 0) {M : M3} (hM : M ≠ 0) :
    conicPullbackSim O R M ≠ 0 := by
  have hmul : simNormalizeMatrix O R * simDenormalizeMatrix O R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [simNormalizeMatrix, simDenormalizeMatrix, Matrix.mul_apply, Fin.sum_univ_three, hR]
  intro h0; apply hM
  have h1 := congrArg (fun X ↦ (simDenormalizeMatrix O R)ᵀ * X * simDenormalizeMatrix O R) h0
  simp only [conicPullbackSim_def, Matrix.mul_zero, Matrix.zero_mul] at h1
  calc M = (simNormalizeMatrix O R * simDenormalizeMatrix O R)ᵀ * M *
            (simNormalizeMatrix O R * simDenormalizeMatrix O R) := by
          rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (simDenormalizeMatrix O R)ᵀ * ((simNormalizeMatrix O R)ᵀ * M * simNormalizeMatrix O R) *
          simDenormalizeMatrix O R := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := h1

/-- For $R \ne 0$, `conicPullbackSim O R` preserves `IsRectangularHyperbolaMatrix`. -/
theorem isRectangularHyperbolaMatrix_conicPullbackSim (O : P2) {R : ℝ} (hR : R ≠ 0) {M : M3}
    (hM : IsRectangularHyperbolaMatrix M) :
    IsRectangularHyperbolaMatrix (conicPullbackSim O R M) := by
  have h00 : conicPullbackSim O R M 0 0 = R⁻¹ ^ 2 * M 0 0 := by
    simp [conicPullbackSim_def, simNormalizeMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h01 : conicPullbackSim O R M 0 1 = R⁻¹ ^ 2 * M 0 1 := by
    simp [conicPullbackSim_def, simNormalizeMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h11 : conicPullbackSim O R M 1 1 = R⁻¹ ^ 2 * M 1 1 := by
    simp [conicPullbackSim_def, simNormalizeMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hR2 : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR)
  refine ⟨conicPullbackSim_isSymm O R hM.1, by rw [h00, h11]; linear_combination R⁻¹ ^ 2 * hM.2.1,
    by rw [h00, h01]; exact hM.2.2.imp (mul_ne_zero hR2) (mul_ne_zero hR2)⟩

/-- For $R \ne 0$ and symmetric `M`, `c` is a center of `conicPullbackSim O R M` iff
`simNormalize O R c` is a center of `M`. -/
theorem isConicCenter_conicPullbackSim_iff (O : P2) {R : ℝ} (hR : R ≠ 0) {M : M3} (hM : M.IsSymm)
    (c : P2) : IsConicCenter (conicPullbackSim O R M) c ↔ IsConicCenter M (simNormalize O R c) := by
  have hs01 : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
  rw [isConicCenter_iff, isConicCenter_iff,
    show conicPullbackSim O R M 0 0 * c 0 + conicPullbackSim O R M 0 1 * c 1 +
        conicPullbackSim O R M 0 2 =
        R⁻¹ * (M 0 0 * simNormalize O R c 0 + M 0 1 * simNormalize O R c 1 + M 0 2) by
      simp [conicPullbackSim_def, simNormalizeMatrix, simNormalize_def, Matrix.mul_apply,
        Fin.sum_univ_three]; ring,
    show conicPullbackSim O R M 0 1 * c 0 + conicPullbackSim O R M 1 1 * c 1 +
        conicPullbackSim O R M 1 2 =
        R⁻¹ * (M 0 1 * simNormalize O R c 0 + M 1 1 * simNormalize O R c 1 + M 1 2) by
      simp [conicPullbackSim_def, simNormalizeMatrix, simNormalize_def, Matrix.mul_apply,
        Fin.sum_univ_three, hs01]; ring, mul_eq_zero, mul_eq_zero]
  simp [inv_ne_zero hR]

/-- Symmetric $3 \times 3$ conic matrix representing
$\mathrm{Re}(\alpha z^2 + \beta z) + \gamma \|z\|^2 + \delta = 0$ on $z = x + i y$. -/
noncomputable def complexConicMatrix (α β : ℂ) (γ δ : ℝ) : M3 :=
  Matrix.of
    ![![α.re + γ, -α.im, β.re / 2], ![-α.im, -α.re + γ, -β.im / 2], ![β.re / 2, -β.im / 2, δ]]
theorem complexConicMatrix_def (α β : ℂ) (γ δ : ℝ) :
    complexConicMatrix α β γ δ = Matrix.of ![![α.re + γ, -α.im, β.re / 2],
      ![-α.im, -α.re + γ, -β.im / 2], ![β.re / 2, -β.im / 2, δ]] := by rfl
/-- `complexConicMatrix α β γ δ` is always symmetric. -/
theorem complexConicMatrix_isSymm (α β : ℂ) (γ δ : ℝ) :
    (complexConicMatrix α β γ δ).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Affine conic incidence for `complexConicMatrix α β γ δ` in complex coordinates. -/
theorem isAffineOnConic_complexConicMatrix_iff (α β : ℂ) (γ δ : ℝ) (p : P2) :
    IsAffineOnConic (complexConicMatrix α β γ δ) p ↔
      (α * (eucToComplex p) ^ 2 + β * eucToComplex p).re +
        γ * ‖eucToComplex p‖ ^ 2 + δ = 0 := by
  rw [isAffineOnConic_iff_of_isSymm (complexConicMatrix_isSymm α β γ δ),
    show ‖eucToComplex p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [eucToComplex_re, eucToComplex_im]; ring]
  simp only [complexConicMatrix_def, Matrix.of_apply, Matrix.cons_val, Complex.add_re,
    Complex.mul_re, sq, Complex.mul_im, eucToComplex_re, eucToComplex_im]
  constructor <;> intro h <;> linear_combination h

/-- `complexConicMatrix α β γ δ` is a rectangular hyperbola matrix iff $\gamma = 0$ and
$\alpha \ne 0$. -/
theorem isRectangularHyperbolaMatrix_complexConicMatrix_iff (α β : ℂ) (γ δ : ℝ) :
    IsRectangularHyperbolaMatrix (complexConicMatrix α β γ δ) ↔ γ = 0 ∧ α ≠ 0 := by
  rw [isRectangularHyperbolaMatrix_iff]; have hsym := complexConicMatrix_isSymm α β γ δ
  change (complexConicMatrix α β γ δ).IsSymm ∧ (α.re + γ) + (-α.re + γ) = 0 ∧
      (α.re + γ ≠ 0 ∨ -α.im ≠ 0) ↔ γ = 0 ∧ α ≠ 0
  constructor
  · rintro ⟨_, htr, hnz⟩; have hγ : γ = 0 := by linarith
    refine ⟨hγ, fun hα ↦ ?_⟩; rw [hα, hγ] at hnz; simp at hnz
  · rintro ⟨rfl, hα⟩; refine ⟨hsym, by ring, ?_⟩; by_contra h; push Not at h
    exact hα (Complex.ext (by simp; linarith [h.1]) (by simp; linarith [h.2]))

/-- For $\gamma = 0$, `c` is a center of `complexConicMatrix α β 0 δ` iff
$2 \alpha \cdot \mathrm{eucToComplex}(c) + \beta = 0$. -/
theorem isConicCenter_complexConicMatrix_iff (α β : ℂ) (δ : ℝ) (c : P2) :
    IsConicCenter (complexConicMatrix α β 0 δ) c ↔ 2 * α * eucToComplex c + β = 0 := by
  rw [isConicCenter_iff, Complex.ext_iff]
  simp only [complexConicMatrix_def, Matrix.of_apply, Matrix.cons_val, add_zero, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.zero_im, eucToComplex_re, eucToComplex_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `complexConicMatrix α β γ δ` vanishes iff all four parameters vanish. -/
theorem complexConicMatrix_eq_zero_iff (α β : ℂ) (γ δ : ℝ) :
    complexConicMatrix α β γ δ = 0 ↔ α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  constructor
  · intro h
    have h00 : α.re + γ = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 0) 0
    have h01 : -α.im = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 0) 1
    have h11 : -α.re + γ = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 1) 1
    have h02 : β.re / 2 = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 0) 2
    have h12 : -β.im / 2 = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 1) 2
    have h22 : δ = 0 := by simpa [complexConicMatrix_def] using congrFun (congrFun h 2) 2
    exact ⟨Complex.ext (by simp; linarith) (by simp; linarith),
      Complex.ext (by simp; linarith) (by simp; linarith), by linarith, h22⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexConicMatrix_def]

/-- `complexConicMatrix α β γ δ` is nonzero whenever at least one parameter is nonzero. -/
theorem complexConicMatrix_ne_zero {α β : ℂ} {γ δ : ℝ}
    (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) : complexConicMatrix α β γ δ ≠ 0 := fun h0 ↦ by
  rcases (complexConicMatrix_eq_zero_iff α β γ δ).mp h0 with ⟨rfl, rfl, rfl, rfl⟩; simp at h

end PlanarAffineConics

/-! ### Unit-Circle Triangle Formulas (Complex Coordinates) -/

section UnitCircleTriangles

private lemma ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hz0 := ne_zero_of_norm_eq_one hz
  exact mul_left_cancel₀ hz0
    ((by rw [mul_star_eq_norm_sq, hz]; norm_num : z * star z = 1).trans (mul_inv_cancel₀ hz0).symm)
private lemma norm_sub_sq_unit {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ((‖z - w‖ ^ 2 : ℝ) : ℂ) = -(z - w) ^ 2 / (z * w) := by
  have hz0 := ne_zero_of_norm_eq_one hz; have hw0 := ne_zero_of_norm_eq_one hw
  rw [← mul_star_eq_norm_sq, star_sub, star_eq_inv_of_norm_eq_one hz,
    star_eq_inv_of_norm_eq_one hw]; field_simp [hz0, hw0]; ring
private lemma one_sub_norm_sq_ne_zero {p : ℂ} (hp : ‖p‖ ≠ 1) :
    (1 : ℂ) - ((‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have hd : (1 : ℝ) - ‖p‖ ^ 2 ≠ 0 := fun h0 ↦
    hp ((sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp (by linarith : ‖p‖ ^ 2 = (1 : ℝ) ^ 2))
  exact_mod_cast hd

/-- Three pairwise distinct unit-circle complex points map to an affinely independent triple. -/
theorem affineIndependent_complexToEuc_of_unit_circle {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![complexToEuc a, complexToEuc b, complexToEuc c] := by
  rw [affineIndependent_fin_three_iff_linearIndependent_vsub, linearIndependent_fin2]
  have ha0 := ne_zero_of_norm_eq_one ha; have hb0 := ne_zero_of_norm_eq_one hb
  have hc0 := ne_zero_of_norm_eq_one hc
  have hdet : (b - a) * star (c - a) - star (b - a) * (c - a) ≠ 0 := by
    rw [star_sub, star_sub, star_eq_inv_of_norm_eq_one ha, star_eq_inv_of_norm_eq_one hb,
      star_eq_inv_of_norm_eq_one hc,
      show (b - a) * (c⁻¹ - a⁻¹) - (b⁻¹ - a⁻¹) * (c - a) =
        (b - c) * (b - a) * (a - c) / (a * b * c) by field_simp [ha0, hb0, hc0]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hab.symm))
      (sub_ne_zero.mpr hac)) (mul_ne_zero (mul_ne_zero ha0 hb0) hc0)
  refine ⟨fun h0 ↦ sub_ne_zero.mpr hac.symm ?_, fun t ht ↦ hdet ?_⟩
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, vsub_eq_sub, ← complexToEuc_sub,
      eucToComplex_complexToEuc, eucToComplex_zero] using congrArg eucToComplex h0
  · have h' := congrArg eucToComplex ht
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, vsub_eq_sub, ← complexToEuc_sub,
      eucToComplex_smul, eucToComplex_complexToEuc] at h'
    rw [← h', star_mul, Complex.star_def, Complex.conj_ofReal]; ring

/-- Planar `Affine.Triangle` formed by three distinct complex numbers on the unit circle. -/
def unitCircleTriangle {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Affine.Triangle ℝ P2 :=
  ⟨![complexToEuc a, complexToEuc b, complexToEuc c],
    affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc⟩

section UnitCircleTriangleProps
variable {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
@[simp, grind =] theorem unitCircleTriangle_points_zero :
    (unitCircleTriangle ha hb hc hab hac hbc).points 0 = complexToEuc a := by rfl
@[simp, grind =] theorem unitCircleTriangle_points_one :
    (unitCircleTriangle ha hb hc hab hac hbc).points 1 = complexToEuc b := by rfl
@[simp, grind =] theorem unitCircleTriangle_points_two :
    (unitCircleTriangle ha hb hc hab hac hbc).points 2 = complexToEuc c := by rfl
/-- The circumcenter of `unitCircleTriangle` is `0`. -/
theorem circumcenter_unitCircleTriangle :
    (unitCircleTriangle ha hb hc hab hac hbc).circumcenter = 0 := by
  symm; have htop : affineSpan ℝ (Set.range (unitCircleTriangle ha hb hc hab hac hbc).points) = ⊤ :=
    ((unitCircleTriangle ha hb hc hab hac hbc).independent
      |>.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  refine (unitCircleTriangle ha hb hc hab hac hbc).eq_circumcenter_of_dist_eq
    (htop ▸ AffineSubspace.mem_top ℝ _ _) (r := 1) fun i ↦ by
      fin_cases i <;> simp [unitCircleTriangle, ha, hb, hc]
/-- The circumradius of `unitCircleTriangle` is `1`. -/
theorem circumradius_unitCircleTriangle :
    (unitCircleTriangle ha hb hc hab hac hbc).circumradius = 1 := by
  rw [← (unitCircleTriangle ha hb hc hab hac hbc).dist_circumcenter_eq_circumradius 0,
    circumcenter_unitCircleTriangle, unitCircleTriangle_points_zero, dist_zero_right,
    norm_complexToEuc, ha]
/-- The orthocenter of `unitCircleTriangle` is `complexToEuc (a + b + c)`. -/
theorem orthocenter_unitCircleTriangle :
    (unitCircleTriangle ha hb hc hab hac hbc).orthocenter = complexToEuc (a + b + c) := by
  set T := unitCircleTriangle ha hb hc hab hac hbc; have hH := orthocenter_vsub_circumcenter T
  rw [circumcenter_unitCircleTriangle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero] at hH
  rw [hH, ← baryPoint_triangle_one_one_one T, baryPoint_one_one_one, centroid_three_eq_smul_add,
    smul_smul]; norm_num [T, complexToEuc_add]
end UnitCircleTriangleProps

/-- Complex formula for the isogonal conjugate of `p` in a unit-circle triangle $(a, b, c)$. -/
noncomputable def complexIsogonalConj (a b c p : ℂ) : ℂ :=
  ((a + b + c - p) - a * b * c * star p * star (a + b + c - p)) / (1 - ((‖p‖ ^ 2 : ℝ) : ℂ))
theorem complexIsogonalConj_def (a b c p : ℂ) :
    complexIsogonalConj a b c p = ((a + b + c - p) -
      a * b * c * star p * star (a + b + c - p)) / (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Characterization of `complexIsogonalConj`: for unit $a, b, c$ and $\|p\| \ne 1$,
$p + q + a b c \overline{p} \overline{q} = a + b + c$ iff
$q = \mathrm{complexIsogonalConj}(a, b, c, p)$. -/
theorem complexIsogonalConj_iff {a b c p q : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ ≠ 1) :
    p + q + a * b * c * star p * star q = a + b + c ↔ q = complexIsogonalConj a b c p := by
  have ha0 := ne_zero_of_norm_eq_one ha; have hb0 := ne_zero_of_norm_eq_one hb
  have hc0 := ne_zero_of_norm_eq_one hc; have hd := one_sub_norm_sq_ne_zero hp
  have hstar_a := star_eq_inv_of_norm_eq_one ha; have hstar_b := star_eq_inv_of_norm_eq_one hb
  have hstar_c := star_eq_inv_of_norm_eq_one hc
  have habc0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  have hps : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_norm_sq p
  constructor
  · intro heq
    have h1 : q + a * b * c * star p * star q = a + b + c - p := by linear_combination heq
    have h2 : star q + (a * b * c)⁻¹ * p * q = star (a + b + c - p) := by
      have hconj := congrArg star h1
      simp only [star_add, star_mul, star_star, hstar_a, hstar_b, hstar_c] at hconj
      rw [show c⁻¹ * (b⁻¹ * a⁻¹) = (a * b * c)⁻¹ by field_simp [ha0, hb0, hc0]] at hconj
      linear_combination hconj
    rw [complexIsogonalConj_def, eq_div_iff hd]
    linear_combination h1 - a * b * c * star p * h2 + q * hps +
      p * star p * q * mul_inv_cancel₀ habc0
  · rintro rfl; set s := a + b + c - p; set d : ℂ := 1 - ((‖p‖ ^ 2 : ℝ) : ℂ)
    have hstar_q : star (complexIsogonalConj a b c p) = (star s - (a * b * c)⁻¹ * p * s) / d := by
      rw [complexIsogonalConj_def, star_div₀]
      change star (s - a * b * c * star p * star s) / star d = _
      rw [show star d = d by rw [star_sub, star_one, Complex.star_def, Complex.conj_ofReal],
        star_sub, star_mul, star_mul, star_mul, star_mul, star_star, star_star,
        hstar_a, hstar_b, hstar_c]; congr 1; field_simp [ha0, hb0, hc0]
    rw [hstar_q, complexIsogonalConj_def]
    change p + (s - a * b * c * star p * star s) / d +
      a * b * c * star p * ((star s - (a * b * c)⁻¹ * p * s) / d) = a + b + c
    have hnum : d * (p + (s - a * b * c * star p * star s) / d +
        a * b * c * star p * ((star s - (a * b * c)⁻¹ * p * s) / d) - (a + b + c)) = 0 := by
      field_simp [hd, habc0]; linear_combination -s * hps
    exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hd)

/-- `complexIsogonalConj a b c p` satisfies the unit-circle isogonal relation. -/
theorem complexIsogonalConj_spec {a b c p : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ ≠ 1) :
    p + complexIsogonalConj a b c p +
      a * b * c * star p * star (complexIsogonalConj a b c p) = a + b + c :=
  (complexIsogonalConj_iff ha hb hc hp).mpr rfl

/-- Exact algebraic bridge between `EuclideanGeometry.isogonalConjugate` and `complexIsogonalConj`
for every $p \in \mathbb{C}$ with $\|p\| \ne 1$, including sideline points. -/
theorem isogonalConjugate_complexToEuc_eq {a b c p : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : ‖p‖ ≠ 1) :
    isogonalConjugate (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc)
      (complexToEuc p) = complexToEuc (complexIsogonalConj a b c p) := by
  set hABC := affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc
  set u := orthBaryCoord hABC 0 (complexToEuc p); set v := orthBaryCoord hABC 1 (complexToEuc p)
  set w := orthBaryCoord hABC 2 (complexToEuc p)
  have hsum : u + v + w = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hABC (complexToEuc p)
  have hsum_ne : u + v + w ≠ 0 := hsum ▸ one_ne_zero
  have hp_bary : complexToEuc p = baryPoint (complexToEuc a) (complexToEuc b) (complexToEuc c)
      u v w := (baryPoint_orthBaryCoord_eq_self hABC (complexToEuc p)).symm
  have hp_lin : p = (u : ℂ) * a + (v : ℂ) * b + (w : ℂ) * c := by
    have hsmul := congrArg eucToComplex (smul_baryPoint (complexToEuc a) (complexToEuc b)
      (complexToEuc c) hsum_ne)
    rw [← hp_bary, hsum, one_smul] at hsmul
    simpa only [eucToComplex_add, eucToComplex_smul, eucToComplex_complexToEuc] using hsmul
  have ha0 := ne_zero_of_norm_eq_one ha; have hb0 := ne_zero_of_norm_eq_one hb
  have hc0 := ne_zero_of_norm_eq_one hc
  have hstar_a := star_eq_inv_of_norm_eq_one ha; have hstar_b := star_eq_inv_of_norm_eq_one hb
  have hstar_c := star_eq_inv_of_norm_eq_one hc
  have hstar_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hp_star : star p = (u : ℂ) * a⁻¹ + (v : ℂ) * b⁻¹ + (w : ℂ) * c⁻¹ := by
    rw [hp_lin, star_add, star_add, star_mul, star_mul, star_mul, hstar_ofReal, hstar_ofReal,
      hstar_ofReal, hstar_a, hstar_b, hstar_c]; ring
  have hsumC : (u : ℂ) + (v : ℂ) + (w : ℂ) = 1 := by exact_mod_cast hsum
  set A₂ : ℝ := ‖complexToEuc b -ᵥ complexToEuc c‖ ^ 2
  set B₂ : ℝ := ‖complexToEuc c -ᵥ complexToEuc a‖ ^ 2
  set C₂ : ℝ := ‖complexToEuc a -ᵥ complexToEuc b‖ ^ 2
  have hside (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ((‖complexToEuc x -ᵥ complexToEuc y‖ ^ 2 : ℝ) : ℂ) = -(x - y) ^ 2 / (x * y) := by
    rw [show ‖complexToEuc x -ᵥ complexToEuc y‖ ^ 2 = ‖x - y‖ ^ 2 by
      simp only [vsub_eq_sub, ← complexToEuc_sub, norm_complexToEuc], norm_sub_sq_unit hx hy]
  have hA₂ : (A₂ : ℂ) = -(b - c) ^ 2 / (b * c) := hside b c hb hc
  have hB₂ : (B₂ : ℂ) = -(c - a) ^ 2 / (c * a) := hside c a hc ha
  have hC₂ : (C₂ : ℂ) = -(a - b) ^ 2 / (a * b) := hside a b ha hb
  set D : ℝ := A₂ * v * w + B₂ * u * w + C₂ * u * v
  have hD_eq : (D : ℂ) = 1 - ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_star_eq_norm_sq p, hp_star, hp_lin]; push_cast [D]; rw [hA₂, hB₂, hC₂]
    field_simp [ha0, hb0, hc0]
    linear_combination (a * b * c * ((u : ℂ) + (v : ℂ) + (w : ℂ) + 1)) * hsumC
  have hD_neC : (D : ℂ) ≠ 0 := hD_eq.symm ▸ one_sub_norm_sq_ne_zero hp
  have hD_ne : D ≠ 0 := by exact_mod_cast hD_neC
  set Q := isogonalConjugate hABC (complexToEuc p); set q := eucToComplex Q
  have hDq : (D : ℂ) * q = (A₂ : ℂ) * (v : ℂ) * (w : ℂ) * a +
      (B₂ : ℂ) * (u : ℂ) * (w : ℂ) * b + (C₂ : ℂ) * (u : ℂ) * (v : ℂ) * c := by
    have hsmul := congrArg eucToComplex (smul_baryPoint (complexToEuc a) (complexToEuc b)
      (complexToEuc c) (u := A₂ * v * w) (v := B₂ * u * w) (w := C₂ * u * v) hD_ne)
    rw [show baryPoint (complexToEuc a) (complexToEuc b) (complexToEuc c)
        (A₂ * v * w) (B₂ * u * w) (C₂ * u * v) = Q by
      change _ = isogonalConjugate hABC (complexToEuc p)
      rw [hp_bary, isogonalConjugate_baryPoint hABC hsum_ne]] at hsmul
    simpa only [q, D, eucToComplex_add, eucToComplex_smul, eucToComplex_complexToEuc,
      Complex.ofReal_mul] using hsmul
  have hDqs : (D : ℂ) * star q = (A₂ : ℂ) * (v : ℂ) * (w : ℂ) * a⁻¹ +
      (B₂ : ℂ) * (u : ℂ) * (w : ℂ) * b⁻¹ + (C₂ : ℂ) * (u : ℂ) * (v : ℂ) * c⁻¹ := by
    have hconj := congrArg star hDq
    simp only [star_add, star_mul, hstar_ofReal, hstar_a, hstar_b, hstar_c] at hconj
    linear_combination hconj
  have hrel : p + q + a * b * c * star p * star q = a + b + c := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp _).resolve_left hD_neC
    rw [show (D : ℂ) * (p + q + a * b * c * star p * star q - (a + b + c)) = (D : ℂ) * p +
        (D : ℂ) * q + a * b * c * star p * ((D : ℂ) * star q) - (D : ℂ) * (a + b + c) by ring,
      hDq, hDqs, hp_star, hp_lin]; push_cast [D]; rw [hA₂, hB₂, hC₂]
    rw [show (u : ℂ) = 1 - (v : ℂ) - (w : ℂ) by linear_combination hsumC]
    field_simp [ha0, hb0, hc0]; ring
  rw [← complexToEuc_eucToComplex Q, ← (complexIsogonalConj_iff ha hb hc hp).mp hrel]

/-- Complex-coordinate form of `isogonalConjugate_complexToEuc_eq`. -/
theorem eucToComplex_isogonalConjugate_unitCircle {a b c p : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : ‖p‖ ≠ 1) :
    eucToComplex
        (isogonalConjugate (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc)
          (complexToEuc p)) = complexIsogonalConj a b c p := by
  rw [isogonalConjugate_complexToEuc_eq ha hb hc hab hac hbc hp, eucToComplex_complexToEuc]

/-- Characterization of `isogonalConjugate` on a unit-circle triangle via
$p + q + a b c \overline{p} \overline{q} = a + b + c$. -/
theorem isogonalConjugate_unitCircle_iff {a b c p q : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : ‖p‖ ≠ 1) :
    eucToComplex
        (isogonalConjugate (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc)
          (complexToEuc p)) = q ↔ p + q + a * b * c * star p * star q = a + b + c := by
  rw [eucToComplex_isogonalConjugate_unitCircle ha hb hc hab hac hbc hp,
    complexIsogonalConj_iff ha hb hc hp, eq_comm]

end UnitCircleTriangles

/-! ### Cyclic Quadrilaterals and Euler-Line Parameterizations -/

section CyclicQuadAndEulerLine

/-- Four pairwise distinct points $A, B, C, D \in \mathbb{R}^2$ on the circle $(O, R)$ ($R > 0$). -/
def IsCyclicQuad (A B C D O : P2) (R : ℝ) : Prop :=
  0 < R ∧ dist A O = R ∧ dist B O = R ∧ dist C O = R ∧ dist D O = R ∧
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D
theorem isCyclicQuad_def (A B C D O : P2) (R : ℝ) :
    IsCyclicQuad A B C D O R = (0 < R ∧ dist A O = R ∧ dist B O = R ∧ dist C O = R ∧ dist D O = R ∧
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) := by rfl
@[simp, grind =] theorem isCyclicQuad_iff {A B C D O : P2} {R : ℝ} :
    IsCyclicQuad A B C D O R ↔ 0 < R ∧ dist A O = R ∧ dist B O = R ∧ dist C O = R ∧ dist D O = R ∧
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by rfl

/-- Three distinct planar points on a circle of positive radius are affinely independent. -/
theorem affineIndependent_of_dist_eq {X Y Z O : P2} {R : ℝ} (hR : 0 < R)
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) : AffineIndependent ℝ ![X, Y, Z] := by
  rw [← affineIndependent_simNormalize_fin_three O hR.ne']
  have hlin := affineIndependent_complexToEuc_of_unit_circle
    (a := eucToComplex (simNormalize O R X)) (b := eucToComplex (simNormalize O R Y))
    (c := eucToComplex (simNormalize O R Z))
    (by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hX])
    (by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hY])
    (by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hZ])
    (fun h ↦ hXY (simNormalize_injective O hR.ne' (eucToComplex_injective h)))
    (fun h ↦ hXZ (simNormalize_injective O hR.ne' (eucToComplex_injective h)))
    (fun h ↦ hYZ (simNormalize_injective O hR.ne' (eucToComplex_injective h)))
  simpa only [complexToEuc_eucToComplex] using hlin

/-- Three affinely independent points at distance $R$ from $O$ have circumcenter $O$, circumradius
$R$, and orthocenter $O + (X - O) + (Y - O) + (Z - O)$. -/
theorem circumcenter_of_dist_eq {X Y Z O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) :
    Affine.Simplex.circumcenter (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2) = O := by
  symm; have htop : affineSpan ℝ (Set.range (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2).points) = ⊤
      := (hXYZ.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  refine (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2).eq_circumcenter_of_dist_eq
    (htop ▸ AffineSubspace.mem_top ℝ _ _) (r := R) fun i ↦ by fin_cases i <;> simp [hX, hY, hZ]

/-- Three affinely independent points at distance $R$ from $O$ have circumradius $R$. -/
theorem circumradius_of_dist_eq {X Y Z O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) :
    Affine.Simplex.circumradius (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2) = R := by
  rw [← (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2).dist_circumcenter_eq_circumradius 0,
    circumcenter_of_dist_eq hX hY hZ hXYZ]; exact hX

/-- Orthocenter of three affinely independent points at distance $R$ from $O$ is
$O + (X - O) + (Y - O) + (Z - O)$. -/
theorem orthocenter_of_dist_eq {X Y Z O : P2} {R : ℝ}
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) :
    Affine.Triangle.orthocenter (⟨![X, Y, Z], hXYZ⟩ : Affine.Triangle ℝ P2) =
      O + (X - O) + (Y - O) + (Z - O) := by
  set T : Affine.Triangle ℝ P2 := ⟨![X, Y, Z], hXYZ⟩; have hH := orthocenter_vsub_circumcenter T
  rw [circumcenter_of_dist_eq hX hY hZ hXYZ, vsub_eq_sub, vsub_eq_sub,
    ← baryPoint_triangle_one_one_one T, baryPoint_one_one_one, centroid_three_eq_smul_add] at hH
  have hpts : T.points 0 = X ∧ T.points 1 = Y ∧ T.points 2 = Z := ⟨rfl, rfl, rfl⟩
  rw [hpts.1, hpts.2.1, hpts.2.2] at hH
  calc T.orthocenter = (T.orthocenter - O) + O := by abel
    _ = (3 : ℝ) • ((1 / 3 : ℝ) • (X + Y + Z) - O) + O := by rw [hH]
    _ = O + (X - O) + (Y - O) + (Z - O) := by module

section CyclicQuadMembers
variable {A B C D O : P2} {R : ℝ} (h : IsCyclicQuad A B C D O R)
include h
/-- Sub-triangle $(B, C, D)$ of a cyclic quadrilateral is affinely independent. -/
theorem IsCyclicQuad.affineIndependent_BCD : AffineIndependent ℝ ![B, C, D] :=
  affineIndependent_of_dist_eq h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2
/-- Sub-triangle $(A, C, D)$ of a cyclic quadrilateral is affinely independent. -/
theorem IsCyclicQuad.affineIndependent_ACD : AffineIndependent ℝ ![A, C, D] :=
  affineIndependent_of_dist_eq h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2
/-- Sub-triangle $(A, B, D)$ of a cyclic quadrilateral is affinely independent. -/
theorem IsCyclicQuad.affineIndependent_ABD : AffineIndependent ℝ ![A, B, D] :=
  affineIndependent_of_dist_eq h.1 h.2.1 h.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
/-- Sub-triangle $(A, B, C)$ of a cyclic quadrilateral is affinely independent. -/
theorem IsCyclicQuad.affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] :=
  affineIndependent_of_dist_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
/-- Sub-triangle $\triangle BCD$ opposite vertex $A$ of a cyclic quadrilateral. -/
def IsCyclicQuad.subTriangleA : Affine.Triangle ℝ P2 := ⟨![B, C, D], h.affineIndependent_BCD⟩
/-- Sub-triangle $\triangle ACD$ opposite vertex $B$ of a cyclic quadrilateral. -/
def IsCyclicQuad.subTriangleB : Affine.Triangle ℝ P2 := ⟨![A, C, D], h.affineIndependent_ACD⟩
/-- Sub-triangle $\triangle ABD$ opposite vertex $C$ of a cyclic quadrilateral. -/
def IsCyclicQuad.subTriangleC : Affine.Triangle ℝ P2 := ⟨![A, B, D], h.affineIndependent_ABD⟩
/-- Sub-triangle $\triangle ABC$ opposite vertex $D$ of a cyclic quadrilateral. -/
def IsCyclicQuad.subTriangleD : Affine.Triangle ℝ P2 := ⟨![A, B, C], h.affineIndependent_ABC⟩
/-- Circumcenter, circumradius, and orthocenter of `h.subTriangleA`. -/
theorem IsCyclicQuad.subTriangleA_centers : h.subTriangleA.circumcenter = O ∧
    h.subTriangleA.circumradius = R ∧
    h.subTriangleA.orthocenter = O + (B - O) + (C - O) + (D - O) :=
  ⟨circumcenter_of_dist_eq h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_BCD,
    circumradius_of_dist_eq h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_BCD,
    orthocenter_of_dist_eq h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_BCD⟩
/-- Circumcenter, circumradius, and orthocenter of `h.subTriangleB`. -/
theorem IsCyclicQuad.subTriangleB_centers : h.subTriangleB.circumcenter = O ∧
    h.subTriangleB.circumradius = R ∧
    h.subTriangleB.orthocenter = O + (A - O) + (C - O) + (D - O) :=
  ⟨circumcenter_of_dist_eq h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_ACD,
    circumradius_of_dist_eq h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_ACD,
    orthocenter_of_dist_eq h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.affineIndependent_ACD⟩
/-- Circumcenter, circumradius, and orthocenter of `h.subTriangleC`. -/
theorem IsCyclicQuad.subTriangleC_centers : h.subTriangleC.circumcenter = O ∧
    h.subTriangleC.circumradius = R ∧
    h.subTriangleC.orthocenter = O + (A - O) + (B - O) + (D - O) :=
  ⟨circumcenter_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.2.1 h.affineIndependent_ABD,
    circumradius_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.2.1 h.affineIndependent_ABD,
    orthocenter_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.2.1 h.affineIndependent_ABD⟩
/-- Circumcenter, circumradius, and orthocenter of `h.subTriangleD`. -/
theorem IsCyclicQuad.subTriangleD_centers : h.subTriangleD.circumcenter = O ∧
    h.subTriangleD.circumradius = R ∧
    h.subTriangleD.orthocenter = O + (A - O) + (B - O) + (C - O) :=
  ⟨circumcenter_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.1 h.affineIndependent_ABC,
    circumradius_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.1 h.affineIndependent_ABC,
    orthocenter_of_dist_eq h.2.1 h.2.2.1 h.2.2.2.1 h.affineIndependent_ABC⟩
/-- Normalizing a cyclic quadrilateral by `simNormalize O R` yields a unit-circle cyclic
quadrilateral centered at `0`. -/
theorem IsCyclicQuad.simNormalize_isCyclicQuad :
    IsCyclicQuad (simNormalize O R A) (simNormalize O R B) (simNormalize O R C)
      (simNormalize O R D) 0 1 := by
  have hinj := simNormalize_injective O h.1.ne'
  refine ⟨zero_lt_one, by rw [dist_zero_right, norm_simNormalize_eq_one O h.1 h.2.1],
    by rw [dist_zero_right, norm_simNormalize_eq_one O h.1 h.2.2.1],
    by rw [dist_zero_right, norm_simNormalize_eq_one O h.1 h.2.2.2.1],
    by rw [dist_zero_right, norm_simNormalize_eq_one O h.1 h.2.2.2.2.1],
    hinj.ne h.2.2.2.2.2.1, hinj.ne h.2.2.2.2.2.2.1, hinj.ne h.2.2.2.2.2.2.2.1,
    hinj.ne h.2.2.2.2.2.2.2.2.1, hinj.ne h.2.2.2.2.2.2.2.2.2.1, hinj.ne h.2.2.2.2.2.2.2.2.2.2⟩
end CyclicQuadMembers

/-- Euler-line parameter relation $P - O = \lambda (H - O)$. -/
def HasEulerLineParam (O H P : P2) (lam : ℝ) : Prop := P - O = lam • (H - O)
theorem hasEulerLineParam_def (O H P : P2) (lam : ℝ) :
    HasEulerLineParam O H P lam = (P - O = lam • (H - O)) := by rfl
@[simp, grind =] theorem hasEulerLineParam_iff {O H P : P2} {lam : ℝ} :
    HasEulerLineParam O H P lam ↔ P - O = lam • (H - O) := by rfl

/-- For $\lambda \ne 0$, $P - O = \lambda (H - O)$ is equivalent to
$P - H = \frac{\lambda - 1}{\lambda} (P - O)$. -/
theorem hasEulerLineParam_iff_sub_orthocenter {O H P : P2} {lam : ℝ} (hlam : lam ≠ 0) :
    HasEulerLineParam O H P lam ↔ P - H = ((lam - 1) / lam) • (P - O) := by
  rw [hasEulerLineParam_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, smul_smul, div_mul_cancel₀ _ hlam]
    calc P - H = (P - O) - (H - O) := by abel
      _ = lam • (H - O) - (H - O) := by rw [h]
      _ = (lam - 1) • (H - O) := by module
  · have hHO : H - O = lam⁻¹ • (P - O) := by
      calc H - O = (P - O) - (P - H) := by abel
        _ = (P - O) - ((lam - 1) / lam) • (P - O) := by rw [h]
        _ = (1 - (lam - 1) / lam) • (P - O) := by module
        _ = lam⁻¹ • (P - O) := by rw [show (1 - (lam - 1) / lam) = lam⁻¹ by field_simp [hlam]; ring]
    rw [hHO, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- For $\mu \ne 1$, $P - H = \mu (P - O)$ is equivalent to `HasEulerLineParam O H P (1 - μ)⁻¹`. -/
theorem sub_orthocenter_eq_smul_iff_hasEulerLineParam {O H P : P2} {μ : ℝ} (hμ : μ ≠ 1) :
    P - H = μ • (P - O) ↔ HasEulerLineParam O H P (1 - μ)⁻¹ := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  rw [hasEulerLineParam_iff_sub_orthocenter (inv_ne_zero h1μ),
    show ((1 - μ)⁻¹ - 1) / (1 - μ)⁻¹ = μ by field_simp [h1μ]; ring]

/-- `HasEulerLineParam` is invariant under similarity normalization for $R \ne 0$. -/
theorem hasEulerLineParam_simNormalize_iff (O₀ : P2) {R : ℝ} (hR : R ≠ 0) (O H P : P2) (lam : ℝ) :
    HasEulerLineParam (simNormalize O₀ R O) (simNormalize O₀ R H) (simNormalize O₀ R P) lam ↔
      HasEulerLineParam O H P lam := by
  rw [hasEulerLineParam_iff, hasEulerLineParam_iff, simNormalize_sub, simNormalize_sub, smul_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [smul_smul, ← mul_assoc, mul_inv_cancel₀ hR, one_mul, one_smul] using
    congrArg (R • ·) h

/-- Centered at `0`, `HasEulerLineParam 0 H P lam` reduces to $P = \lambda H$. -/
theorem hasEulerLineParam_zero_iff (H P : P2) (lam : ℝ) :
    HasEulerLineParam 0 H P lam ↔ P = lam • H := by rw [hasEulerLineParam_iff, sub_zero, sub_zero]

/-- Complex-coordinate form of `HasEulerLineParam 0`. -/
theorem hasEulerLineParam_complexToEuc_zero_iff (h p : ℂ) (lam : ℝ) :
    HasEulerLineParam 0 (complexToEuc h) (complexToEuc p) lam ↔ p = (lam : ℂ) * h := by
  rw [hasEulerLineParam_zero_iff, ← complexToEuc_real_smul, complexToEuc_injective.eq_iff]

end CyclicQuadAndEulerLine

end Papers.arxiv_2511_13298
