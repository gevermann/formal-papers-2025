module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Three-Dimensional Torsion Reference Frame and Circular Parameterization

Three-dimensional Euclidean geometric primitives for the `iDDGP` framework in
`EuclideanSpace ℝ (Fin 3)`: spherical shells, cross-product operations, axial/radial distance
parameters `λ, ρ, p, q`, the local orthonormal reference frame `(ê, ŷ, ẑ)`, the parametric
sphere-intersection circle `^{(u,v,w)}χ_z(τ)`, the distance-to-angle mappings `τ⁺, τ⁻`, signed
torsion angles `φ_{u,v,w,z} ∈ (-π, π]`, and wrapped angular addition `⊕`.

## Main declarations

* `Papers.arxiv_2508_09143.sphericalShell`, `Papers.arxiv_2508_09143.eucCross`: spherical
  shells and Euclidean cross product in `ℝ³`.
* `Papers.arxiv_2508_09143.axialProj`, `Papers.arxiv_2508_09143.radialDist`,
  `Papers.arxiv_2508_09143.torsionParamP`, `Papers.arxiv_2508_09143.torsionParamQ`,
  `Papers.arxiv_2508_09143.torsionCosFromDist`: distance parameters for sphere intersections and
  torsion cosines.
* `Papers.arxiv_2508_09143.frameAxisE`, `Papers.arxiv_2508_09143.frameUnitV`,
  `Papers.arxiv_2508_09143.frameNormalZ`, `Papers.arxiv_2508_09143.frameInPlaneY`,
  `Papers.arxiv_2508_09143.circleCenterA`, `Papers.arxiv_2508_09143.circleAxisB`,
  `Papers.arxiv_2508_09143.circleAxisC`, `Papers.arxiv_2508_09143.torsionCirclePoint`:
  orthonormal frame and circular parameterization in `ℝ³`.
* `Papers.arxiv_2508_09143.tauPlus`, `Papers.arxiv_2508_09143.tauMinus`,
  `Papers.arxiv_2508_09143.torsionAngleRel`, `Papers.arxiv_2508_09143.torsionIntervalSet`,
  `Papers.arxiv_2508_09143.torsionAngle`, `Papers.arxiv_2508_09143.angleWrapAdd`,
  `Papers.arxiv_2508_09143.angleShiftSet`: distance-to-angle branches, relational angular
  intervals, signed torsion angles in `(-π, π]`, and wrapped angular addition.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Section 2 geometric parameterization: `sphericalShell`, `axialProj`, `radialDist`,
    `torsionParamP`, `torsionParamQ`, `torsionCosFromDist`, `frameAxisE`, `frameUnitV`,
    `frameNormalZ`, `frameInPlaneY`, `circleCenterA`, `circleAxisB`, `circleAxisC`,
    `torsionCirclePoint`.
  * Lemma 1 and Proposition 2 (Section 2): `tauPlus`, `tauMinus`, `torsionAngleRel`,
    `torsionIntervalSet`.
  * Section 3 wrapped addition `⊕` modulo `2π` represented in `(-π, π]`: `angleWrapAdd`,
    `angleShiftSet`.
-/

public section

namespace Papers.arxiv_2508_09143

open scoped RealInnerProductSpace Matrix

/-- Spherical shell `S(c, d) = {x ∈ ℝ³ | ‖x - c‖ ∈ d}` centered at `c` with distance set `d`
(Eq. (4), `2026_jogo.tex:232`). -/
def sphericalShell (c : EuclideanSpace ℝ (Fin 3)) (d : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x - c‖ ∈ d}

theorem sphericalShell_def (c : EuclideanSpace ℝ (Fin 3)) (d : Set ℝ) :
    sphericalShell c d = {x | ‖x - c‖ ∈ d} := by
  rfl

@[simp]
theorem mem_sphericalShell_iff (c x : EuclideanSpace ℝ (Fin 3)) (d : Set ℝ) :
    x ∈ sphericalShell c d ↔ ‖x - c‖ ∈ d := by
  rfl

theorem sphericalShell_singleton (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    sphericalShell c {r} = Metric.sphere c r := by
  ext x
  simp

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def eucCross (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y)

theorem eucCross_def (x y : EuclideanSpace ℝ (Fin 3)) :
    eucCross x y = WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y) := by
  rfl

@[simp]
theorem ofLp_eucCross (x y : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (eucCross x y) = WithLp.ofLp x ⨯₃ WithLp.ofLp y := by
  rfl

@[simp]
theorem eucCross_self (x : EuclideanSpace ℝ (Fin 3)) : eucCross x x = 0 := by
  ext i
  simp [eucCross_def]

theorem eucCross_anticomm (x y : EuclideanSpace ℝ (Fin 3)) :
    eucCross x y = -eucCross y x := by
  ext i
  have h := congr_fun (cross_anticomm (WithLp.ofLp x) (WithLp.ofLp y)) i
  simpa [eucCross_def] using neg_eq_iff_eq_neg.mp h

@[simp]
theorem eucCross_zero_left (y : EuclideanSpace ℝ (Fin 3)) : eucCross 0 y = 0 := by
  ext i; simp [eucCross_def]

@[simp]
theorem eucCross_zero_right (x : EuclideanSpace ℝ (Fin 3)) : eucCross x 0 = 0 := by
  ext i; simp [eucCross_def]

theorem eucCross_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    eucCross (c • x) y = c • eucCross x y := by
  ext i; simp [eucCross_def]

theorem eucCross_smul_right (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    eucCross x (c • y) = c • eucCross x y := by
  ext i; simp [eucCross_def]

theorem eucCross_add_left (x₁ x₂ y : EuclideanSpace ℝ (Fin 3)) :
    eucCross (x₁ + x₂) y = eucCross x₁ y + eucCross x₂ y := by
  ext i; simp [eucCross_def]

theorem eucCross_add_right (x y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    eucCross x (y₁ + y₂) = eucCross x y₁ + eucCross x y₂ := by
  ext i; simp [eucCross_def]

theorem eucCross_sub_left (x₁ x₂ y : EuclideanSpace ℝ (Fin 3)) :
    eucCross (x₁ - x₂) y = eucCross x₁ y - eucCross x₂ y := by
  ext i; simp [eucCross_def]

theorem eucCross_sub_right (x y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    eucCross x (y₁ - y₂) = eucCross x y₁ - eucCross x y₂ := by
  ext i; simp [eucCross_def]

/-- Axial projection parameter `λ(v, w, z) = (d_{z,v}² + d_{w,v}² - d_{z,w}²) / (2 d_{w,v})`
(Eq. (8), `2026_jogo.tex:263`). -/
noncomputable def axialProj (dwv dzv dzw : ℝ) : ℝ :=
  (dzv ^ 2 + dwv ^ 2 - dzw ^ 2) / (2 * dwv)

theorem axialProj_def (dwv dzv dzw : ℝ) :
    axialProj dwv dzv dzw = (dzv ^ 2 + dwv ^ 2 - dzw ^ 2) / (2 * dwv) := by
  rfl

/-- Radial distance parameter `ρ(v, w, z) = √(d_{z,v}² - λ(v, w, z)²)` from the axis `(x_v, x_w)`
(Eq. (8), `2026_jogo.tex:263`). -/
noncomputable def radialDist (dwv dzv dzw : ℝ) : ℝ :=
  Real.sqrt (dzv ^ 2 - axialProj dwv dzv dzw ^ 2)

theorem radialDist_def (dwv dzv dzw : ℝ) :
    radialDist dwv dzv dzw = Real.sqrt (dzv ^ 2 - axialProj dwv dzv dzw ^ 2) := by
  rfl

theorem radialDist_nonneg (dwv dzv dzw : ℝ) : 0 ≤ radialDist dwv dzv dzw :=
  Real.sqrt_nonneg _

/-- Distance parameter `p(u, v, w, z) = (λ(v,w,z) - λ(v,w,u))² + ρ(v,w,z)² + ρ(v,w,u)²`
(Eq. (8), `2026_jogo.tex:263`). -/
noncomputable def torsionParamP (dwv dvu dwu dzv dzw : ℝ) : ℝ :=
  (axialProj dwv dzv dzw - axialProj dwv dvu dwu) ^ 2 +
    radialDist dwv dzv dzw ^ 2 + radialDist dwv dvu dwu ^ 2

theorem torsionParamP_def (dwv dvu dwu dzv dzw : ℝ) :
    torsionParamP dwv dvu dwu dzv dzw =
      (axialProj dwv dzv dzw - axialProj dwv dvu dwu) ^ 2 +
        radialDist dwv dzv dzw ^ 2 + radialDist dwv dvu dwu ^ 2 := by
  rfl

/-- Distance parameter `q(u, v, w, z) = ρ(v, w, z) ρ(v, w, u)` (Eq. (8), `2026_jogo.tex:263`). -/
noncomputable def torsionParamQ (dwv dvu dwu dzv dzw : ℝ) : ℝ :=
  radialDist dwv dzv dzw * radialDist dwv dvu dwu

theorem torsionParamQ_def (dwv dvu dwu dzv dzw : ℝ) :
    torsionParamQ dwv dvu dwu dzv dzw = radialDist dwv dzv dzw * radialDist dwv dvu dwu := by
  rfl

/-- Cosine of the torsion angle expressed in terms of pairwise distances
`(p(u,v,w,z) - d_{z,u}²) / (2 q(u,v,w,z))` (Eq. (5), `2026_jogo.tex:257`). -/
noncomputable def torsionCosFromDist (dwv dvu dwu dzv dzw dzu : ℝ) : ℝ :=
  (torsionParamP dwv dvu dwu dzv dzw - dzu ^ 2) / (2 * torsionParamQ dwv dvu dwu dzv dzw)

theorem torsionCosFromDist_def (dwv dvu dwu dzv dzw dzu : ℝ) :
    torsionCosFromDist dwv dvu dwu dzv dzw dzu =
      (torsionParamP dwv dvu dwu dzv dzw - dzu ^ 2) /
        (2 * torsionParamQ dwv dvu dwu dzv dzw) := by
  rfl

/-- Unit axis vector `ê = (x_w - x_v) / ‖x_w - x_v‖` (Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def frameAxisE (xv xw : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖xw - xv‖⁻¹ • (xw - xv)

theorem frameAxisE_def (xv xw : EuclideanSpace ℝ (Fin 3)) :
    frameAxisE xv xw = ‖xw - xv‖⁻¹ • (xw - xv) := by
  rfl

/-- Unit reference direction `v̂ = (x_u - x_v) / ‖x_u - x_v‖` (Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def frameUnitV (xu xv : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖xu - xv‖⁻¹ • (xu - xv)

theorem frameUnitV_def (xu xv : EuclideanSpace ℝ (Fin 3)) :
    frameUnitV xu xv = ‖xu - xv‖⁻¹ • (xu - xv) := by
  rfl

/-- Unit plane normal `ẑ = (ê × v̂) / ‖ê × v̂‖` to `{x_u, x_v, x_w}`
(Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def frameNormalZ (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖eucCross (frameAxisE xv xw) (frameUnitV xu xv)‖⁻¹ •
    eucCross (frameAxisE xv xw) (frameUnitV xu xv)

theorem frameNormalZ_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    frameNormalZ xu xv xw =
      ‖eucCross (frameAxisE xv xw) (frameUnitV xu xv)‖⁻¹ •
        eucCross (frameAxisE xv xw) (frameUnitV xu xv) := by
  rfl

/-- Unit in-plane vector `ŷ = (ẑ × ê) / ‖ẑ × ê‖` orthogonal to `ê`
(Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def frameInPlaneY (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw)‖⁻¹ •
    eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw)

theorem frameInPlaneY_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    frameInPlaneY xu xv xw =
      ‖eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw)‖⁻¹ •
        eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw) := by
  rfl

/-- Circle center `a(v, w, z) = x_v + λ(v, w, z) ê` (Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def circleCenterA (xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  xv + axialProj ‖xw - xv‖ dzv dzw • frameAxisE xv xw

theorem circleCenterA_def (xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    circleCenterA xv xw dzv dzw = xv + axialProj ‖xw - xv‖ dzv dzw • frameAxisE xv xw := by
  rfl

/-- In-plane radial vector `b(u, v, w, z) = ρ(v, w, z) ŷ` (Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def circleAxisB (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  radialDist ‖xw - xv‖ dzv dzw • frameInPlaneY xu xv xw

theorem circleAxisB_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    circleAxisB xu xv xw dzv dzw = radialDist ‖xw - xv‖ dzv dzw • frameInPlaneY xu xv xw := by
  rfl

/-- Out-of-plane normal radial vector `c(u, v, w, z) = ρ(v, w, z) ẑ`
(Eq. (10), `2026_jogo.tex:287`). -/
noncomputable def circleAxisC (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  radialDist ‖xw - xv‖ dzv dzw • frameNormalZ xu xv xw

theorem circleAxisC_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    circleAxisC xu xv xw dzv dzw = radialDist ‖xw - xv‖ dzv dzw • frameNormalZ xu xv xw := by
  rfl

/-- Parametric circle map `^{(u,v,w)}x_z(τ) = a(v,w,z) + cos τ • b(u,v,w,z) + sin τ • c(u,v,w,z)`
(Eq. (9), `2026_jogo.tex:281`). -/
noncomputable def torsionCirclePoint (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  circleCenterA xv xw dzv dzw +
    Real.cos τ • circleAxisB xu xv xw dzv dzw +
    Real.sin τ • circleAxisC xu xv xw dzv dzw

theorem torsionCirclePoint_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw τ : ℝ) :
    torsionCirclePoint xu xv xw dzv dzw τ =
      circleCenterA xv xw dzv dzw +
        Real.cos τ • circleAxisB xu xv xw dzv dzw +
        Real.sin τ • circleAxisC xu xv xw dzv dzw := by
  rfl

/-- Positive torsion-angle branch `τ⁺(d) = arccos((p - d²) / (2q))`
(Lemma 1, `2026_jogo.tex:295-306`). -/
noncomputable def tauPlus (p q d : ℝ) : ℝ :=
  Real.arccos ((p - d ^ 2) / (2 * q))

theorem tauPlus_def (p q d : ℝ) :
    tauPlus p q d = Real.arccos ((p - d ^ 2) / (2 * q)) := by
  rfl

/-- Negative torsion-angle branch `τ⁻(d) = -arccos((p - d²) / (2q))`
(Lemma 1, `2026_jogo.tex:295-306`). -/
noncomputable def tauMinus (p q d : ℝ) : ℝ :=
  -Real.arccos ((p - d ^ 2) / (2 * q))

theorem tauMinus_def (p q d : ℝ) :
    tauMinus p q d = -Real.arccos ((p - d ^ 2) / (2 * q)) := by
  rfl

@[simp]
theorem tauMinus_eq_neg_tauPlus (p q d : ℝ) : tauMinus p q d = -tauPlus p q d := by
  rfl

/-- Two-valued distance-to-angle relation
`R_{u,v,w,z}(d) = ({τ⁻(d)} \ {-π}) ∪ {τ⁺(d)} ⊆ (-π, π]` on `[√(p - 2q), √(p + 2q)]`
(Proposition 2, `2026_jogo.tex:313-345`). -/
def torsionAngleRel (p q d : ℝ) : Set ℝ :=
  {t | d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) ∧
    ((t = tauMinus p q d ∧ t ≠ -Real.pi) ∨ t = tauPlus p q d)}

theorem torsionAngleRel_def (p q d : ℝ) :
    torsionAngleRel p q d =
      {t | d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) ∧
        ((t = tauMinus p q d ∧ t ≠ -Real.pi) ∨ t = tauPlus p q d)} := by
  rfl

@[simp]
theorem mem_torsionAngleRel_iff (p q d t : ℝ) :
    t ∈ torsionAngleRel p q d ↔
      d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) ∧
        ((t = tauMinus p q d ∧ t ≠ -Real.pi) ∨ t = tauPlus p q d) := by
  rfl

theorem torsionAngleRel_subset_Ioc (p q d : ℝ) :
    torsionAngleRel p q d ⊆ Set.Ioc (-Real.pi) Real.pi := by
  intro t ht
  rcases (mem_torsionAngleRel_iff p q d t).mp ht with ⟨_, ⟨rfl, hne⟩ | rfl⟩
  · rw [tauMinus_def] at hne ⊢
    have hle : -Real.pi ≤ -Real.arccos ((p - d ^ 2) / (2 * q)) := by
      linarith [Real.arccos_le_pi ((p - d ^ 2) / (2 * q))]
    exact ⟨lt_of_le_of_ne hle (Ne.symm hne),
      by linarith [Real.arccos_nonneg ((p - d ^ 2) / (2 * q)), Real.pi_pos]⟩
  · rw [tauPlus_def]
    exact ⟨by linarith [Real.arccos_nonneg ((p - d ^ 2) / (2 * q)), Real.pi_pos],
      Real.arccos_le_pi _⟩

/-- Relational image `𝒯_{u,v,w,z} = ⋃_{d ∈ d_{z,u}} R_{u,v,w,z}(d) ⊆ (-π, π]` of a distance set
`dSet` under `torsionAngleRel p q` (Proposition 2, `2026_jogo.tex:313-345`). -/
def torsionIntervalSet (p q : ℝ) (dSet : Set ℝ) : Set ℝ :=
  ⋃ d ∈ dSet, torsionAngleRel p q d

theorem torsionIntervalSet_def (p q : ℝ) (dSet : Set ℝ) :
    torsionIntervalSet p q dSet = ⋃ d ∈ dSet, torsionAngleRel p q d := by
  rfl

@[simp]
theorem mem_torsionIntervalSet_iff (p q : ℝ) (dSet : Set ℝ) (t : ℝ) :
    t ∈ torsionIntervalSet p q dSet ↔
      ∃ d ∈ dSet,
        d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)) ∧
          ((t = tauMinus p q d ∧ t ≠ -Real.pi) ∨ t = tauPlus p q d) := by
  constructor
  · intro ht
    rcases Set.mem_iUnion₂.mp ht with ⟨d, hd, htd⟩
    exact ⟨d, hd, (mem_torsionAngleRel_iff p q d t).mp htd⟩
  · rintro ⟨d, hd, htd⟩
    exact Set.mem_iUnion₂.mpr ⟨d, hd, (mem_torsionAngleRel_iff p q d t).mpr htd⟩

/-- Every angle in `torsionIntervalSet p q dSet` lies strictly in `(-π, π]`. -/
theorem torsionIntervalSet_subset_Ioc (p q : ℝ) (dSet : Set ℝ) :
    torsionIntervalSet p q dSet ⊆ Set.Ioc (-Real.pi) Real.pi := by
  intro t ht
  rcases Set.mem_iUnion₂.mp ht with ⟨d, _, htd⟩
  exact torsionAngleRel_subset_Ioc p q d htd

theorem neg_pi_notMem_torsionIntervalSet (p q : ℝ) (dSet : Set ℝ) :
    -Real.pi ∉ torsionIntervalSet p q dSet :=
  fun h ↦ lt_irrefl _ (torsionIntervalSet_subset_Ioc p q dSet h).1

/-- Signed torsion (dihedral) angle `φ_{u,v,w,z} ∈ (-π, π]` between the half-planes
`(x_v, x_w; x_u)` and `(x_v, x_w; x_z)` around the oriented axis `ê = (x_w - x_v) / ‖x_w - x_v‖`. -/
noncomputable def torsionAngle (xu xv xw xz : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 ≤ ⟪xz - xv, frameNormalZ xu xv xw⟫ then
    Real.arccos
      (⟪xz - xv, frameInPlaneY xu xv xw⟫ /
        Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
          ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2))
  else
    -Real.arccos
      (⟪xz - xv, frameInPlaneY xu xv xw⟫ /
        Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
          ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2))

theorem torsionAngle_def (xu xv xw xz : EuclideanSpace ℝ (Fin 3)) :
    torsionAngle xu xv xw xz =
      if 0 ≤ ⟪xz - xv, frameNormalZ xu xv xw⟫ then
        Real.arccos
          (⟪xz - xv, frameInPlaneY xu xv xw⟫ /
            Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
              ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2))
      else
        -Real.arccos
          (⟪xz - xv, frameInPlaneY xu xv xw⟫ /
            Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
              ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2)) := by
  rfl

/-- `torsionAngle` always lies in `(-π, π]`. -/
theorem torsionAngle_mem_Ioc (xu xv xw xz : EuclideanSpace ℝ (Fin 3)) :
    torsionAngle xu xv xw xz ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [torsionAngle_def]
  set yComp := ⟪xz - xv, frameInPlaneY xu xv xw⟫
  set zComp := ⟪xz - xv, frameNormalZ xu xv xw⟫
  set r := Real.sqrt (yComp ^ 2 + zComp ^ 2)
  split_ifs with hz
  · exact ⟨by linarith [Real.pi_pos, Real.arccos_nonneg (yComp / r)], Real.arccos_le_pi _⟩
  · push Not at hz
    have hrPos : 0 < r := by
      apply Real.sqrt_pos_of_pos
      nlinarith [sq_nonneg yComp]
    have hlt : -r < yComp := by
      have hsq : yComp ^ 2 < r ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [abs_lt.mp (sq_lt_sq.mp hsq)]
    have hgt : -1 < yComp / r := by
      rw [lt_div_iff₀ hrPos]
      linarith
    have harccosLt : Real.arccos (yComp / r) < Real.pi := by
      linarith [Real.arccos_eq_pi_div_two_sub_arcsin (yComp / r),
        Real.neg_pi_div_two_lt_arcsin.mpr hgt]
    exact ⟨by linarith, by linarith [Real.arccos_nonneg (yComp / r), Real.pi_pos]⟩

/-- Wrapped angular addition `a ⊕ b ∈ (-π, π]` (Section 3 of `2026_jogo.tex`), defined via the
canonical `(-π, π]` representative of `(a + b : Real.Angle)`. -/
noncomputable def angleWrapAdd (a b : ℝ) : ℝ :=
  ((a + b : ℝ) : Real.Angle).toReal

theorem angleWrapAdd_def (a b : ℝ) :
    angleWrapAdd a b = ((a + b : ℝ) : Real.Angle).toReal := by
  rfl

theorem angleWrapAdd_mem_Ioc (a b : ℝ) :
    angleWrapAdd a b ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.Angle.toReal_mem_Ioc _

@[simp]
theorem cos_angleWrapAdd (a b : ℝ) :
    Real.cos (angleWrapAdd a b) = Real.cos (a + b) := by
  rw [angleWrapAdd_def, ← Real.Angle.cos_coe, Real.Angle.coe_toReal, Real.Angle.cos_coe]

@[simp]
theorem sin_angleWrapAdd (a b : ℝ) :
    Real.sin (angleWrapAdd a b) = Real.sin (a + b) := by
  rw [angleWrapAdd_def, ← Real.Angle.sin_coe, Real.Angle.coe_toReal, Real.Angle.sin_coe]

/-- Pointwise angular shift `φ ⊕ 𝒯 = {φ ⊕ τ | τ ∈ 𝒯} ⊆ (-π, π]`
(Corollary 7, `2026_jogo.tex:667-693`). -/
def angleShiftSet (φ : ℝ) (T : Set ℝ) : Set ℝ :=
  {ω : ℝ | ∃ τ ∈ T, angleWrapAdd φ τ = ω}

theorem angleShiftSet_def (φ : ℝ) (T : Set ℝ) :
    angleShiftSet φ T = angleWrapAdd φ '' T := by
  rfl

@[simp]
theorem mem_angleShiftSet_iff (φ : ℝ) (T : Set ℝ) (ω : ℝ) :
    ω ∈ angleShiftSet φ T ↔ ∃ τ ∈ T, angleWrapAdd φ τ = ω := by
  rfl

theorem angleShiftSet_subset_Ioc (φ : ℝ) (T : Set ℝ) :
    angleShiftSet φ T ⊆ Set.Ioc (-Real.pi) Real.pi := by
  rintro _ ⟨τ, _, rfl⟩
  exact angleWrapAdd_mem_Ioc φ τ

end Papers.arxiv_2508_09143
