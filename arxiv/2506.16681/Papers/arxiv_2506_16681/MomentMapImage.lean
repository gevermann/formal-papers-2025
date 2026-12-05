module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "About the Bohr-Sommerfeld
   polytope and the multiplicative SU(2)-eigenvalue problem for the trinion", arXiv:2506.16681
   (v1, 29-Jan-2025-Trinion-Quantum-Horn.tex), https://arxiv.org/abs/2506.16681v1. Original paper
   copyright (c) 2025 Nathan Grieve, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2506_16681.TrinionRepSpace
import TauCeti.RepresentationTheory.Irreducible

/-!
# The Bohr–Sommerfeld Moment Tetrahedron and Multiplicative $\mathrm{SU}(2)$ Eigenvalues

This module formalizes the polyhedral geometry of the Bohr–Sommerfeld tetrahedron
$\Delta \subseteq [0, \pi]^3$, the Jeffrey–Weitsman parametrization of the trinion
$\mathrm{SU}(2)$-representation space $\mathcal{M}$, the homeomorphism between $\mathcal{M}$ and
$\Delta$ under the holonomy moment map, the solution of the three-factor multiplicative
$\mathrm{SU}(2)$-eigenvalue problem, and the characterization of reducible and irreducible
representations via the facets and interior of $\Delta$, from Nathan Grieve, *About the
Bohr-Sommerfeld polytope and the multiplicative $\mathrm{SU}(2)$-eigenvalue problem for the
trinion* (`arXiv:2506.16681v1`), proved under standard Lean axioms.

## Main declarations

* **Bohr–Sommerfeld tetrahedron and polyhedral geometry**:
  * `Trinion.bohrSommerfeldTetrahedron`, `Trinion.bohrSommerfeldTetrahedron_def`,
    `Trinion.mem_bohrSommerfeldTetrahedron_iff`,
    `Trinion.bohrSommerfeldTetrahedron_subset_cube`,
    `Trinion.mem_bohrSommerfeldTetrahedron_iff_abs_le_min`,
    `Trinion.cos_add_le_cos_and_cos_le_cos_sub_iff_mem_bohrSommerfeldTetrahedron`: the
    Bohr–Sommerfeld tetrahedron $\Delta \subseteq \mathbb{R}^3$, its inscription in $[0, \pi]^3$,
    its compact min/abs holonomy inequality, and its equivalence on $[0, \pi]^3$ with
    $\cos(\theta_1 + \theta_2) \le \cos\theta_3 \le \cos(\theta_1 - \theta_2)$.
  * `Trinion.vertexS`, `Trinion.vertexR`, `Trinion.vertexQ`, `Trinion.vertexP`,
    `Trinion.convex_bohrSommerfeldTetrahedron`,
    `Trinion.bohrSommerfeldTetrahedron_eq_convexHull`,
    `Trinion.isClosed_bohrSommerfeldTetrahedron`,
    `Trinion.isCompact_bohrSommerfeldTetrahedron`: the four vertices
    $S = (0,0,0)$, $R = (\pi,\pi,0)$, $Q = (0,\pi,\pi)$, $P = (\pi,0,\pi)$, convexity,
    convex-hull identity $\Delta = \mathrm{conv}\{S, R, Q, P\}$, closedness, and compactness.
  * `Trinion.mem_interior_bohrSommerfeldTetrahedron_iff`,
    `Trinion.pi_div_two_mem_interior_bohrSommerfeldTetrahedron`,
    `Trinion.notMem_interior_bohrSommerfeldTetrahedron_iff`: strict-inequality characterization of
    $\mathrm{int}(\Delta)$, interior witness $(\pi/2, \pi/2, \pi/2)$, and the four bounding facet
    hyperplane equations on $\Delta \setminus \mathrm{int}(\Delta)$.
* **Jeffrey–Weitsman parametrization and moment-map homeomorphism**:
  * `Trinion.jwMatrix`, `Trinion.trace_jwMatrix`, `Trinion.jwMatrix_mem_conjClass`,
    `Trinion.trace_conjRep_mul_jwMatrix`, `Trinion.conjRep_mul_jwMatrix_mem_conjClass_iff`,
    `Trinion.exists_conj_eq_conjRep_and_jwMatrix`: the explicit second-factor matrix
    $g_2(\theta_2, \beta) \in \mathrm{SU}(2)$, product trace identity, and simultaneous
    $\mathrm{SU}(2)$-conjugation normal form for pairs in $\mathrm{SU}(2) \times \mathrm{SU}(2)$.
  * `Trinion.momentMap_mem_bohrSommerfeldTetrahedron`, `Trinion.momentMap_injective`,
    `Trinion.range_momentMap`, `Trinion.momentMapEquivRange`, `Trinion.momentMapHomeomorph`,
    `Trinion.instT2SpaceRepSpace`: injectivity of $\theta : \mathcal{M} \to \mathbb{R}^3$,
    equality $\mathrm{range}(\theta) = \Delta$, bijection with the moment-map image, and
    topological homeomorphism $\mathcal{M} \simeq_{\mathrm{top}} \Delta$.
* **Multiplicative $\mathrm{SU}(2)$-eigenvalue problem for three conjugacy classes**:
  * `Trinion.su2_trinion_eigenvalue_iff`,
    `Trinion.su2_trinion_eigenvalue_iff_inequalities`: characterization of triples
    $(\theta_1, \theta_2, \theta_3) \in [0, \pi]^3$ admitting $A_i \in \mathrm{C}(\theta_i)$ with
    $A_1 A_2 A_3 = 1$ as membership in $\Delta$.
* **Reducible and irreducible representations on $\Delta$**:
  * `Trinion.trinionStdRep`, `Trinion.isIrreducible_trinionStdRep_smul_iff`,
    `Trinion.IsIrreducibleRep`, `Trinion.not_isIrreducible_trinionStdRep_iff_exists_smul_mem_torus`,
    `Trinion.isIrreducible_trinionStdRep_iff_not_commute`,
    `Trinion.coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_smul_eq`,
    `Trinion.eq_one_or_eq_conjRep_pi_of_isIrreducible_of_smul_eq`,
    `Trinion.mem_center_of_isIrreducible_of_smul_eq`: the standard $2$-dimensional complex
    representation of $\pi_1$ attached to $\rho : \pi_1 \to \mathrm{SU}(2)$, invariance of
    irreducibility under conjugation, equivalence of reducibility with simultaneous torus
    diagonalizability and commutativity of generator holonomies, and center-stabilizer rigidity
    $\{\pm 1\}$ for irreducible representations.
  * `Trinion.isIrreducibleRep_iff_momentMap_mem_interior`,
    `Trinion.not_isIrreducibleRep_iff_facet_eq`, `Trinion.quarterTurnRep`,
    `Trinion.exists_isIrreducibleRep_momentMap_eq_pi_div_two`: equivalence of irreducibility with
    membership in $\mathrm{int}(\Delta)$, facet characterization of reducible representations, and
    concrete irreducible representation witness at $(\pi/2, \pi/2, \pi/2)$.

## Source correspondence

Specification file: `29-Jan-2025-Trinion-Quantum-Horn.tex`
(`arXiv:2506.16681v1`).
* Section 1, Theorem 1.3 (, lines 286–323) and its proof in
  Section 2 (lines 421–445): `Trinion.su2_trinion_eigenvalue_iff` and
  `Trinion.su2_trinion_eigenvalue_iff_inequalities`.
* Section 2, Theorem 2.1 (, lines 376–400):
  `Trinion.momentMap_injective`, `Trinion.range_momentMap`, `Trinion.momentMapEquivRange`, and
  `Trinion.momentMapHomeomorph`.
* Section 3 (, lines 447–746): Bohr–Sommerfeld tetrahedron inequalities,
  min/abs holonomy inequality, inscription in $[0, \pi]^3$, vertices $S, R, Q, P$ and convex hull,
  bounding hyperplanes, Jeffrey–Weitsman parametrization and normal-form proof of surjectivity and
  injectivity, and Lemma 3.5 characterization (lines 476–494) of reducible representations via the
  complement of $\mathrm{int}(\Delta)$ and the four facet equations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16681

open scoped Matrix IsMulCommutative

namespace Trinion

/-! ### The Bohr–Sommerfeld tetrahedron $\Delta \subseteq \mathbb{R}^3$ and polyhedral geometry -/

/-- The Bohr–Sommerfeld tetrahedron $\Delta \subseteq \mathbb{R}^3$ cut out by the four affine
inequalities $\theta_0 - \theta_1 \le \theta_2$, $-\theta_0 + \theta_1 \le \theta_2$,
$\theta_2 \le \theta_0 + \theta_1$, and $\theta_2 \le 2\pi - (\theta_0 + \theta_1)$. -/
noncomputable def bohrSommerfeldTetrahedron : Set (Fin 3 → ℝ) :=
  {θ | θ 0 - θ 1 ≤ θ 2 ∧ -θ 0 + θ 1 ≤ θ 2 ∧ θ 2 ≤ θ 0 + θ 1 ∧
    θ 2 ≤ 2 * Real.pi - (θ 0 + θ 1)}

/-- Unfolding identity for `Trinion.bohrSommerfeldTetrahedron`. -/
theorem bohrSommerfeldTetrahedron_def :
    bohrSommerfeldTetrahedron =
      {θ | θ 0 - θ 1 ≤ θ 2 ∧ -θ 0 + θ 1 ≤ θ 2 ∧ θ 2 ≤ θ 0 + θ 1 ∧
        θ 2 ≤ 2 * Real.pi - (θ 0 + θ 1)} :=
  (rfl)

@[simp, grind =]
theorem mem_bohrSommerfeldTetrahedron_iff {θ : Fin 3 → ℝ} :
    θ ∈ bohrSommerfeldTetrahedron ↔
      θ 0 - θ 1 ≤ θ 2 ∧ -θ 0 + θ 1 ≤ θ 2 ∧ θ 2 ≤ θ 0 + θ 1 ∧
        θ 2 ≤ 2 * Real.pi - (θ 0 + θ 1) :=
  Iff.rfl

/-- Every point of the Bohr–Sommerfeld tetrahedron $\Delta$ has all three coordinates in
$[0, \pi]$. -/
theorem mem_Icc_of_mem_bohrSommerfeldTetrahedron {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bohrSommerfeldTetrahedron) (i : Fin 3) :
    θ i ∈ Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_bohrSommerfeldTetrahedron_iff.mp hθ
  fin_cases i
  · simp only [Fin.zero_eta]; exact ⟨by linarith, by linarith⟩
  · simp only [Fin.mk_one]; exact ⟨by linarith, by linarith⟩
  · simp only [Fin.reduceFinMk]; exact ⟨by linarith, by linarith⟩

/-- The Bohr–Sommerfeld tetrahedron $\Delta$ is inscribed in the cube $[0, \pi]^3$. -/
theorem bohrSommerfeldTetrahedron_subset_cube :
    bohrSommerfeldTetrahedron ⊆ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) Real.pi) :=
  fun _ hθ i _ ↦ mem_Icc_of_mem_bohrSommerfeldTetrahedron hθ i

/-- Equivalence between the four defining inequalities of $\Delta$ and the compact holonomy
inequality
$|\theta_0 - \theta_1| \le \theta_2 \le \min(\theta_0 + \theta_1, 2\pi - (\theta_0 + \theta_1))$. -/
theorem mem_bohrSommerfeldTetrahedron_iff_abs_le_min {θ : Fin 3 → ℝ} :
    θ ∈ bohrSommerfeldTetrahedron ↔
      |θ 0 - θ 1| ≤ θ 2 ∧ θ 2 ≤ min (θ 0 + θ 1) (2 * Real.pi - (θ 0 + θ 1)) := by
  rw [mem_bohrSommerfeldTetrahedron_iff, abs_le, le_min_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨by linarith, h1⟩, ⟨h3, h4⟩⟩,
    fun ⟨⟨h2, h1⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, by linarith, h3, h4⟩⟩

private lemma abs_sub_mem_Icc_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) (hy : y ∈ Set.Icc (0 : ℝ) Real.pi) :
    |x - y| ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩

private lemma min_add_two_pi_sub_mem_Icc_and_cos_eq {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) (hy : y ∈ Set.Icc (0 : ℝ) Real.pi) :
    min (x + y) (2 * Real.pi - (x + y)) ∈ Set.Icc (0 : ℝ) Real.pi ∧
      Real.cos (min (x + y) (2 * Real.pi - (x + y))) = Real.cos (x + y) := by
  rcases le_or_gt (x + y) Real.pi with hle | hgt
  · rw [min_eq_left (by linarith)]
    exact ⟨⟨by linarith [hx.1, hy.1], hle⟩, rfl⟩
  · rw [min_eq_right (by linarith)]
    exact ⟨⟨by linarith [hx.2, hy.2], by linarith⟩, Real.cos_two_pi_sub (x + y)⟩

/-- On the cube $[0, \pi]^3$, the cosine double inequality
$\cos(\theta_0 + \theta_1) \le \cos\theta_2 \le \cos(\theta_0 - \theta_1)$ is equivalent to
membership in the Bohr–Sommerfeld tetrahedron $\Delta$. -/
theorem cos_add_le_cos_and_cos_le_cos_sub_iff_mem_bohrSommerfeldTetrahedron {θ : Fin 3 → ℝ}
    (hθ : ∀ i : Fin 3, θ i ∈ Set.Icc (0 : ℝ) Real.pi) :
    (Real.cos (θ 0 + θ 1) ≤ Real.cos (θ 2) ∧ Real.cos (θ 2) ≤ Real.cos (θ 0 - θ 1)) ↔
      θ ∈ bohrSommerfeldTetrahedron := by
  have habs := abs_sub_mem_Icc_of_mem_Icc (hθ 0) (hθ 1)
  obtain ⟨hminIcc, hcosMin⟩ := min_add_two_pi_sub_mem_Icc_and_cos_eq (hθ 0) (hθ 1)
  rw [mem_bohrSommerfeldTetrahedron_iff_abs_le_min, ← hcosMin, ← Real.cos_abs (θ 0 - θ 1),
    Real.strictAntiOn_cos.le_iff_ge hminIcc (hθ 2),
    Real.strictAntiOn_cos.le_iff_ge (hθ 2) habs, and_comm]

/-- The vertex $S = (0, 0, 0)$ of the Bohr–Sommerfeld tetrahedron $\Delta$. -/
def vertexS : Fin 3 → ℝ := ![0, 0, 0]

/-- Unfolding identity for `Trinion.vertexS`. -/
theorem vertexS_def : vertexS = ![0, 0, 0] := (rfl)

@[simp, grind =] theorem vertexS_zero : vertexS 0 = 0 := (rfl)
@[simp, grind =] theorem vertexS_one : vertexS 1 = 0 := (rfl)
@[simp, grind =] theorem vertexS_two : vertexS 2 = 0 := (rfl)

/-- The vertex $R = (\pi, \pi, 0)$ of the Bohr–Sommerfeld tetrahedron $\Delta$. -/
noncomputable def vertexR : Fin 3 → ℝ := ![Real.pi, Real.pi, 0]

/-- Unfolding identity for `Trinion.vertexR`. -/
theorem vertexR_def : vertexR = ![Real.pi, Real.pi, 0] := (rfl)

@[simp, grind =] theorem vertexR_zero : vertexR 0 = Real.pi := (rfl)
@[simp, grind =] theorem vertexR_one : vertexR 1 = Real.pi := (rfl)
@[simp, grind =] theorem vertexR_two : vertexR 2 = 0 := (rfl)

/-- The vertex $Q = (0, \pi, \pi)$ of the Bohr–Sommerfeld tetrahedron $\Delta$. -/
noncomputable def vertexQ : Fin 3 → ℝ := ![0, Real.pi, Real.pi]

/-- Unfolding identity for `Trinion.vertexQ`. -/
theorem vertexQ_def : vertexQ = ![0, Real.pi, Real.pi] := (rfl)

@[simp, grind =] theorem vertexQ_zero : vertexQ 0 = 0 := (rfl)
@[simp, grind =] theorem vertexQ_one : vertexQ 1 = Real.pi := (rfl)
@[simp, grind =] theorem vertexQ_two : vertexQ 2 = Real.pi := (rfl)

/-- The vertex $P = (\pi, 0, \pi)$ of the Bohr–Sommerfeld tetrahedron $\Delta$. -/
noncomputable def vertexP : Fin 3 → ℝ := ![Real.pi, 0, Real.pi]

/-- Unfolding identity for `Trinion.vertexP`. -/
theorem vertexP_def : vertexP = ![Real.pi, 0, Real.pi] := (rfl)

@[simp, grind =] theorem vertexP_zero : vertexP 0 = Real.pi := (rfl)
@[simp, grind =] theorem vertexP_one : vertexP 1 = 0 := (rfl)
@[simp, grind =] theorem vertexP_two : vertexP 2 = Real.pi := (rfl)

/-- The vertex $S = (0, 0, 0)$ belongs to $\Delta$. -/
theorem vertexS_mem_bohrSommerfeldTetrahedron : vertexS ∈ bohrSommerfeldTetrahedron := by
  simp [Real.pi_nonneg]

/-- The vertex $R = (\pi, \pi, 0)$ belongs to $\Delta$. -/
theorem vertexR_mem_bohrSommerfeldTetrahedron : vertexR ∈ bohrSommerfeldTetrahedron := by
  rw [mem_bohrSommerfeldTetrahedron_iff, vertexR_zero, vertexR_one, vertexR_two]
  have hpi := Real.pi_nonneg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The vertex $Q = (0, \pi, \pi)$ belongs to $\Delta$. -/
theorem vertexQ_mem_bohrSommerfeldTetrahedron : vertexQ ∈ bohrSommerfeldTetrahedron := by
  rw [mem_bohrSommerfeldTetrahedron_iff, vertexQ_zero, vertexQ_one, vertexQ_two]
  have hpi := Real.pi_nonneg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The vertex $P = (\pi, 0, \pi)$ belongs to $\Delta$. -/
theorem vertexP_mem_bohrSommerfeldTetrahedron : vertexP ∈ bohrSommerfeldTetrahedron := by
  rw [mem_bohrSommerfeldTetrahedron_iff, vertexP_zero, vertexP_one, vertexP_two]
  have hpi := Real.pi_nonneg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The Bohr–Sommerfeld tetrahedron $\Delta$ is nonempty. -/
theorem bohrSommerfeldTetrahedron_nonempty : bohrSommerfeldTetrahedron.Nonempty :=
  ⟨vertexS, vertexS_mem_bohrSommerfeldTetrahedron⟩

/-- The Bohr–Sommerfeld tetrahedron $\Delta \subseteq \mathbb{R}^3$ is convex. -/
theorem convex_bohrSommerfeldTetrahedron : Convex ℝ bohrSommerfeldTetrahedron := by
  rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
  rw [mem_bohrSommerfeldTetrahedron_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h4 := add_le_add (mul_le_mul_of_nonneg_left hx4 ha) (mul_le_mul_of_nonneg_left hy4 hb)
  have hring : a * (2 * Real.pi - (x 0 + x 1)) + b * (2 * Real.pi - (y 0 + y 1)) =
      (a + b) * (2 * Real.pi) - (a * x 0 + b * y 0 + (a * x 1 + b * y 1)) := by ring
  rw [hring, hab, one_mul] at h4
  exact h4

/-- The Bohr–Sommerfeld tetrahedron $\Delta$ equals the convex hull of its four vertices
$S = (0, 0, 0)$, $R = (\pi, \pi, 0)$, $Q = (0, \pi, \pi)$, and $P = (\pi, 0, \pi)$. -/
theorem bohrSommerfeldTetrahedron_eq_convexHull :
    bohrSommerfeldTetrahedron =
      convexHull ℝ ({vertexS, vertexR, vertexQ, vertexP} : Set (Fin 3 → ℝ)) := by
  refine Set.Subset.antisymm (fun θ hθ ↦ ?_) (convexHull_min ?_ convex_bohrSommerfeldTetrahedron)
  · obtain ⟨h1, h2, h3, h4⟩ := mem_bohrSommerfeldTetrahedron_iff.mp hθ
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    let w : Fin 4 → ℝ :=
      ![1 - (θ 0 + θ 1 + θ 2) / (2 * Real.pi), (θ 0 + θ 1 - θ 2) / (2 * Real.pi),
        (-θ 0 + θ 1 + θ 2) / (2 * Real.pi), (θ 0 - θ 1 + θ 2) / (2 * Real.pi)]
    let z : Fin 4 → Fin 3 → ℝ := ![vertexS, vertexR, vertexQ, vertexP]
    refine mem_convexHull_of_exists_fintype w z (fun i ↦ ?_) ?_ (fun i ↦ ?_) ?_
    · fin_cases i
      · dsimp [w]; rw [sub_nonneg, div_le_one h2pi_pos]; linarith
      · exact div_nonneg (by linarith) h2pi_pos.le
      · exact div_nonneg (by linarith) h2pi_pos.le
      · exact div_nonneg (by linarith) h2pi_pos.le
    · simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hpi_ne]; ring
    · fin_cases i <;> simp [z]
    · ext j
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, z,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fin_cases j
      · simp only [Fin.zero_eta, vertexS_zero, vertexR_zero, vertexQ_zero, vertexP_zero]
        field_simp [hpi_ne]; ring
      · simp only [Fin.mk_one, vertexS_one, vertexR_one, vertexQ_one, vertexP_one]
        field_simp [hpi_ne]; ring
      · simp only [Fin.reduceFinMk, vertexS_two, vertexR_two, vertexQ_two, vertexP_two]
        field_simp [hpi_ne]; ring
  · rintro v (rfl | rfl | rfl | rfl)
    · exact vertexS_mem_bohrSommerfeldTetrahedron
    · exact vertexR_mem_bohrSommerfeldTetrahedron
    · exact vertexQ_mem_bohrSommerfeldTetrahedron
    · exact vertexP_mem_bohrSommerfeldTetrahedron

/-- The Bohr–Sommerfeld tetrahedron $\Delta$ is closed in $\mathbb{R}^3$. -/
theorem isClosed_bohrSommerfeldTetrahedron : IsClosed bohrSommerfeldTetrahedron := by
  have hc0 : Continuous (fun θ : Fin 3 → ℝ ↦ θ 0) := continuous_apply 0
  have hc1 : Continuous (fun θ : Fin 3 → ℝ ↦ θ 1) := continuous_apply 1
  have hc2 : Continuous (fun θ : Fin 3 → ℝ ↦ θ 2) := continuous_apply 2
  exact IsClosed.inter (isClosed_le (hc0.sub hc1) hc2)
    (IsClosed.inter (isClosed_le (hc0.neg.add hc1) hc2)
      (IsClosed.inter (isClosed_le hc2 (hc0.add hc1))
        (isClosed_le hc2 (continuous_const.sub (hc0.add hc1)))))

/-- The Bohr–Sommerfeld tetrahedron $\Delta$ is compact in $\mathbb{R}^3$. -/
theorem isCompact_bohrSommerfeldTetrahedron : IsCompact bohrSommerfeldTetrahedron :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    isClosed_bohrSommerfeldTetrahedron bohrSommerfeldTetrahedron_subset_cube

/-- Compactness of `Trinion.bohrSommerfeldTetrahedron` with the subspace topology. -/
instance instCompactSpaceBohrSommerfeldTetrahedron : CompactSpace bohrSommerfeldTetrahedron :=
  isCompact_iff_compactSpace.mp isCompact_bohrSommerfeldTetrahedron

private lemma add_perturbation_mem_ball {θ v : Fin 3 → ℝ} {ε : ℝ}
    (hv : ∀ i : Fin 3, |v i| < ε) (hε : 0 < ε) : θ + v ∈ Metric.ball θ ε := by
  rw [Metric.mem_ball, dist_self_add_left, pi_norm_lt_iff hε]
  simpa only [Real.norm_eq_abs] using hv

/-- A point $\theta \in \mathbb{R}^3$ belongs to the topological interior of the Bohr–Sommerfeld
tetrahedron $\Delta$ if and only if all four defining affine inequalities hold strictly. -/
theorem mem_interior_bohrSommerfeldTetrahedron_iff {θ : Fin 3 → ℝ} :
    θ ∈ interior bohrSommerfeldTetrahedron ↔
      θ 0 - θ 1 < θ 2 ∧ -θ 0 + θ 1 < θ 2 ∧ θ 2 < θ 0 + θ 1 ∧
        θ 2 < 2 * Real.pi - (θ 0 + θ 1) := by
  constructor
  · intro hθ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ)
    have hδ_pos : 0 < ε / 2 := half_pos hε
    have hδ_lt : ε / 2 < ε := half_lt_self hε
    have hp0 : θ + ![ε / 2, 0, 0] ∈ bohrSommerfeldTetrahedron :=
      hball (add_perturbation_mem_ball
        (fun i ↦ by fin_cases i <;> simp [abs_of_pos hδ_pos, hδ_lt, hε]) hε)
    have hp1 : θ + ![0, ε / 2, 0] ∈ bohrSommerfeldTetrahedron :=
      hball (add_perturbation_mem_ball
        (fun i ↦ by fin_cases i <;> simp [abs_of_pos hδ_pos, hδ_lt, hε]) hε)
    have hp2 : θ + ![0, 0, ε / 2] ∈ bohrSommerfeldTetrahedron :=
      hball (add_perturbation_mem_ball
        (fun i ↦ by fin_cases i <;> simp [abs_of_pos hδ_pos, hδ_lt, hε]) hε)
    rw [mem_bohrSommerfeldTetrahedron_iff] at hp0 hp1 hp2
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_zero] at hp0 hp1 hp2
    exact ⟨by linarith [hp0.1], by linarith [hp1.2.1], by linarith [hp2.2.2.1],
      by linarith [hp0.2.2.2]⟩
  · intro hstrict
    let U : Set (Fin 3 → ℝ) :=
      {φ | φ 0 - φ 1 < φ 2 ∧ -φ 0 + φ 1 < φ 2 ∧ φ 2 < φ 0 + φ 1 ∧
        φ 2 < 2 * Real.pi - (φ 0 + φ 1)}
    have hc0 : Continuous (fun φ : Fin 3 → ℝ ↦ φ 0) := continuous_apply 0
    have hc1 : Continuous (fun φ : Fin 3 → ℝ ↦ φ 1) := continuous_apply 1
    have hc2 : Continuous (fun φ : Fin 3 → ℝ ↦ φ 2) := continuous_apply 2
    have hU_open : IsOpen U :=
      IsOpen.inter (isOpen_lt (hc0.sub hc1) hc2)
        (IsOpen.inter (isOpen_lt (hc0.neg.add hc1) hc2)
          (IsOpen.inter (isOpen_lt hc2 (hc0.add hc1))
            (isOpen_lt hc2 (continuous_const.sub (hc0.add hc1)))))
    have hU_sub : U ⊆ bohrSommerfeldTetrahedron :=
      fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
    exact interior_maximal hU_sub hU_open hstrict

/-- The central point $(\pi/2, \pi/2, \pi/2)$ lies in the topological interior of the
Bohr–Sommerfeld tetrahedron $\Delta$. -/
theorem pi_div_two_mem_interior_bohrSommerfeldTetrahedron :
    (![Real.pi / 2, Real.pi / 2, Real.pi / 2] : Fin 3 → ℝ) ∈
      interior bohrSommerfeldTetrahedron := by
  rw [mem_interior_bohrSommerfeldTetrahedron_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The topological interior of the Bohr–Sommerfeld tetrahedron $\Delta$ is nonempty. -/
theorem interior_bohrSommerfeldTetrahedron_nonempty :
    (interior bohrSommerfeldTetrahedron).Nonempty :=
  ⟨![Real.pi / 2, Real.pi / 2, Real.pi / 2], pi_div_two_mem_interior_bohrSommerfeldTetrahedron⟩

/-- A point $\theta \in \Delta$ fails to lie in $\mathrm{int}(\Delta)$ if and only if it satisfies
at least one of the four bounding facet hyperplane equations
$\theta_0 + \theta_1 - \theta_2 = 0$, $\theta_1 + \theta_2 - \theta_0 = 0$,
$\theta_2 + \theta_0 - \theta_1 = 0$, or $\theta_0 + \theta_1 + \theta_2 = 2\pi$. -/
theorem notMem_interior_bohrSommerfeldTetrahedron_iff {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bohrSommerfeldTetrahedron) :
    θ ∉ interior bohrSommerfeldTetrahedron ↔
      θ 0 + θ 1 - θ 2 = 0 ∨ θ 1 + θ 2 - θ 0 = 0 ∨ θ 2 + θ 0 - θ 1 = 0 ∨
        θ 0 + θ 1 + θ 2 = 2 * Real.pi := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_bohrSommerfeldTetrahedron_iff.mp hθ
  rw [mem_interior_bohrSommerfeldTetrahedron_iff]
  constructor
  · intro hnot
    push Not at hnot
    by_cases hc1 : θ 0 - θ 1 < θ 2
    · by_cases hc2 : -θ 0 + θ 1 < θ 2
      · by_cases hc3 : θ 2 < θ 0 + θ 1
        · have hc4 := hnot hc1 hc2 hc3
          exact Or.inr (Or.inr (Or.inr (by linarith)))
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (heq | heq | heq | heq) ⟨hs1, hs2, hs3, hs4⟩ <;> linarith

/-! ### Matrix structure of $\mathrm{SU}(2)$ and the Jeffrey–Weitsman parametrization -/

private lemma su2_apply_one_one_eq_star (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  have h := congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate g) 0) 0
  simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] using h.symm

private lemma su2_apply_one_zero_eq_neg_star (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have h := congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate g) 0) 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] at h
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  simpa [Complex.star_def] using congrArg star h

private lemma su2_ext_zero_row {g h : TauCeti.SU2}
    (h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :
    g = h := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact h00
  · exact h01
  · rw [su2_apply_one_zero_eq_neg_star, su2_apply_one_zero_eq_neg_star, h01]
  · rw [su2_apply_one_one_eq_star, su2_apply_one_one_eq_star, h00]

private lemma su2_normSq_add_normSq_eq_one (g : TauCeti.SU2) :
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [Matrix.det_fin_two, su2_apply_one_one_eq_star, su2_apply_one_zero_eq_neg_star] at hdet
  simpa [Complex.star_def, Complex.mul_conj, sub_neg_eq_add] using congrArg Complex.re hdet

private lemma su2_zero_zero_re_eq_cos_su2Angle (g : TauCeti.SU2) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = Real.cos (su2Angle g) := by
  have htr : ((g : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
    rw [Matrix.trace_fin_two, su2_apply_one_one_eq_star, Complex.star_def]
    simp [two_mul]
  rw [cos_su2Angle, htr]
  ring

private noncomputable def su2OfEntries (z w : ℂ) (h : z * star z + w * star w = 1) :
    TauCeti.SU2 :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => z
      | 0, 1 => w
      | 1, 0 => -star w
      | 1, 1 => star z, by
    rw [mem_specialUnitaryGroup_iff_mul_conjTranspose]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply_eq]
        exact h
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
        simp only [Matrix.of_apply, Matrix.conjTranspose_apply, star_neg, star_star]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
        simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply_eq, star_neg, star_star]
        linear_combination h
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      linear_combination h⟩

private lemma jwEntries_unit (θ₂ β : ℝ) :
    ((Real.cos θ₂ : ℂ) + Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ)) *
        star ((Real.cos θ₂ : ℂ) + Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ)) +
      ((Real.sin θ₂ * Real.sin β : ℝ) : ℂ) * star ((Real.sin θ₂ * Real.sin β : ℝ) : ℂ) = 1 := by
  set c₂ : ℝ := Real.cos θ₂
  set s₂ : ℝ := Real.sin θ₂
  set cβ : ℝ := Real.cos β
  set sβ : ℝ := Real.sin β
  have h1 : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  have h2 : cβ ^ 2 + sβ ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  have hreal : c₂ ^ 2 + s₂ ^ 2 * (cβ ^ 2 + sβ ^ 2) = 1 := by rw [h2, mul_one, h1]
  have hcast : ((c₂ ^ 2 + s₂ ^ 2 * (cβ ^ 2 + sβ ^ 2) : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast at hcast ⊢
  calc
    ((c₂ : ℂ) + Complex.I * (s₂ * cβ)) * (c₂ + -Complex.I * (s₂ * cβ)) +
        s₂ * sβ * (s₂ * sβ) =
      (c₂ : ℂ) ^ 2 - Complex.I ^ 2 * ((s₂ : ℂ) ^ 2 * cβ ^ 2) + (s₂ : ℂ) ^ 2 * sβ ^ 2 := by ring
    _ = (c₂ : ℂ) ^ 2 + (s₂ : ℂ) ^ 2 * (cβ ^ 2 + sβ ^ 2) := by rw [Complex.I_sq]; ring
    _ = 1 := hcast

/-- The Jeffrey–Weitsman second-factor matrix in $\mathrm{SU}(2)$ with entries
$(\cos\theta_2 + i\sin\theta_2\cos\beta,\; \sin\theta_2\sin\beta;\;
-\sin\theta_2\sin\beta,\; \cos\theta_2 - i\sin\theta_2\cos\beta)$. -/
noncomputable def jwMatrix (θ₂ β : ℝ) : TauCeti.SU2 :=
  su2OfEntries ((Real.cos θ₂ : ℂ) + Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ))
    ((Real.sin θ₂ * Real.sin β : ℝ) : ℂ) (jwEntries_unit θ₂ β)

/-- Unfolding identity for `Trinion.jwMatrix` on underlying matrices. -/
theorem coe_jwMatrix_def (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (Real.cos θ₂ : ℂ) + Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ)
        | 0, 1 => ((Real.sin θ₂ * Real.sin β : ℝ) : ℂ)
        | 1, 0 => -((Real.sin θ₂ * Real.sin β : ℝ) : ℂ)
        | 1, 1 => (Real.cos θ₂ : ℂ) - Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, jwMatrix, su2OfEntries,
    Matrix.of_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, ← sub_eq_add_neg]

@[simp, grind =]
theorem jwMatrix_apply_zero_zero (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (Real.cos θ₂ : ℂ) + Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ) := by
  rw [coe_jwMatrix_def]; rfl

@[simp, grind =]
theorem jwMatrix_apply_zero_one (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = ((Real.sin θ₂ * Real.sin β : ℝ) : ℂ) := by
  rw [coe_jwMatrix_def]; rfl

@[simp, grind =]
theorem jwMatrix_apply_one_zero (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -((Real.sin θ₂ * Real.sin β : ℝ) : ℂ) := by
  rw [coe_jwMatrix_def]; rfl

@[simp, grind =]
theorem jwMatrix_apply_one_one (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      (Real.cos θ₂ : ℂ) - Complex.I * ((Real.sin θ₂ * Real.cos β : ℝ) : ℂ) := by
  rw [coe_jwMatrix_def]; rfl

/-- The trace of `jwMatrix θ₂ β` equals $2\cos\theta_2$. -/
@[simp, grind =]
theorem trace_jwMatrix (θ₂ β : ℝ) :
    (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos θ₂ : ℂ) := by
  rw [Matrix.trace_fin_two, jwMatrix_apply_zero_zero, jwMatrix_apply_one_one]; ring

/-- For every $\theta_2, \beta \in \mathbb{R}$, `jwMatrix θ₂ β` lies in the conjugacy class
$\mathrm{C}(\theta_2)$. -/
theorem jwMatrix_mem_conjClass (θ₂ β : ℝ) : jwMatrix θ₂ β ∈ conjClass θ₂ :=
  mem_conjClass_iff_trace_eq.mpr (trace_jwMatrix θ₂ β)

@[simp, grind =]
theorem su2Angle_jwMatrix {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi) (β : ℝ) :
    su2Angle (jwMatrix θ₂ β) = θ₂ :=
  (mem_conjClass_iff_su2Angle_eq hθ₂).mp (jwMatrix_mem_conjClass θ₂ β)

/-- The trace of the product $C(\theta_1) \cdot g_2(\theta_2, \beta)$ in $\mathrm{SU}(2)$ equals
$2(\cos\theta_1\cos\theta_2 - \sin\theta_1\sin\theta_2\cos\beta)$. -/
theorem trace_conjRep_mul_jwMatrix (θ₁ θ₂ β : ℝ) :
    ((conjRep θ₁ * jwMatrix θ₂ β : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      2 * ((Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * Real.cos β : ℝ) : ℂ) := by
  rw [Submonoid.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, conjRep_apply_zero_zero, conjRep_apply_zero_one,
    conjRep_apply_one_zero, conjRep_apply_one_one, jwMatrix_apply_zero_zero,
    jwMatrix_apply_one_one]
  set c₁ : ℝ := Real.cos θ₁; set s₁ : ℝ := Real.sin θ₁
  set c₂ : ℝ := Real.cos θ₂; set s₂ : ℝ := Real.sin θ₂
  set cβ : ℝ := Real.cos β
  push_cast
  calc
    ((c₁ : ℂ) + Complex.I * s₁) * (c₂ + Complex.I * (s₂ * cβ)) +
        0 * (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
        (0 * (jwMatrix θ₂ β : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
          ((c₁ : ℂ) - Complex.I * s₁) * (c₂ - Complex.I * (s₂ * cβ))) =
      2 * ((c₁ : ℂ) * c₂ + Complex.I ^ 2 * (s₁ * s₂ * cβ)) := by ring
    _ = 2 * ((c₁ : ℂ) * c₂ - s₁ * s₂ * cβ) := by rw [Complex.I_sq]; ring

/-- Cosine of the conjugacy angle of $C(\theta_1) \cdot g_2(\theta_2, \beta)$. -/
theorem cos_su2Angle_conjRep_mul_jwMatrix (θ₁ θ₂ β : ℝ) :
    Real.cos (su2Angle (conjRep θ₁ * jwMatrix θ₂ β)) =
      Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * Real.cos β := by
  rw [cos_su2Angle, trace_conjRep_mul_jwMatrix]
  set r : ℝ := Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * Real.cos β
  rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

/-- The product $C(\theta_1) \cdot g_2(\theta_2, \beta)$ belongs to $\mathrm{C}(\theta_3)$ if and
only if $\cos\theta_1\cos\theta_2 - \sin\theta_1\sin\theta_2\cos\beta = \cos\theta_3$. -/
theorem conjRep_mul_jwMatrix_mem_conjClass_iff (θ₁ θ₂ β θ₃ : ℝ) :
    conjRep θ₁ * jwMatrix θ₂ β ∈ conjClass θ₃ ↔
      Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * Real.cos β = Real.cos θ₃ := by
  rw [mem_conjClass_iff_trace_eq, trace_conjRep_mul_jwMatrix]
  refine ⟨fun h ↦ Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h),
    fun h ↦ by rw [h]⟩

/-! ### Simultaneous $\mathrm{SU}(2)$-conjugation normal form -/

private lemma conjRep_conj_apply_zero_one (φ : ℝ) (h : TauCeti.SU2) :
    ((conjRep φ * h * (conjRep φ)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      Complex.exp ((2 * φ : ℝ) * Complex.I) * (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  rw [← conjRep_neg, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [conjRep_apply_zero_zero, conjRep_apply_zero_one, conjRep_apply_one_one,
    Real.cos_neg, Real.sin_neg, zero_mul, add_zero]
  have hexp1 : (Real.cos φ : ℂ) + Complex.I * Real.sin φ = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp2 : (Real.cos φ : ℂ) - Complex.I * ((-Real.sin φ : ℝ) : ℂ) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hexp1, hexp2]
  have hexp_sq : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * hexp_sq

private lemma exists_angle_exp_two_mul_eq_norm (w : ℂ) :
    ∃ φ : ℝ, Complex.exp ((2 * φ : ℝ) * Complex.I) * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    let z : Circle := ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)])⟩
    obtain ⟨ψ, hψ⟩ := Circle.exp_surjective z⁻¹
    refine ⟨ψ / 2, ?_⟩
    have hcoe : Complex.exp ((ψ : ℂ) * Complex.I) = ((z⁻¹ : Circle) : ℂ) := by
      simpa [Circle.coe_exp] using congrArg (fun c : Circle ↦ (c : ℂ)) hψ
    have h2 : ((2 * (ψ / 2) : ℝ) : ℂ) * Complex.I = (ψ : ℂ) * Complex.I := by push_cast; ring
    rw [h2, hcoe, Circle.coe_inv]
    change (w / (‖w‖ : ℂ))⁻¹ * w = (‖w‖ : ℂ)
    field_simp [hw, hnorm_ne]

/-- Every pair $(g_1, g_2) \in \mathrm{SU}(2) \times \mathrm{SU}(2)$ is simultaneously
$\mathrm{SU}(2)$-conjugate to $(C(\theta_1), g_2(\theta_2, \beta))$ for some $\beta \in [0, \pi]$,
where $\theta_i = \mathrm{su2Angle}(g_i)$ and $\sin\theta_2 \sin\beta \ge 0$. -/
theorem exists_conj_eq_conjRep_and_jwMatrix (g₁ g₂ : TauCeti.SU2) :
    ∃ u : TauCeti.SU2, ∃ β ∈ Set.Icc (0 : ℝ) Real.pi,
      u * g₁ * u⁻¹ = conjRep (su2Angle g₁) ∧
        u * g₂ * u⁻¹ = jwMatrix (su2Angle g₂) β ∧
        0 ≤ Real.sin (su2Angle g₂) * Real.sin β := by
  obtain ⟨u₁, hu₁⟩ := isConj_iff.mp (mem_conjClass_iff.mp (mem_conjClass_su2Angle g₁))
  let h₂ : TauCeti.SU2 := u₁ * g₂ * u₁⁻¹
  obtain ⟨φ, hφ⟩ := exists_angle_exp_two_mul_eq_norm ((h₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  let u : TauCeti.SU2 := conjRep φ * u₁
  let k₂ : TauCeti.SU2 := conjRep φ * h₂ * (conjRep φ)⁻¹
  have hu_g₁ : u * g₁ * u⁻¹ = conjRep (su2Angle g₁) := by
    have hassoc : u * g₁ * u⁻¹ = conjRep φ * (u₁ * g₁ * u₁⁻¹) * (conjRep φ)⁻¹ := by
      dsimp only [u]; group
    rw [hassoc, hu₁, ← conjRep_neg, ← conjRep_add, ← conjRep_add]
    congr 1; ring
  have hu_g₂ : u * g₂ * u⁻¹ = k₂ := by
    dsimp only [u, k₂, h₂]; group
  have hk₂_angle : su2Angle k₂ = su2Angle g₂ := by rw [← hu_g₂, su2Angle_conj]
  have hk₂_01 : (k₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (‖(h₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ : ℂ) := by
    rw [conjRep_conj_apply_zero_one, hφ]
  have hk₂_re : ((k₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = Real.cos (su2Angle g₂) := by
    rw [su2_zero_zero_re_eq_cos_su2Angle, hk₂_angle]
  set r : ℝ := ‖(h₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖
  set y : ℝ := ((k₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hpyth : y ^ 2 + r ^ 2 = Real.sin (su2Angle g₂) ^ 2 := by
    have hnorm := su2_normSq_add_normSq_eq_one k₂
    rw [Complex.normSq_apply, hk₂_re, hk₂_01, Complex.normSq_ofReal] at hnorm
    nlinarith [Real.cos_sq_add_sin_sq (su2Angle g₂)]
  have hsin_nonneg : 0 ≤ Real.sin (su2Angle g₂) :=
    Real.sin_nonneg_of_mem_Icc (su2Angle_mem_Icc g₂)
  rcases eq_or_lt_of_le hsin_nonneg with hsin0 | hsin_pos
  · have hy0 : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg r, hsin0]
    have hr0 : r = 0 := by nlinarith [sq_nonneg y, sq_nonneg r, hsin0]
    refine ⟨u, 0, ⟨le_rfl, Real.pi_nonneg⟩, hu_g₁, ?_, by simp [← hsin0]⟩
    rw [hu_g₂]
    refine su2_ext_zero_row ?_ ?_
    · rw [jwMatrix_apply_zero_zero, ← hsin0, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
      exact Complex.ext (by simpa using hk₂_re) (by simpa using hy0)
    · rw [jwMatrix_apply_zero_one, hk₂_01, hr0, Real.sin_zero, mul_zero]
  · have hysq : y ^ 2 ≤ Real.sin (su2Angle g₂) ^ 2 := by nlinarith [sq_nonneg r]
    have habs_y : |y| ≤ Real.sin (su2Angle g₂) := by
      simpa [abs_of_pos hsin_pos] using sq_le_sq.mp hysq
    have hc_le : |y / Real.sin (su2Angle g₂)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsin_pos, div_le_one hsin_pos]; exact habs_y
    obtain ⟨hclb, hcub⟩ := abs_le.mp hc_le
    let β : ℝ := Real.arccos (y / Real.sin (su2Angle g₂))
    have hβ_Icc : β ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcosβ : Real.cos β = y / Real.sin (su2Angle g₂) := Real.cos_arccos hclb hcub
    have hprod_nonneg : 0 ≤ Real.sin (su2Angle g₂) * Real.sin β :=
      mul_nonneg hsin_pos.le (Real.sin_nonneg_of_mem_Icc hβ_Icc)
    have hy_eq : Real.sin (su2Angle g₂) * Real.cos β = y := by
      rw [hcosβ, mul_div_cancel₀ _ hsin_pos.ne']
    have hsin_prod : Real.sin (su2Angle g₂) * Real.sin β = r := by
      have hsq : (Real.sin (su2Angle g₂) * Real.sin β) ^ 2 = r ^ 2 := by
        calc
          (Real.sin (su2Angle g₂) * Real.sin β) ^ 2 =
              Real.sin (su2Angle g₂) ^ 2 * (1 - Real.cos β ^ 2) := by
            nlinarith [Real.cos_sq_add_sin_sq β]
          _ = Real.sin (su2Angle g₂) ^ 2 - (Real.sin (su2Angle g₂) * Real.cos β) ^ 2 := by ring
          _ = r ^ 2 := by rw [hy_eq]; linarith
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
    refine ⟨u, β, hβ_Icc, hu_g₁, ?_, hprod_nonneg⟩
    rw [hu_g₂]
    refine su2_ext_zero_row ?_ ?_
    · rw [jwMatrix_apply_zero_zero, hy_eq]
      exact Complex.ext (by simp [hk₂_re]) (by simp [y])
    · rw [jwMatrix_apply_zero_one, hsin_prod, hk₂_01]

/-- Every representation $\rho : \pi_1 \to \mathrm{SU}(2)$ can be conjugated into Jeffrey–Weitsman
normal form $(C(\theta_0(\rho)), g_2(\theta_1(\rho), \beta))$ on the first two boundary
generators for some $\beta \in [0, \pi]$. -/
theorem exists_smul_gen_eq_conjRep_and_jwMatrix (ρ : TrinionGroup →* TauCeti.SU2) :
    ∃ u : TauCeti.SU2, ∃ β ∈ Set.Icc (0 : ℝ) Real.pi,
      (u • ρ) (gen 0) = conjRep (repAngle 0 ρ) ∧
        (u • ρ) (gen 1) = jwMatrix (repAngle 1 ρ) β := by
  obtain ⟨u, β, hβ, hg0, hg1, -⟩ :=
    exists_conj_eq_conjRep_and_jwMatrix (ρ (gen 0)) (ρ (gen 1))
  exact ⟨u, β, hβ, by simpa [repAngle_def] using hg0, by simpa [repAngle_def] using hg1⟩

/-! ### Injectivity, range, and homeomorphism of `momentMap` -/

private lemma cos_repAngle_two_of_jwNormalForm {ρ : TrinionGroup →* TauCeti.SU2} {θ₀ θ₁ β : ℝ}
    (h0 : ρ (gen 0) = conjRep θ₀) (h1 : ρ (gen 1) = jwMatrix θ₁ β) :
    Real.cos (repAngle 2 ρ) =
      Real.cos θ₀ * Real.cos θ₁ - Real.sin θ₀ * Real.sin θ₁ * Real.cos β := by
  rw [repAngle_def, gen_two_eq_inv, map_inv, map_mul, su2Angle_inv, h0, h1,
    cos_su2Angle_conjRep_mul_jwMatrix]

/-- For every equivalence class $x \in \mathcal{M}$, `momentMap x` belongs to the
Bohr–Sommerfeld tetrahedron $\Delta$. -/
theorem momentMap_mem_bohrSommerfeldTetrahedron (x : RepSpace) :
    momentMap x ∈ bohrSommerfeldTetrahedron := by
  obtain ⟨ρ, rfl⟩ := mkRep_surjective x
  obtain ⟨u, β, -, hg0, hg1⟩ := exists_smul_gen_eq_conjRep_and_jwMatrix ρ
  have hcos2 : Real.cos (momentMap (mkRep ρ) 2) =
      Real.cos (momentMap (mkRep ρ) 0) * Real.cos (momentMap (mkRep ρ) 1) -
        Real.sin (momentMap (mkRep ρ) 0) * Real.sin (momentMap (mkRep ρ) 1) * Real.cos β := by
    simpa only [momentMap_mkRep, repAngle_smul] using cos_repAngle_two_of_jwNormalForm hg0 hg1
  have hcube := momentMap_mem_cube (mkRep ρ)
  have hsin : 0 ≤ Real.sin (momentMap (mkRep ρ) 0) * Real.sin (momentMap (mkRep ρ) 1) :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc (hcube 0 trivial))
      (Real.sin_nonneg_of_mem_Icc (hcube 1 trivial))
  refine (cos_add_le_cos_and_cos_le_cos_sub_iff_mem_bohrSommerfeldTetrahedron
    (fun i ↦ hcube i trivial)).mp ⟨?_, ?_⟩
  · rw [Real.cos_add, hcos2]; nlinarith [Real.cos_le_one β]
  · rw [Real.cos_sub, hcos2]; nlinarith [Real.neg_one_le_cos β]

private lemma conj_conjRep_of_sin_eq_zero {θ : ℝ} (hsin : Real.sin θ = 0) (v : TauCeti.SU2) :
    v * conjRep θ * v⁻¹ = conjRep θ := by
  have hscalar : (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ) = (Real.cos θ : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsin]
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hscalar, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]

/-- The moment map $\theta = (\theta_0, \theta_1, \theta_2) : \mathcal{M} \to \mathbb{R}^3$ on
the trinion $\mathrm{SU}(2)$-representation space is injective. -/
theorem momentMap_injective : Function.Injective momentMap := by
  intro x₁ x₂ hmap
  obtain ⟨ρ₁, rfl⟩ := mkRep_surjective x₁
  obtain ⟨ρ₂, rfl⟩ := mkRep_surjective x₂
  set θ : Fin 3 → ℝ := momentMap (mkRep ρ₁)
  have hθ₁ : ∀ i : Fin 3, repAngle i ρ₁ = θ i := fun i ↦
    (congrFun (momentMap_mkRep ρ₁) i).symm
  have hθ₂ : ∀ i : Fin 3, repAngle i ρ₂ = θ i := fun i ↦
    (congrFun (momentMap_mkRep ρ₂) i).symm.trans (congrFun hmap i).symm
  obtain ⟨u₁, β₁, hβ₁, hu₁0, hu₁1⟩ := exists_smul_gen_eq_conjRep_and_jwMatrix ρ₁
  obtain ⟨u₂, β₂, hβ₂, hu₂0, hu₂1⟩ := exists_smul_gen_eq_conjRep_and_jwMatrix ρ₂
  rw [hθ₁ 0] at hu₁0; rw [hθ₁ 1] at hu₁1
  rw [hθ₂ 0] at hu₂0; rw [hθ₂ 1] at hu₂1
  have hcos₁ : Real.cos (θ 2) =
      Real.cos (θ 0) * Real.cos (θ 1) - Real.sin (θ 0) * Real.sin (θ 1) * Real.cos β₁ := by
    rw [← hθ₁ 2, ← repAngle_smul 2 u₁ ρ₁]; exact cos_repAngle_two_of_jwNormalForm hu₁0 hu₁1
  have hcos₂ : Real.cos (θ 2) =
      Real.cos (θ 0) * Real.cos (θ 1) - Real.sin (θ 0) * Real.sin (θ 1) * Real.cos β₂ := by
    rw [← hθ₂ 2, ← repAngle_smul 2 u₂ ρ₂]; exact cos_repAngle_two_of_jwNormalForm hu₂0 hu₂1
  have hprod_eq : Real.sin (θ 0) * (Real.sin (θ 1) * Real.cos β₁) =
      Real.sin (θ 0) * (Real.sin (θ 1) * Real.cos β₂) := by linarith
  rw [← mkRep_smul u₁ ρ₁, ← mkRep_smul u₂ ρ₂]
  by_cases hsin0 : Real.sin (θ 0) = 0
  · obtain ⟨v, hv⟩ := isConj_iff.mp
      ((mem_conjClass_iff.mp (jwMatrix_mem_conjClass (θ 1) β₁)).trans
        (mem_conjClass_iff.mp (jwMatrix_mem_conjClass (θ 1) β₂)).symm)
    refine mkRep_eq_iff.mpr ⟨v, hom_ext fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, smul_apply, hu₁0, hu₂0]
      exact conj_conjRep_of_sin_eq_zero hsin0 v
    · simp only [Fin.mk_one, smul_apply, hu₁1, hu₂1, hv]
    · simp only [Fin.reduceFinMk, gen_two_eq_inv, map_inv, map_mul, smul_apply, hu₁0, hu₁1,
        hu₂0, hu₂1, hv, conj_conjRep_of_sin_eq_zero hsin0 v]
  · have hsc : Real.sin (θ 1) * Real.cos β₁ = Real.sin (θ 1) * Real.cos β₂ :=
      mul_left_cancel₀ hsin0 hprod_eq
    have hjw_eq : jwMatrix (θ 1) β₁ = jwMatrix (θ 1) β₂ := by
      by_cases hsin1 : Real.sin (θ 1) = 0
      · exact su2_ext_zero_row (by simp [hsin1]) (by simp [hsin1])
      · rw [Real.injOn_cos hβ₁ hβ₂ (mul_left_cancel₀ hsin1 hsc)]
    refine congrArg mkRep (hom_ext fun i ↦ ?_)
    fin_cases i
    · simp only [Fin.zero_eta, hu₁0, hu₂0]
    · simp only [Fin.mk_one, hu₁1, hu₂1, hjw_eq]
    · simp only [Fin.reduceFinMk, gen_two_eq_inv, map_inv, map_mul, hu₁0, hu₁1, hu₂0, hu₂1, hjw_eq]

/-- The image of `momentMap : RepSpace → (Fin 3 → ℝ)` is precisely the Bohr–Sommerfeld
tetrahedron $\Delta$. -/
theorem range_momentMap : Set.range momentMap = bohrSommerfeldTetrahedron := by
  refine Set.Subset.antisymm ?_ (fun θ hθ ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    exact momentMap_mem_bohrSommerfeldTetrahedron x
  · have hcube := mem_Icc_of_mem_bohrSommerfeldTetrahedron hθ
    obtain ⟨hc_lb, hc_ub⟩ :=
      (cos_add_le_cos_and_cos_le_cos_sub_iff_mem_bohrSommerfeldTetrahedron hcube).mpr hθ
    rw [Real.cos_add] at hc_lb
    rw [Real.cos_sub] at hc_ub
    have hsin_prod_nonneg : 0 ≤ Real.sin (θ 0) * Real.sin (θ 1) :=
      mul_nonneg (Real.sin_nonneg_of_mem_Icc (hcube 0)) (Real.sin_nonneg_of_mem_Icc (hcube 1))
    have hex_β : ∃ β : ℝ,
        Real.cos (θ 0) * Real.cos (θ 1) - Real.sin (θ 0) * Real.sin (θ 1) * Real.cos β =
          Real.cos (θ 2) := by
      rcases eq_or_lt_of_le hsin_prod_nonneg with hsp0 | hsp_pos
      · refine ⟨0, ?_⟩; rw [Real.cos_zero, mul_one]; linarith
      · set t : ℝ := (Real.cos (θ 0) * Real.cos (θ 1) - Real.cos (θ 2)) /
          (Real.sin (θ 0) * Real.sin (θ 1))
        refine ⟨Real.arccos t, ?_⟩
        rw [Real.cos_arccos (by rw [le_div_iff₀ hsp_pos]; linarith)
          (by rw [div_le_iff₀ hsp_pos]; linarith), mul_div_cancel₀ _ hsp_pos.ne']
        ring
    obtain ⟨β, hβ⟩ := hex_β
    let ρ : TrinionGroup →* TauCeti.SU2 :=
      (homEquivPair TauCeti.SU2).symm (conjRep (θ 0), jwMatrix (θ 1) β)
    refine ⟨mkRep ρ, ?_⟩
    ext i
    rw [momentMap_apply, holonomyAngle_mkRep, repAngle_def]
    fin_cases i
    · simp only [Fin.zero_eta, ρ, homEquivPair_symm_apply_gen_zero, su2Angle_conjRep (hcube 0)]
    · simp only [Fin.mk_one, ρ, homEquivPair_symm_apply_gen_one, su2Angle_jwMatrix (hcube 1)]
    · simp only [Fin.reduceFinMk, ρ, homEquivPair_symm_apply_gen_two, su2Angle_inv]
      refine Real.injOn_cos (su2Angle_mem_Icc _) (hcube 2) ?_
      rw [cos_su2Angle_conjRep_mul_jwMatrix, hβ]

/-- Bijective correspondence between the trinion $\mathrm{SU}(2)$-representation space
$\mathcal{M}$ and the image `Set.range momentMap` of the moment map. -/
noncomputable def momentMapEquivRange : RepSpace ≃ Set.range momentMap :=
  Equiv.ofInjective momentMap momentMap_injective

/-- Unfolding identity for `Trinion.momentMapEquivRange`. -/
theorem momentMapEquivRange_def :
    momentMapEquivRange = Equiv.ofInjective momentMap momentMap_injective :=
  (rfl)

@[simp, grind =]
theorem coe_momentMapEquivRange (x : RepSpace) :
    (momentMapEquivRange x : Fin 3 → ℝ) = momentMap x :=
  (rfl)

@[simp, grind =]
theorem momentMap_momentMapEquivRange_symm (y : Set.range momentMap) :
    momentMap (momentMapEquivRange.symm y) = (y : Fin 3 → ℝ) :=
  congrArg Subtype.val (momentMapEquivRange.apply_symm_apply y)

private noncomputable def momentMapToTetrahedron (x : RepSpace) : bohrSommerfeldTetrahedron :=
  ⟨momentMap x, momentMap_mem_bohrSommerfeldTetrahedron x⟩

private lemma momentMapToTetrahedron_bijective : Function.Bijective momentMapToTetrahedron := by
  refine ⟨fun x₁ x₂ h ↦ momentMap_injective (congrArg Subtype.val h), fun y ↦ ?_⟩
  have hy : (y : Fin 3 → ℝ) ∈ Set.range momentMap := by rw [range_momentMap]; exact y.2
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- Bijection between `RepSpace` and `bohrSommerfeldTetrahedron` induced by `momentMap`. -/
noncomputable def momentMapEquiv : RepSpace ≃ bohrSommerfeldTetrahedron :=
  Equiv.ofBijective momentMapToTetrahedron momentMapToTetrahedron_bijective

@[simp, grind =]
theorem coe_momentMapEquiv (x : RepSpace) :
    (momentMapEquiv x : Fin 3 → ℝ) = momentMap x :=
  (rfl)

@[simp, grind =]
theorem momentMap_momentMapEquiv_symm (y : bohrSommerfeldTetrahedron) :
    momentMap (momentMapEquiv.symm y) = (y : Fin 3 → ℝ) :=
  (coe_momentMapEquiv (momentMapEquiv.symm y)).symm.trans
    (congrArg Subtype.val (momentMapEquiv.apply_symm_apply y))

/-- Topological homeomorphism $\mathcal{M} \simeq_{\mathrm{top}} \Delta$ between the trinion
$\mathrm{SU}(2)$-representation space and the Bohr–Sommerfeld tetrahedron induced by the moment
map. -/
noncomputable def momentMapHomeomorph : RepSpace ≃ₜ bohrSommerfeldTetrahedron :=
  Continuous.homeoOfEquivCompactToT2 (f := momentMapEquiv)
    (continuous_momentMap.subtype_mk momentMap_mem_bohrSommerfeldTetrahedron)

@[simp, grind =]
theorem coe_momentMapHomeomorph (x : RepSpace) :
    (momentMapHomeomorph x : Fin 3 → ℝ) = momentMap x :=
  (rfl)

@[simp, grind =]
theorem momentMap_momentMapHomeomorph_symm (y : bohrSommerfeldTetrahedron) :
    momentMap (momentMapHomeomorph.symm y) = (y : Fin 3 → ℝ) :=
  (coe_momentMapHomeomorph (momentMapHomeomorph.symm y)).symm.trans
    (congrArg Subtype.val (momentMapHomeomorph.apply_symm_apply y))

@[simp, grind =]
theorem momentMapHomeomorph_symm_mk (x : RepSpace) :
    momentMapHomeomorph.symm ⟨momentMap x, momentMap_mem_bohrSommerfeldTetrahedron x⟩ = x :=
  momentMapHomeomorph.symm_apply_apply x

/-- The trinion $\mathrm{SU}(2)$-representation space $\mathcal{M}$ is Hausdorff. -/
instance instT2SpaceRepSpace : T2Space RepSpace :=
  momentMapHomeomorph.symm.t2Space

/-! ### Multiplicative $\mathrm{SU}(2)$-eigenvalue problem for three conjugacy classes -/

/-- For angles $\theta_0, \theta_1, \theta_2 \in [0, \pi]$, there exist special unitary matrices
$A_0, A_1, A_2 \in \mathrm{SU}(2)$ with $A_i \in \mathrm{C}(\theta_i)$ and $A_0 A_1 A_2 = 1$ if
and only if $\theta = (\theta_0, \theta_1, \theta_2)$ belongs to the Bohr–Sommerfeld tetrahedron
$\Delta$. -/
theorem su2_trinion_eigenvalue_iff {θ : Fin 3 → ℝ}
    (hθ : ∀ i : Fin 3, θ i ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∃ A : Fin 3 → TauCeti.SU2,
      (∀ i : Fin 3, A i ∈ conjClass (θ i)) ∧ A 0 * A 1 * A 2 = 1) ↔
      θ ∈ bohrSommerfeldTetrahedron := by
  rw [← range_momentMap]
  constructor
  · rintro ⟨A, hA, hprod⟩
    refine ⟨mkRep (lift A hprod), ?_⟩
    ext i
    rw [momentMap_apply, holonomyAngle_mkRep, repAngle_def, lift_gen]
    exact (mem_conjClass_iff_su2Angle_eq (hθ i)).mp (hA i)
  · rintro ⟨x, rfl⟩
    obtain ⟨ρ, rfl⟩ := mkRep_surjective x
    refine ⟨fun i ↦ ρ (gen i), fun i ↦ ?_, by
      rw [← map_mul, ← map_mul, gen_zero_mul_gen_one_mul_gen_two, map_one]⟩
    exact (mem_conjClass_iff_su2Angle_eq (hθ i)).mpr
      ((holonomyAngle_mkRep_eq_su2Angle i ρ).symm.trans (momentMap_apply (mkRep ρ) i).symm)

/-- Unfolded four-inequality form of the three-factor multiplicative $\mathrm{SU}(2)$-eigenvalue
characterization on $[0, \pi]^3$. -/
theorem su2_trinion_eigenvalue_iff_inequalities {θ : Fin 3 → ℝ}
    (hθ : ∀ i : Fin 3, θ i ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∃ A : Fin 3 → TauCeti.SU2,
      (∀ i : Fin 3, A i ∈ conjClass (θ i)) ∧ A 0 * A 1 * A 2 = 1) ↔
      θ 0 - θ 1 ≤ θ 2 ∧ -θ 0 + θ 1 ≤ θ 2 ∧ θ 2 ≤ θ 0 + θ 1 ∧
        θ 2 ≤ 2 * Real.pi - (θ 0 + θ 1) :=
  (su2_trinion_eigenvalue_iff hθ).trans mem_bohrSommerfeldTetrahedron_iff

/-! ### Reducible and irreducible representations and the facets/interior of $\Delta$ -/

/-- The standard $2$-dimensional complex representation of `TrinionGroup` induced by a homomorphism
$\rho : \pi_1 \to \mathrm{SU}(2)$ acting on $\mathbb{C}^2$ by matrix-vector multiplication. -/
noncomputable def trinionStdRep (ρ : TrinionGroup →* TauCeti.SU2) :
    Representation ℂ TrinionGroup (Fin 2 → ℂ) where
  toFun γ := Matrix.mulVecLin (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by rw [map_one, Submonoid.coe_one, Matrix.mulVecLin_one]; rfl
  map_mul' γ₁ γ₂ := by rw [map_mul, Submonoid.coe_mul, Matrix.mulVecLin_mul]; rfl

/-- Unfolding identity for `Trinion.trinionStdRep` on elements of `TrinionGroup`. -/
theorem trinionStdRep_def (ρ : TrinionGroup →* TauCeti.SU2) (γ : TrinionGroup) :
    trinionStdRep ρ γ = Matrix.mulVecLin (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) :=
  (rfl)

@[simp, grind =]
theorem trinionStdRep_apply (ρ : TrinionGroup →* TauCeti.SU2) (γ : TrinionGroup)
    (v : Fin 2 → ℂ) :
    trinionStdRep ρ γ v = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v :=
  (rfl)

private noncomputable def su2LinearEquiv (u : TauCeti.SU2) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofLinearMap
    (Matrix.mulVecLin (u : Matrix (Fin 2) (Fin 2) ℂ))
    (Matrix.mulVecLin ((u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))
    (by
      rw [← Matrix.mulVecLin_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
        Matrix.mulVecLin_one])
    (by
      rw [← Matrix.mulVecLin_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        Matrix.mulVecLin_one])

/-- Conjugating $\rho : \pi_1 \to \mathrm{SU}(2)$ by $u \in \mathrm{SU}(2)$ preserves
irreducibility of `trinionStdRep ρ`. -/
@[simp]
theorem isIrreducible_trinionStdRep_smul_iff (u : TauCeti.SU2)
    (ρ : TrinionGroup →* TauCeti.SU2) :
    (trinionStdRep (u • ρ)).IsIrreducible ↔ (trinionStdRep ρ).IsIrreducible := by
  have hint : ∀ (v : TauCeti.SU2) (σ : TrinionGroup →* TauCeti.SU2) (γ : TrinionGroup)
      (x : Fin 2 → ℂ),
      su2LinearEquiv v (trinionStdRep σ γ x) = trinionStdRep (v • σ) γ (su2LinearEquiv v x) := by
    intro v σ γ x
    change (v : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((σ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) =
      ((v * σ γ * v⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        ((v : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)
    have hvv : ((v⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (v : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc _ _ (v : Matrix (Fin 2) (Fin 2) ℂ), hvv, mul_one]
  refine ⟨fun h ↦ ?_, Representation.isIrreducible_of_linearEquiv (su2LinearEquiv u) (hint u ρ)⟩
  simpa only [inv_smul_smul] using
    Representation.isIrreducible_of_linearEquiv (su2LinearEquiv u⁻¹) (hint u⁻¹ (u • ρ)) h

/-- Irreducibility predicate on the trinion $\mathrm{SU}(2)$-representation space $\mathcal{M}$,
descended from `Representation.IsIrreducible` on $\mathbb{C}^2$. A point $x \in \mathcal{M}$ is
reducible precisely when `¬ IsIrreducibleRep x`. -/
def IsIrreducibleRep : RepSpace → Prop :=
  Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
    (fun ρ ↦ (trinionStdRep ρ).IsIrreducible)
    fun _ _ ⟨u, hu⟩ ↦ propext (hu ▸ isIrreducible_trinionStdRep_smul_iff u _)

/-- Unfolding identity for `Trinion.IsIrreducibleRep`. -/
theorem isIrreducibleRep_def (x : RepSpace) :
    IsIrreducibleRep x =
      Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
        (fun ρ ↦ (trinionStdRep ρ).IsIrreducible)
        (fun _ _ ⟨u, hu⟩ ↦ propext (hu ▸ isIrreducible_trinionStdRep_smul_iff u _)) x :=
  (rfl)

@[simp, grind =]
theorem isIrreducibleRep_mkRep_iff (ρ : TrinionGroup →* TauCeti.SU2) :
    IsIrreducibleRep (mkRep ρ) ↔ (trinionStdRep ρ).IsIrreducible := by
  rw [isIrreducibleRep_def, mkRep_def]; rfl

private lemma forall_trinionGroup_mem_of_gen_mem {H : Subgroup TrinionGroup}
    (h0 : gen 0 ∈ H) (h1 : gen 1 ∈ H) (γ : TrinionGroup) : γ ∈ H := by
  rw [← trinionGroupMulEquivFreeTwo.symm_apply_apply γ]
  induction trinionGroupMulEquivFreeTwo γ with
  | one => simpa only [map_one] using H.one_mem
  | of i =>
    fin_cases i
    · simpa only [Fin.zero_eta, trinionGroupMulEquivFreeTwo_symm_of_zero] using h0
    · simpa only [Fin.mk_one, trinionGroupMulEquivFreeTwo_symm_of_one] using h1
  | inv_of i ih => simpa only [map_inv] using H.inv_mem ih
  | mul a b ha hb => simpa only [map_mul] using H.mul_mem ha hb

/-- A representation $\rho : \pi_1 \to \mathrm{SU}(2)$ is reducible on $\mathbb{C}^2$ if and only
if it is $\mathrm{SU}(2)$-conjugate into the diagonal maximal torus `TauCeti.SU2.torus`. -/
theorem not_isIrreducible_trinionStdRep_iff_exists_smul_mem_torus
    (ρ : TrinionGroup →* TauCeti.SU2) :
    ¬ (trinionStdRep ρ).IsIrreducible ↔
      ∃ u : TauCeti.SU2, ∀ γ : TrinionGroup, (u • ρ) γ ∈ TauCeti.SU2.torus := by
  constructor
  · intro hred
    have hnt : Nontrivial (Fin 2 → ℂ) := ⟨![1, 0], 0, fun h ↦ one_ne_zero (congrFun h 0)⟩
    have hex_sub : ∃ σ : Subrepresentation (trinionStdRep ρ), σ ≠ ⊥ ∧ σ ≠ ⊤ := by
      by_contra hall
      push Not at hall
      refine hred ⟨fun σ ↦ ?_⟩
      by_cases hbot : σ = ⊥
      · exact Or.inl hbot
      · exact Or.inr (hall σ hbot)
    obtain ⟨σ, hσ_bot, hσ_top⟩ := hex_sub
    have hle2 : Module.finrank ℂ σ.toSubmodule ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le σ.toSubmodule
    have hne0 : Module.finrank ℂ σ.toSubmodule ≠ 0 := fun h0 ↦
      hσ_bot (Subrepresentation.toSubmodule_injective
        ((Submodule.finrank_eq_zero.mp h0).trans Subrepresentation.toSubmodule_bot.symm))
    have hne2 : Module.finrank ℂ σ.toSubmodule ≠ 2 := fun h2 ↦
      hσ_top (Subrepresentation.toSubmodule_injective
        ((Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2)).trans
          Subrepresentation.toSubmodule_top.symm))
    have hfin1 : Module.finrank ℂ σ.toSubmodule = 1 := by omega
    obtain ⟨⟨v, hv_mem⟩, hv_ne_sub, hv_span⟩ := finrank_eq_one_iff'.mp hfin1
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv_ne_sub (Subtype.ext hv0)
    set s : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
    have hs_pos : 0 < s := by
      by_contra hs_le
      refine hv_ne ?_
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.zero_apply]
        exact Complex.normSq_eq_zero.mp
          (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)])
      · simp only [Fin.mk_one, Pi.zero_apply]
        exact Complex.normSq_eq_zero.mp
          (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)])
    set n : ℝ := Real.sqrt s
    have hn_pos : 0 < n := Real.sqrt_pos_of_pos hs_pos
    have hnsq : n ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hunit :
        (star (v 0) / (n : ℂ)) * star (star (v 0) / (n : ℂ)) +
          (star (v 1) / (n : ℂ)) * star (star (v 1) / (n : ℂ)) = 1 := by
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      simp only [star_div₀, star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
        div_eq_one_iff_eq (mul_ne_zero hn_ne hn_ne), mul_comm _ (v 0), mul_comm _ (v 1),
        Complex.mul_conj, Complex.mul_conj]
      have hnsq' : s = n * n := by rw [← sq, hnsq]
      exact_mod_cast hnsq'
    let u : TauCeti.SU2 := su2OfEntries (star (v 0) / (n : ℂ)) (star (v 1) / (n : ℂ)) hunit
    set uv : Fin 2 → ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v
    have huv1 : uv 1 = 0 := by
      simp only [uv, u, su2OfEntries, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        star_div₀, star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    have huv_ne : uv ≠ 0 := by
      intro huv0
      have hback : ((u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ uv = 0 := by
        rw [huv0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        Matrix.one_mulVec] at hback
      exact hv_ne hback
    have huv0_ne : uv 0 ≠ 0 := by
      intro h0; refine huv_ne ?_; ext i
      fin_cases i
      · simpa only [Fin.zero_eta, Pi.zero_apply] using h0
      · simpa only [Fin.mk_one, Pi.zero_apply] using huv1
    refine ⟨u, fun γ ↦ TauCeti.SU2.mem_torus_iff.mpr ?_⟩
    obtain ⟨c, hc⟩ := hv_span ⟨trinionStdRep ρ γ v, σ.apply_mem_toSubmodule γ hv_mem⟩
    have hc_val : c • v = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := congrArg Subtype.val hc
    have hconj_v : (((u • ρ) γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ uv = c • uv := by
      have huu : ((u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
          (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      calc
        (((u • ρ) γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ uv =
            ((u : Matrix (Fin 2) (Fin 2) ℂ) * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *
              (((u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
                (u : Matrix (Fin 2) (Fin 2) ℂ))) *ᵥ v := by
          simp only [uv, smul_apply, Submonoid.coe_mul, Matrix.mulVec_mulVec, mul_assoc]
        _ = (u : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
          rw [huu, mul_one, Matrix.mulVec_mulVec]
        _ = c • uv := by rw [← hc_val, Matrix.mulVec_smul]
    have h10_mul := congrFun hconj_v 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, huv1, mul_zero,
      add_zero, smul_zero] at h10_mul
    have h10 : (((u • ρ) γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      (mul_eq_zero.mp h10_mul).resolve_right huv0_ne
    have h01 : (((u • ρ) γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      have hs := congrArg star (su2_apply_one_zero_eq_neg_star ((u • ρ) γ))
      rw [h10, star_zero, star_neg, star_star] at hs
      exact neg_eq_zero.mp hs.symm
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨u, htor⟩ h_irr
    have h_irr_u : (trinionStdRep (u • ρ)).IsIrreducible :=
      (isIrreducible_trinionStdRep_smul_iff u ρ).mpr h_irr
    let W : Subrepresentation (trinionStdRep (u • ρ)) :=
      { toSubmodule := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
        apply_mem_toSubmodule := fun γ x hx ↦ by
          simp only [LinearMap.mem_ker, LinearMap.proj_apply, trinionStdRep_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx ⊢
          have h10 : (((u • ρ) γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
            (TauCeti.SU2.mem_torus_iff.mp (htor γ)) (by decide)
          rw [h10, hx, zero_mul, mul_zero, add_zero] }
    rcases h_irr_u.eq_bot_or_eq_top W with hbot | htop
    · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ W.toSubmodule := by simp [W]
      rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrFun hmem 0)
    · have hmem : (![0, 1] : Fin 2 → ℂ) ∈ W.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; trivial
      simp [W] at hmem

private lemma exists_smul_mem_torus_iff_commute_gen (ρ : TrinionGroup →* TauCeti.SU2) :
    (∃ u : TauCeti.SU2, ∀ γ : TrinionGroup, (u • ρ) γ ∈ TauCeti.SU2.torus) ↔
      Commute (ρ (gen 0)) (ρ (gen 1)) := by
  constructor
  · rintro ⟨u, htor⟩
    have hcomm_u : (u • ρ) (gen 0) * (u • ρ) (gen 1) = (u • ρ) (gen 1) * (u • ρ) (gen 0) :=
      Subtype.ext_iff.mp (mul_comm (⟨_, htor (gen 0)⟩ : TauCeti.SU2.torus)
        (⟨_, htor (gen 1)⟩ : TauCeti.SU2.torus))
    rw [smul_apply, smul_apply] at hcomm_u
    change ρ (gen 0) * ρ (gen 1) = ρ (gen 1) * ρ (gen 0)
    have hmul : u * (ρ (gen 0) * ρ (gen 1)) * u⁻¹ = u * (ρ (gen 1) * ρ (gen 0)) * u⁻¹ := by
      calc
        u * (ρ (gen 0) * ρ (gen 1)) * u⁻¹ =
            (u * ρ (gen 0) * u⁻¹) * (u * ρ (gen 1) * u⁻¹) := by group
        _ = (u * ρ (gen 1) * u⁻¹) * (u * ρ (gen 0) * u⁻¹) := hcomm_u
        _ = u * (ρ (gen 1) * ρ (gen 0)) * u⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel hmul)
  · intro hcomm
    obtain ⟨u, hu0⟩ := TauCeti.SU2.exists_conj_mem_torus (ρ (gen 0))
    obtain ⟨z, hz⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp hu0
    have hcomm_u : TauCeti.SU2.torusHom z * (u • ρ) (gen 1) =
        (u • ρ) (gen 1) * TauCeti.SU2.torusHom z := by
      rw [hz, smul_apply]
      have hc : ρ (gen 0) * ρ (gen 1) = ρ (gen 1) * ρ (gen 0) := hcomm
      calc
        (u * ρ (gen 0) * u⁻¹) * (u * ρ (gen 1) * u⁻¹) =
            u * (ρ (gen 0) * ρ (gen 1)) * u⁻¹ := by group
        _ = u * (ρ (gen 1) * ρ (gen 0)) * u⁻¹ := by rw [hc]
        _ = (u * ρ (gen 1) * u⁻¹) * (u * ρ (gen 0) * u⁻¹) := by group
    by_cases hz2 : (z : ℂ) ^ 2 = 1
    · obtain ⟨v, hv1⟩ := TauCeti.SU2.exists_conj_mem_torus ((u • ρ) (gen 1))
      have hscalar : (TauCeti.SU2.torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • 1 := by
        rcases sq_eq_one_iff.mp hz2 with hz1 | hzn1
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hz1]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hzn1]
      have hv0 : ((v * u) • ρ) (gen 0) ∈ TauCeti.SU2.torus := by
        rw [mul_smul, smul_apply, smul_apply, ← hz]
        have hfix : v * TauCeti.SU2.torusHom z * v⁻¹ = TauCeti.SU2.torusHom z := by
          refine Subtype.ext ?_
          rw [Submonoid.coe_mul, Submonoid.coe_mul, hscalar, Matrix.mul_smul, Matrix.smul_mul,
            mul_one, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
        rw [hfix]
        exact TauCeti.SU2.torusHom_mem_torus z
      have hv1' : ((v * u) • ρ) (gen 1) ∈ TauCeti.SU2.torus := by
        rw [mul_smul, smul_apply]; exact hv1
      exact ⟨v * u, forall_trinionGroup_mem_of_gen_mem
        (H := TauCeti.SU2.torus.comap ((v * u) • ρ)) hv0 hv1'⟩
    · have hu1 := TauCeti.SU2.mem_torus_of_commute_torusHom hz2 hcomm_u
      exact ⟨u, forall_trinionGroup_mem_of_gen_mem (H := TauCeti.SU2.torus.comap (u • ρ))
        (by simpa only [Subgroup.mem_comap, smul_apply] using hu0) hu1⟩

/-- The standard $2$-dimensional complex representation `trinionStdRep ρ` is irreducible if and
only if the holonomies $\rho(c_0)$ and $\rho(c_1)$ do not commute in $\mathrm{SU}(2)$. -/
theorem isIrreducible_trinionStdRep_iff_not_commute (ρ : TrinionGroup →* TauCeti.SU2) :
    (trinionStdRep ρ).IsIrreducible ↔ ¬ Commute (ρ (gen 0)) (ρ (gen 1)) := by
  rw [← not_iff_not, not_not, not_isIrreducible_trinionStdRep_iff_exists_smul_mem_torus,
    exists_smul_mem_torus_iff_commute_gen]

/-- The diagonal representative $C(\pi)$ equals $-1$ as a $2 \times 2$ complex matrix. -/
@[simp, grind =]
theorem coe_conjRep_pi : (conjRep Real.pi : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- If `trinionStdRep ρ` is irreducible, any element $u \in \mathrm{SU}(2)$ commuting with both
$\rho(c_0)$ and $\rho(c_1)$ has underlying matrix equal to $1$ or $-1$. -/
theorem coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_commute_gen
    {ρ : TrinionGroup →* TauCeti.SU2} (hρ : (trinionStdRep ρ).IsIrreducible)
    {u : TauCeti.SU2} (hu0 : Commute u (ρ (gen 0))) (hu1 : Commute u (ρ (gen 1))) :
    (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (u : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  obtain ⟨w, hw⟩ := TauCeti.SU2.exists_conj_mem_torus u
  obtain ⟨z, hz⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp hw
  have hu_eq : u = w⁻¹ * TauCeti.SU2.torusHom z * w := by rw [hz]; group
  by_cases hz2 : (z : ℂ) ^ 2 = 1
  · rcases sq_eq_one_iff.mp hz2 with hz1 | hzn1
    · left
      have htor1 : (TauCeti.SU2.torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hz1]
      rw [hu_eq, Submonoid.coe_mul, Submonoid.coe_mul, htor1, mul_one, ← Submonoid.coe_mul,
        inv_mul_cancel, Submonoid.coe_one]
    · right
      have htorn1 : (TauCeti.SU2.torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hzn1]
      rw [hu_eq, Submonoid.coe_mul, Submonoid.coe_mul, htorn1, Matrix.mul_neg, Matrix.mul_one,
        Matrix.neg_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  · exfalso
    have hcomm_w : ∀ i : Fin 3, Commute u (ρ (gen i)) →
        TauCeti.SU2.torusHom z * (w • ρ) (gen i) = (w • ρ) (gen i) * TauCeti.SU2.torusHom z := by
      intro i hui
      have hc : u * ρ (gen i) = ρ (gen i) * u := hui
      rw [hz, smul_apply]
      calc
        (w * u * w⁻¹) * (w * ρ (gen i) * w⁻¹) = w * (u * ρ (gen i)) * w⁻¹ := by group
        _ = w * (ρ (gen i) * u) * w⁻¹ := by rw [hc]
        _ = (w * ρ (gen i) * w⁻¹) * (w * u * w⁻¹) := by group
    have hw0 := TauCeti.SU2.mem_torus_of_commute_torusHom hz2 (hcomm_w 0 hu0)
    have hw1 := TauCeti.SU2.mem_torus_of_commute_torusHom hz2 (hcomm_w 1 hu1)
    have hnot := (isIrreducible_trinionStdRep_iff_not_commute (w • ρ)).mp
      ((isIrreducible_trinionStdRep_smul_iff w ρ).mpr hρ)
    exact hnot (Subtype.ext_iff.mp (mul_comm (⟨_, hw0⟩ : TauCeti.SU2.torus)
      (⟨_, hw1⟩ : TauCeti.SU2.torus)))

/-- If `trinionStdRep ρ` is irreducible, any $u \in \mathrm{SU}(2)$ fixing $\rho$ under
conjugation has underlying matrix equal to $1$ or $-1$. -/
theorem coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_smul_eq
    {ρ : TrinionGroup →* TauCeti.SU2} (hρ : (trinionStdRep ρ).IsIrreducible)
    {u : TauCeti.SU2} (hu : u • ρ = ρ) :
    (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (u : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hcomm : ∀ i : Fin 3, Commute u (ρ (gen i)) := by
    intro i
    have hi := DFunLike.congr_fun hu (gen i)
    rw [smul_apply] at hi
    exact eq_of_mul_inv_eq_one (by rw [← mul_inv_eq_iff_eq_mul.mp hi]; group)
  exact coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_commute_gen hρ (hcomm 0) (hcomm 1)

/-- If `trinionStdRep ρ` is irreducible, any $u \in \mathrm{SU}(2)$ fixing $\rho$ under
conjugation equals $1$ or $C(\pi) = -I_2$. -/
theorem eq_one_or_eq_conjRep_pi_of_isIrreducible_of_smul_eq
    {ρ : TrinionGroup →* TauCeti.SU2} (hρ : (trinionStdRep ρ).IsIrreducible)
    {u : TauCeti.SU2} (hu : u • ρ = ρ) :
    u = 1 ∨ u = conjRep Real.pi := by
  rcases coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_smul_eq hρ hu with h1 | hn1
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext (hn1.trans coe_conjRep_pi.symm))

/-- If `trinionStdRep ρ` is irreducible, any $u \in \mathrm{SU}(2)$ fixing $\rho$ under
conjugation lies in the center of $\mathrm{SU}(2)$. -/
theorem mem_center_of_isIrreducible_of_smul_eq
    {ρ : TrinionGroup →* TauCeti.SU2} (hρ : (trinionStdRep ρ).IsIrreducible)
    {u : TauCeti.SU2} (hu : u • ρ = ρ) :
    u ∈ Subgroup.center TauCeti.SU2 := by
  rw [Subgroup.mem_center_iff]
  intro g
  rcases coe_eq_one_or_coe_eq_neg_one_of_isIrreducible_of_smul_eq hρ hu with h1 | hn1
  · exact Subtype.ext (by simp [h1])
  · exact Subtype.ext (by simp [hn1])

private lemma commute_conjRep_jwMatrix_iff (θ₀ θ₁ β : ℝ) :
    Commute (conjRep θ₀) (jwMatrix θ₁ β) ↔
      Real.sin θ₀ * Real.sin θ₁ * Real.sin β = 0 := by
  constructor
  · intro hcomm
    have h01 := congrFun (congrFun (congrArg Subtype.val (show conjRep θ₀ * jwMatrix θ₁ β =
      jwMatrix θ₁ β * conjRep θ₀ from hcomm)) 0) 1
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, conjRep_apply_zero_zero,
      conjRep_apply_zero_one, conjRep_apply_one_one, jwMatrix_apply_zero_one, zero_mul, mul_zero,
      add_zero, zero_add] at h01
    have him := congrArg Complex.im (sub_eq_zero.mpr h01)
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im] at him
    linear_combination (1 / 2) * him
  · intro hprod
    have htor0 : conjRep θ₀ ∈ TauCeti.SU2.torus := by
      rw [conjRep_def]; exact TauCeti.SU2.torusExp_mem_torus θ₀
    rcases mul_eq_zero.mp hprod with h01 | hsinβ
    · rcases mul_eq_zero.mp h01 with hsin0 | hsin1
      · have hscalar : (conjRep θ₀ : Matrix (Fin 2) (Fin 2) ℂ) = (Real.cos θ₀ : ℂ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hsin0]
        exact Subtype.ext (by simp [hscalar])
      · have htor1 : jwMatrix θ₁ β ∈ TauCeti.SU2.torus := by
          refine TauCeti.SU2.mem_torus_iff.mpr fun i j hij ↦ ?_
          fin_cases i <;> fin_cases j <;> simp_all
        exact Subtype.ext_iff.mp (mul_comm (⟨_, htor0⟩ : TauCeti.SU2.torus)
          (⟨_, htor1⟩ : TauCeti.SU2.torus))
    · have htor1 : jwMatrix θ₁ β ∈ TauCeti.SU2.torus := by
        refine TauCeti.SU2.mem_torus_iff.mpr fun i j hij ↦ ?_
        fin_cases i <;> fin_cases j <;> simp_all
      exact Subtype.ext_iff.mp (mul_comm (⟨_, htor0⟩ : TauCeti.SU2.torus)
        (⟨_, htor1⟩ : TauCeti.SU2.torus))

private lemma cos_strict_ineq_iff_mem_interior_bohrSommerfeldTetrahedron {θ : Fin 3 → ℝ}
    (hθ : ∀ i : Fin 3, θ i ∈ Set.Icc (0 : ℝ) Real.pi) :
    (Real.cos (θ 0 + θ 1) < Real.cos (θ 2) ∧ Real.cos (θ 2) < Real.cos (θ 0 - θ 1)) ↔
      θ ∈ interior bohrSommerfeldTetrahedron := by
  have habs := abs_sub_mem_Icc_of_mem_Icc (hθ 0) (hθ 1)
  obtain ⟨hminIcc, hcosMin⟩ := min_add_two_pi_sub_mem_Icc_and_cos_eq (hθ 0) (hθ 1)
  rw [mem_interior_bohrSommerfeldTetrahedron_iff, ← hcosMin, ← Real.cos_abs (θ 0 - θ 1),
    Real.strictAntiOn_cos.lt_iff_gt hminIcc (hθ 2),
    Real.strictAntiOn_cos.lt_iff_gt (hθ 2) habs, lt_min_iff, abs_lt]
  exact ⟨fun ⟨⟨h3, h4⟩, ⟨h2, h1⟩⟩ ↦ ⟨h1, by linarith, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h3, h4⟩, ⟨by linarith, h1⟩⟩⟩

/-- An equivalence class $x \in \mathcal{M}$ represents an irreducible representation if and only
if its moment-map image `momentMap x` lies in the topological interior of the Bohr–Sommerfeld
tetrahedron $\Delta$. -/
theorem isIrreducibleRep_iff_momentMap_mem_interior (x : RepSpace) :
    IsIrreducibleRep x ↔ momentMap x ∈ interior bohrSommerfeldTetrahedron := by
  obtain ⟨ρ, rfl⟩ := mkRep_surjective x
  obtain ⟨u, β, hβ, hg0, hg1⟩ := exists_smul_gen_eq_conjRep_and_jwMatrix ρ
  set θ : Fin 3 → ℝ := momentMap (mkRep ρ)
  have hθ0 : repAngle 0 ρ = θ 0 := (congrFun (momentMap_mkRep ρ) 0).symm
  have hθ1 : repAngle 1 ρ = θ 1 := (congrFun (momentMap_mkRep ρ) 1).symm
  rw [hθ0] at hg0; rw [hθ1] at hg1
  have hcube : ∀ i : Fin 3, θ i ∈ Set.Icc (0 : ℝ) Real.pi :=
    fun i ↦ momentMap_mem_cube (mkRep ρ) i trivial
  have hcos2 : Real.cos (θ 2) =
      Real.cos (θ 0) * Real.cos (θ 1) - Real.sin (θ 0) * Real.sin (θ 1) * Real.cos β := by
    have hθ2 : repAngle 2 (u • ρ) = θ 2 := by
      rw [repAngle_smul]; exact (congrFun (momentMap_mkRep ρ) 2).symm
    rw [← hθ2]
    exact cos_repAngle_two_of_jwNormalForm hg0 hg1
  rw [isIrreducibleRep_mkRep_iff, ← isIrreducible_trinionStdRep_smul_iff u ρ,
    isIrreducible_trinionStdRep_iff_not_commute, hg0, hg1, commute_conjRep_jwMatrix_iff,
    ← cos_strict_ineq_iff_mem_interior_bohrSommerfeldTetrahedron hcube]
  have hs0 : 0 ≤ Real.sin (θ 0) := Real.sin_nonneg_of_mem_Icc (hcube 0)
  have hs1 : 0 ≤ Real.sin (θ 1) := Real.sin_nonneg_of_mem_Icc (hcube 1)
  rw [Real.cos_add, Real.cos_sub, hcos2]
  constructor
  · intro hne
    have hs0_pos : 0 < Real.sin (θ 0) := lt_of_le_of_ne hs0 (fun h ↦ hne (by simp [← h]))
    have hs1_pos : 0 < Real.sin (θ 1) := lt_of_le_of_ne hs1 (fun h ↦ hne (by simp [← h]))
    have hsβ_ne : Real.sin β ≠ 0 := fun h ↦ hne (by simp [h])
    have hsp_pos : 0 < Real.sin (θ 0) * Real.sin (θ 1) := mul_pos hs0_pos hs1_pos
    have hcosβ_sq : Real.cos β ^ 2 < 1 ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq β, sq_pos_of_ne_zero hsβ_ne]
    obtain ⟨hc_gt, hc_lt⟩ := abs_lt.mp (by simpa using sq_lt_sq.mp hcosβ_sq)
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlt1, hlt2⟩ hzero
    rcases mul_eq_zero.mp hzero with h01 | hsβ0
    · have h01' : Real.sin (θ 0) * Real.sin (θ 1) = 0 := h01
      linarith
    · have hcβ_sq : Real.cos β ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq β]
      rcases sq_eq_one_iff.mp hcβ_sq with hc1 | hcn1 <;> nlinarith

/-- An equivalence class $x \in \mathcal{M}$ represents a reducible representation if and only if
its holonomy angles satisfy at least one of the four bounding facet equations
$\theta_0 + \theta_1 - \theta_2 = 0$, $\theta_1 + \theta_2 - \theta_0 = 0$,
$\theta_2 + \theta_0 - \theta_1 = 0$, or $\theta_0 + \theta_1 + \theta_2 = 2\pi$. -/
theorem not_isIrreducibleRep_iff_facet_eq (x : RepSpace) :
    ¬ IsIrreducibleRep x ↔
      momentMap x 0 + momentMap x 1 - momentMap x 2 = 0 ∨
        momentMap x 1 + momentMap x 2 - momentMap x 0 = 0 ∨
        momentMap x 2 + momentMap x 0 - momentMap x 1 = 0 ∨
        momentMap x 0 + momentMap x 1 + momentMap x 2 = 2 * Real.pi := by
  rw [isIrreducibleRep_iff_momentMap_mem_interior,
    notMem_interior_bohrSommerfeldTetrahedron_iff (momentMap_mem_bohrSommerfeldTetrahedron x)]

/-- Explicit irreducible representation $\rho : \pi_1 \to \mathrm{SU}(2)$ sending the first two
boundary generators to the orthogonal quarter-turn generators $C(\pi/2)$ and
$g_2(\pi/2, \pi/2)$. -/
noncomputable def quarterTurnRep : TrinionGroup →* TauCeti.SU2 :=
  (homEquivPair TauCeti.SU2).symm
    (conjRep (Real.pi / 2), jwMatrix (Real.pi / 2) (Real.pi / 2))

/-- Unfolding identity for `Trinion.quarterTurnRep`. -/
theorem quarterTurnRep_def :
    quarterTurnRep =
      (homEquivPair TauCeti.SU2).symm
        (conjRep (Real.pi / 2), jwMatrix (Real.pi / 2) (Real.pi / 2)) :=
  (rfl)

/-- The moment map carries `[quarterTurnRep]` to the interior point $(\pi/2, \pi/2, \pi/2)$ of the
Bohr–Sommerfeld tetrahedron. -/
theorem momentMap_mkRep_quarterTurnRep :
    momentMap (mkRep quarterTurnRep) = ![Real.pi / 2, Real.pi / 2, Real.pi / 2] := by
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  ext i
  rw [momentMap_apply, holonomyAngle_mkRep, repAngle_def, quarterTurnRep_def]
  fin_cases i
  · simp [su2Angle_conjRep hpi2]
  · simp [su2Angle_jwMatrix hpi2]
  · simp only [Fin.reduceFinMk, homEquivPair_symm_apply_gen_two, su2Angle_inv, Matrix.cons_val]
    refine Real.injOn_cos (su2Angle_mem_Icc _) hpi2 ?_
    rw [cos_su2Angle_conjRep_mul_jwMatrix]
    simp

/-- The explicit representation `[quarterTurnRep]` in `RepSpace` is irreducible. -/
theorem isIrreducibleRep_mkRep_quarterTurnRep : IsIrreducibleRep (mkRep quarterTurnRep) := by
  rw [isIrreducibleRep_iff_momentMap_mem_interior, momentMap_mkRep_quarterTurnRep]
  exact pi_div_two_mem_interior_bohrSommerfeldTetrahedron

/-- Non-vacuity witness: there exists an irreducible representation class in `RepSpace` whose
holonomy angles equal $(\pi/2, \pi/2, \pi/2)$. -/
theorem exists_isIrreducibleRep_momentMap_eq_pi_div_two :
    ∃ x : RepSpace, IsIrreducibleRep x ∧
      momentMap x = ![Real.pi / 2, Real.pi / 2, Real.pi / 2] :=
  ⟨mkRep quarterTurnRep, isIrreducibleRep_mkRep_quarterTurnRep, momentMap_mkRep_quarterTurnRep⟩

end Trinion

end Papers.arxiv_2506_16681

end
