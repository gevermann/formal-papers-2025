module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2506_12360.AT1Existence

/-!
# Conforming `P₁` Finite Element Discretization, Discrete Weak Formulation, and Solvability

This module formalizes under standard Lean axioms Section 3 and Subsection 3.2 of Fernando and
Mallikarjunaiah (`arXiv:2506.12360v1`): the planar reference simplex `refSimplex2D` and affine
element chart bridge, nodal `P₁` Lagrange basis Kronecker delta, conforming `P₁` spaces,
element-sum discrete variational forms and domain-integral identities, discrete displacement and
phase-field solvability, the zero-load unit-square counterexample, crack-space solvability, and
unconditional discrete constrained two-field `AT1` minimization.

## Main declarations

* `Papers.«arxiv-2506.12360».refSimplex2D`, `Papers.«arxiv-2506.12360».triangleNodalBasisP1`.
* `Papers.«arxiv-2506.12360».feSpace`, `Papers.«arxiv-2506.12360».constFE`,
  `Papers.«arxiv-2506.12360».feSpaceHomDirichlet`, `Papers.«arxiv-2506.12360».feSpaceCrack`.
* `Papers.«arxiv-2506.12360».discBilinearA1`, `Papers.«arxiv-2506.12360».discBilinearA2`,
  `Papers.«arxiv-2506.12360».discLinearL2`, `Papers.«arxiv-2506.12360».discAT1Energy`.
* `Papers.«arxiv-2506.12360».existsUnique_discWeakDisplacement`,
  `Papers.«arxiv-2506.12360».existsUnique_discWeakPhase_of_grad_pos`,
  `Papers.«arxiv-2506.12360».not_exists_discWeakPhase_zeroLoad_unitSquare`,
  `Papers.«arxiv-2506.12360».existsUnique_discWeakPhase_crackSpace`,
  `Papers.«arxiv-2506.12360».exists_discConstrainedTwoFieldMinimizer`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`),
Section 3 (lines 377–402) and Subsection 3.2 (`\begin{dwf}`, lines 424–440, Eqs. `(24a)`–`(24b)`).

## Formalization notes

In `\begin{dwf}` (`arXiv:2506.12360v1`, lines 430–438), posing Eq. `(24b)` on unrestricted
$\mathcal{S}_h$ fails at zero Dirichlet load ($g_h = 0 \implies u_h = 0$): testing against
$1 \in \mathcal{S}_h$ yields $0 = \frac{G_c}{c_v}\sum_{K \in T_h}\int_K \xi^{-1}\,dx > 0$
(`not_exists_discWeakPhase_zeroLoad_unitSquare`). Unique solvability holds on $\mathcal{S}_h$ iff
$\|\nabla_h u_h\|_{L^2(\Omega)}^2 > 0$, holds for all $u_h$ on $\mathcal{S}^n_{cr,h}$ when
$\mathscr{F}_h^{CR} \ne \emptyset$, and holds unconditionally for constrained minimization.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_12360

open Bornology Filter FiniteElement Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-! ### 1. Reference Simplex, Element Affine Maps, Nodal `P₁` Basis, and Conforming Spaces -/

section ReferenceSimplexAndNodalBasis

/-- Open planar reference simplex $\widehat{\tau} = \{z \in \mathbb{R}^2 : z_0, z_1 > 0,\
z_0 + z_1 < 1\}$. -/
def refSimplex2D : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}
theorem refSimplex2D_def : refSimplex2D = {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1} := by rfl

@[simp, grind =]
theorem mem_refSimplex2D_iff {z : Fin 2 → ℝ} :
    z ∈ refSimplex2D ↔ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1 := by rfl

theorem isOpen_refSimplex2D : IsOpen refSimplex2D :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem convex_refSimplex2D : Convex ℝ refSimplex2D := by
  intro x hx y hy a b ha hb hab; rw [mem_refSimplex2D_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb hy.1.le),
      add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2.1) (mul_nonneg hb hy.2.1.le),
      by nlinarith [hx.2.2, hy.2.2]⟩

theorem nonempty_refSimplex2D : refSimplex2D.Nonempty :=
  ⟨fun _ ↦ (1 / 3 : ℝ), by rw [mem_refSimplex2D_iff]; norm_num⟩

theorem closure_refSimplex2D_eq :
    closure refSimplex2D = {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))))
    fun z hz ↦ ?_
  let z0 : Fin 2 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let seq : ℕ → Fin 2 → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • z + ((n : ℝ) + 2)⁻¹ • z0
  have hmem (n : ℕ) : seq n ∈ refSimplex2D := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ (by norm_num) hn
    rw [mem_refSimplex2D_iff]; simp only [seq, z0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hz.1], by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩
  have htend : Tendsto seq atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ by
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).mul
      (tendsto_const_nhds (x := z i))).add (hinv0.mul (tendsto_const_nhds (x := z0 i)))
  exact mem_closure_of_tendsto htend (.of_forall hmem)

private lemma barycentricCoord_refAffineEquiv_two (S : Tri2) (hdim : Module.finrank ℝ Euc2 = 2)
    (z : Fin 2 → ℝ) : barycentricCoord S 0 (S.refAffineEquiv hdim z) = z 0 ∧
      barycentricCoord S 1 (S.refAffineEquiv hdim z) = z 1 ∧
      barycentricCoord S 2 (S.refAffineEquiv hdim z) = 1 - z 0 - z 1 := by
  let w : Fin 3 → ℝ := ![z 0, z 1, 1 - z 0 - z 1]
  have hw : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]
  have hcomb : S.refAffineEquiv hdim z = Finset.univ.affineCombination ℝ S.points w := by
    rw [S.refAffineEquiv_apply_eq_barycentric hdim z, Fin.sum_univ_two, Fin.sum_univ_two,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    change (1 - (z 0 + z 1)) • S.points 2 + (z 0 • S.points 0 + z 1 • S.points 1) =
      z 0 • S.points 0 + z 1 • S.points 1 + (1 - z 0 - z 1) • S.points 2; module
  have hc (i : Fin 3) : barycentricCoord S i (S.refAffineEquiv hdim z) = w i := by
    rw [hcomb, barycentricCoord_def]
    exact (simplexAffineBasis S).coord_apply_combination_of_mem (Finset.mem_univ i) hw
  exact ⟨hc 0, hc 1, hc 2⟩

/-- `S.refAffineEquiv` maps `closure refSimplex2D` onto `S.closedInterior`. -/
theorem image_closure_refSimplex2D_refAffineEquiv (S : Tri2) :
    S.refAffineEquiv (by simp : Module.finrank ℝ Euc2 = 2) '' closure refSimplex2D =
      S.closedInterior := by
  let hdim : Module.finrank ℝ Euc2 = 2 := by simp
  rw [closure_refSimplex2D_eq]; ext y; constructor
  · rintro ⟨z, hz, rfl⟩; obtain ⟨hb0, hb1, hb2⟩ := barycentricCoord_refAffineEquiv_two S hdim z
    rw [mem_closedInterior_iff_barycentricCoord_nonneg]; intro i; fin_cases i
    · change 0 ≤ barycentricCoord S 0 (S.refAffineEquiv hdim z); linarith [hz.1]
    · change 0 ≤ barycentricCoord S 1 (S.refAffineEquiv hdim z); linarith [hz.2.1]
    · change 0 ≤ barycentricCoord S 2 (S.refAffineEquiv hdim z); linarith [hz.2.2]
  · intro hy; let z : Fin 2 → ℝ := fun j ↦ barycentricCoord S (Fin.castSucc j) y
    have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg S y).mp hy
    have hsum := sum_barycentricCoord S y; rw [Fin.sum_univ_three] at hsum
    refine ⟨z, ⟨hnn 0, hnn 1, by change barycentricCoord S 0 y + barycentricCoord S 1 y ≤ 1
                                 linarith [hnn 2]⟩, ?_⟩
    rw [S.refAffineEquiv_apply_eq_barycentric _ z, Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 - (barycentricCoord S 0 y + barycentricCoord S 1 y)) • S.points 2 +
      (barycentricCoord S 0 y • S.points 0 + barycentricCoord S 1 y • S.points 1) = y
    have hc := (simplexAffineBasis S).affineCombination_coord_eq_self y
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis S).sum_coord_apply_eq_one y), Fin.sum_univ_three] at hc
    simp only [← barycentricCoord_def, simplexAffineBasis_apply] at hc
    rw [show 1 - (barycentricCoord S 0 y + barycentricCoord S 1 y) = barycentricCoord S 2 y by
      linarith]; exact Eq.trans (by module) hc

/-- Vertex enumeration in `MvPolynomial.PrincipalLattice 2 1`. -/
def triangleVertexLattice (i : Fin 3) : MvPolynomial.PrincipalLattice 2 1 := match i with
  | 0 => ⟨![1, 0], by decide⟩ | 1 => ⟨![0, 1], by decide⟩ | 2 => ⟨![0, 0], by decide⟩
theorem triangleVertexLattice_def (i : Fin 3) : triangleVertexLattice i = match i with
    | 0 => ⟨![1, 0], by decide⟩ | 1 => ⟨![0, 1], by decide⟩ | 2 => ⟨![0, 0], by decide⟩ := by rfl

@[simp, grind =]
theorem principalNode_triangleVertexLattice (S : Tri2) (i : Fin 3) :
    S.principalNode (triangleVertexLattice i) = S.points i := by
  rw [S.principalNode_eq_sum_smul, Fin.sum_univ_three]
  change Affine.Simplex.principalWeights 2 1 (triangleVertexLattice i) (Fin.castSucc 0) •
      S.points 0 + Affine.Simplex.principalWeights 2 1 (triangleVertexLattice i)
        (Fin.castSucc 1) • S.points 1 +
    Affine.Simplex.principalWeights 2 1 (triangleVertexLattice i) (Fin.last 2) • S.points 2 = _
  rw [Affine.Simplex.principalWeights_castSucc_of_pos one_pos (triangleVertexLattice i) 0,
    Affine.Simplex.principalWeights_castSucc_of_pos one_pos (triangleVertexLattice i) 1,
    Affine.Simplex.principalWeights_last_of_pos one_pos (triangleVertexLattice i)]
  fin_cases i <;>
    simp [triangleVertexLattice, MvPolynomial.barycentricSlack_def, Fin.sum_univ_two]

theorem bijective_triangleVertexLattice : Function.Bijective triangleVertexLattice := by
  refine (Fintype.bijective_iff_injective_and_card triangleVertexLattice).mpr
    ⟨fun i j hij ↦ ?_, by rw [Fintype.card_fin, MvPolynomial.card_principalLattice]; decide⟩
  fin_cases i <;> fin_cases j <;> simp_all [triangleVertexLattice]

/-- Element-level Lagrange `P₁` nodal basis polynomial $\varphi_{S, i} \in \mathbb{P}_1$. -/
def triangleNodalBasisP1 (S : Tri2) (i : Fin 3) : Module.polyFunSubmodule Euc2 1 :=
  (S.isUnisolvent_polyFunSubmodule_euclidean_principalNode 1).nodalBasis (triangleVertexLattice i)
theorem triangleNodalBasisP1_def (S : Tri2) (i : Fin 3) : triangleNodalBasisP1 S i =
    (S.isUnisolvent_polyFunSubmodule_euclidean_principalNode 1).nodalBasis
      (triangleVertexLattice i) := by rfl

/-- **Lagrange `P₁` Kronecker delta**: $\varphi_{S, i}(z_j) = \delta_{ij}$ at vertices of `S`. -/
theorem triangleNodalBasisP1_apply_vertex (S : Tri2) (i j : Fin 3) :
    (triangleNodalBasisP1 S i : Euc2 → ℝ) (S.points j) = if i = j then 1 else 0 := by
  rw [triangleNodalBasisP1_def, ← principalNode_triangleVertexLattice S j]; by_cases hij : i = j
  · subst hij; simpa using (S.isUnisolvent_polyFunSubmodule_euclidean_principalNode
      1).apply_nodalBasis_self (triangleVertexLattice i)
  · simpa [hij] using (S.isUnisolvent_polyFunSubmodule_euclidean_principalNode
      1).apply_nodalBasis_of_ne fun h ↦ hij (bijective_triangleVertexLattice.1 h)

theorem coe_triangleNodalBasisP1_eq_eval_refAffineEquiv (S : Tri2) (i : Fin 3) :
    (triangleNodalBasisP1 S i : Euc2 → ℝ) = fun x ↦ MvPolynomial.eval
      ((S.refAffineEquiv (by simp : Module.finrank ℝ Euc2 = 2)).symm x)
      (MvPolynomial.simplicialRefLagrange (triangleVertexLattice i)) :=
  S.coe_nodalBasis_polyFunSubmodule_principalNode finrank_euclideanSpace_fin one_pos
    (triangleVertexLattice i)

end ReferenceSimplexAndNodalBasis

section DiscreteSpaces

variable {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}

/-- Conforming scalar piecewise linear (`P₁`) Lagrange finite element space $\mathcal{S}_h$. -/
abbrev feSpace (hmesh : IsConformingMesh Ω mesh σ Q) := ConformingScalarFE hmesh 1

/-- Constant scalar functions belong to the planar `P₁` polynomial space. -/
theorem const_mem_polyFunSubmodule (c : ℝ) :
    Function.const Euc2 c ∈ Module.polyFunSubmodule Euc2 1 :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), fun _ ↦ by simp⟩

/-- Constant conforming `P₁` finite element equal to `c` on `closure Ω` and `0` outside. -/
def constFE (hmesh : IsConformingMesh Ω mesh σ Q) (c : ℝ) : feSpace hmesh :=
  toConformingScalarFE hmesh ⟨Function.const _ c, ⟨continuousOn_const, fun _ _ ↦
    ⟨Function.const _ c, const_mem_polyFunSubmodule c, fun _ _ ↦ rfl⟩⟩⟩
theorem constFE_def (hmesh : IsConformingMesh Ω mesh σ Q) (c : ℝ) : constFE hmesh c =
    toConformingScalarFE hmesh ⟨Function.const _ c, ⟨continuousOn_const, fun _ _ ↦
      ⟨Function.const _ c, const_mem_polyFunSubmodule c, fun _ _ ↦ rfl⟩⟩⟩ := by rfl

theorem constFE_apply_of_mem_closure (hmesh : IsConformingMesh Ω mesh σ Q) (c : ℝ) {x : Euc2}
    (hx : x ∈ closure Ω) : constFE hmesh c x = c := by
  rw [constFE_def, toConformingScalarFE_apply_of_mem_closure hmesh _ hx]; rfl

theorem constFE_apply_of_mem (hmesh : IsConformingMesh Ω mesh σ Q) (c : ℝ) {x : Euc2}
    (hx : x ∈ Ω) : constFE hmesh c x = c :=
  constFE_apply_of_mem_closure hmesh c (subset_closure hx)

theorem constFE_ne_zero (hmesh : IsConformingMesh Ω mesh σ Q) {c : ℝ} (hc : c ≠ 0) :
    constFE hmesh c ≠ 0 := fun h0 ↦ hc <| by
  obtain ⟨x₀, hx₀⟩ := hmesh.nonempty_domain
  have hx := congrArg (fun f : feSpace hmesh ↦ f x₀) h0
  rwa [constFE_apply_of_mem hmesh c hx₀, ConformingFE.coe_zero, Pi.zero_apply] at hx

@[simp, grind =]
theorem grad_constFE (hmesh : IsConformingMesh Ω mesh σ Q) (c : ℝ) :
    (constFE hmesh c).grad = 0 := by
  ext x m; change (piecewiseGrad (ConformingFE.toSubmoduleLM (constFE hmesh c)) x).ofLp m = 0
  rw [piecewiseGrad_def, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  have hrep : localPolyRep T.2 (ConformingFE.toSubmoduleLM (constFE hmesh c)) =
      ⟨Function.const _ c, const_mem_polyFunSubmodule c⟩ := localPolyRep_eq_of_eqOn T.2 fun y hy ↦
    constFE_apply_of_mem_closure hmesh c (hmesh.closedInterior_subset_closure T.2 hy)
  rw [hrep]; by_cases hx : x ∈ interior T.1.closedInterior <;> simp [hx]

/-- Homogeneous Dirichlet `P₁` subspace $\mathcal{S}_{d,h}$ vanishing on facets `ΓD`. -/
def feSpaceHomDirichlet (hmesh : IsConformingMesh Ω mesh σ Q) (ΓD : Finset (Tri2 × Fin 3)) :
    Submodule ℝ (feSpace hmesh) := zeroOnFacetsScalarSubmodule hmesh 1 ΓD
theorem feSpaceHomDirichlet_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (ΓD : Finset (Tri2 × Fin 3)) :
    feSpaceHomDirichlet hmesh ΓD = zeroOnFacetsScalarSubmodule hmesh 1 ΓD := by rfl

@[simp, grind =]
theorem mem_feSpaceHomDirichlet_iff {hmesh : IsConformingMesh Ω mesh σ Q}
    {ΓD : Finset (Tri2 × Fin 3)} {φh : feSpace hmesh} :
    φh ∈ feSpaceHomDirichlet hmesh ΓD ↔ ∀ b ∈ ΓD, ∀ x ∈ simplexFace b.1 b.2, φh x = 0 := by
  rw [feSpaceHomDirichlet_def, mem_zeroOnFacetsScalarSubmodule_iff]

/-- Inhomogeneous Dirichlet `P₁` affine trial set $\mathcal{S}^n_{g,h}$. -/
def feSpaceInhomDirichlet (hmesh : IsConformingMesh Ω mesh σ Q) (ΓD : Finset (Tri2 × Fin 3))
    (gh : feSpace hmesh) : Set (feSpace hmesh) := {uh | uh - gh ∈ feSpaceHomDirichlet hmesh ΓD}
theorem feSpaceInhomDirichlet_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (ΓD : Finset (Tri2 × Fin 3)) (gh : feSpace hmesh) :
    feSpaceInhomDirichlet hmesh ΓD gh = {uh | uh - gh ∈ feSpaceHomDirichlet hmesh ΓD} := by rfl

@[simp, grind =]
theorem mem_feSpaceInhomDirichlet_iff {hmesh : IsConformingMesh Ω mesh σ Q}
    {ΓD : Finset (Tri2 × Fin 3)} {gh uh : feSpace hmesh} :
    uh ∈ feSpaceInhomDirichlet hmesh ΓD gh ↔ uh - gh ∈ feSpaceHomDirichlet hmesh ΓD := by rfl

theorem self_mem_feSpaceInhomDirichlet (hmesh : IsConformingMesh Ω mesh σ Q)
    (ΓD : Finset (Tri2 × Fin 3)) (gh : feSpace hmesh) :
    gh ∈ feSpaceInhomDirichlet hmesh ΓD gh := by
  rw [mem_feSpaceInhomDirichlet_iff, sub_self]; exact Submodule.zero_mem _

/-- Cracked mesh facets $\mathscr{F}_h^{CR}$ where $\psi_h \le \mathrm{tol}_{CR}$ pointwise. -/
def crackedMeshFacets (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh) (tolCR : ℝ) :
    Finset (Tri2 × Fin 3) := @Finset.filter _ (fun p ↦ ∀ z ∈ simplexFace p.1 p.2, ψh z ≤ tolCR)
      (Classical.decPred _) (mesh ×ˢ Finset.univ)
theorem crackedMeshFacets_def (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh)
    (tolCR : ℝ) : crackedMeshFacets hmesh ψh tolCR =
      @Finset.filter _ (fun p ↦ ∀ z ∈ simplexFace p.1 p.2, ψh z ≤ tolCR)
        (Classical.decPred _) (mesh ×ˢ Finset.univ) := by rfl

@[simp, grind =]
theorem mem_crackedMeshFacets_iff {hmesh : IsConformingMesh Ω mesh σ Q} {ψh : feSpace hmesh}
    {tolCR : ℝ} {p : Tri2 × Fin 3} : p ∈ crackedMeshFacets hmesh ψh tolCR ↔
      p.1 ∈ mesh ∧ ∀ z ∈ simplexFace p.1 p.2, ψh z ≤ tolCR := by rw [crackedMeshFacets_def]; simp

/-- Discrete crack region $C_h = \bigcup_{f \in \mathscr{F}_h^{CR}} \bar{f}$. -/
def discreteCrackRegion (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh)
    (tolCR : ℝ) : Set Euc2 := ⋃ p ∈ crackedMeshFacets hmesh ψh tolCR, simplexFace p.1 p.2
theorem discreteCrackRegion_def (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh)
    (tolCR : ℝ) : discreteCrackRegion hmesh ψh tolCR =
      ⋃ p ∈ crackedMeshFacets hmesh ψh tolCR, simplexFace p.1 p.2 := by rfl

@[simp, grind =]
theorem mem_discreteCrackRegion_iff {hmesh : IsConformingMesh Ω mesh σ Q} {ψh : feSpace hmesh}
    {tolCR : ℝ} {z : Euc2} : z ∈ discreteCrackRegion hmesh ψh tolCR ↔
      ∃ p ∈ crackedMeshFacets hmesh ψh tolCR, z ∈ simplexFace p.1 p.2 := by
  simp only [discreteCrackRegion_def, mem_iUnion, exists_prop]

/-- Crack-irreversible conforming `P₁` subspace $\mathcal{S}^n_{cr,h}$. -/
def feSpaceCrack (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh) (tolCR : ℝ) :
    Submodule ℝ (feSpace hmesh) :=
  zeroOnFacetsScalarSubmodule hmesh 1 (crackedMeshFacets hmesh ψh tolCR)
theorem feSpaceCrack_def (hmesh : IsConformingMesh Ω mesh σ Q) (ψh : feSpace hmesh) (tolCR : ℝ) :
    feSpaceCrack hmesh ψh tolCR =
      zeroOnFacetsScalarSubmodule hmesh 1 (crackedMeshFacets hmesh ψh tolCR) := by rfl

@[simp, grind =]
theorem mem_feSpaceCrack_iff {hmesh : IsConformingMesh Ω mesh σ Q} {ψh : feSpace hmesh}
    {tolCR : ℝ} {φh : feSpace hmesh} : φh ∈ feSpaceCrack hmesh ψh tolCR ↔
      ∀ p ∈ crackedMeshFacets hmesh ψh tolCR, ∀ z ∈ simplexFace p.1 p.2, φh z = 0 := by
  rw [feSpaceCrack_def, mem_zeroOnFacetsScalarSubmodule_iff]

theorem mem_feSpaceCrack_iff_eq_zero_on_discreteCrackRegion
    {hmesh : IsConformingMesh Ω mesh σ Q} {ψh : feSpace hmesh} {tolCR : ℝ} {φh : feSpace hmesh} :
    φh ∈ feSpaceCrack hmesh ψh tolCR ↔ ∀ z ∈ discreteCrackRegion hmesh ψh tolCR, φh z = 0 := by
  rw [mem_feSpaceCrack_iff]; simp only [mem_discreteCrackRegion_iff]
  exact ⟨fun h z ⟨p, hp, hz⟩ ↦ h p hp z hz, fun h p hp z hz ↦ h z ⟨p, hp, hz⟩⟩

end DiscreteSpaces

/-! ### 2. Subsection 3.2 Discrete Weak Formulation and Domain-Integral Identities -/

section DiscreteVariationalForms

variable {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}

/-- Element-sum discrete displacement bilinear form. -/
def discBilinearA1 (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh uh φh : feSpace hmesh) : ℝ := ∑ K ∈ mesh, ∫ x in K.closedInterior,
      μ * degradationWeight η (vh x) * ⟪uh.grad x, φh.grad x⟫_ℝ ∂volume
theorem discBilinearA1_def (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh uh φh : feSpace hmesh) : discBilinearA1 hmesh μ η vh uh φh = ∑ K ∈ mesh,
      ∫ x in K.closedInterior,
        μ * degradationWeight η (vh x) * ⟪uh.grad x, φh.grad x⟫_ℝ ∂volume := by rfl

/-- Element-sum discrete phase-field bilinear form. -/
def discBilinearA2 (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ) (ξ : Euc2 → ℝ)
    (uh vh φh : feSpace hmesh) : ℝ :=
  (∑ K ∈ mesh, ∫ x in K.closedInterior, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * vh x * φh x ∂volume) +
    (2 * Gc / cv) * ∑ K ∈ mesh, ∫ x in K.closedInterior, ξ x * ⟪vh.grad x, φh.grad x⟫_ℝ ∂volume
theorem discBilinearA2_def (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ) (ξ : Euc2 → ℝ)
    (uh vh φh : feSpace hmesh) : discBilinearA2 hmesh μ Gc cv η ξ uh vh φh =
      (∑ K ∈ mesh, ∫ x in K.closedInterior, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * vh x * φh x ∂volume) +
        (2 * Gc / cv) * ∑ K ∈ mesh, ∫ x in K.closedInterior,
          ξ x * ⟪vh.grad x, φh.grad x⟫_ℝ ∂volume := by rfl

/-- Element-sum discrete phase-field linear functional. -/
def discLinearL2 (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ) (ξ : Euc2 → ℝ)
    (φh : feSpace hmesh) : ℝ :=
  (Gc / cv) * ∑ K ∈ mesh, ∫ x in K.closedInterior, (φh x / ξ x) ∂volume
theorem discLinearL2_def (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ) (ξ : Euc2 → ℝ)
    (φh : feSpace hmesh) : discLinearL2 hmesh Gc cv ξ φh =
      (Gc / cv) * ∑ K ∈ mesh, ∫ x in K.closedInterior, (φh x / ξ x) ∂volume := by rfl

@[simp, grind =]
theorem discBilinearA1_zero_left (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh φh : feSpace hmesh) : discBilinearA1 hmesh μ η vh 0 φh = 0 := by
  simp [discBilinearA1_def, show (0 : feSpace hmesh).grad = 0 from ConformingFE.gradLM.map_zero]

private lemma exists_bound_feSpace_val (hmesh : IsConformingMesh Ω mesh σ Q)
    (wh : feSpace hmesh) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖wh x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn wh.continuousOn_closure
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩; by_cases hx : x ∈ closure Ω
  · exact (hC x hx).trans (le_max_left C 0)
  · simp [wh.apply_eq_zero_of_notMem_closure hx]

private lemma measurable_and_bounded_grad (hmesh : IsConformingMesh Ω mesh σ Q)
    (wh : feSpace hmesh) : Measurable wh.grad ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖wh.grad x‖ ≤ M := by
  have heq : wh.grad = fun x ↦ ∑ T ∈ mesh.attach, (interior T.1.closedInterior).indicator
      (gradient (localPolyRep T.2 (ConformingFE.toSubmoduleLM wh) : Euc2 → ℝ)) x := by
    ext x m; change (piecewiseGrad (ConformingFE.toSubmoduleLM wh) x).ofLp m = _
    rw [piecewiseGrad_def]
  have hcont (T : {S // S ∈ mesh}) :
      Continuous (gradient (localPolyRep T.2 (ConformingFE.toSubmoduleLM wh) : Euc2 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localPolyRep T.2 (ConformingFE.toSubmoduleLM wh)).2).2
  refine ⟨heq ▸ Finset.measurable_sum mesh.attach fun T _ ↦
    (hcont T).measurable.indicator isOpen_interior.measurableSet, ?_⟩
  choose C hC using fun T : {S // S ∈ mesh} ↦
    (isCompact_closedInterior T.1).exists_bound_of_continuousOn (hcont T).continuousOn
  refine ⟨∑ T ∈ mesh.attach, max (C T) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun x ↦ ?_⟩
  rw [heq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
  by_cases hx : x ∈ interior T.1.closedInterior
  · rw [Set.indicator_of_mem hx]; exact (hC T x (interior_subset hx)).trans (le_max_left _ _)
  · simp [hx]

private lemma integrableOn_of_bounded_domain (hmesh : IsConformingMesh Ω mesh σ Q) {f : Euc2 → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω)) (M : ℝ)
    (hbound : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ M) : IntegrableOn f Ω volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (memLp_top_of_bound hf_meas M hbound).integrable le_top
private lemma aestronglyMeasurable_feSpace (hmesh : IsConformingMesh Ω mesh σ Q)
    (wh : feSpace hmesh) : AEStronglyMeasurable (wh : Euc2 → ℝ) (volume.restrict Ω) :=
  (wh.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
private lemma integrableOn_weighted_grad (hmesh : IsConformingMesh Ω mesh σ Q) {w : Euc2 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω)) {Cw : ℝ} (hw_nn : 0 ≤ Cw)
    (hw_bd : ∀ᵐ x ∂volume.restrict Ω, ‖w x‖ ≤ Cw) (u φ : feSpace hmesh) :
    IntegrableOn (fun x ↦ w x * ⟪u.grad x, φ.grad x⟫_ℝ) Ω volume := by
  obtain ⟨hmu, Mu, hMu0, hMu⟩ := measurable_and_bounded_grad hmesh u
  obtain ⟨hmφ, Mφ, _, hMφ⟩ := measurable_and_bounded_grad hmesh φ
  refine integrableOn_of_bounded_domain hmesh
    (hw_meas.mul (hmu.aestronglyMeasurable.inner hmφ.aestronglyMeasurable)) (Cw * (Mu * Mφ)) ?_
  filter_upwards [hw_bd] with x hx; rw [norm_mul]; exact mul_le_mul hx
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hMu x) (hMφ x) (norm_nonneg _) hMu0))
    (norm_nonneg _) hw_nn
private lemma integrableOn_weighted_val (hmesh : IsConformingMesh Ω mesh σ Q) {w : Euc2 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω)) {Cw : ℝ} (hw_nn : 0 ≤ Cw)
    (hw_bd : ∀ᵐ x ∂volume.restrict Ω, ‖w x‖ ≤ Cw) (v φ : feSpace hmesh) :
    IntegrableOn (fun x ↦ w x * v x * φ x) Ω volume := by
  obtain ⟨Mv, hMv0, hMv⟩ := exists_bound_feSpace_val hmesh v
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_feSpace_val hmesh φ
  refine integrableOn_of_bounded_domain hmesh
    ((hw_meas.mul (aestronglyMeasurable_feSpace hmesh v)).mul
      (aestronglyMeasurable_feSpace hmesh φ)) (Cw * (Mv * Mφ)) ?_
  filter_upwards [hw_bd] with x hx; rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul hx (mul_le_mul (hMv x) (hMφ x) (norm_nonneg _) hMv0) (by positivity) hw_nn
private def mkSymmBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V → ℝ)
    (hc : ∀ u v, f u v = f v u) (ha : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (hs : ∀ (r : ℝ) u v, f (r • u) v = r • f u v) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ f ha hs (fun u v₁ v₂ ↦ by rw [hc, ha, hc v₁, hc v₂])
    (fun r u v ↦ by rw [hc, hs, hc])
private def weightedGradLM (hmesh : IsConformingMesh Ω mesh σ Q) {w : Euc2 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω)) {Cw : ℝ} (hw_nn : 0 ≤ Cw)
    (hw_bd : ∀ᵐ x ∂volume.restrict Ω, ‖w x‖ ≤ Cw) : feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  mkSymmBilin (fun u φ ↦ ∫ x in Ω, w x * ⟪u.grad x, φ.grad x⟫_ℝ ∂volume)
    (fun _ _ ↦ setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by rw [real_inner_comm])
    (fun u₁ u₂ φ ↦ by
      rw [← integral_add (integrableOn_weighted_grad hmesh hw_meas hw_nn hw_bd u₁ φ)
        (integrableOn_weighted_grad hmesh hw_meas hw_nn hw_bd u₂ φ)]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
        rw [show (u₁ + u₂).grad x = u₁.grad x + u₂.grad x from
          congrFun (ConformingFE.gradLM.map_add u₁ u₂) x, inner_add_left, mul_add])
    (fun r u _ ↦ by
      simp only [smul_eq_mul, ← integral_const_mul]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
        rw [show (r • u).grad x = r • u.grad x from
          congrFun (ConformingFE.gradLM.map_smul r u) x, real_inner_smul_left]; ring)
private def weightedValLM (hmesh : IsConformingMesh Ω mesh σ Q) {w : Euc2 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω)) {Cw : ℝ} (hw_nn : 0 ≤ Cw)
    (hw_bd : ∀ᵐ x ∂volume.restrict Ω, ‖w x‖ ≤ Cw) : feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  mkSymmBilin (fun v φ ↦ ∫ x in Ω, w x * v x * φ x ∂volume)
    (fun _ _ ↦ setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by ring)
    (fun v₁ v₂ φ ↦ by
      rw [← integral_add (integrableOn_weighted_val hmesh hw_meas hw_nn hw_bd v₁ φ)
        (integrableOn_weighted_val hmesh hw_meas hw_nn hw_bd v₂ φ)]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by
        simp only [ConformingFE.coe_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [smul_eq_mul, ← integral_const_mul]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by
        simp only [ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
private lemma a1_weight_meas_bd (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh : feSpace hmesh) :
    AEStronglyMeasurable (fun x ↦ μ * degradationWeight η (vh x)) (volume.restrict Ω) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict Ω, ‖μ * degradationWeight η (vh x)‖ ≤ C := by
  obtain ⟨Mv, _, hMv⟩ := exists_bound_feSpace_val hmesh vh
  refine ⟨aestronglyMeasurable_const.mul ((continuous_degradationWeight
      η).comp_aestronglyMeasurable (aestronglyMeasurable_feSpace hmesh vh)),
    ‖μ‖ * (‖1 - η‖ * Mv ^ 2 + ‖η‖), by positivity, .of_forall fun x ↦ ?_⟩
  rw [norm_mul, degradationWeight_def]; refine mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg μ)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hMv x) 2) (norm_nonneg _)
private lemma a2_react_weight_meas_bd (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (uh : feSpace hmesh) :
    AEStronglyMeasurable (fun x ↦ μ * ‖uh.grad x‖ ^ 2 * (1 - η)) (volume.restrict Ω) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict Ω, ‖μ * ‖uh.grad x‖ ^ 2 * (1 - η)‖ ≤ C := by
  obtain ⟨hmu, Mu, _, hMu⟩ := measurable_and_bounded_grad hmesh uh
  refine ⟨(aestronglyMeasurable_const.mul (hmu.aestronglyMeasurable.norm.pow 2)).mul
    aestronglyMeasurable_const, ‖μ‖ * Mu ^ 2 * ‖1 - η‖, by positivity, .of_forall fun x ↦ ?_⟩
  simp only [norm_mul, norm_pow, norm_norm]; exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hMu x) 2) (norm_nonneg μ))
    (norm_nonneg _)
private lemma xi_bound_ae {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) :
    ∀ᵐ x ∂volume.restrict Ω, ‖ξ x‖ ≤ max |ξMin| |ξMax| := by
  filter_upwards [hξ_bounds] with x hx; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_abs_self (-ξMin), abs_neg ξMin, le_max_left |ξMin| |ξMax|, hx.1],
    by linarith [le_abs_self ξMax, le_max_right |ξMin| |ξMax|, hx.2]⟩
private lemma integrableOn_l2_domain (hmesh : IsConformingMesh Ω mesh σ Q) {ξ : Euc2 → ℝ}
    {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (φh : feSpace hmesh) :
    IntegrableOn (fun x ↦ φh x / ξ x) Ω volume := by
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_bound_feSpace_val hmesh φh
  refine integrableOn_of_bounded_domain hmesh
    ((aestronglyMeasurable_feSpace hmesh φh).div₀ hξ_meas) (Mφ / ξMin) ?_
  filter_upwards [hξ_bounds] with x hx
  rw [norm_div, Real.norm_of_nonneg (hξMin.trans_le hx.1).le]
  exact div_le_div₀ hMφ0 (hMφ x) hξMin hx.1

/-- **Exact domain-integral identity for `discBilinearA1`** over $\Omega$. -/
theorem discBilinearA1_eq_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh uh φh : feSpace hmesh) : discBilinearA1 hmesh μ η vh uh φh =
      ∫ x in Ω, μ * degradationWeight η (vh x) * ⟪uh.grad x, φh.grad x⟫_ℝ ∂volume := by
  obtain ⟨hw_m, Cw, hCw, hw_b⟩ := a1_weight_meas_bd hmesh μ η vh
  rw [discBilinearA1_def, ← hmesh.setIntegral_eq_sum_closedInterior
    (integrableOn_weighted_grad hmesh hw_m hCw hw_b uh φh)]

/-- **Split domain-integral identity for `discBilinearA2`** over $\Omega$. -/
theorem discBilinearA2_eq_add_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh vh φh : feSpace hmesh) :
    discBilinearA2 hmesh μ Gc cv η ξ uh vh φh =
      (∫ x in Ω, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * vh x * φh x ∂volume) +
        (2 * Gc / cv) * ∫ x in Ω, ξ x * ⟪vh.grad x, φh.grad x⟫_ℝ ∂volume := by
  obtain ⟨hr_m, Cr, hCr, hr_b⟩ := a2_react_weight_meas_bd hmesh μ η uh
  rw [discBilinearA2_def, ← hmesh.setIntegral_eq_sum_closedInterior
      (integrableOn_weighted_val hmesh hr_m hCr hr_b vh φh),
    ← hmesh.setIntegral_eq_sum_closedInterior
      (integrableOn_weighted_grad hmesh hξ_meas (by positivity) (xi_bound_ae hξ_bounds) vh φh)]

/-- **Combined domain-integral identity for `discBilinearA2`** over $\Omega$. -/
theorem discBilinearA2_eq_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh vh φh : feSpace hmesh) :
    discBilinearA2 hmesh μ Gc cv η ξ uh vh φh =
      ∫ x in Ω, (μ * ‖uh.grad x‖ ^ 2 * (1 - η) * vh x * φh x +
        (2 * Gc / cv) * (ξ x * ⟪vh.grad x, φh.grad x⟫_ℝ)) ∂volume := by
  obtain ⟨hr_m, Cr, hCr, hr_b⟩ := a2_react_weight_meas_bd hmesh μ η uh
  rw [discBilinearA2_eq_add_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds uh vh φh,
    ← integral_const_mul, ← integral_add (integrableOn_weighted_val hmesh hr_m hCr hr_b vh φh)
      ((integrableOn_weighted_grad hmesh hξ_meas (by positivity)
        (xi_bound_ae hξ_bounds) vh φh).const_mul (2 * Gc / cv))]

/-- **Exact domain-integral identity for `discLinearL2`** over $\Omega$. -/
theorem discLinearL2_eq_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξMin : 0 < ξMin) (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (φh : feSpace hmesh) :
    discLinearL2 hmesh Gc cv ξ φh = (Gc / cv) * ∫ x in Ω, (φh x / ξ x) ∂volume := by
  rw [discLinearL2_def, ← hmesh.setIntegral_eq_sum_closedInterior
    (integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds φh)]

private def discBilinearA1LM (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh : feSpace hmesh) : feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  let h := a1_weight_meas_bd hmesh μ η vh
  weightedGradLM hmesh h.1 h.2.choose_spec.1 h.2.choose_spec.2

private lemma discBilinearA1LM_apply (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh uh φh : feSpace hmesh) :
    discBilinearA1LM hmesh μ η vh uh φh = discBilinearA1 hmesh μ η vh uh φh :=
  (discBilinearA1_eq_setIntegral hmesh μ η vh uh φh).symm

private def xiGradLM (hmesh : IsConformingMesh Ω mesh σ Q) {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) :
    feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  weightedGradLM hmesh hξ_meas ((abs_nonneg ξMin).trans (le_max_left _ _)) (xi_bound_ae hξ_bounds)

private def discBilinearA2LM (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh : feSpace hmesh) :
    feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  let hr := a2_react_weight_meas_bd hmesh μ η uh
  weightedValLM hmesh hr.1 hr.2.choose_spec.1 hr.2.choose_spec.2 +
    (2 * Gc / cv) • xiGradLM hmesh hξ_meas hξ_bounds

private lemma discBilinearA2LM_apply (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh vh φh : feSpace hmesh) :
    discBilinearA2LM hmesh μ Gc cv η hξ_meas hξ_bounds uh vh φh =
      discBilinearA2 hmesh μ Gc cv η ξ uh vh φh :=
  (discBilinearA2_eq_add_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds uh vh φh).symm

private def discLinearL2LM (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ) {ξ : Euc2 → ℝ}
    {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) : feSpace hmesh →ₗ[ℝ] ℝ where
  toFun φh := discLinearL2 hmesh Gc cv ξ φh
  map_add' φ₁ φ₂ := by
    rw [discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds (φ₁ + φ₂),
      discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds φ₁,
      discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds φ₂, ← mul_add,
      ← integral_add (integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds φ₁)
        (integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds φ₂)]
    exact congrArg ((Gc / cv) * ·) <| setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦
      by simp [ConformingFE.coe_add, add_div]
  map_smul' r φh := by
    simp only [RingHom.id_apply, smul_eq_mul,
      discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds]
    rw [show ∫ x in Ω, ((r • φh) x / ξ x) ∂volume = r * ∫ x in Ω, (φh x / ξ x) ∂volume from by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦
        by simp [ConformingFE.coe_smul, mul_div_assoc]]; ring

private lemma discLinearL2LM_apply (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξMin : 0 < ξMin) (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (φh : feSpace hmesh) :
    discLinearL2LM hmesh Gc cv hξ_meas hξMin hξ_bounds φh = discLinearL2 hmesh Gc cv ξ φh := rfl

end DiscreteVariationalForms

/-! ### 3. Discrete Solvability, Zero-Load Counterexample, and Constrained Minimization -/

section DiscreteSolvabilityAndMinimization

variable {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}

/-- Quantitative residual-stiffness coercivity bound for `discBilinearA1`. -/
theorem mul_pressureGradNormSq_le_discBilinearA1 (hmesh : IsConformingMesh Ω mesh σ Q) {μ η : ℝ}
    (hμ : 0 ≤ μ) (hη1 : η ≤ 1) (vh wh : feSpace hmesh) :
    μ * η * pressureGradNormSq hmesh 1 wh ≤ discBilinearA1 hmesh μ η vh wh wh := by
  obtain ⟨hw_m, Cw, hCw, hw_b⟩ := a1_weight_meas_bd hmesh μ η vh
  rw [discBilinearA1_eq_setIntegral, pressureGradNormSq_def, pressureGradInner_def,
    ← integral_const_mul]
  refine integral_mono
    (integrableOn_weighted_grad hmesh aestronglyMeasurable_const (norm_nonneg (μ * η))
      (.of_forall fun _ ↦ le_rfl) wh wh)
    (integrableOn_weighted_grad hmesh hw_m hCw hw_b wh wh) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_degradationWeight hη1 (vh x)) hμ) real_inner_self_nonneg

private lemma pressureGradNormSq_eq_zero_iff_on_zeroOnFacets (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {Γ : Finset (Tri2 × Fin 3)} (hΓ : ∃ p ∈ Γ, p.1 ∈ mesh)
    {wh : feSpace hmesh} (hwh : wh ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ) :
    pressureGradNormSq hmesh 1 wh = 0 ↔ wh = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, pressureGradNormSq_zero]⟩
  obtain ⟨c, hc⟩ := (pressureGradNormSq_eq_zero_iff_const hmesh hconn wh).mp h0
  obtain ⟨p, hpΓ, hpmesh⟩ := hΓ; obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero
    (euclideanHausdorffMeasure_simplexFace_pos p.1 p.2).ne'
  have hz₀_cl := hmesh.closedInterior_subset_closure hpmesh (mem_simplexFace_iff.mp hz₀).1
  have hc0 : c = 0 := (hc z₀ hz₀_cl).symm.trans
    ((mem_zeroOnFacetsScalarSubmodule_iff.mp hwh) p hpΓ z₀ hz₀)
  exact ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ (hc x hx).trans hc0

/-- **Existence and uniqueness of the discrete weak displacement.** -/
theorem existsUnique_discWeakDisplacement (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {ΓD : Finset (Tri2 × Fin 3)} (hΓD : ΓD ⊆ boundaryMeshFacets Ω mesh)
    (hΓD_ne : ΓD.Nonempty) {μ η : ℝ} (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (vh gh : feSpace hmesh) : ∃! uh : feSpace hmesh, uh ∈ feSpaceInhomDirichlet hmesh ΓD gh ∧
      ∀ φh ∈ feSpaceHomDirichlet hmesh ΓD, discBilinearA1 hmesh μ η vh uh φh = 0 := by
  let Vd := feSpaceHomDirichlet hmesh ΓD
  let B : Vd →ₗ[ℝ] Vd →ₗ[ℝ] ℝ := (discBilinearA1LM hmesh μ η vh).compl₁₂ Vd.subtype Vd.subtype
  let ℓ : Vd →ₗ[ℝ] ℝ := -(discBilinearA1LM hmesh μ η vh gh).comp Vd.subtype
  obtain ⟨p₀, hp₀⟩ := hΓD_ne
  have hex_mesh : ∃ p ∈ ΓD, p.1 ∈ mesh := ⟨p₀, hp₀, (mem_boundaryMeshFacets_iff.mp (hΓD hp₀)).1⟩
  have hdef (w : Vd) (hw : w ≠ 0) (hB0 : B w w = 0) : False := by
    have hle := mul_pressureGradNormSq_le_discBilinearA1 hmesh hμ.le hη1 vh w.1
    rw [← discBilinearA1LM_apply, show discBilinearA1LM hmesh μ η vh w.1 w.1 = B w w from rfl,
      hB0] at hle
    exact hw <| Subtype.ext <| (pressureGradNormSq_eq_zero_iff_on_zeroOnFacets hmesh hconn
      hex_mesh (feSpaceHomDirichlet_def hmesh ΓD ▸ w.2)).mp <| by
        nlinarith [mul_pos hμ hη0, pressureGradNormSq_nonneg hmesh w.1]
  obtain ⟨w, hw_sol, hw_uniq⟩ := existsUnique_bilinear_eq_of_definite B hdef ℓ
  refine ⟨gh + w.1, ⟨by rw [mem_feSpaceInhomDirichlet_iff, add_sub_cancel_left]; exact w.2,
    fun φh hφh ↦ ?_⟩, fun uh' ⟨huh'_mem, huh'_eq⟩ ↦ ?_⟩
  · rw [← discBilinearA1LM_apply, map_add, LinearMap.add_apply,
      show discBilinearA1LM hmesh μ η vh w.1 φh = -discBilinearA1LM hmesh μ η vh gh φh from
        hw_sol ⟨φh, hφh⟩, add_neg_cancel]
  · have hw' : (⟨uh' - gh, huh'_mem⟩ : Vd) = w := hw_uniq ⟨uh' - gh, huh'_mem⟩ fun φ ↦ by
      change discBilinearA1LM hmesh μ η vh (uh' - gh) φ.1 = -discBilinearA1LM hmesh μ η vh gh φ.1
      rw [map_sub, LinearMap.sub_apply, discBilinearA1LM_apply, huh'_eq φ.1 φ.2, zero_sub]
    rw [← show uh' - gh = w.1 from congrArg Subtype.val hw', add_sub_cancel]

theorem discWeakDisplacement_eq_zero_of_zero_dirichlet (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {ΓD : Finset (Tri2 × Fin 3)} (hΓD : ΓD ⊆ boundaryMeshFacets Ω mesh)
    (hΓD_ne : ΓD.Nonempty) {μ η : ℝ} (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {vh uh : feSpace hmesh} (huh_mem : uh ∈ feSpaceInhomDirichlet hmesh ΓD 0)
    (huh_eq : ∀ φh ∈ feSpaceHomDirichlet hmesh ΓD, discBilinearA1 hmesh μ η vh uh φh = 0) :
    uh = 0 := (existsUnique_discWeakDisplacement hmesh hconn hΓD hΓD_ne hμ hη0 hη1 vh 0).unique
  ⟨huh_mem, huh_eq⟩
  ⟨self_mem_feSpaceInhomDirichlet hmesh ΓD 0, fun _ _ ↦ discBilinearA1_zero_left _ _ _ _ _⟩

private lemma react_and_diff_lower_bound (hmesh : IsConformingMesh Ω mesh σ Q)
    {μ Gc cv η ξMin ξMax : ℝ} (hμ : 0 ≤ μ) (hη1 : η ≤ 1) (hGc : 0 < Gc) (hcv : 0 < cv)
    {ξ : Euc2 → ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh wh : feSpace hmesh) :
    0 ≤ ∫ x in Ω, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * wh x * wh x ∂volume ∧
      (2 * Gc / cv) * (ξMin * pressureGradNormSq hmesh 1 wh) ≤
        (2 * Gc / cv) * ∫ x in Ω, ξ x * ⟪wh.grad x, wh.grad x⟫_ℝ ∂volume := by
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  refine ⟨integral_nonneg fun x ↦ ?_, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · rw [show μ * ‖uh.grad x‖ ^ 2 * (1 - η) * wh x * wh x =
      μ * (1 - η) * ‖uh.grad x‖ ^ 2 * (wh x) ^ 2 by ring]; positivity
  · rw [pressureGradNormSq_def, pressureGradInner_def, ← integral_const_mul]
    refine integral_mono_ae
      (integrableOn_weighted_grad hmesh aestronglyMeasurable_const (norm_nonneg ξMin)
        (.of_forall fun _ ↦ le_rfl) wh wh)
      (integrableOn_weighted_grad hmesh hξ_meas (by positivity) (xi_bound_ae hξ_bounds) wh wh) ?_
    filter_upwards [hξ_bounds] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 real_inner_self_nonneg

/-- **Necessary and sufficient strict positivity of `discBilinearA2` on $\mathcal{S}_h$**. -/
theorem discBilinearA2_pos_iff_pressureGradNormSq_pos (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {μ Gc cv η ξMin ξMax : ℝ} (hμ : 0 < μ) (hGc : 0 < Gc)
    (hcv : 0 < cv) (hη1 : η < 1) {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh : feSpace hmesh) :
    (∀ wh : feSpace hmesh, wh ≠ 0 → 0 < discBilinearA2 hmesh μ Gc cv η ξ uh wh wh) ↔
      0 < pressureGradNormSq hmesh 1 uh := by
  have hcoeff_u : 0 < μ * (1 - η) := mul_pos hμ (sub_pos.mpr hη1)
  have hconst_eval (c : ℝ) : ∫ x in Ω, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * c * c ∂volume =
      c ^ 2 * (μ * (1 - η) * pressureGradNormSq hmesh 1 uh) := by
    rw [pressureGradNormSq_eq_w1p, norm_gradient_scalarFEToW1p_sq, ← integral_const_mul,
      ← integral_const_mul]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by ring
  constructor
  · intro hpos; have h1 := hpos (constFE hmesh 1) (constFE_ne_zero hmesh one_ne_zero)
    rw [discBilinearA2_eq_add_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds] at h1
    have hr1 : ∫ x in Ω, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * constFE hmesh 1 x *
        constFE hmesh 1 x ∂volume = μ * (1 - η) * pressureGradNormSq hmesh 1 uh := by
      rw [setIntegral_congr_fun hmesh.isOpen.measurableSet
        (g := fun x ↦ μ * ‖uh.grad x‖ ^ 2 * (1 - η) * 1 * 1)
        fun x hx ↦ by rw [constFE_apply_of_mem hmesh 1 hx]]; simpa using hconst_eval 1
    simp only [hr1, grad_constFE, Pi.zero_apply, inner_zero_right, mul_zero, integral_zero,
      add_zero] at h1
    exact pos_of_mul_pos_right h1 hcoeff_u.le
  · intro hgrad wh hwh; rw [discBilinearA2_eq_add_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds]
    obtain ⟨hr_nn, hd_nn⟩ :=
      react_and_diff_lower_bound hmesh hμ.le hη1.le hGc hcv hξ_meas hξ_bounds uh wh
    by_contra hnot; push Not at hnot
    have hgrad_w0 : pressureGradNormSq hmesh 1 wh = 0 := by
      nlinarith [mul_pos (show 0 < 2 * Gc / cv by positivity) hξMin,
        pressureGradNormSq_nonneg hmesh wh]
    rw [hgrad_w0, mul_zero, mul_zero] at hd_nn
    obtain ⟨c, hc⟩ := (pressureGradNormSq_eq_zero_iff_const hmesh hconn wh).mp hgrad_w0
    have hrc : (∫ x in Ω, μ * ‖uh.grad x‖ ^ 2 * (1 - η) * wh x * wh x ∂volume) =
        c ^ 2 * (μ * (1 - η) * pressureGradNormSq hmesh 1 uh) :=
      (setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ by
        rw [hc x (subset_closure hx)]).trans (hconst_eval c)
    have hc0 : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : c ^ 2 * (μ * (1 - η) * pressureGradNormSq hmesh 1 uh) = 0)).resolve_right
        (mul_pos hcoeff_u hgrad).ne')
    exact hwh (ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ (hc x hx).trans hc0)

/-- **Unique solvability of the discrete phase-field equation on $\mathcal{S}_h$** when
$\|\nabla_h u_h\|_{L^2(\Omega)}^2 > 0$. -/
theorem existsUnique_discWeakPhase_of_grad_pos (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {μ Gc cv η ξMin ξMax : ℝ} (hμ : 0 < μ) (hGc : 0 < Gc)
    (hcv : 0 < cv) (hη1 : η < 1) {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) {uh : feSpace hmesh}
    (hgrad : 0 < pressureGradNormSq hmesh 1 uh) : ∃! vh : feSpace hmesh, ∀ φh : feSpace hmesh,
      discBilinearA2 hmesh μ Gc cv η ξ uh vh φh = discLinearL2 hmesh Gc cv ξ φh := by
  have hpos := (discBilinearA2_pos_iff_pressureGradNormSq_pos hmesh hconn hμ hGc hcv hη1
    hξ_meas hξMin hξ_bounds uh).mpr hgrad
  simpa only [discBilinearA2LM_apply, discLinearL2LM_apply] using
    existsUnique_bilinear_eq_of_definite (discBilinearA2LM hmesh μ Gc cv η hξ_meas hξ_bounds uh)
      (fun wh hwh ↦ (discBilinearA2LM_apply hmesh μ Gc cv η hξ_meas hξ_bounds uh wh wh).symm ▸
        (hpos wh hwh).ne') (discLinearL2LM hmesh Gc cv hξ_meas hξMin hξ_bounds)

theorem discLinearL2_constFE_one_pos (hmesh : IsConformingMesh Ω mesh σ Q)
    {Gc cv ξMin ξMax : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) :
    0 < discLinearL2 hmesh Gc cv ξ (constFE hmesh 1) := by
  rw [discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds]
  have hvol_enn : 0 < volume Ω := hmesh.isOpen.measure_pos volume hmesh.nonempty_domain
  have : (ae (volume.restrict Ω)).NeBot := ae_neBot.mpr (by simpa using hvol_enn.ne')
  obtain ⟨_, h1, h2⟩ := hξ_bounds.exists
  have hlb : ξMax⁻¹ * volume.real Ω ≤ ∫ x in Ω, (constFE hmesh 1 x / ξ x) ∂volume := by
    rw [show ξMax⁻¹ * volume.real Ω = ∫ _ in Ω, ξMax⁻¹ ∂volume by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine integral_mono_ae (integrableOn_const hmesh.isBounded.measure_lt_top.ne)
      (integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds (constFE hmesh 1)) ?_
    filter_upwards [hξ_bounds, ae_restrict_mem hmesh.isOpen.measurableSet] with x hx hxΩ
    rw [constFE_apply_of_mem hmesh 1 hxΩ, one_div]; exact inv_anti₀ (hξMin.trans_le hx.1) hx.2
  exact mul_pos (div_pos hGc hcv) ((mul_pos (inv_pos.mpr (hξMin.trans_le (h1.trans h2)))
    (ENNReal.toReal_pos hvol_enn.ne' hmesh.isBounded.measure_lt_top.ne)).trans_le hlb)

/-- **Discrepancy 2 discrete counterexample on the unit square** (`uniformTriMesh N hN`). -/
theorem not_exists_discWeakPhase_zeroLoad_unitSquare {N : ℕ} (hN : 0 < N)
    {Gc cv ξMin ξMax : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (μ η : ℝ) {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict TaylorHood.unitSquareOpen))
    (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict TaylorHood.unitSquareOpen, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) :
    ¬ ∃ vh : feSpace (isConformingMesh_uniformTriMesh N hN),
      ∀ φh : feSpace (isConformingMesh_uniformTriMesh N hN),
        discBilinearA2 (isConformingMesh_uniformTriMesh N hN) μ Gc cv η ξ 0 vh φh =
          discLinearL2 (isConformingMesh_uniformTriMesh N hN) Gc cv ξ φh := by
  let hmesh := isConformingMesh_uniformTriMesh N hN
  rintro ⟨vh, hvh⟩; have h1 := hvh (constFE hmesh 1)
  have h0 : discBilinearA2 hmesh μ Gc cv η ξ 0 vh (constFE hmesh 1) = 0 := by
    simp [discBilinearA2_def, show (0 : feSpace hmesh).grad = 0 from ConformingFE.gradLM.map_zero,
      grad_constFE]
  exact (discLinearL2_constFE_one_pos hmesh hGc hcv hξ_meas hξMin hξ_bounds).ne (h0 ▸ h1)

/-- **Repaired crack-space discrete phase-field solvability** on $\mathcal{S}^n_{cr,h}$ for
every $u_h \in \mathcal{S}_h$ whenever `crackedMeshFacets` is nonempty. -/
theorem existsUnique_discWeakPhase_crackSpace (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {ψh : feSpace hmesh} {tolCR : ℝ}
    (hcr : (crackedMeshFacets hmesh ψh tolCR).Nonempty) {μ Gc cv η ξMin ξMax : ℝ} (hμ : 0 ≤ μ)
    (hη1 : η ≤ 1) (hGc : 0 < Gc) (hcv : 0 < cv) {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (uh : feSpace hmesh) :
    ∃! vh : feSpace hmesh, vh ∈ feSpaceCrack hmesh ψh tolCR ∧
      ∀ φh ∈ feSpaceCrack hmesh ψh tolCR,
        discBilinearA2 hmesh μ Gc cv η ξ uh vh φh = discLinearL2 hmesh Gc cv ξ φh := by
  let Vc := feSpaceCrack hmesh ψh tolCR
  let B := (discBilinearA2LM hmesh μ Gc cv η hξ_meas hξ_bounds uh).compl₁₂ Vc.subtype Vc.subtype
  let ℓ := (discLinearL2LM hmesh Gc cv hξ_meas hξMin hξ_bounds).comp Vc.subtype
  obtain ⟨p₀, hp₀⟩ := hcr
  have hex_mesh : ∃ p ∈ crackedMeshFacets hmesh ψh tolCR, p.1 ∈ mesh :=
    ⟨p₀, hp₀, (mem_crackedMeshFacets_iff.mp hp₀).1⟩
  have hdef (w : Vc) (hw : w ≠ 0) (hB0 : B w w = 0) : False := by
    obtain ⟨hr_nn, hd_nn⟩ :=
      react_and_diff_lower_bound hmesh hμ hη1 hGc hcv hξ_meas hξ_bounds uh w.1
    have hsum_eq : B w w = discBilinearA2 hmesh μ Gc cv η ξ uh w.1 w.1 :=
      discBilinearA2LM_apply hmesh μ Gc cv η hξ_meas hξ_bounds uh w.1 w.1
    rw [hB0, discBilinearA2_eq_add_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds] at hsum_eq
    exact hw <| Subtype.ext <| (pressureGradNormSq_eq_zero_iff_on_zeroOnFacets hmesh hconn
      hex_mesh (feSpaceCrack_def hmesh ψh tolCR ▸ w.2)).mp <| by
        nlinarith [mul_pos (show 0 < 2 * Gc / cv by positivity) hξMin,
          pressureGradNormSq_nonneg hmesh w.1]
  obtain ⟨v, hv_sol, hv_uniq⟩ := existsUnique_bilinear_eq_of_definite B hdef ℓ
  refine ⟨v.1, ⟨v.2, fun φh hφh ↦ ?_⟩, fun vh' ⟨hvh'_mem, hvh'_eq⟩ ↦ ?_⟩
  · simpa only [B, ℓ, LinearMap.compl₁₂_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      discBilinearA2LM_apply, discLinearL2LM_apply] using hv_sol ⟨φh, hφh⟩
  · exact congrArg Subtype.val (hv_uniq ⟨vh', hvh'_mem⟩ fun φ ↦ by
      simpa only [B, ℓ, LinearMap.compl₁₂_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        discBilinearA2LM_apply, discLinearL2LM_apply] using hvh'_eq φ.1 φ.2)

/-- Discrete element-sum `AT1` three-field regularized fracture energy on $\mathcal{S}_h^2$. -/
def discAT1Energy (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η ζ α : ℝ) (ξ : Euc2 → ℝ)
    (uh vh : feSpace hmesh) : ℝ :=
  (∑ K ∈ mesh, ∫ x in K.closedInterior,
      (μ / 2) * degradationWeight η (vh x) * ‖uh.grad x‖ ^ 2 ∂volume) +
    (Gc / cv) * (∑ K ∈ mesh, ∫ x in K.closedInterior,
      ((1 - vh x + ζ) / ξ x + ξ x * ‖vh.grad x‖ ^ 2) ∂volume) +
    ∑ K ∈ mesh, ∫ x in K.closedInterior, α * ξ x ∂volume
theorem discAT1Energy_def (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η ζ α : ℝ)
    (ξ : Euc2 → ℝ) (uh vh : feSpace hmesh) : discAT1Energy hmesh μ Gc cv η ζ α ξ uh vh =
      (∑ K ∈ mesh, ∫ x in K.closedInterior,
          (μ / 2) * degradationWeight η (vh x) * ‖uh.grad x‖ ^ 2 ∂volume) +
        (Gc / cv) * (∑ K ∈ mesh, ∫ x in K.closedInterior,
          ((1 - vh x + ζ) / ξ x + ξ x * ‖vh.grad x‖ ^ 2) ∂volume) +
        ∑ K ∈ mesh, ∫ x in K.closedInterior, α * ξ x ∂volume := by rfl

private lemma elastic_sum_eq_half_discBilinearA1 (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ)
    (vh uh : feSpace hmesh) : (∑ K ∈ mesh, ∫ x in K.closedInterior,
      (μ / 2) * degradationWeight η (vh x) * ‖uh.grad x‖ ^ 2 ∂volume) =
      (1 / 2) * discBilinearA1 hmesh μ η vh uh uh := by
  rw [discBilinearA1_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (isClosed_closedInterior K).measurableSet fun x _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq]; ring

private lemma integrableOn_surface_parts (hmesh : IsConformingMesh Ω mesh σ Q) (ζ : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξMin : 0 < ξMin) (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (vh : feSpace hmesh) : IntegrableOn (fun x ↦ (1 - vh x + ζ) / ξ x) Ω volume ∧
      IntegrableOn (fun x ↦ ξ x * ‖vh.grad x‖ ^ 2) Ω volume ∧
      IntegrableOn (fun x ↦ (1 - vh x + ζ) / ξ x + ξ x * ‖vh.grad x‖ ^ 2) Ω volume := by
  have hs1 : IntegrableOn (fun x ↦ (1 - vh x + ζ) / ξ x) Ω volume :=
    ((integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds (constFE hmesh (1 + ζ))).sub
      (integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds vh)).congr_fun (fun x hx ↦ by
        change constFE hmesh (1 + ζ) x / ξ x - vh x / ξ x = _
        rw [constFE_apply_of_mem hmesh (1 + ζ) hx]; ring) hmesh.isOpen.measurableSet
  have hs2 : IntegrableOn (fun x ↦ ξ x * ‖vh.grad x‖ ^ 2) Ω volume :=
    (integrableOn_weighted_grad hmesh hξ_meas ((abs_nonneg ξMin).trans (le_max_left _ _))
      (xi_bound_ae hξ_bounds) vh vh).congr_fun
      (fun x _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]) hmesh.isOpen.measurableSet
  exact ⟨hs1, hs2, hs1.add hs2⟩

/-- Domain-integral identity for `discAT1Energy` over $\Omega$. -/
theorem discAT1Energy_eq_setIntegral (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η ζ α : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξMin : 0 < ξMin) (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (uh vh : feSpace hmesh) : discAT1Energy hmesh μ Gc cv η ζ α ξ uh vh =
      (∫ x in Ω, (μ / 2) * degradationWeight η (vh x) * ‖uh.grad x‖ ^ 2 ∂volume) +
        (Gc / cv) * (∫ x in Ω, ((1 - vh x + ζ) / ξ x + ξ x * ‖vh.grad x‖ ^ 2) ∂volume) +
        ∫ x in Ω, α * ξ x ∂volume := by
  obtain ⟨_, _, hs⟩ := integrableOn_surface_parts hmesh ζ hξ_meas hξMin hξ_bounds vh
  have hint_p : IntegrableOn (fun x ↦ α * ξ x) Ω volume := by
    refine integrableOn_of_bounded_domain hmesh (aestronglyMeasurable_const.mul hξ_meas)
      (‖α‖ * max |ξMin| |ξMax|) ?_; filter_upwards [xi_bound_ae hξ_bounds] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg α)
  rw [discAT1Energy_def, elastic_sum_eq_half_discBilinearA1, discBilinearA1_eq_setIntegral,
    ← integral_const_mul, setIntegral_congr_fun hmesh.isOpen.measurableSet
      (g := fun x ↦ (μ / 2) * degradationWeight η (vh x) * ‖uh.grad x‖ ^ 2)
      (fun x _ ↦ by dsimp only; rw [← real_inner_self_eq_norm_sq]; ring),
    ← hmesh.setIntegral_eq_sum_closedInterior hs,
    ← hmesh.setIntegral_eq_sum_closedInterior hint_p]

/-- Discrete pointwise box-irreversibility constraint set on $\overline{\Omega}$. -/
def discIrreversibleSet (hmesh : IsConformingMesh Ω mesh σ Q) (vPrevh : feSpace hmesh) :
    Set (feSpace hmesh) := {vh : feSpace hmesh | ∀ x ∈ closure Ω, 0 ≤ vh x ∧ vh x ≤ vPrevh x}
theorem discIrreversibleSet_def (hmesh : IsConformingMesh Ω mesh σ Q) (vPrevh : feSpace hmesh) :
    discIrreversibleSet hmesh vPrevh =
      {vh : feSpace hmesh | ∀ x ∈ closure Ω, 0 ≤ vh x ∧ vh x ≤ vPrevh x} := by rfl

@[simp, grind =]
theorem mem_discIrreversibleSet_iff {hmesh : IsConformingMesh Ω mesh σ Q}
    {vPrevh vh : feSpace hmesh} : vh ∈ discIrreversibleSet hmesh vPrevh ↔
      ∀ x ∈ closure Ω, 0 ≤ vh x ∧ vh x ≤ vPrevh x := by rfl

theorem zero_mem_discIrreversibleSet {hmesh : IsConformingMesh Ω mesh σ Q}
    {vPrevh : feSpace hmesh} (hvPrev : ∀ x ∈ closure Ω, 0 ≤ vPrevh x) :
    0 ∈ discIrreversibleSet hmesh vPrevh := fun x hx ↦ ⟨le_rfl, hvPrev x hx⟩

theorem nonempty_discIrreversibleSet {hmesh : IsConformingMesh Ω mesh σ Q}
    {vPrevh : feSpace hmesh} (hvPrev : ∀ x ∈ closure Ω, 0 ≤ vPrevh x) :
    (discIrreversibleSet hmesh vPrevh).Nonempty := ⟨0, zero_mem_discIrreversibleSet hvPrev⟩

theorem convex_discIrreversibleSet (hmesh : IsConformingMesh Ω mesh σ Q)
    (vPrevh : feSpace hmesh) : Convex ℝ (discIrreversibleSet hmesh vPrevh) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab x hx
  simp only [ConformingFE.coe_add, ConformingFE.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hv₁ x hx).1) (mul_nonneg hb (hv₂ x hx).1), ?_⟩
  calc a * v₁ x + b * v₂ x ≤ a * vPrevh x + b * vPrevh x :=
        add_le_add (mul_le_mul_of_nonneg_left (hv₁ x hx).2 ha)
          (mul_le_mul_of_nonneg_left (hv₂ x hx).2 hb)
    _ = vPrevh x := by rw [← add_mul, hab, one_mul]

private def evalFE (hmesh : IsConformingMesh Ω mesh σ Q) (x : Euc2) : feSpace hmesh →ₗ[ℝ] ℝ :=
  ⟨⟨fun wh ↦ wh x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem isClosed_discIrreversibleSet (hmesh : IsConformingMesh Ω mesh σ Q)
    (vPrevh : feSpace hmesh) : IsClosed (discIrreversibleSet hmesh vPrevh) := by
  have heq : discIrreversibleSet hmesh vPrevh =
      ⋂ x ∈ closure Ω, {vh : feSpace hmesh | 0 ≤ evalFE hmesh x vh} ∩
        {vh : feSpace hmesh | evalFE hmesh x vh ≤ vPrevh x} := by ext vh; simp [evalFE]
  rw [heq]; exact isClosed_biInter fun x _ ↦
    (isClosed_le continuous_const (evalFE hmesh x).continuous_of_finiteDimensional).inter
      (isClosed_le (evalFE hmesh x).continuous_of_finiteDimensional continuous_const)

theorem isBounded_discIrreversibleSet (hmesh : IsConformingMesh Ω mesh σ Q)
    (vPrevh : feSpace hmesh) : IsBounded (discIrreversibleSet hmesh vPrevh) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖vPrevh‖, fun vh hvh ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [ConformingFE.norm_sq_eq_setIntegral, ConformingFE.norm_sq_eq_setIntegral]
  refine setIntegral_mono_on
    ((vh.continuousOn_closure.norm.pow 2).integrableOn_compact
      hmesh.isCompact_closure |>.mono_set subset_closure)
    ((vPrevh.continuousOn_closure.norm.pow 2).integrableOn_compact
      hmesh.isCompact_closure |>.mono_set subset_closure)
    hmesh.isOpen.measurableSet fun x hx ↦ ?_
  obtain ⟨h0, hle⟩ := hvh x (subset_closure hx)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle) 2

/-- Compactness of `discIrreversibleSet hmesh vPrevh` in finite-dimensional `feSpace hmesh`. -/
theorem isCompact_discIrreversibleSet (hmesh : IsConformingMesh Ω mesh σ Q)
    (vPrevh : feSpace hmesh) : IsCompact (discIrreversibleSet hmesh vPrevh) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_discIrreversibleSet hmesh vPrevh)
    (isBounded_discIrreversibleSet hmesh vPrevh)

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma bilinear_expand_coord {m : ℕ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (bv : Module.Basis (Fin m) ℝ (feSpace hmesh))
    (B : feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ) (w₁ w₂ : feSpace hmesh) :
    B w₁ w₂ = ∑ i, ∑ j, bv.equivFun w₁ i * bv.equivFun w₂ j * B (bv i) (bv j) := by
  have hw (w : feSpace hmesh) : ∑ i, bv.equivFun w i • bv i = w := by
    rw [← bv.equivFun_symm_apply, bv.equivFun.symm_apply_apply]
  conv_lhs => rw [← hw w₁, ← hw w₂]
  rw [map_sum B, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]; ring
private lemma continuous_bilinear_coord {α : Type*} [TopologicalSpace α] {m : ℕ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (bv : Module.Basis (Fin m) ℝ (feSpace hmesh))
    (B : feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ) (u₁ u₂ : α → feSpace hmesh)
    (hu₁ : ∀ i, Continuous fun a ↦ bv.equivFun (u₁ a) i)
    (hu₂ : ∀ j, Continuous fun a ↦ bv.equivFun (u₂ a) j) :
    Continuous (fun a ↦ B (u₁ a) (u₂ a)) := by
  simp_rw [fun a ↦ bilinear_expand_coord bv B (u₁ a) (u₂ a)]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    continuous_sum_finset Finset.univ fun j _ ↦ ((hu₁ i).mul (hu₂ j)).mul continuous_const
private lemma prodVal_meas_bd (hmesh : IsConformingMesh Ω mesh σ Q) (φ₁ φ₂ : feSpace hmesh) :
    AEStronglyMeasurable (fun x ↦ φ₁ x * φ₂ x) (volume.restrict Ω) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict Ω, ‖φ₁ x * φ₂ x‖ ≤ C := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_feSpace_val hmesh φ₁
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_feSpace_val hmesh φ₂
  exact ⟨(aestronglyMeasurable_feSpace hmesh φ₁).mul (aestronglyMeasurable_feSpace hmesh φ₂),
    M₁ * M₂, mul_nonneg hM₁0 hM₂0, .of_forall fun x ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hM₁ x) (hM₂ x) (norm_nonneg _) hM₁0)⟩
private def prodValGradLM (hmesh : IsConformingMesh Ω mesh σ Q) (φ₁ φ₂ : feSpace hmesh) :
    feSpace hmesh →ₗ[ℝ] feSpace hmesh →ₗ[ℝ] ℝ :=
  let h := prodVal_meas_bd hmesh φ₁ φ₂
  weightedGradLM hmesh h.1 h.2.choose_spec.1 h.2.choose_spec.2
private lemma continuous_discBilinearA1_self_coord (α : Type*) [TopologicalSpace α] {m : ℕ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (bv : Module.Basis (Fin m) ℝ (feSpace hmesh))
    (μ η : ℝ) (u v : α → feSpace hmesh) (hu : ∀ i, Continuous fun a ↦ bv.equivFun (u a) i)
    (hv : ∀ j, Continuous fun a ↦ bv.equivFun (v a) j) :
    Continuous (fun a ↦ discBilinearA1 hmesh μ η (v a) (u a) (u a)) := by
  have h4 : Continuous
      (fun a ↦ ∫ x in Ω, (v a x * v a x) * ⟪(u a).grad x, (u a).grad x⟫_ℝ ∂volume) := by
    have hexp (a : α) : ∫ x in Ω, (v a x * v a x) * ⟪(u a).grad x, (u a).grad x⟫_ℝ ∂volume =
        ∑ i, ∑ j, bv.equivFun (v a) i * bv.equivFun (v a) j *
          prodValGradLM hmesh (bv i) (bv j) (u a) (u a) := by
      let hr := a2_react_weight_meas_bd hmesh 1 0 (u a)
      let Wu := weightedValLM hmesh hr.1 hr.2.choose_spec.1 hr.2.choose_spec.2
      have hW (w₁ w₂ : feSpace hmesh) :
          ∫ x in Ω, (w₁ x * w₂ x) * ⟪(u a).grad x, (u a).grad x⟫_ℝ ∂volume = Wu w₁ w₂ :=
        setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by
          rw [real_inner_self_eq_norm_sq]; ring
      rw [hW (v a) (v a), bilinear_expand_coord bv Wu (v a) (v a)]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg _ (hW (bv i) (bv j)).symm
    simp_rw [hexp]; exact continuous_sum_finset Finset.univ fun i _ ↦
      continuous_sum_finset Finset.univ fun j _ ↦ ((hv i).mul (hv j)).mul
        (continuous_bilinear_coord bv (prodValGradLM hmesh (bv i) (bv j)) u u hu hu)
  have heq : (fun a ↦ discBilinearA1 hmesh μ η (v a) (u a) (u a)) = fun a ↦
      (μ * (1 - η)) * (∫ x in Ω, (v a x * v a x) * ⟪(u a).grad x, (u a).grad x⟫_ℝ ∂volume) +
        (μ * η) * pressureGradNormSq hmesh 1 (u a) := by
    ext a; obtain ⟨hm, C, hC, hb⟩ := prodVal_meas_bd hmesh (v a) (v a)
    have hi1 := integrableOn_weighted_grad hmesh hm hC hb (u a) (u a)
    have hi2 := integrableOn_weighted_grad hmesh (w := fun _ ↦ 1) aestronglyMeasurable_const
      zero_le_one (.of_forall fun _ ↦ by simp) (u a) (u a)
    rw [discBilinearA1_eq_setIntegral, show (fun x ↦ μ * degradationWeight η (v a x) *
        ⟪(u a).grad x, (u a).grad x⟫_ℝ) = fun x ↦ (μ * (1 - η)) * ((v a x * v a x) *
        ⟪(u a).grad x, (u a).grad x⟫_ℝ) + (μ * η) * ((1 : ℝ) * ⟪(u a).grad x, (u a).grad x⟫_ℝ) by
      ext x; rw [degradationWeight_def]; ring, integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, pressureGradNormSq_def, pressureGradInner_def]; simp
  rw [heq]; exact (h4.const_mul (μ * (1 - η))).add
    ((continuous_bilinear_coord bv (pressureGradInner hmesh 1) u u hu hu).const_mul (μ * η))
private lemma continuous_discAT1Energy_coord (α : Type*) [TopologicalSpace α] {m : ℕ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (bv : Module.Basis (Fin m) ℝ (feSpace hmesh))
    (μ Gc cv η ζ α_pen : ℝ) {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax) (u v : α → feSpace hmesh)
    (hu : ∀ i, Continuous fun a ↦ bv.equivFun (u a) i)
    (hv : ∀ j, Continuous fun a ↦ bv.equivFun (v a) j) :
    Continuous (fun a ↦ discAT1Energy hmesh μ Gc cv η ζ α_pen ξ (u a) (v a)) := by
  have hw (w : feSpace hmesh) : ∑ i, bv.equivFun w i • bv i = w := by
    rw [← bv.equivFun_symm_apply, bv.equivFun.symm_apply_apply]
  have hel := continuous_discBilinearA1_self_coord α hmesh bv μ η u v hu hv
  have hlin : Continuous (fun a ↦ discLinearL2LM hmesh 1 1 hξ_meas hξMin hξ_bounds (v a)) := by
    have hexp (a : α) : discLinearL2LM hmesh 1 1 hξ_meas hξMin hξ_bounds (v a) =
        ∑ j, bv.equivFun (v a) j * discLinearL2LM hmesh 1 1 hξ_meas hξMin hξ_bounds (bv j) := by
      conv_lhs => rw [← hw (v a)]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    simp_rw [hexp]; exact continuous_sum_finset Finset.univ fun j _ ↦ (hv j).mul continuous_const
  have hdiff := continuous_bilinear_coord bv (xiGradLM hmesh hξ_meas hξ_bounds) v v hv hv
  have heq : (fun a ↦ discAT1Energy hmesh μ Gc cv η ζ α_pen ξ (u a) (v a)) = fun a ↦
      ((1 / 2) * discBilinearA1 hmesh μ η (v a) (u a) (u a) +
        (Gc / cv) * (((∫ x in Ω, (constFE hmesh (1 + ζ) x / ξ x) ∂volume) -
          discLinearL2LM hmesh 1 1 hξ_meas hξMin hξ_bounds (v a)) +
          xiGradLM hmesh hξ_meas hξ_bounds (v a) (v a))) +
        ∑ K ∈ mesh, ∫ x in K.closedInterior, α_pen * ξ x ∂volume := by
    ext a; rw [discAT1Energy_def, elastic_sum_eq_half_discBilinearA1]
    obtain ⟨hs1, hs2, hs⟩ := integrableOn_surface_parts hmesh ζ hξ_meas hξMin hξ_bounds (v a)
    have hc := integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds (constFE hmesh (1 + ζ))
    have hvi := integrableOn_l2_domain hmesh hξ_meas hξMin hξ_bounds (v a)
    have h1_eq : ∫ x in Ω, ((1 - v a x + ζ) / ξ x) ∂volume =
        (∫ x in Ω, (constFE hmesh (1 + ζ) x / ξ x) ∂volume) -
          discLinearL2LM hmesh 1 1 hξ_meas hξMin hξ_bounds (v a) := by
      rw [discLinearL2LM_apply, discLinearL2_eq_setIntegral hmesh 1 1 hξ_meas hξMin hξ_bounds,
        div_one, one_mul, ← integral_sub hc hvi]
      exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ by
        change _ = constFE hmesh (1 + ζ) x / ξ x - v a x / ξ x
        rw [constFE_apply_of_mem hmesh (1 + ζ) hx]; ring
    rw [← hmesh.setIntegral_eq_sum_closedInterior hs, integral_add hs1 hs2, h1_eq,
      show ∫ x in Ω, ξ x * ‖(v a).grad x‖ ^ 2 ∂volume =
        xiGradLM hmesh hξ_meas hξ_bounds (v a) (v a) from
        setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ by
          rw [← real_inner_self_eq_norm_sq]]
  rw [heq]; exact ((hel.const_mul (1 / 2)).add
    (((continuous_const.sub hlin).add hdiff).const_mul (Gc / cv))).add continuous_const
private lemma continuous_subspace_coord {n m : ℕ} {hmesh : IsConformingMesh Ω mesh σ Q}
    {ΓD : Finset (Tri2 × Fin 3)} (b : Module.Basis (Fin n) ℝ (feSpaceHomDirichlet hmesh ΓD))
    (bv : Module.Basis (Fin m) ℝ (feSpace hmesh)) (i : Fin m) :
    Continuous fun c : Fin n → ℝ ↦ bv.equivFun (b.equivFun.symm c).1 i := by
  have hexp (c : Fin n → ℝ) : bv.equivFun (b.equivFun.symm c).1 i =
      ∑ k : Fin n, c k * bv.equivFun (b k).1 i := by
    rw [b.equivFun_symm_apply, Submodule.coe_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hexp]
  exact continuous_sum_finset Finset.univ fun k _ ↦ (continuous_apply k).mul continuous_const
private lemma continuous_equivFun_symm_coord {m : ℕ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (bv : Module.Basis (Fin m) ℝ (feSpace hmesh)) (j : Fin m) :
    Continuous fun d : Fin m → ℝ ↦ bv.equivFun (bv.equivFun.symm d) j := by
  simpa only [LinearEquiv.apply_symm_apply] using continuous_apply (i := j)
private lemma poincare_coord_feSpaceHomDirichlet (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {ΓD : Finset (Tri2 × Fin 3)} (hΓD : ΓD ⊆ boundaryMeshFacets Ω mesh)
    (hΓD_ne : ΓD.Nonempty) {n m : ℕ}
    (b : Module.Basis (Fin n) ℝ (feSpaceHomDirichlet hmesh ΓD))
    (bv : Module.Basis (Fin m) ℝ (feSpace hmesh)) : ∃ α_P : ℝ, 0 < α_P ∧ ∀ c : Fin n → ℝ,
      α_P * ‖c‖ ^ 2 ≤ pressureGradNormSq hmesh 1 (b.equivFun.symm c).1 := by
  rcases subsingleton_or_nontrivial (Fin n → ℝ) with hsub | hnt
  · refine ⟨1, one_pos, fun c ↦ ?_⟩; rw [Subsingleton.elim c 0, norm_zero]; simp
  · obtain ⟨p₀, hp₀⟩ := hΓD_ne
    have hex_mesh : ∃ p ∈ ΓD, p.1 ∈ mesh := ⟨p₀, hp₀, (mem_boundaryMeshFacets_iff.mp (hΓD hp₀)).1⟩
    have hw_coord := continuous_subspace_coord b bv
    obtain ⟨c₀, hc₀_sph, hc₀_min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_bilinear_coord bv
        (pressureGradInner hmesh 1) (fun c ↦ (b.equivFun.symm c).1)
        (fun c ↦ (b.equivFun.symm c).1) hw_coord hw_coord).continuousOn
    have hw₀_ne : (b.equivFun.symm c₀).1 ≠ 0 := fun h0 ↦ by
      simp [b.equivFun.symm.injective (Subtype.ext h0 |>.trans (map_zero _).symm)] at hc₀_sph
    refine ⟨pressureGradNormSq hmesh 1 (b.equivFun.symm c₀).1, lt_of_le_of_ne
      (pressureGradNormSq_nonneg hmesh _)
      (fun h0 ↦ hw₀_ne <| (pressureGradNormSq_eq_zero_iff_on_zeroOnFacets hmesh hconn hex_mesh
        (feSpaceHomDirichlet_def hmesh ΓD ▸ (b.equivFun.symm c₀).2)).mp h0.symm), fun c ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc; simp
    · have hnc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hmin_u : pressureGradNormSq hmesh 1 (b.equivFun.symm c₀).1 ≤
          pressureGradNormSq hmesh 1 (b.equivFun.symm (‖c‖⁻¹ • c)).1 :=
        isMinOn_iff.mp hc₀_min (‖c‖⁻¹ • c) (by simp [norm_smul, inv_mul_cancel₀ hnc_pos.ne'])
      rw [show pressureGradNormSq hmesh 1 (b.equivFun.symm (‖c‖⁻¹ • c)).1 =
          (‖c‖⁻¹) ^ 2 * pressureGradNormSq hmesh 1 (b.equivFun.symm c).1 by
        rw [pressureGradNormSq_def, pressureGradNormSq_def, b.equivFun.symm.map_smul,
          Submodule.coe_smul, (pressureGradInner hmesh 1).map_smul, LinearMap.smul_apply,
          LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring] at hmin_u
      refine (mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖c‖)).trans_eq ?_
      rw [inv_pow, mul_comm (‖c‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hnc_pos.ne'),
        mul_one]
private lemma discAT1Energy_lower_bound_shift (hmesh : IsConformingMesh Ω mesh σ Q) {μ η : ℝ}
    (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η ≤ 1) (Gc cv ζ α : ℝ) (ξ : Euc2 → ℝ)
    (gh w vh : feSpace hmesh) : (μ * η / 4) * pressureGradNormSq hmesh 1 w +
      (discAT1Energy hmesh μ Gc cv η ζ α ξ gh vh - discBilinearA1 hmesh μ η vh gh gh) ≤
      discAT1Energy hmesh μ Gc cv η ζ α ξ (gh + w) vh := by
  have hdiff : discAT1Energy hmesh μ Gc cv η ζ α ξ (gh + w) vh -
      discAT1Energy hmesh μ Gc cv η ζ α ξ gh vh = (1 / 2) *
        (discBilinearA1LM hmesh μ η vh (gh + w) (gh + w) -
          discBilinearA1LM hmesh μ η vh gh gh) := by
    rw [discAT1Energy_def, discAT1Energy_def, elastic_sum_eq_half_discBilinearA1,
      elastic_sum_eq_half_discBilinearA1, ← discBilinearA1LM_apply, ← discBilinearA1LM_apply]
    ring
  have hexp1 : discBilinearA1LM hmesh μ η vh (gh + w) (gh + w) =
      discBilinearA1LM hmesh μ η vh gh gh + discBilinearA1LM hmesh μ η vh gh w +
        discBilinearA1LM hmesh μ η vh w gh + discBilinearA1LM hmesh μ η vh w w := by
    simp only [map_add, LinearMap.add_apply]; ring
  have hexp2 : discBilinearA1LM hmesh μ η vh (gh + (1 / 2 : ℝ) • w) (gh + (1 / 2 : ℝ) • w) =
      discBilinearA1LM hmesh μ η vh gh gh + (1 / 2) * discBilinearA1LM hmesh μ η vh gh w +
        (1 / 2) * discBilinearA1LM hmesh μ η vh w gh +
        (1 / 4) * discBilinearA1LM hmesh μ η vh w w := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hpsd :
      0 ≤ discBilinearA1LM hmesh μ η vh (gh + (1 / 2 : ℝ) • w) (gh + (1 / 2 : ℝ) • w) := by
    rw [discBilinearA1LM_apply]; exact (mul_nonneg (mul_nonneg hμ.le hη0.le)
      (pressureGradNormSq_nonneg hmesh _)).trans
        (mul_pressureGradNormSq_le_discBilinearA1 hmesh hμ.le hη1 _ _)
  have hAw : μ * η * pressureGradNormSq hmesh 1 w ≤ discBilinearA1LM hmesh μ η vh w w :=
    (discBilinearA1LM_apply hmesh μ η vh w w).symm ▸
      mul_pressureGradNormSq_le_discBilinearA1 hmesh hμ.le hη1 vh w
  have hAg := discBilinearA1LM_apply hmesh μ η vh gh gh; linarith
private lemma exists_min_of_quad_coercive_fst {n m : ℕ}
    {K : Set (Fin m → ℝ)} (hK_comp : IsCompact K) {d₀ : Fin m → ℝ} (hd₀ : d₀ ∈ K)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hF : Continuous F) {α_c Bmin : ℝ} (hα : 0 < α_c)
    (hcoercive : ∀ c : Fin n → ℝ, ∀ d ∈ K, α_c * ‖c‖ ^ 2 + Bmin ≤ F (c, d)) :
    ∃ c_opt : Fin n → ℝ, ∃ d_opt ∈ K, ∀ c : Fin n → ℝ, ∀ d ∈ K, F (c_opt, d_opt) ≤ F (c, d) := by
  have hR_arg : 0 ≤ (max (F (0, d₀) - Bmin + 1) 1) / α_c :=
    div_nonneg (zero_le_one.trans (le_max_right _ _)) hα.le
  let R : ℝ := Real.sqrt ((max (F (0, d₀) - Bmin + 1) 1) / α_c)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have h0_mem : ((0 : Fin n → ℝ), d₀) ∈ Metric.closedBall (0 : Fin n → ℝ) R ×ˢ K :=
    ⟨mem_closedBall_self hR_nn, hd₀⟩
  obtain ⟨⟨c_opt, d_opt⟩, ⟨_, hd_opt⟩, hopt_min⟩ :=
    ((isCompact_closedBall (0 : Fin n → ℝ) R).prod hK_comp).exists_isMinOn
      ⟨(0, d₀), h0_mem⟩ hF.continuousOn
  refine ⟨c_opt, d_opt, hd_opt, fun c d hd ↦ ?_⟩
  by_cases hc : c ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · exact isMinOn_iff.mp hopt_min (c, d) ⟨hc, hd⟩
  · have hgt : R < ‖c‖ := by simpa [Metric.mem_closedBall] using hc
    have hR_sq : α_c * R ^ 2 = max (F (0, d₀) - Bmin + 1) 1 := by
      dsimp only [R]; rw [Real.sq_sqrt hR_arg, mul_div_cancel₀ _ hα.ne']
    have hR_lt : R ^ 2 < ‖c‖ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nn, abs_norm])
    linarith [isMinOn_iff.mp hopt_min (0, d₀) h0_mem, le_max_left (F (0, d₀) - Bmin + 1) 1,
      mul_lt_mul_of_pos_left hR_lt hα, hcoercive c d hd]

/-- **Unconditional existence of a discrete constrained two-field `AT1` minimizer** on
`feSpaceInhomDirichlet ×ˢ discIrreversibleSet` (including at zero load $g_h = 0$). -/
theorem exists_discConstrainedTwoFieldMinimizer (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) {ΓD : Finset (Tri2 × Fin 3)} (hΓD : ΓD ⊆ boundaryMeshFacets Ω mesh)
    (hΓD_ne : ΓD.Nonempty) {μ η : ℝ} (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η ≤ 1) (Gc cv ζ α : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ} (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξMin : 0 < ξMin) (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (gh : feSpace hmesh) {vPrevh : feSpace hmesh} (hvPrev : ∀ x ∈ closure Ω, 0 ≤ vPrevh x) :
    ∃ uh vh : feSpace hmesh, uh ∈ feSpaceInhomDirichlet hmesh ΓD gh ∧
      vh ∈ discIrreversibleSet hmesh vPrevh ∧
      ∀ uh' ∈ feSpaceInhomDirichlet hmesh ΓD gh, ∀ vh' ∈ discIrreversibleSet hmesh vPrevh,
        discAT1Energy hmesh μ Gc cv η ζ α ξ uh vh ≤
          discAT1Energy hmesh μ Gc cv η ζ α ξ uh' vh' := by
  obtain ⟨n, m, b, ⟨bv⟩⟩ : ∃ (n m : ℕ)
      (_ : Module.Basis (Fin n) ℝ (feSpaceHomDirichlet hmesh ΓD)),
      Nonempty (Module.Basis (Fin m) ℝ (feSpace hmesh)) :=
    ⟨_, _, Module.finBasis ℝ _, ⟨Module.finBasis ℝ _⟩⟩
  have hKd_comp : IsCompact (bv.equivFun '' discIrreversibleSet hmesh vPrevh) :=
    (isCompact_discIrreversibleSet hmesh vPrevh).image
      bv.equivFun.toLinearMap.continuous_of_finiteDimensional
  have h0_Kd : (0 : Fin m → ℝ) ∈ bv.equivFun '' discIrreversibleSet hmesh vPrevh :=
    ⟨0, zero_mem_discIrreversibleSet hvPrev, map_zero _⟩
  have hu_coord (i : Fin m) : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      bv.equivFun (gh + (b.equivFun.symm p.1).1) i := by
    have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        bv.equivFun (gh + (b.equivFun.symm p.1).1) i) =
        fun p ↦ bv.equivFun gh i + bv.equivFun (b.equivFun.symm p.1).1 i :=
      funext fun p ↦ by rw [map_add, Pi.add_apply]
    rw [heq]; exact (continuous_const : Continuous fun _ ↦ _).add
      ((continuous_subspace_coord b bv i).comp continuous_fst)
  have hcontF := continuous_discAT1Energy_coord ((Fin n → ℝ) × (Fin m → ℝ)) hmesh bv μ Gc cv η ζ
    α hξ_meas hξMin hξ_bounds (fun p ↦ gh + (b.equivFun.symm p.1).1)
    (fun p ↦ bv.equivFun.symm p.2) hu_coord
    fun j ↦ (continuous_equivFun_symm_coord bv j).comp continuous_snd
  have hcontBase : Continuous (fun d : Fin m → ℝ ↦ discAT1Energy hmesh μ Gc cv η ζ α ξ gh
      (bv.equivFun.symm d) - discBilinearA1 hmesh μ η (bv.equivFun.symm d) gh gh) :=
    (continuous_discAT1Energy_coord (Fin m → ℝ) hmesh bv μ Gc cv η ζ α hξ_meas hξMin hξ_bounds
        (fun _ ↦ gh) (fun d ↦ bv.equivFun.symm d) (fun _ ↦ continuous_const)
        (continuous_equivFun_symm_coord bv)).sub
      (continuous_discBilinearA1_self_coord (Fin m → ℝ) hmesh bv μ η (fun _ ↦ gh)
        (fun d ↦ bv.equivFun.symm d) (fun _ ↦ continuous_const)
        (continuous_equivFun_symm_coord bv))
  obtain ⟨α_P, hα_P, hpoincare⟩ := poincare_coord_feSpaceHomDirichlet hmesh hconn hΓD hΓD_ne b bv
  obtain ⟨d_min, _, hd_min⟩ := hKd_comp.exists_isMinOn ⟨0, h0_Kd⟩ hcontBase.continuousOn
  have hcoercive (c : Fin n → ℝ) (d : Fin m → ℝ)
      (hd : d ∈ bv.equivFun '' discIrreversibleSet hmesh vPrevh) :
      ((μ * η / 4) * α_P) * ‖c‖ ^ 2 +
        (discAT1Energy hmesh μ Gc cv η ζ α ξ gh (bv.equivFun.symm d_min) -
          discBilinearA1 hmesh μ η (bv.equivFun.symm d_min) gh gh) ≤
        discAT1Energy hmesh μ Gc cv η ζ α ξ
          (gh + (b.equivFun.symm c).1) (bv.equivFun.symm d) := by
    have hbase := isMinOn_iff.mp hd_min d hd
    have hsh := discAT1Energy_lower_bound_shift hmesh hμ hη0 hη1 Gc cv ζ α ξ gh
      (b.equivFun.symm c).1 (bv.equivFun.symm d)
    have hp := mul_le_mul_of_nonneg_left (hpoincare c) (show 0 ≤ μ * η / 4 by positivity)
    linarith
  obtain ⟨c_opt, d_opt, ⟨v_opt, hv_opt_mem, rfl⟩, hmin⟩ :=
    exists_min_of_quad_coercive_fst hKd_comp h0_Kd hcontF (by positivity) hcoercive
  refine ⟨gh + (b.equivFun.symm c_opt).1, v_opt,
    by rw [mem_feSpaceInhomDirichlet_iff, add_sub_cancel_left]; exact (b.equivFun.symm c_opt).2,
    hv_opt_mem, fun uh' huh' vh' hvh' ↦ ?_⟩
  have hstep := hmin (b.equivFun ⟨uh' - gh, huh'⟩) (bv.equivFun vh') ⟨vh', hvh', rfl⟩
  rw [bv.equivFun.symm_apply_apply, bv.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply]
    at hstep
  rwa [show gh + (⟨uh' - gh, huh'⟩ : feSpaceHomDirichlet hmesh ΓD).1 = uh' from
    add_sub_cancel _ _] at hstep

end DiscreteSolvabilityAndMinimization

end Papers.arxiv_2506_12360

end
