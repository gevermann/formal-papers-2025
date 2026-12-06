module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiyuan Li, Shreya Arya, Robert Ghrist,
   "Learning from Frustration: Torsor CNNs on Graphs", arXiv:2510.23288 (v1),
   https://arxiv.org/abs/2510.23288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_23288.TorsorCNN

/-!
# Multi-View $\mathrm{SO}(3)$ View-Graph Torsors, Alignment, and Regularization

Formalization in Lean 4 under standard Lean axioms of Appendix C.1 (`sec:practical`, "Rotated
Multi-View 3D Recognition on ModelNet40") of Li, Arya, and Ghrist (`arXiv:2510.23288v1`):
camera-pose $\mathrm{SO}(3)$ edge potentials $\psi_{ij} = R_i R_j^\top$, normalized and
unnormalized view-graph Torsor CNN layers, reference-view alignment and mean pooling along walks,
triplet loss and grounded expected intra-class variance reduction, synchronization energy
regularization $\mathcal{L}_{\mathrm{sync}}$, and a concrete $\mathrm{SO}(3)$ non-vacuity witness.

## Main declarations

* **Camera-pose potentials**: `cameraPosePotential`, `cameraPosePotential_apply`,
  `coe_cameraPosePotential`, `cameraPosePotential_isConsistent`.
* **View-graph layers**: `viewGraphTorsorLayer`, `viewGraphTorsorSum`,
  `viewGraphTorsorLayer_gaugeEquivariant`, `viewGraphTorsorLayer_preserves_sync`,
  `viewGraphTorsorSum_gaugeEquivariant`,
  `viewGraphTorsorLayer_eq_viewGraphTorsorSum_of_weightSum_eq_one`.
* **Alignment and pooling**: `alignAlongWalk`, `alignAlongWalk_eq_of_isFeatureSynchronized`,
  `alignAlongWalk_eq_walkPotential_reverse`, `appendixC1_literal_walkPotential_ne_ref`,
  `alignAlongWalk_gaugeTransform`, `alignToReferenceView`, `walkAlignment`, `meanPoolAligned`,
  `meanPoolAligned_eq_of_isFeatureSynchronized`,
  `meanPoolAligned_walk_eq_of_isFeatureSynchronized`, `exists_walkAlignment_meanPoolAligned_eq`.
* **Triplet loss and variance**: `tripletLoss`, `alignedTripletLoss`,
  `tripletLoss_of_perfect_alignment`, `alignedTripletLoss_of_perfect_alignment`, `expectedSqDist`,
  `alignedIntraDist`, `alignedInterDist`, `alignedIntraDist_eq_zero_of_perfect_alignment`,
  `aligned_margin_of_variance_reduction`.
* **Synchronization energy and witness**: `syncEnergyReg`,
  `syncEnergyReg_eq_two_mul_volume_mul_frustration`, `syncEnergyReg_gaugeInvariant`,
  `syncEnergyReg_eq_zero_iff`, `multiViewSO3_witness_nontrivial`.

## Source correspondence

* Daiyuan Li, Shreya Arya, Robert Ghrist, "Learning from Frustration: Torsor CNNs on Graphs",
  arXiv:2510.23288 (v1), Appendix C.1 (`sec:practical`).

## Formalization notes

* Appendix C.1 (`arXiv:2510.23288v1`, `arXiv_version.tex`, lines 748–749) momentarily writes
  $\hat{f}(i) = \rho(\psi_{ir}) f(i)$ for $\psi_{ir}$ along a path from $i$ to the reference view
  $r$, reversing the paper's standing edge-potential convention $f(u) = \rho(\psi_{uv}) f(v)$
  (`arXiv_version.tex`, lines 287, 302, 334, 421, 737, 758–759). `alignAlongWalk` and
  `walkAlignment` faithfully apply $\rho((\mathrm{walkPotential}\;\psi\;p)^{-1}) =
  \rho(\mathrm{walkPotential}\;\psi\;p.\mathrm{reverse})$ (i.e., $\rho(\psi_{ri})$), so
  synchronized fields align to `f r` (`alignAlongWalk_eq_of_isFeatureSynchronized`,
  `appendixC1_literal_walkPotential_ne_ref`).
-/

public section

universe u u' x y z₁ z₂

open scoped Sym2 Matrix
open PaperLib

namespace Papers.arxiv_2510_23288

/-! ### Camera-Pose $\mathrm{SO}(3)$ Edge Potentials -/

section CameraPose

/-- The relative-rotation edge potential $\psi_{ij} = R_i R_j^\top \in \mathrm{SO}(3)$ induced on
a view-graph `X` by camera pose rotations `R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
@[expose, nolint defsWithUnderscore]
def cameraPosePotential {V : Type u} (X : SimpleGraph V)
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    X.EdgePotential (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  SimpleGraph.EdgePotential.coboundary X R

/-- Dartwise formula `cameraPosePotential X R d = R d.fst * (R d.snd)⁻¹`. -/
@[simp]
theorem cameraPosePotential_apply {V : Type u} (X : SimpleGraph V)
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (d : X.Dart) :
    cameraPosePotential X R d = R d.fst * (R d.snd)⁻¹ :=
  rfl

/-- Matrix-transpose formula $\psi_{ij} = R_i R_j^\top$ for `cameraPosePotential`. -/
theorem coe_cameraPosePotential {V : Type u} (X : SimpleGraph V)
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (d : X.Dart) :
    ((cameraPosePotential X R d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      (R d.fst : Matrix (Fin 3) (Fin 3) ℝ) * (R d.snd : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rw [cameraPosePotential_apply, Submonoid.coe_mul, ← Matrix.star_eq_inv,
    Matrix.specialUnitaryGroup.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Every camera-pose edge potential `cameraPosePotential X R` is consistent. -/
theorem cameraPosePotential_isConsistent {V : Type u} (X : SimpleGraph V)
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsConsistentPotential (cameraPosePotential X R) :=
  ⟨R, fun d ↦ by simp⟩

end CameraPose

/-! ### View-Graph Torsor CNN Layers -/

section ViewGraphLayer

variable {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
  {k : Type y} {G : Type x} [Group G]
  {F_in : Type z₁} [AddCommGroup F_in] {F_out : Type z₂} [AddCommGroup F_out]

/-- Normalized view-graph Torsor CNN layer with post-activation `σ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def viewGraphTorsorLayer [Field k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (σ : F_out → F_out) (f_in : V → F_in) (i : V) : F_out :=
  σ (torsorConvLayer ρ_in ψ K w f_in i)

/-- Definitional characterization of `viewGraphTorsorLayer`. -/
theorem viewGraphTorsorLayer_def [Field k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (σ : F_out → F_out) (f_in : V → F_in) :
    viewGraphTorsorLayer ρ_in ψ K w σ f_in =
      fun i ↦ σ (torsorConvLayer ρ_in ψ K w f_in i) :=
  rfl

/-- Unnormalized weighted view-graph Torsor CNN layer with post-activation `σ`:
$(\Phi f)(i) = \sigma\!\left(\sum_{j \sim i} w_{ij}\, K(\rho(\psi_{ij}) f(j))\right)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def viewGraphTorsorSum [CommRing k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (σ : F_out → F_out) (f_in : V → F_in) (i : V) : F_out :=
  σ (∑ j ∈ (X.neighborFinset i).attach,
    let d : X.Dart := neighborDart X i j
    w d • K (ρ_in (ψ d)⁻¹ (f_in j.1)))

/-- Definitional characterization of `viewGraphTorsorSum`. -/
theorem viewGraphTorsorSum_def [CommRing k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (σ : F_out → F_out) (f_in : V → F_in) :
    viewGraphTorsorSum ρ_in ψ K w σ f_in =
      fun i ↦ σ (∑ j ∈ (X.neighborFinset i).attach,
        let d : X.Dart := neighborDart X i j
        w d • K (ρ_in (ψ d)⁻¹ (f_in j.1))) :=
  rfl

/-- Gauge equivariance of `viewGraphTorsorLayer`. -/
theorem viewGraphTorsorLayer_gaugeEquivariant [Field k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (σ : F_out → F_out) (hσ : IsEquivariantNonlinearity ρ_out σ)
    (γ : V → G) (f_in : V → F_in) :
    viewGraphTorsorLayer ρ_in (ψ.gaugeTransform γ) K w σ
        (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (viewGraphTorsorLayer ρ_in ψ K w σ f_in) := by
  ext i
  exact torsorConvNonlinear_gaugeEquivariant ρ_in ρ_out ψ K hK w σ hσ γ f_in i

/-- `viewGraphTorsorLayer` preserves feature synchronization. -/
theorem viewGraphTorsorLayer_preserves_sync [Field k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (σ : F_out → F_out) (hσ : IsEquivariantNonlinearity ρ_out σ)
    {f_in : V → F_in} (hf : IsFeatureSynchronized ρ_in ψ f_in) :
    IsFeatureSynchronized ρ_out ψ (viewGraphTorsorLayer ρ_in ψ K w σ f_in) :=
  torsorConvNonlinear_preserves_sync ρ_in ρ_out ψ K hK w σ hσ hf

/-- Gauge equivariance of `viewGraphTorsorSum`. -/
theorem viewGraphTorsorSum_gaugeEquivariant [CommRing k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (σ : F_out → F_out) (hσ : IsEquivariantNonlinearity ρ_out σ)
    (γ : V → G) (f_in : V → F_in) :
    viewGraphTorsorSum ρ_in (ψ.gaugeTransform γ) K w σ
        (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (viewGraphTorsorSum ρ_in ψ K w σ f_in) := by
  ext i
  simp only [viewGraphTorsorSum, gaugeTransformFeature_apply]
  have hterm : ∀ j ∈ (X.neighborFinset i).attach,
      w (neighborDart X i j) •
        K (ρ_in ((ψ.gaugeTransform γ) (neighborDart X i j))⁻¹ (ρ_in (γ j.1)⁻¹ (f_in j.1))) =
      ρ_out (γ i)⁻¹ (w (neighborDart X i j) •
        K (ρ_in (ψ (neighborDart X i j))⁻¹ (f_in j.1))) := by
    intro j _
    let d : X.Dart := neighborDart X i j
    have hinv : ((ψ.gaugeTransform γ) d)⁻¹ = (γ i)⁻¹ * (ψ d)⁻¹ * γ j.1 := by
      simp [d, SimpleGraph.EdgePotential.gaugeTransform_apply, mul_inv_rev, mul_assoc]
    change w d • K (ρ_in ((ψ.gaugeTransform γ) d)⁻¹ (ρ_in (γ j.1)⁻¹ (f_in j.1))) =
      ρ_out (γ i)⁻¹ (w d • K (ρ_in (ψ d)⁻¹ (f_in j.1)))
    rw [hinv, map_mul, map_mul]
    simp only [mul_apply_eq_comp, Representation.self_inv_apply]
    rw [hK.isIntertwining (γ i)⁻¹, map_smul]
  rw [Finset.sum_congr rfl hterm, ← map_sum, hσ (γ i)⁻¹]

/-- When `vertexWeightSum X w i = 1`, `viewGraphTorsorLayer` equals `viewGraphTorsorSum`. -/
theorem viewGraphTorsorLayer_eq_viewGraphTorsorSum_of_weightSum_eq_one
    [Field k] [Module k F_in] [Module k F_out]
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k) (σ : F_out → F_out)
    (i : V) (hw : vertexWeightSum X w i = 1) (f_in : V → F_in) :
    viewGraphTorsorLayer ρ_in ψ K w σ f_in i = viewGraphTorsorSum ρ_in ψ K w σ f_in i := by
  classical
  simp only [viewGraphTorsorLayer, torsorConvLayer_apply, torsorConvApply_def, viewGraphTorsorSum,
    hw, one_ne_zero, ↓reduceIte, inv_one, one_smul]

end ViewGraphLayer

/-! ### Reference-View Feature Alignment and Mean Pooling -/

section ReferenceAlignment

variable {V : Type u} {X : SimpleGraph V} {k : Type y} {G : Type x} {F : Type z₁} [Group G]

/-- Feature alignment of `f i` to the reference view `r` along a walk `p : X.Walk i r`,
applying `(walkPotential ψ p)⁻¹ = walkPotential ψ p.reverse`. -/
@[expose, nolint defsWithUnderscore]
def alignAlongWalk [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (ψ : X.EdgePotential G) {i r : V}
    (p : X.Walk i r) (f : V → F) : F :=
  ρ (walkPotential ψ p)⁻¹ (f i)

@[simp]
theorem alignAlongWalk_nil [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (ψ : X.EdgePotential G) (r : V) (f : V → F) :
    alignAlongWalk ρ ψ (.nil : X.Walk r r) f = f r := by
  simp [alignAlongWalk]

/-- On any feature-synchronized assignment `f`, alignment along every walk `p : X.Walk i r`
recovers `f r` independently of the choice of path `p`. -/
theorem alignAlongWalk_eq_of_isFeatureSynchronized [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) {ψ : X.EdgePotential G}
    {f : V → F} (hf : IsFeatureSynchronized ρ ψ f) {i r : V} (p : X.Walk i r) :
    alignAlongWalk ρ ψ p f = f r := by
  have hwalk : f i = ρ (walkPotential ψ p) (f r) := by
    induction p with
    | nil => simp
    | @cons u v w hadj q ih =>
      rw [walkPotential_cons, map_mul, mul_apply_eq_comp, ← ih]
      exact hf ⟨(u, v), hadj⟩
  rw [alignAlongWalk, hwalk, Representation.inv_self_apply]

/-- `alignAlongWalk ρ ψ p f` equivalently transports `f i` using the reversed walk potential
`walkPotential ψ p.reverse` (from `r` to `i`). -/
theorem alignAlongWalk_eq_walkPotential_reverse [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (ψ : X.EdgePotential G) {i r : V}
    (p : X.Walk i r) (f : V → F) :
    alignAlongWalk ρ ψ p f = ρ (walkPotential ψ p.reverse) (f i) := by
  rw [alignAlongWalk, walkPotential_reverse]

/-- Under the standing transport convention `f u = ρ (ψ_{uv}) (f v)` (`arXiv_version.tex`,
lines 287, 302, 334, 737, 758), aligning `f i` to a reference view `r` along a walk `p :
X.Walk i r` requires inverting `walkPotential ψ p` (`alignAlongWalk`), whereas applying the
uninverted `walkPotential ψ p` (as momentarily written at `arXiv_version.tex`, line 749) fails
to recover `f r` on a concrete $\mathrm{SO}(3)$ view-graph. -/
theorem appendixC1_literal_walkPotential_ne_ref :
    ∃ (R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (f : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (p : (SimpleGraph.completeGraph (Fin 3)).Walk 1 0),
      let ψ := cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R
      IsFeatureSynchronized (soOrthogonalRep 3) ψ f ∧
      alignAlongWalk (soOrthogonalRep 3) ψ p f = f 0 ∧
      soOrthogonalRep 3 (walkPotential ψ p) (f 1) ≠ f 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  let gRot : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff.mpr (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]),
       by simp [M, Matrix.det_fin_three]⟩⟩
  let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := ![1, gRot, 1]
  let w₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun v ↦ soOrthogonalRep 3 (R v) w₀
  let p : (SimpleGraph.completeGraph (Fin 3)).Walk 1 0 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 1 0) .nil
  have hsync : IsFeatureSynchronized (soOrthogonalRep 3)
      (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) f :=
    isFeatureSynchronized_of_groupSynchronized (soOrthogonalRep 3) (fun d ↦ by simp) w₀
  refine ⟨R, f, p, hsync, alignAlongWalk_eq_of_isFeatureSynchronized _ hsync p, fun h ↦ ?_⟩
  have h0 := congrArg (·.ofLp 0) h
  have hp : walkPotential (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) p =
      gRot := by
    simp [p, R]
  rw [hp] at h0
  simp only [f, R, Matrix.cons_val_one, Matrix.cons_val_zero, map_one,
    soOrthogonalRep_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp] at h0
  norm_num [gRot, M, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

private theorem walkPotential_gaugeTransform
    (ψ : X.EdgePotential G) (γ : V → G) {i r : V} (p : X.Walk i r) :
    walkPotential (ψ.gaugeTransform γ) p = (γ i)⁻¹ * walkPotential ψ p * γ r := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    rw [walkPotential_cons, walkPotential_cons,
      SimpleGraph.EdgePotential.gaugeTransform_apply, ih]
    group

/-- Under a local gauge transformation `γ : V → G`, walk alignment transforms covariantly by
`ρ (γ r)⁻¹` at the reference view `r`. -/
theorem alignAlongWalk_gaugeTransform [CommRing k] [AddCommGroup F] [Module k F]
    (ρ : Representation k G F) (ψ : X.EdgePotential G) (γ : V → G)
    {i r : V} (p : X.Walk i r) (f : V → F) :
    alignAlongWalk ρ (ψ.gaugeTransform γ) p (gaugeTransformFeature ρ γ f) =
      ρ (γ r)⁻¹ (alignAlongWalk ρ ψ p f) := by
  simp only [alignAlongWalk, gaugeTransformFeature_apply, walkPotential_gaugeTransform,
    mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp, Representation.self_inv_apply]

/-- Alignment of vertex features `f : V → F` to a reference view: `i ↦ ρ (ψ_to_ref i) (f i)`. -/
@[expose, nolint defsWithUnderscore]
def alignToReferenceView [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (ψ_to_ref : V → G) (f : V → F) (i : V) : F :=
  ρ (ψ_to_ref i) (f i)

/-- The alignment transformation `V → G` induced by walks `paths : ∀ i : V, X.Walk i r` to a
reference view `r : V`, given by `i ↦ (walkPotential ψ (paths i))⁻¹`. -/
@[expose, nolint defsWithUnderscore]
def walkAlignment (ψ : X.EdgePotential G) {r : V} (paths : ∀ i : V, X.Walk i r) (i : V) : G :=
  (walkPotential ψ (paths i))⁻¹

@[simp]
theorem alignToReferenceView_walkAlignment [Semiring k] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (ψ : X.EdgePotential G) {r : V}
    (paths : ∀ i : V, X.Walk i r) (f : V → F) (i : V) :
    alignToReferenceView ρ (walkAlignment ψ paths) f i = alignAlongWalk ρ ψ (paths i) f :=
  rfl

/-- Mean-pooled aligned global descriptor $z = |V|^{-1} \sum_{i \in V} \hat{f}(i)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanPoolAligned [Fintype V] [Field k] [AddCommGroup F] [Module k F]
    (ρ : Representation k G F) (ψ_to_ref : V → G) (f : V → F) : F :=
  ((Fintype.card V : k))⁻¹ • ∑ i : V, alignToReferenceView ρ ψ_to_ref f i

/-- Definitional characterization of `meanPoolAligned`. -/
theorem meanPoolAligned_def [Fintype V] [Field k] [AddCommGroup F] [Module k F]
    (ρ : Representation k G F) (ψ_to_ref : V → G) (f : V → F) :
    meanPoolAligned ρ ψ_to_ref f =
      ((Fintype.card V : k))⁻¹ • ∑ i : V, alignToReferenceView ρ ψ_to_ref f i :=
  rfl

/-- If `f` is synchronized with `ψ` and `ψ_to_ref` transports every view consistently to the
explicit reference view `r : V` (`ψ_to_ref r = 1` and `ψ_to_ref u * ψ_{uv} = ψ_to_ref v`), then
on a connected graph `X` mean pooling recovers `f r`. -/
theorem meanPoolAligned_eq_of_isFeatureSynchronized
    [Fintype V] [Nonempty V] (hconn : X.Connected) [Field k] [CharZero k]
    [AddCommGroup F] [Module k F] (ρ : Representation k G F) {ψ : X.EdgePotential G}
    (r : V) {ψ_to_ref : V → G} (href : ψ_to_ref r = 1)
    (hpath : ∀ d : X.Dart, ψ_to_ref d.fst * ψ d = ψ_to_ref d.snd)
    {f : V → F} (hf : IsFeatureSynchronized ρ ψ f) :
    meanPoolAligned ρ ψ_to_ref f = f r := by
  have hwalk : ∀ (i j : V), X.Walk i j →
      alignToReferenceView ρ ψ_to_ref f i = alignToReferenceView ρ ψ_to_ref f j := by
    intro i j p
    induction p with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      let d : X.Dart := ⟨(u, v), hadj⟩
      calc
        alignToReferenceView ρ ψ_to_ref f u
            = ρ (ψ_to_ref u) (ρ (ψ d) (f v)) := by rw [alignToReferenceView, hf d]
        _ = ρ (ψ_to_ref u * ψ d) (f v) := by rw [map_mul]; rfl
        _ = alignToReferenceView ρ ψ_to_ref f v := by rw [hpath d, alignToReferenceView]
        _ = alignToReferenceView ρ ψ_to_ref f w := ih
  have halign : ∀ i : V, alignToReferenceView ρ ψ_to_ref f i = f r := by
    intro i
    obtain ⟨p⟩ := hconn.preconnected i r
    rw [hwalk i r p]
    simp [alignToReferenceView, href]
  unfold meanPoolAligned
  simp only [halign, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- For any family of walks `paths : ∀ i : V, X.Walk i r` to an explicit reference view `r : V`,
mean pooling the walk-aligned features of any synchronized field `f` recovers `f r`. -/
theorem meanPoolAligned_walk_eq_of_isFeatureSynchronized
    [Fintype V] [Nonempty V] [Field k] [CharZero k] [AddCommGroup F] [Module k F]
    (ρ : Representation k G F) {ψ : X.EdgePotential G}
    (r : V) (paths : ∀ i : V, X.Walk i r)
    {f : V → F} (hf : IsFeatureSynchronized ρ ψ f) :
    meanPoolAligned ρ (walkAlignment ψ paths) f = f r := by
  have halign : ∀ i : V, alignToReferenceView ρ (walkAlignment ψ paths) f i = f r := fun i ↦ by
    rw [alignToReferenceView_walkAlignment]
    exact alignAlongWalk_eq_of_isFeatureSynchronized ρ hf (paths i)
  unfold meanPoolAligned
  simp only [halign, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- On any nonempty connected graph `X`, for any explicit reference view `r : V`, there exists a
family of walks `paths : ∀ i : V, X.Walk i r` whose walk-aligned mean pooling recovers `f r` for
every feature-synchronized assignment `f`. -/
theorem exists_walkAlignment_meanPoolAligned_eq
    [Fintype V] [Nonempty V] (hconn : X.Connected) [Field k] [CharZero k]
    [AddCommGroup F] [Module k F] (ρ : Representation k G F)
    (ψ : X.EdgePotential G) (r : V) :
    ∃ paths : ∀ i : V, X.Walk i r,
      ∀ {f : V → F}, IsFeatureSynchronized ρ ψ f →
        meanPoolAligned ρ (walkAlignment ψ paths) f = f r :=
  ⟨fun i ↦ Classical.choice (hconn.preconnected i r),
    fun hf ↦ meanPoolAligned_walk_eq_of_isFeatureSynchronized ρ r _ hf⟩

end ReferenceAlignment

/-! ### Triplet Loss and Grounded Intra-Class Variance Reduction -/

section TripletLoss

variable {Ω : Type u'} [MeasurableSpace Ω] {G : Type x} {F : Type z₁}
  [SeminormedAddCommGroup F]

/-- Standard triplet loss
$\mathcal{L}_{\mathrm{triplet}}(f^a, f^p, f^n; \alpha) = \max(0, \|f^a - f^p\|^2 - \|f^a - f^n\|^2
+ \alpha)$. -/
@[expose, nolint defsWithUnderscore]
def tripletLoss (f_a f_p f_n : F) (α : ℝ) : ℝ :=
  max 0 (‖f_a - f_p‖ ^ 2 - ‖f_a - f_n‖ ^ 2 + α)

/-- Definitional characterization of `tripletLoss`. -/
theorem tripletLoss_def (f_a f_p f_n : F) (α : ℝ) :
    tripletLoss f_a f_p f_n α = max 0 (‖f_a - f_p‖ ^ 2 - ‖f_a - f_n‖ ^ 2 + α) := rfl

/-- Aligned triplet loss $\mathcal{L}_{\mathrm{triplet}}(f^a, \rho(\psi_{ap}) f^p,
\rho(\psi_{an}) f^n; \alpha)$. -/
@[expose, nolint defsWithUnderscore]
def alignedTripletLoss [Monoid G] [Module ℝ F]
    (ρ : Representation ℝ G F) (ψ_ap ψ_an : G) (f_a f_p f_n : F) (α : ℝ) : ℝ :=
  tripletLoss f_a (ρ ψ_ap f_p) (ρ ψ_an f_n) α

/-- Definitional characterization of `alignedTripletLoss`. -/
theorem alignedTripletLoss_def [Monoid G] [Module ℝ F]
    (ρ : Representation ℝ G F) (ψ_ap ψ_an : G) (f_a f_p f_n : F) (α : ℝ) :
    alignedTripletLoss ρ ψ_ap ψ_an f_a f_p f_n α =
      tripletLoss f_a (ρ ψ_ap f_p) (ρ ψ_an f_n) α := rfl

/-- Under exact alignment `f_p_aligned = f_a`, `tripletLoss` simplifies to
$\max(0, \alpha - \|f^a - \hat{f}^n\|^2)$. -/
theorem tripletLoss_of_perfect_alignment
    (f_a f_p_aligned f_n_aligned : F) (α : ℝ) (halign : f_p_aligned = f_a) :
    tripletLoss f_a f_p_aligned f_n_aligned α = max 0 (α - ‖f_a - f_n_aligned‖ ^ 2) := by
  subst halign
  simp [tripletLoss, sub_eq_add_neg, add_comm]

/-- Under exact alignment `f_a = ρ ψ_ap f_p`, `alignedTripletLoss` simplifies to
$\max(0, \alpha - \|f^a - \rho(\psi_{an}) f^n\|^2)$. -/
theorem alignedTripletLoss_of_perfect_alignment [Monoid G] [Module ℝ F]
    (ρ : Representation ℝ G F) (ψ_ap ψ_an : G) (f_a f_p f_n : F) (α : ℝ)
    (halign : f_a = ρ ψ_ap f_p) :
    alignedTripletLoss ρ ψ_ap ψ_an f_a f_p f_n α =
      max 0 (α - ‖f_a - ρ ψ_an f_n‖ ^ 2) :=
  tripletLoss_of_perfect_alignment f_a (ρ ψ_ap f_p) (ρ ψ_an f_n) α halign.symm

/-- Expected squared distance $\mathbb{E}_\mu[\|u(\omega) - v(\omega)\|^2]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expectedSqDist (μ : MeasureTheory.Measure Ω) (u v : Ω → F) : ℝ :=
  ∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ

/-- Definitional characterization of `expectedSqDist`. -/
theorem expectedSqDist_def (μ : MeasureTheory.Measure Ω) (u v : Ω → F) :
    expectedSqDist μ u v = ∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ := rfl

/-- `expectedSqDist` is always nonnegative. -/
theorem expectedSqDist_nonneg (μ : MeasureTheory.Measure Ω) (u v : Ω → F) :
    0 ≤ expectedSqDist μ u v :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected aligned intra-class squared distance. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alignedIntraDist [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω) (ρ : Representation ℝ G F)
    (ψ_ap : Ω → G) (f_a f_p : Ω → F) : ℝ :=
  expectedSqDist μ f_a (fun ω ↦ ρ (ψ_ap ω) (f_p ω))

/-- Definitional characterization of `alignedIntraDist`. -/
theorem alignedIntraDist_def [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω) (ρ : Representation ℝ G F)
    (ψ_ap : Ω → G) (f_a f_p : Ω → F) :
    alignedIntraDist μ ρ ψ_ap f_a f_p =
      expectedSqDist μ f_a (fun ω ↦ ρ (ψ_ap ω) (f_p ω)) := rfl

/-- Expected aligned inter-class squared distance. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alignedInterDist [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω) (ρ : Representation ℝ G F)
    (ψ_an : Ω → G) (f_a f_n : Ω → F) : ℝ :=
  expectedSqDist μ f_a (fun ω ↦ ρ (ψ_an ω) (f_n ω))

/-- Definitional characterization of `alignedInterDist`. -/
theorem alignedInterDist_def [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω) (ρ : Representation ℝ G F)
    (ψ_an : Ω → G) (f_a f_n : Ω → F) :
    alignedInterDist μ ρ ψ_an f_a f_n =
      expectedSqDist μ f_a (fun ω ↦ ρ (ψ_an ω) (f_n ω)) := rfl

/-- Under pointwise perfect alignment, the expected aligned intra-class distance vanishes and is
bounded above by the unaligned expected intra-class distance. -/
theorem alignedIntraDist_eq_zero_of_perfect_alignment [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω)
    (ρ : Representation ℝ G F) (ψ_ap : Ω → G) (f_a f_p : Ω → F)
    (halign : ∀ ω : Ω, f_a ω = ρ (ψ_ap ω) (f_p ω)) :
    alignedIntraDist μ ρ ψ_ap f_a f_p = 0 ∧
      alignedIntraDist μ ρ ψ_ap f_a f_p ≤ expectedSqDist μ f_a f_p := by
  have hzero : alignedIntraDist μ ρ ψ_ap f_a f_p = 0 := by
    simp [alignedIntraDist, expectedSqDist, halign]
  exact ⟨hzero, hzero ▸ expectedSqDist_nonneg μ f_a f_p⟩

/-- Margin preservation under grounded intra-class variance reduction. -/
theorem aligned_margin_of_variance_reduction [Monoid G] [Module ℝ F]
    (μ : MeasureTheory.Measure Ω)
    (ρ : Representation ℝ G F) (ψ_ap ψ_an : Ω → G) (f_a f_p f_n : Ω → F) (α : ℝ)
    (hred : alignedIntraDist μ ρ ψ_ap f_a f_p ≤ expectedSqDist μ f_a f_p)
    (hinter : expectedSqDist μ f_a f_n ≤ alignedInterDist μ ρ ψ_an f_a f_n)
    (hmargin : expectedSqDist μ f_a f_p < expectedSqDist μ f_a f_n - α) :
    alignedIntraDist μ ρ ψ_ap f_a f_p < alignedInterDist μ ρ ψ_an f_a f_n - α := by
  linarith

end TripletLoss

/-! ### Synchronization Energy Regularizer -/

section SyncEnergy

variable {V : Type u} [Fintype V] {X : SimpleGraph V} [DecidableRel X.Adj]
  {G : Type x} {F : Type z₁} [Group G]

/-- Directed synchronization energy regularizer
$\mathcal{L}_{\mathrm{sync}}(f) := \sum_{(i,j) \in E_{\mathrm{dir}}} \|f(i) -
\rho(\psi_{ij}) f(j)\|^2$. -/
@[expose, nolint defsWithUnderscore]
def syncEnergyReg [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Representation ℝ G F) (ψ : X.EdgePotential G) (f : V → F) : ℝ :=
  ∑ d : X.Dart, ‖f d.fst - ρ (ψ d) (f d.snd)‖ ^ 2

/-- `syncEnergyReg` is always nonnegative. -/
theorem syncEnergyReg_nonneg [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Representation ℝ G F) (ψ : X.EdgePotential G) (f : V → F) :
    0 ≤ syncEnergyReg ρ ψ f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Relation $\mathcal{L}_{\mathrm{sync}}(f) = 2\,\mathrm{vol}(X)\,\eta_F(f; X, \psi)$ for any
isometric representation `ρ`. -/
theorem syncEnergyReg_eq_two_mul_volume_mul_frustration
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) :
    syncEnergyReg ρ ψ f = 2 * (graphVolume X : ℝ) * frustrationFunctional ρ hiso ψ f := by
  classical
  have hdart_sum :
      (∑ d : X.Dart, ‖f d.fst - ρ (ψ d) (f d.snd)‖ ^ 2) =
        2 * ∑ e : X.edgeSet, edgeResidualSq ρ hiso ψ f e := by
    let p : X.Dart → X.edgeSet := fun d ↦ ⟨d.edge, d.edge_mem⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : X.Adj u v := he
      let d₀ : X.Dart := ⟨(u, v), hadj⟩
      have hfib : (Finset.univ.filter fun d : X.Dart ↦ p d = ⟨s(u, v), he⟩) = {d₀, d₀.symm} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, p, Subtype.ext_iff]
        exact SimpleGraph.dart_edge_eq_iff d d₀
      rw [hfib, Finset.sum_pair (SimpleGraph.Dart.symm_ne d₀).symm,
        edgeResidualSq_mk ρ hiso ψ f hadj]
      have h2 : ‖f d₀.symm.fst - ρ (ψ d₀.symm) (f d₀.symm.snd)‖ ^ 2 =
          ‖f d₀.fst - ρ (ψ d₀) (f d₀.snd)‖ ^ 2 :=
        (edgeResidualSq_adj_symm ρ hiso ψ f hadj).symm
      rw [h2, two_mul]
  rw [syncEnergyReg, frustrationFunctional_def, hdart_sum]
  by_cases hvol : graphVolume X = 0
  · have hE : IsEmpty X.edgeSet := by
      rw [graphVolume_eq_two_mul_card_edges] at hvol
      have hcard : X.edgeFinset.card = 0 := by omega
      rw [Finset.card_eq_zero] at hcard
      refine ⟨fun e ↦ ?_⟩
      have hm : e.1 ∈ X.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
      rw [hcard] at hm
      exact Finset.notMem_empty _ hm
    simp [hvol]
  · have hvol_ne : (graphVolume X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvol
    field_simp [hvol_ne]

/-- Gauge invariance of `syncEnergyReg` for isometric representations. -/
theorem syncEnergyReg_gaugeInvariant [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (γ : V → G) (f : V → F) :
    syncEnergyReg ρ (ψ.gaugeTransform γ) (gaugeTransformFeature ρ γ f) =
      syncEnergyReg ρ ψ f := by
  rw [syncEnergyReg_eq_two_mul_volume_mul_frustration ρ hiso,
    syncEnergyReg_eq_two_mul_volume_mul_frustration ρ hiso,
    frustrationFunctional_gaugeInvariant]

/-- On any normed feature space `F`, `syncEnergyReg ρ ψ f = 0` iff `f` is feature-synchronized. -/
theorem syncEnergyReg_eq_zero_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Representation ℝ G F) (ψ : X.EdgePotential G) (f : V → F) :
    syncEnergyReg ρ ψ f = 0 ↔ IsFeatureSynchronized ρ ψ f := by
  rw [syncEnergyReg, Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  rfl

end SyncEnergy

/-! ### Non-Vacuity Witness on $\mathrm{SO}(3)$ -/

section Witness

/-- Concrete unconditional non-vacuity witness on `completeGraph (Fin 3)` with three distinct
non-commuting $\mathrm{SO}(3)$ camera rotations, a nontrivial consistent camera-pose potential,
a nonzero synchronized 3D feature field recovered by walk-aligned mean pooling with zero
synchronization energy, and a misaligned feature field with strictly positive synchronization
energy. -/
theorem multiViewSO3_witness_nontrivial :
    ∃ (R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (paths : ∀ i : Fin 3, (SimpleGraph.completeGraph (Fin 3)).Walk i 0)
      (f f_bad : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      Function.Injective R ∧
      R 1 * R 2 ≠ R 2 * R 1 ∧
      cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R ≠ 1 ∧
      IsConsistentPotential (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) ∧
      f ≠ 0 ∧
      IsFeatureSynchronized (soOrthogonalRep 3)
        (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) f ∧
      meanPoolAligned (soOrthogonalRep 3)
        (walkAlignment (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) paths) f =
        f 0 ∧
      syncEnergyReg (soOrthogonalRep 3)
        (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) f = 0 ∧
      0 < syncEnergyReg (soOrthogonalRep 3)
        (cameraPosePotential (SimpleGraph.completeGraph (Fin 3)) R) f_bad := by
  obtain ⟨g₁, g₂, hcomm⟩ :=
    Matrix.SpecialOrthogonalGroup.exists_noncomm_specialOrthogonalGroup_fin_three
  let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := ![1, g₁, g₂]
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ hcomm (by rw [h, one_mul, mul_one])
  have hg₂_ne : g₂ ≠ 1 := fun h ↦ hcomm (by rw [h, one_mul, mul_one])
  have hg₁₂_ne : g₁ ≠ g₂ := fun h ↦ hcomm (by rw [h])
  have hR_inj : Function.Injective R := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [R] at hij
    all_goals first | rfl | exact absurd hij hg₁_ne | exact absurd hij.symm hg₁_ne |
      exact absurd hij hg₂_ne | exact absurd hij.symm hg₂_ne |
      exact absurd hij hg₁₂_ne | exact absurd hij.symm hg₁₂_ne
  let X := SimpleGraph.completeGraph (Fin 3)
  let ψ := cameraPosePotential X R
  let d₁₀ : X.Dart := ⟨(1, 0), by decide⟩
  have hψ_d₁₀ : ψ d₁₀ = g₁ := by simp [ψ, R, d₁₀]
  have hψ_ne : ψ ≠ 1 := fun h ↦ hg₁_ne (hψ_d₁₀.symm.trans (by rw [h]; rfl))
  have hconn : X.Connected := ⟨fun i j ↦ by
    by_cases hij : i = j
    · exact hij ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hij⟩
  obtain ⟨paths, hpaths⟩ := exists_walkAlignment_meanPoolAligned_eq hconn (soOrthogonalRep 3) ψ 0
  let w₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun v ↦ soOrthogonalRep 3 (R v) w₀
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 : (f 0).ofLp 0 = 0 := congrArg (fun x : _ ↦ x.ofLp 0) (congrFun h 0)
    simp [f, R, w₀] at h0
  have hf_sync : IsFeatureSynchronized (soOrthogonalRep 3) ψ f :=
    isFeatureSynchronized_of_groupSynchronized (soOrthogonalRep 3) (fun d ↦ by simp [ψ]) w₀
  have hbad_vec : ∃ w : EuclideanSpace ℝ (Fin 3), soOrthogonalRep 3 g₁ w ≠ w := by
    by_contra h
    push Not at h
    apply hg₁_ne
    apply Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_injective 3
    exact LinearIsometryEquiv.ext fun w ↦ by simpa [soOrthogonalRep_apply] using h w
  obtain ⟨w_bad, hw_bad⟩ := hbad_vec
  let f_bad : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ w_bad
  have hf_bad_sync : ¬ IsFeatureSynchronized (soOrthogonalRep 3) ψ f_bad := fun hsync ↦
    hw_bad ((hψ_d₁₀ ▸ hsync d₁₀).symm)
  have hreg_pos : 0 < syncEnergyReg (soOrthogonalRep 3) ψ f_bad :=
    lt_of_le_of_ne (syncEnergyReg_nonneg (soOrthogonalRep 3) ψ f_bad)
      (Ne.symm fun hz ↦ hf_bad_sync ((syncEnergyReg_eq_zero_iff _ ψ f_bad).mp hz))
  exact ⟨R, paths, f, f_bad, hR_inj, hcomm, hψ_ne, cameraPosePotential_isConsistent X R,
    hf_ne, hf_sync, hpaths hf_sync,
    (syncEnergyReg_eq_zero_iff (soOrthogonalRep 3) ψ f).mpr hf_sync, hreg_pos⟩

end Witness

end Papers.arxiv_2510_23288
