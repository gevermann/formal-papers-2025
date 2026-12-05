module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Torsors
public import Papers.arxiv_2504_20363.SimplicialRealization
public import Papers.arxiv_2504_20363.Connections
public import TauCeti.Topology.Circle.Degree

import TauCeti.Topology.Homotopy.Path
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# Vector Fields, Swirling Cancellation, Total Curvature, and Total Index

This module formalizes Sections 5.1--5.2 (`discrete_gauge_theory_vector_fields.tex`) and
Sections 6.1--6.2 (`discrete_gauge_theory_totals.tex`) of Greg Langmead, *Discrete differential
geometry in homotopy type theory* (`arXiv:2504.20363`), under standard Lean axioms.

## Main results

* **Vector fields, torsor subtraction, and path multiplication** (Section 5.1--5.2):
  `VectorField`, `torsorSub`, `shearHomeomorph`, `multPath`, `multPath_homotopic_mul`, and finite
  pointwise products of paths `pathProd` with degree and angle-change additivity.
* **Edge rotation and swirling cancellation** (Section 5.2): `edgeRotation`, `comm_action_of_rho`,
  `edgeRotation_mul_symm`, `edgeSwirl`, `edgeSwirl_cancellation_multPath`, and
  `edgeSwirl_cancellation_mul`.
* **Face swirling and local index** (Section 6.1): `faceSwirl`, `faceSwirlAut`,
  `faceSwirlCircle`, `faceHolonomyCircle_eq_prod_edgeRotation`,
  `faceSwirlCircle_homotopic_mul_edgeSwirl`, `angleChange_faceSwirlCircle`, `faceIndexLoop`,
  `faceIndex`, and `faceIndex_eq_degree_aut`.
* **Total curvature and total index theorem** (Section 6.2): `netHolonomy`, `totalFlatness`,
  `totalSwirling`, `totalIndex`, `netHolonomy_eq_one`, `totalFlatnessLoop`, `totalSwirlingLoop`,
  `totalSwirling_homotopic_refl`, and `degree_totalFlatness_eq_totalIndex`.
-/

namespace Papers.arxiv_2504_20363

public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy

universe u v

/-! ### Section 5.1--5.2: Vector Fields, Subtraction, Path Multiplication, and `pathProd` -/

section VectorFieldsAndSubtraction

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}

/-- A vector field on the 1-skeleton of `K` with respect to a principal circle 1-connection `B₁`:
a point in each vertex fiber together with dependent edge paths compatible with edge reversal up
to endpoint-fixing homotopy. -/
structure VectorField (B₁ : CircleOneConnection B₀) : Type (max u v) where
  /-- Fiber value at each vertex. -/
  val : ∀ v : ι, B₀.Fiber v
  /-- Dependent path `T_{ji}(X_i) ⇝ X_j` in the target fiber along each directed edge. -/
  edgePath : ∀ e : DirEdge K, Path (B₁.transport e (val e.src)) (val e.dst)
  /-- Compatibility with edge reversal up to path homotopy rel endpoints. -/
  edgePath_symm : ∀ e : DirEdge K,
    (edgePath e.symm).Homotopic
      ((((edgePath e).map (B₁.transport e.symm).continuous).symm).cast
        rfl (B₁.transport_symm_comp_apply e (val e.src)).symm)

/-- Torsor subtraction `y - x`, returning the unique `δ : Circle` such that `δ • x = y`. -/
def torsorSub {T : Type u} [TopologicalSpace T] [TopCircleTorsor T] (x y : T) : Circle :=
  y /ₛ x

/-- Unapplied definitional formula for `torsorSub`. -/
theorem torsorSub_def {T : Type u} [TopologicalSpace T] [TopCircleTorsor T] :
    (torsorSub (T := T)) = fun x y ↦ y /ₛ x := by rfl

/-- Evaluation of `torsorSub`. -/
@[simp, grind =]
theorem torsorSub_apply {T : Type u} [TopologicalSpace T] [TopCircleTorsor T] (x y : T) :
    torsorSub x y = y /ₛ x := by rfl

/-- Characteristic action identity `torsorSub x y • x = y`. -/
theorem torsorSub_smul {T : Type u} [TopologicalSpace T] [TopCircleTorsor T] (x y : T) :
    torsorSub x y • x = y := sdiv_smul y x

/-- The shear homeomorphism `(x, δ) ↦ (x, δ • x)` on a topological `Circle`-torsor, with inverse
`(x, y) ↦ (x, torsorSub x y)`. -/
def shearHomeomorph (T : Type u) [TopologicalSpace T] [TopCircleTorsor T] :
    T × Circle ≃ₜ T × T where
  toFun p := (p.1, p.2 • p.1)
  invFun p := (p.1, torsorSub p.1 p.2)
  left_inv p := Prod.ext rfl (by simp [smul_sdiv])
  right_inv p := Prod.ext rfl (torsorSub_smul p.1 p.2)
  continuous_toFun :=
    continuous_fst.prodMk (continuous_smul.comp (continuous_snd.prodMk continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk
      (TopCircleTorsor.continuous_sdiv.comp (continuous_snd.prodMk continuous_fst))

/-- Evaluation of `shearHomeomorph`. -/
@[simp, grind =]
theorem shearHomeomorph_apply (T : Type u) [TopologicalSpace T] [TopCircleTorsor T]
    (x : T) (z : Circle) :
    shearHomeomorph T (x, z) = (x, z • x) := by rfl

/-- Evaluation of `(shearHomeomorph T).symm`. -/
@[simp, grind =]
theorem shearHomeomorph_symm_apply (T : Type u) [TopologicalSpace T] [TopCircleTorsor T]
    (x y : T) :
    (shearHomeomorph T).symm (x, y) = (x, torsorSub x y) := by rfl

/-- Path multiplication `μ_=(p, p')` in a commutative topological group, formed by concatenating
`x' * p` (reordered by commutativity) with `y * p'`. -/
def multPath {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x y x' y' : G} (p : Path x y) (p' : Path x' y') : Path (x * x') (y * y') :=
  ((p.map (continuous_const.mul continuous_id : Continuous fun g : G ↦ x' * g)).cast
      (mul_comm x x') (mul_comm y x')).trans
    (p'.map (continuous_const.mul continuous_id : Continuous fun g : G ↦ y * g))

/-- Definitional formula for `multPath`. -/
theorem multPath_def {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x y x' y' : G} (p : Path x y) (p' : Path x' y') :
    multPath p p' =
      ((p.map (continuous_const.mul continuous_id : Continuous fun g : G ↦ x' * g)).cast
          (mul_comm x x') (mul_comm y x')).trans
        (p'.map (continuous_const.mul continuous_id : Continuous fun g : G ↦ y * g)) := by rfl

private def unitConvexComb (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have := s.2.1; have := s.2.2; have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
    constructor <;> nlinarith⟩

private theorem unitConvexComb_zero (a b : I) : unitConvexComb 0 a b = a := by
  apply Subtype.ext; change (1 - (0 : ℝ)) * (a : ℝ) + (0 : ℝ) * (b : ℝ) = (a : ℝ); ring

private theorem unitConvexComb_one (a b : I) : unitConvexComb 1 a b = b := by
  apply Subtype.ext; change (1 - (1 : ℝ)) * (a : ℝ) + (1 : ℝ) * (b : ℝ) = (b : ℝ); ring

private theorem unitConvexComb_self (s a : I) : unitConvexComb s a a = a := by
  apply Subtype.ext; change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (a : ℝ) = (a : ℝ); ring

/-- The concatenated path product `multPath p p'` is homotopic rel endpoints to the pointwise
product `p.mul p'`. -/
theorem multPath_homotopic_mul {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {x y x' y' : G} (p : Path x y) (p' : Path x' y') :
    (multPath p p').Homotopic (p.mul p') := by
  let u₀ : I → I := fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let v₀ : I → I := fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hu₀ : Continuous u₀ :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hv₀ : Continuous v₀ :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hcomb : ∀ {f : I → I}, Continuous f →
      Continuous fun q : I × I ↦ unitConvexComb q.1 (f q.2) q.2 :=
    fun hf ↦ Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hf.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))) _
  refine Path.homotopic_of_continuous_square
    (fun q ↦ p (unitConvexComb q.1 (u₀ q.2) q.2) * p' (unitConvexComb q.1 (v₀ q.2) q.2))
    ((p.continuous.comp (hcomb hu₀)).mul (p'.continuous.comp (hcomb hv₀))) ?_ ?_ ?_ ?_
  · intro t
    rw [unitConvexComb_zero, unitConvexComb_zero, multPath_def]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have h2t : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
      rw [show u₀ t = ⟨2 * (t : ℝ), h2t⟩ from Set.projIcc_of_mem zero_le_one h2t,
        show v₀ t = 0 from Set.projIcc_of_le_left zero_le_one (by linarith),
        p'.source, mul_comm, Path.trans_apply_of_eq_two_mul _ _ ⟨2 * (t : ℝ), h2t⟩ rfl]; rfl
    · push Not at ht
      have h2t1 : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
      rw [show u₀ t = 1 from Set.projIcc_of_right_le zero_le_one (by linarith),
        show v₀ t = ⟨2 * (t : ℝ) - 1, h2t1⟩ from Set.projIcc_of_mem zero_le_one h2t1,
        p.target, Path.trans_apply_of_eq_two_mul_sub_one _ _ ⟨2 * (t : ℝ) - 1, h2t1⟩ rfl]; rfl
  · intro t; rw [unitConvexComb_one, unitConvexComb_one]; rfl
  · intro s
    have hu0 : u₀ 0 = 0 := Subtype.ext (by simp [u₀])
    have hv0 : v₀ 0 = 0 := Set.projIcc_of_le_left zero_le_one (by norm_num)
    rw [hu0, hv0, unitConvexComb_self, p.source, p'.source]
  · intro s
    have hu0 : u₀ 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)
    have hv0 : v₀ 1 = 1 := by
      have h1 : (2 * ((1 : I) : ℝ) - 1 : ℝ) = 1 := by norm_num
      exact Subtype.ext (by change (Set.projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) : ℝ) = 1
                            rw [h1]; simp)
    rw [hu0, hv0, unitConvexComb_self, p.target, p'.target]

private theorem continuous_finset_prod_circle {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → Circle} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (1 : Circle))
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite product of a family of paths in `Circle`. -/
def pathProd {α : Type*} (s : Finset α) {x y : α → Circle}
    (γ : ∀ a, Path (x a) (y a)) : Path (∏ a ∈ s, x a) (∏ a ∈ s, y a) where
  toFun t := ∏ a ∈ s, γ a t
  continuous_toFun := continuous_finset_prod_circle s fun a _ ↦ (γ a).continuous
  source' := by simp
  target' := by simp

/-- Definitional formula for the underlying function of `pathProd`. -/
theorem pathProd_def {α : Type*} (s : Finset α) {x y : α → Circle}
    (γ : ∀ a, Path (x a) (y a)) :
    (pathProd s γ : I → Circle) = fun t ↦ ∏ a ∈ s, γ a t := by rfl

/-- Pointwise evaluation of `pathProd`. -/
@[simp, grind =]
theorem pathProd_apply {α : Type*} (s : Finset α) {x y : α → Circle}
    (γ : ∀ a, Path (x a) (y a)) (t : I) :
    pathProd s γ t = ∏ a ∈ s, γ a t := by rfl

/-- Product of paths over the empty finset is the constant path at `1`. -/
@[simp]
theorem pathProd_empty {α : Type*} {x y : α → Circle} (γ : ∀ a, Path (x a) (y a)) :
    pathProd (∅ : Finset α) γ = Path.refl (1 : Circle) := by
  apply Path.ext; funext t; rw [pathProd_apply, Finset.prod_empty]; rfl

/-- Inserting a fresh index into `pathProd` multiplies on the left by that path. -/
theorem pathProd_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    {x y : α → Circle} (γ : ∀ i, Path (x i) (y i)) :
    pathProd (insert a s) γ =
      ((γ a).mul (pathProd s γ)).cast (Finset.prod_insert ha) (Finset.prod_insert ha) := by
  apply Path.ext; funext t; simp [Finset.prod_insert ha]

/-- Product of constant paths is the constant path at the product. -/
theorem pathProd_refl {α : Type*} (s : Finset α) (x : α → Circle) :
    pathProd s (fun a ↦ Path.refl (x a)) = Path.refl (∏ a ∈ s, x a) := by
  apply Path.ext; funext t; simp

/-- Pointwise product of paths distributes strictly over path concatenation. -/
theorem pathProd_trans {α : Type*} (s : Finset α) {x y z : α → Circle}
    (p : ∀ a, Path (x a) (y a)) (q : ∀ a, Path (y a) (z a)) :
    (pathProd s p).trans (pathProd s q) = pathProd s (fun a ↦ (p a).trans (q a)) := by
  apply Path.ext; funext t
  simp only [Path.trans_apply, pathProd_apply]
  split_ifs <;> rfl

/-- Pointwise product preserves path homotopy rel endpoints. -/
theorem pathProd_homotopic {α : Type*} (s : Finset α) {x y : α → Circle}
    {γ₁ γ₂ : ∀ a, Path (x a) (y a)} (h : ∀ a ∈ s, (γ₁ a).Homotopic (γ₂ a)) :
    (pathProd s γ₁).Homotopic (pathProd s γ₂) := by
  let H : ∀ a : {a // a ∈ s}, (γ₁ a.1).Homotopy (γ₂ a.1) :=
    fun a ↦ Classical.choice (h a.1 a.2)
  refine Path.homotopic_of_continuous_square
    (fun q ↦ ∏ a ∈ s.attach, H a q)
    (continuous_finset_prod_circle _ fun a _ ↦ (H a).continuous) ?_ ?_ ?_ ?_
  · intro t
    simpa [pathProd_apply] using (Finset.prod_attach s (fun a ↦ γ₁ a t))
  · intro t
    simpa [pathProd_apply] using (Finset.prod_attach s (fun a ↦ γ₂ a t))
  · intro u
    simpa using (Finset.prod_attach s x)
  · intro u
    simpa using (Finset.prod_attach s y)

/-- Reindexing `pathProd` along a bijection of finsets. -/
theorem pathProd_equiv {α β : Type*} (s : Finset α) (t : Finset β) (e : α ≃ β)
    (he : ∀ a, a ∈ s ↔ e a ∈ t) {x y : β → Circle} (γ : ∀ b, Path (x b) (y b)) :
    pathProd s (fun a ↦ γ (e a)) =
      (pathProd t γ).cast
        (Finset.prod_equiv e he (fun _ _ ↦ rfl))
        (Finset.prod_equiv e he (fun _ _ ↦ rfl)) := by
  apply Path.ext; funext u
  exact Finset.prod_equiv e he (fun _ _ ↦ rfl)

/-- Additivity of `Circle.angleChange` on finite products of paths. -/
theorem angleChange_pathProd {α : Type*} (s : Finset α) {x y : α → Circle}
    (γ : ∀ a, Path (x a) (y a)) :
    Circle.angleChange (pathProd s γ) = ∑ a ∈ s, Circle.angleChange (γ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Circle.angleChange_congr (pathProd ∅ γ) (Path.refl 1)
        (fun _ ↦ by rw [pathProd_apply, Finset.prod_empty]; rfl),
      Circle.angleChange_refl, Finset.sum_empty]
  | insert a s ha ih =>
    have hcongr :
        Circle.angleChange (pathProd (insert a s) γ) =
          Circle.angleChange ((γ a).mul (pathProd s γ)) :=
      Circle.angleChange_congr _ _ fun t ↦ by simp [Finset.prod_insert ha]
    rw [hcongr, Circle.angleChange_mul, ih, Finset.sum_insert ha]

/-- Additivity of `Circle.degree` on finite products of loops. -/
theorem degree_pathProd {α : Type*} (s : Finset α) {x : α → Circle}
    (γ : ∀ a, Path (x a) (x a)) :
    Circle.degree (pathProd s γ) = ∑ a ∈ s, Circle.degree (γ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Circle.degree_congr (pathProd ∅ γ) (Path.refl 1)
        (fun _ ↦ by rw [pathProd_apply, Finset.prod_empty]; rfl),
      Circle.degree_refl, Finset.sum_empty]
  | insert a s ha ih =>
    have hcongr :
        Circle.degree (pathProd (insert a s) γ) =
          Circle.degree ((γ a).mul (pathProd s γ)) :=
      Circle.degree_congr _ _ fun t ↦ by simp [Finset.prod_insert ha]
    rw [hcongr, Circle.degree_mul, ih, Finset.sum_insert ha]

end VectorFieldsAndSubtraction

/-! ### Section 5.2: Edge Rotations and Swirling Cancellation -/

section EdgeRotationAndSwirling

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}

/-- The rotation `ρ_{ji} = T_{ji}(X_i) - X_j` of parallel transport along a directed edge `e`
relative to a vertex choice `X₀`. -/
def edgeRotation (X₀ : ∀ v : ι, B₀.Fiber v) (B₁ : CircleOneConnection B₀) (e : DirEdge K) :
    Circle :=
  torsorSub (X₀ e.dst) (B₁.transport e (X₀ e.src))

/-- Definitional formula for `edgeRotation`. -/
theorem edgeRotation_def (X₀ : ∀ v : ι, B₀.Fiber v) (B₁ : CircleOneConnection B₀)
    (e : DirEdge K) :
    edgeRotation X₀ B₁ e = torsorSub (X₀ e.dst) (B₁.transport e (X₀ e.src)) := by rfl

/-- Evaluation of `edgeRotation` in terms of torsor division. -/
@[simp, grind =]
theorem edgeRotation_apply (X₀ : ∀ v : ι, B₀.Fiber v) (B₁ : CircleOneConnection B₀)
    (e : DirEdge K) :
    edgeRotation X₀ B₁ e = B₁.transport e (X₀ e.src) /ₛ X₀ e.dst := by rfl

/-- Commutativity of the rotation diagram: under basepoint subtraction, parallel transport along
`e` corresponds to multiplication by `edgeRotation X₀ B₁ e`. -/
theorem comm_action_of_rho (X₀ : ∀ v : ι, B₀.Fiber v) (B₁ : CircleOneConnection B₀)
    (e : DirEdge K) (y : B₀.Fiber e.src) :
    torsorSub (X₀ e.dst) (B₁.transport e y) = torsorSub (X₀ e.src) y * edgeRotation X₀ B₁ e := by
  simp only [torsorSub_apply, edgeRotation_apply]
  calc
    B₁.transport e y /ₛ X₀ e.dst
      = B₁.transport e ((y /ₛ X₀ e.src) • X₀ e.src) /ₛ X₀ e.dst := by rw [sdiv_smul]
    _ = ((y /ₛ X₀ e.src) • B₁.transport e (X₀ e.src)) /ₛ X₀ e.dst := by
        rw [(B₁.transport e).map_smul]
    _ = (y /ₛ X₀ e.src) * (B₁.transport e (X₀ e.src) /ₛ X₀ e.dst) := smul_sdiv_assoc _ _ _

/-- Opposite directed edges have inverse edge rotations: `ρ_{ji} * ρ_{ij} = 1`. -/
theorem edgeRotation_mul_symm (X₀ : ∀ v : ι, B₀.Fiber v) (B₁ : CircleOneConnection B₀)
    (e : DirEdge K) :
    edgeRotation X₀ B₁ e * edgeRotation X₀ B₁ e.symm = 1 := by
  have h := comm_action_of_rho X₀ B₁ e.symm (B₁.transport e (X₀ e.src))
  change B₁.transport e.symm (B₁.transport e (X₀ e.src)) /ₛ X₀ e.src =
    edgeRotation X₀ B₁ e * edgeRotation X₀ B₁ e.symm at h
  have h1 : B₁.transport e.symm (B₁.transport e (X₀ e.src)) /ₛ X₀ e.src = 1 := by
    rw [B₁.transport_symm_comp_apply]
    exact sdiv_self (X₀ e.src)
  exact h.symm.trans h1

/-- The edge swirling path `σ_{ij} = X_{ij} - X_j` in `Circle` from `edgeRotation X.val B₁ e` to
`1`. -/
def edgeSwirl {B₁ : CircleOneConnection B₀} (X : VectorField B₁) (e : DirEdge K) :
    Path (edgeRotation X.val B₁ e) (1 : Circle) :=
  ((X.edgePath e).map
    (TopCircleTorsor.continuous_sdiv.comp (continuous_id.prodMk continuous_const))).cast
    (edgeRotation_apply X.val B₁ e) (sdiv_self (X.val e.dst)).symm

/-- Definitional formula for `edgeSwirl`. -/
theorem edgeSwirl_def {B₁ : CircleOneConnection B₀} (X : VectorField B₁) (e : DirEdge K) :
    edgeSwirl X e =
      ((X.edgePath e).map
        (TopCircleTorsor.continuous_sdiv.comp (continuous_id.prodMk continuous_const))).cast
        (edgeRotation_apply X.val B₁ e) (sdiv_self (X.val e.dst)).symm := by rfl

/-- Pointwise evaluation of `edgeSwirl`. -/
@[simp, grind =]
theorem edgeSwirl_apply {B₁ : CircleOneConnection B₀} (X : VectorField B₁) (e : DirEdge K)
    (t : I) :
    edgeSwirl X e t = X.edgePath e t /ₛ X.val e.dst := by rfl

private theorem path_cast_homotopic {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    {p q : Path a b} (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) :
    (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha; subst hb; exact h

/-- Swirling cancellation along an edge and its reversal with `multPath`:
`σ_{ij} + σ_{ji} ∼ refl 1`. -/
theorem edgeSwirl_cancellation_multPath {B₁ : CircleOneConnection B₀} (X : VectorField B₁)
    (e : DirEdge K) :
    ((multPath (edgeSwirl X e) (edgeSwirl X e.symm)).cast
      (edgeRotation_mul_symm X.val B₁ e).symm (mul_one 1).symm).Homotopic (Path.refl 1) := by
  let subSrc : B₀.Fiber e.src → Circle := fun y ↦ y /ₛ X.val e.src
  have hsubSrc : Continuous subSrc :=
    TopCircleTorsor.continuous_sdiv.comp (continuous_id.prodMk continuous_const)
  let subSrcMap : C(B₀.Fiber e.src, Circle) := ⟨subSrc, hsubSrc⟩
  let q : Path (X.val e.src) (B₁.transport e.symm (X.val e.dst)) :=
    ((X.edgePath e).map (B₁.transport e.symm).continuous).cast
      (B₁.transport_symm_comp_apply e (X.val e.src)).symm rfl
  let lhsPath : Path (1 : Circle) 1 :=
    ((q.map hsubSrc).cast (sdiv_self (X.val e.src)).symm rfl).trans
      (((X.edgePath e.symm).map hsubSrc).cast rfl (sdiv_self (X.val e.src)).symm)
  have heq :
      (multPath (edgeSwirl X e) (edgeSwirl X e.symm)).cast
        (edgeRotation_mul_symm X.val B₁ e).symm (mul_one 1).symm = lhsPath := by
    apply Path.ext; funext t
    rw [Path.cast_coe, multPath_def]
    simp only [lhsPath, Path.trans_apply]
    split_ifs with ht
    · change edgeRotation X.val B₁ e.symm * edgeSwirl X e _ =
        B₁.transport e.symm (X.edgePath e _) /ₛ X.val e.src
      rw [mul_comm, edgeSwirl_apply]
      have hact := comm_action_of_rho X.val B₁ e.symm (X.edgePath e ⟨2 * (t : ℝ), by
        constructor <;> linarith [t.2.1, ht]⟩)
      change B₁.transport e.symm (X.edgePath e _) /ₛ X.val e.src =
        (X.edgePath e _ /ₛ X.val e.dst) * edgeRotation X.val B₁ e.symm at hact
      exact hact.symm
    · change (1 : Circle) * edgeSwirl X e.symm _ = X.edgePath e.symm _ /ₛ X.val e.src
      rw [one_mul, edgeSwirl_apply]; rfl
  rw [heq]
  have hsymm : (X.edgePath e.symm).Homotopic q.symm := by
    have h := X.edgePath_symm e
    have hq :
        ((((X.edgePath e).map (B₁.transport e.symm).continuous).symm).cast
          rfl (B₁.transport_symm_comp_apply e (X.val e.src)).symm) = q.symm := by
      apply Path.ext; funext t; rfl
    exact hq ▸ h
  have hmap2 :
      (((X.edgePath e.symm).map hsubSrc).cast rfl (sdiv_self (X.val e.src)).symm).Homotopic
        ((q.symm.map hsubSrc).cast rfl (sdiv_self (X.val e.src)).symm) :=
    path_cast_homotopic (hsymm.map subSrcMap) rfl (sdiv_self (X.val e.src)).symm
  have htrans :
      lhsPath.Homotopic
        (((q.map hsubSrc).cast (sdiv_self (X.val e.src)).symm rfl).trans
          ((q.symm.map hsubSrc).cast rfl (sdiv_self (X.val e.src)).symm)) :=
    (Path.Homotopic.refl _).hcomp hmap2
  have hjoin :
      ((q.map hsubSrc).cast (sdiv_self (X.val e.src)).symm rfl).trans
          ((q.symm.map hsubSrc).cast rfl (sdiv_self (X.val e.src)).symm) =
        ((q.trans q.symm).map hsubSrc).cast
          (sdiv_self (X.val e.src)).symm (sdiv_self (X.val e.src)).symm := by
    apply Path.ext; funext t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let u : I := ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      exact (Path.trans_apply_of_eq_two_mul _ _ u rfl).trans
        (congrArg subSrc (Path.trans_apply_of_eq_two_mul q q.symm u rfl).symm)
    · push Not at ht
      let v : I := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
      exact (Path.trans_apply_of_eq_two_mul_sub_one _ _ v rfl).trans
        (congrArg subSrc (Path.trans_apply_of_eq_two_mul_sub_one q q.symm v rfl).symm)
  refine htrans.trans ?_
  rw [hjoin]
  have hrefl :
      (((q.trans q.symm).map hsubSrc).cast
          (sdiv_self (X.val e.src)).symm (sdiv_self (X.val e.src)).symm).Homotopic
        (((Path.refl (X.val e.src)).map hsubSrc).cast
          (sdiv_self (X.val e.src)).symm (sdiv_self (X.val e.src)).symm) :=
    path_cast_homotopic ((Path.Homotopic.trans_symm q).map subSrcMap)
      (sdiv_self (X.val e.src)).symm (sdiv_self (X.val e.src)).symm
  have hconst :
      ((Path.refl (X.val e.src)).map hsubSrc).cast
          (sdiv_self (X.val e.src)).symm (sdiv_self (X.val e.src)).symm = Path.refl 1 := by
    apply Path.ext; funext t; simp [subSrc]
  exact hconst ▸ hrefl

/-- Swirling cancellation along an edge and its reversal with pointwise path multiplication:
`σ_{ij} * σ_{ji} ∼ refl 1`. -/
theorem edgeSwirl_cancellation_mul {B₁ : CircleOneConnection B₀} (X : VectorField B₁)
    (e : DirEdge K) :
    (((edgeSwirl X e).mul (edgeSwirl X e.symm)).cast
      (edgeRotation_mul_symm X.val B₁ e).symm (mul_one 1).symm).Homotopic (Path.refl 1) :=
  (path_cast_homotopic (multPath_homotopic_mul (edgeSwirl X e) (edgeSwirl X e.symm))
    (edgeRotation_mul_symm X.val B₁ e).symm (mul_one 1).symm).symm.trans
    (edgeSwirl_cancellation_multPath X e)

end EdgeRotationAndSwirling

/-! ### Section 6.1: Face Swirling and Vector-Field Index on a Face -/

section FaceSwirlingAndIndex

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}
variable {B₁ : CircleOneConnection B₀} {O : ComplexOrientation K}

/-- The face swirling path `X_F : tr_F(X(m)) ⇝ X(m)` in the fiber over the base vertex of `F`,
formed by transporting and concatenating the three boundary edge paths of `X`. -/
def faceSwirl (X : VectorField B₁) (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    Path (faceHolonomy B₁ P F (X.val (P.baseVertex F))) (X.val (P.baseVertex F)) :=
  (((X.edgePath (P.edge12 F)).map
      ((B₁.transport (P.edge23 F)).trans (B₁.transport (P.edge31 F))).continuous).cast
    ((faceHolonomy_apply B₁ P F (X.val (P.baseVertex F))).trans
      (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
        (B₁.transport (P.edge12 F) (X.val (P.baseVertex F)))).symm)
    (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
      (X.val (P.edge23 F).src)).symm).trans
    (((X.edgePath (P.edge23 F)).map (B₁.transport (P.edge31 F)).continuous).trans
      (X.edgePath (P.edge31 F)))

/-- Definitional formula for `faceSwirl`. -/
theorem faceSwirl_def (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    faceSwirl X P F =
      (((X.edgePath (P.edge12 F)).map
          ((B₁.transport (P.edge23 F)).trans (B₁.transport (P.edge31 F))).continuous).cast
        ((faceHolonomy_apply B₁ P F (X.val (P.baseVertex F))).trans
          (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
            (B₁.transport (P.edge12 F) (X.val (P.baseVertex F)))).symm)
        (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
          (X.val (P.edge23 F).src)).symm).trans
        (((X.edgePath (P.edge23 F)).map (B₁.transport (P.edge31 F)).continuous).trans
          (X.edgePath (P.edge31 F))) := by rfl

/-- The face swirling path `σ_F^X = ev(X(m))⁻¹(X_F)` in the automorphism group of the base fiber,
connecting `faceHolonomy B₁ P F` to `1`. -/
def faceSwirlAut (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    Path (faceHolonomy B₁ P F)
      (1 : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) (B₀.Fiber (P.baseVertex F))) :=
  ((faceSwirl X P F).map (evalHomeomorph (X.val (P.baseVertex F))).symm.continuous).cast
    (by rw [← evalHomeomorph_apply, Homeomorph.symm_apply_apply])
    (((evalHomeomorph (X.val (P.baseVertex F))).symm_apply_apply 1).symm.trans
      (congrArg (evalHomeomorph (X.val (P.baseVertex F))).symm (evalHomeomorph_one _)))

/-- Definitional formula for `faceSwirlAut`. -/
theorem faceSwirlAut_def (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    faceSwirlAut X P F =
      ((faceSwirl X P F).map (evalHomeomorph (X.val (P.baseVertex F))).symm.continuous).cast
        (by rw [← evalHomeomorph_apply, Homeomorph.symm_apply_apply])
        (((evalHomeomorph (X.val (P.baseVertex F))).symm_apply_apply 1).symm.trans
          (congrArg (evalHomeomorph (X.val (P.baseVertex F))).symm (evalHomeomorph_one _))) := by
  rfl

/-- Pointwise evaluation of `faceSwirlAut`. -/
@[simp, grind =]
theorem faceSwirlAut_apply (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (t : I) :
    faceSwirlAut X P F t = (evalHomeomorph (X.val (P.baseVertex F))).symm (faceSwirl X P F t) := by
  rfl

/-- The `Circle`-valued face swirling path from `faceHolonomyCircle B₁ P F` to `1`. -/
def faceSwirlCircle (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    Path (faceHolonomyCircle B₁ P F) (1 : Circle) :=
  ((faceSwirlAut X P F).map autToCircle.continuous).cast
    (faceHolonomyCircle_def B₁ P F) (map_one autToCircle).symm

/-- Definitional formula for `faceSwirlCircle`. -/
theorem faceSwirlCircle_def (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    faceSwirlCircle X P F =
      ((faceSwirlAut X P F).map autToCircle.continuous).cast
        (faceHolonomyCircle_def B₁ P F) (map_one autToCircle).symm := by rfl

/-- Pointwise evaluation of `faceSwirlCircle` via basepoint torsor division. -/
@[simp, grind =]
theorem faceSwirlCircle_apply (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (t : I) :
    faceSwirlCircle X P F t = faceSwirl X P F t /ₛ X.val (P.baseVertex F) := by
  rw [faceSwirlCircle_def]
  change autToCircle (faceSwirlAut X P F t) = _
  rw [faceSwirlAut_apply, autToCircle_evalHomeomorph_symm]

/-- Decomposition of the face holonomy in `Circle` as the product of the three boundary edge
rotations relative to any vertex choice `X₀`. -/
theorem faceHolonomyCircle_eq_prod_edgeRotation (X₀ : ∀ v : ι, B₀.Fiber v)
    (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    faceHolonomyCircle B₁ P F =
      edgeRotation X₀ B₁ (P.edge12 F) * edgeRotation X₀ B₁ (P.edge23 F) *
        edgeRotation X₀ B₁ (P.edge31 F) := by
  rw [faceHolonomyCircle_def, autToCircle_apply _ (X₀ (P.baseVertex F)), faceHolonomy_apply]
  have h31 := comm_action_of_rho X₀ B₁ (P.edge31 F)
    (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) (X₀ (P.baseVertex F))))
  have h23 := comm_action_of_rho X₀ B₁ (P.edge23 F)
    (B₁.transport (P.edge12 F) (X₀ (P.baseVertex F)))
  change B₁.transport (P.edge31 F)
      (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) (X₀ (P.baseVertex F)))) /ₛ
      X₀ (P.baseVertex F) =
    (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) (X₀ (P.baseVertex F))) /ₛ
      X₀ (P.edge23 F).dst) * edgeRotation X₀ B₁ (P.edge31 F) at h31
  change B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) (X₀ (P.baseVertex F))) /ₛ
      X₀ (P.edge23 F).dst =
    edgeRotation X₀ B₁ (P.edge12 F) * edgeRotation X₀ B₁ (P.edge23 F) at h23
  exact h31.trans (congrArg (· * edgeRotation X₀ B₁ (P.edge31 F)) h23)

private theorem path_mul_homotopic_right {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {x y x' y' : G} (p : Path x y) {q₁ q₂ : Path x' y'}
    (h : q₁.Homotopic q₂) : (p.mul q₁).Homotopic (p.mul q₂) := by
  let H : q₁.Homotopy q₂ := Classical.choice h
  exact Path.homotopic_of_continuous_square (fun q ↦ p q.2 * H q)
    ((p.continuous.comp continuous_snd).mul H.continuous)
    (fun t ↦ by simp [H]) (fun t ↦ by simp [H])
    (fun s ↦ by simp [H]) (fun s ↦ by simp [H])

/-- The face swirling path in `Circle` is homotopic rel endpoints to the pointwise product of the
three boundary edge swirling paths. -/
theorem faceSwirlCircle_homotopic_mul_edgeSwirl (X : VectorField B₁)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    (faceSwirlCircle X P F).Homotopic
      ((((edgeSwirl X (P.edge12 F)).mul (edgeSwirl X (P.edge23 F))).mul
          (edgeSwirl X (P.edge31 F))).cast
        (faceHolonomyCircle_eq_prod_edgeRotation X.val B₁ P F)
        ((mul_one (1 * 1 : Circle)).trans (mul_one 1)).symm) := by
  let p₁ := edgeSwirl X (P.edge12 F)
  let p₂ := edgeSwirl X (P.edge23 F)
  let p₃ := edgeSwirl X (P.edge31 F)
  have h0 :
      faceHolonomyCircle B₁ P F =
        edgeRotation X.val B₁ (P.edge12 F) *
          (edgeRotation X.val B₁ (P.edge23 F) * edgeRotation X.val B₁ (P.edge31 F)) := by
    rw [faceHolonomyCircle_eq_prod_edgeRotation X.val B₁ P F, mul_assoc]
  have h1 : (1 : Circle) = 1 * (1 * 1) := by simp
  have heq : faceSwirlCircle X P F = (multPath p₁ (multPath p₂ p₃)).cast h0 h1 := by
    let seg1 := ((X.edgePath (P.edge12 F)).map
        ((B₁.transport (P.edge23 F)).trans (B₁.transport (P.edge31 F))).continuous).cast
      ((faceHolonomy_apply B₁ P F (X.val (P.baseVertex F))).trans
        (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
          (B₁.transport (P.edge12 F) (X.val (P.baseVertex F)))).symm)
      (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F))
        (X.val (P.edge23 F).src)).symm
    let seg2 : Path (X := B₀.Fiber (P.baseVertex F))
        (B₁.transport (P.edge31 F) (B₁.transport (P.edge23 F) (X.val (P.edge23 F).src)))
        (B₁.transport (P.edge31 F) (X.val (P.edge31 F).src)) :=
      (X.edgePath (P.edge23 F)).map (B₁.transport (P.edge31 F)).continuous
    let seg3 : Path (X := B₀.Fiber (P.baseVertex F))
        (B₁.transport (P.edge31 F) (X.val (P.edge31 F).src)) (X.val (P.baseVertex F)) :=
      X.edgePath (P.edge31 F)
    let seg23 : Path (X := B₀.Fiber (P.baseVertex F))
        (B₁.transport (P.edge31 F) (B₁.transport (P.edge23 F) (X.val (P.edge23 F).src)))
        (X.val (P.baseVertex F)) := seg2.trans seg3
    let seg123 : Path (X := B₀.Fiber (P.baseVertex F))
        (faceHolonomy B₁ P F (X.val (P.baseVertex F))) (X.val (P.baseVertex F)) :=
      seg1.trans seg23
    apply Path.ext; funext t
    rw [faceSwirlCircle_apply]
    change seg123 t /ₛ X.val (P.baseVertex F) = multPath p₁ (multPath p₂ p₃) t
    rw [multPath_def]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let u1 : I := ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      have hl : seg123 t /ₛ X.val (P.baseVertex F) =
          B₁.transport (P.edge31 F) (B₁.transport (P.edge23 F) (X.edgePath (P.edge12 F) u1)) /ₛ
            X.val (P.baseVertex F) := by
        refine (congrArg (· /ₛ X.val (P.baseVertex F))
          (Path.trans_apply_of_eq_two_mul seg1 seg23 u1 rfl)).trans ?_
        exact congrArg (· /ₛ X.val (P.baseVertex F))
          (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge23 F)) (B₁.transport (P.edge31 F)) _)
      have hr : multPath p₁ (multPath p₂ p₃) t =
          (edgeRotation X.val B₁ (P.edge23 F) * edgeRotation X.val B₁ (P.edge31 F)) * p₁ u1 :=
        Path.trans_apply_of_eq_two_mul _ _ u1 rfl
      have h31 := comm_action_of_rho X.val B₁ (P.edge31 F)
        (B₁.transport (P.edge23 F) (X.edgePath (P.edge12 F) u1))
      have h23 := comm_action_of_rho X.val B₁ (P.edge23 F) (X.edgePath (P.edge12 F) u1)
      change B₁.transport (P.edge31 F) (B₁.transport (P.edge23 F) (X.edgePath (P.edge12 F) u1)) /ₛ
          X.val (P.baseVertex F) =
        (B₁.transport (P.edge23 F) (X.edgePath (P.edge12 F) u1) /ₛ X.val (P.edge23 F).dst) *
          edgeRotation X.val B₁ (P.edge31 F) at h31
      change B₁.transport (P.edge23 F) (X.edgePath (P.edge12 F) u1) /ₛ X.val (P.edge23 F).dst =
        p₁ u1 * edgeRotation X.val B₁ (P.edge23 F) at h23
      exact hl.trans (h31.trans ((congrArg (· * edgeRotation X.val B₁ (P.edge31 F)) h23).trans
        ((mul_assoc _ _ _).trans ((mul_comm (p₁ u1) _).trans hr.symm))))
    · push Not at ht
      let v1 : I := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
      have hl : seg123 t /ₛ X.val (P.baseVertex F) = seg23.toFun v1 /ₛ X.val (P.baseVertex F) :=
        congrArg (· /ₛ X.val (P.baseVertex F))
          (Path.trans_apply_of_eq_two_mul_sub_one seg1 seg23 v1 rfl)
      have hr : multPath p₁ (multPath p₂ p₃) t = multPath p₂ p₃ v1 :=
        (Path.trans_apply_of_eq_two_mul_sub_one _ _ v1 rfl).trans (one_mul _)
      refine hl.trans (Eq.trans ?_ hr.symm)
      by_cases hu : (v1 : ℝ) ≤ 1 / 2
      · let u2 : I := ⟨2 * (v1 : ℝ), ⟨by linarith [v1.2.1], by linarith⟩⟩
        have hl2 : seg23.toFun v1 /ₛ X.val (P.baseVertex F) =
            B₁.transport (P.edge31 F) (X.edgePath (P.edge23 F) u2) /ₛ X.val (P.baseVertex F) :=
          congrArg (· /ₛ X.val (P.baseVertex F)) (Path.trans_apply_of_eq_two_mul seg2 seg3 u2 rfl)
        have hr2 : multPath p₂ p₃ v1 = edgeRotation X.val B₁ (P.edge31 F) * p₂ u2 :=
          Path.trans_apply_of_eq_two_mul _ _ u2 rfl
        have h31 := comm_action_of_rho X.val B₁ (P.edge31 F) (X.edgePath (P.edge23 F) u2)
        change B₁.transport (P.edge31 F) (X.edgePath (P.edge23 F) u2) /ₛ X.val (P.baseVertex F) =
          p₂ u2 * edgeRotation X.val B₁ (P.edge31 F) at h31
        exact hl2.trans (h31.trans ((mul_comm (p₂ u2) _).trans hr2.symm))
      · push Not at hu
        let v2 : I := ⟨2 * (v1 : ℝ) - 1, ⟨by linarith, by linarith [v1.2.2]⟩⟩
        have hl2 : seg23.toFun v1 /ₛ X.val (P.baseVertex F) = p₃ v2 :=
          congrArg (· /ₛ X.val (P.baseVertex F))
            (Path.trans_apply_of_eq_two_mul_sub_one seg2 seg3 v2 rfl)
        have hr2 : multPath p₂ p₃ v1 = p₃ v2 :=
          (Path.trans_apply_of_eq_two_mul_sub_one _ _ v2 rfl).trans (one_mul _)
        exact hl2.trans hr2.symm
  rw [heq]
  have hcast := path_cast_homotopic
    ((multPath_homotopic_mul p₁ (multPath p₂ p₃)).trans
      (path_mul_homotopic_right p₁ (multPath_homotopic_mul p₂ p₃))) h0 h1
  have hassoc :
      (p₁.mul (p₂.mul p₃)).cast h0 h1 =
        ((p₁.mul p₂).mul p₃).cast
          (faceHolonomyCircle_eq_prod_edgeRotation X.val B₁ P F)
          ((mul_one (1 * 1 : Circle)).trans (mul_one 1)).symm := by
    apply Path.ext; funext t; exact (mul_assoc (p₁ t) (p₂ t) (p₃ t)).symm
  exact hassoc ▸ hcast

/-- Angle change of the face swirling path is the sum of the three edge-swirling angle changes. -/
theorem angleChange_faceSwirlCircle (X : VectorField B₁) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    Circle.angleChange (faceSwirlCircle X P F) =
      Circle.angleChange (edgeSwirl X (P.edge12 F)) +
        Circle.angleChange (edgeSwirl X (P.edge23 F)) +
        Circle.angleChange (edgeSwirl X (P.edge31 F)) := by
  rw [Circle.angleChange_eq_of_homotopic (faceSwirlCircle_homotopic_mul_edgeSwirl X P F)]
  have hcongr :
      Circle.angleChange
          ((((edgeSwirl X (P.edge12 F)).mul (edgeSwirl X (P.edge23 F))).mul
              (edgeSwirl X (P.edge31 F))).cast
            (faceHolonomyCircle_eq_prod_edgeRotation X.val B₁ P F)
            ((mul_one (1 * 1 : Circle)).trans (mul_one 1)).symm) =
        Circle.angleChange
          (((edgeSwirl X (P.edge12 F)).mul (edgeSwirl X (P.edge23 F))).mul
            (edgeSwirl X (P.edge31 F))) :=
    Circle.angleChange_congr _ _ fun _ ↦ rfl
  rw [hcongr, Circle.angleChange_mul, Circle.angleChange_mul]

/-- The index loop `flat_F · σ_F^X : Path 1 1` in `Circle` associated to a 2-connection `B₂` and
vector field `X` on a pointed oriented 2-face `F`. -/
def faceIndexLoop {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P)
    (X : VectorField B₁) (F : SimplexFaces K 2) : Path (1 : Circle) 1 :=
  (B₂.flat F).toCircle.trans (faceSwirlCircle X P F)

/-- Definitional formula for `faceIndexLoop`. -/
theorem faceIndexLoop_def {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P)
    (X : VectorField B₁) (F : SimplexFaces K 2) :
    faceIndexLoop B₂ X F = (B₂.flat F).toCircle.trans (faceSwirlCircle X P F) := by rfl

/-- The integer index `I_F^X` of a vector field `X` on a 2-face `F`, defined as the winding number
of `faceIndexLoop B₂ X F`. -/
def faceIndex {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P)
    (X : VectorField B₁) (F : SimplexFaces K 2) : ℤ :=
  Circle.degree (faceIndexLoop B₂ X F)

/-- Definitional formula for `faceIndex`. -/
theorem faceIndex_def {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P)
    (X : VectorField B₁) (F : SimplexFaces K 2) :
    faceIndex B₂ X F = Circle.degree (faceIndexLoop B₂ X F) := by rfl

/-- The face index equals the winding number of `flat_F · σ_F^X` formed directly in the fiber
automorphism group and mapped to `Circle` by `autToCircle`. -/
theorem faceIndex_eq_degree_aut {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P)
    (X : VectorField B₁) (F : SimplexFaces K 2) :
    faceIndex B₂ X F =
      Circle.degree (((B₂.flat F).trans (faceSwirlAut X P F)).map autToCircle.continuous) := by
  rw [faceIndex_def]
  refine Circle.degree_congr _ _ fun t ↦ ?_
  rw [faceIndexLoop_def, Path.map_trans, Path.trans_apply, Path.trans_apply]
  split_ifs
  · rw [CircleFlatness.toCircle_apply]; rfl
  · rw [faceSwirlCircle_def]; rfl

end FaceSwirlingAndIndex

/-! ### Section 6.2: Total Curvature, Total Swirling, and Total Index Theorem -/

section Totals

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}
variable {B₁ : CircleOneConnection B₀} {O : ComplexOrientation K}

private def canonDirEdge (u : SimplexFaces K 1) : DirEdge K :=
  ⟨edgeEndpoint u 0, edgeEndpoint u 1, edgeEndpoint_ne u,
    ⟨u.1, u.2.1, mem_face1_iff_edgeEndpoint u⟩⟩

private theorem canonDirEdge_toUndirEdge (u : SimplexFaces K 1) :
    (canonDirEdge u).toUndirEdge = u :=
  Subtype.ext (Finset.ext fun x ↦
    ((canonDirEdge u).mem_toUndirEdge x).trans (mem_face1_iff_edgeEndpoint u x).symm)

private def dirEdgeEquivUndirEdgeBool (K : AbstractSimplicialComplex ι) :
    DirEdge K ≃ SimplexFaces K 1 × Bool := by
  classical
  refine
    { toFun := fun e ↦ (e.toUndirEdge, decide (e.src = edgeEndpoint e.toUndirEdge 1))
      invFun := fun p ↦ if p.2 then (canonDirEdge p.1).symm else canonDirEdge p.1
      left_inv := fun e ↦ ?_
      right_inv := fun ⟨u, b⟩ ↦ ?_ }
  · have h := DirEdge.eq_or_eq_symm_of_toUndirEdge_eq (canonDirEdge_toUndirEdge e.toUndirEdge).symm
    rcases h with he | he
    · have hne : e.src ≠ edgeEndpoint e.toUndirEdge 1 := by
        rw [he, canonDirEdge_toUndirEdge]; exact edgeEndpoint_ne e.toUndirEdge
      simp [hne, he.symm]
    · have heq : e.src = edgeEndpoint e.toUndirEdge 1 := by
        rw [he, DirEdge.toUndirEdge_symm, canonDirEdge_toUndirEdge]; rfl
      simp [heq, he.symm]
  · cases b
    · have hne : (canonDirEdge u).src ≠ edgeEndpoint (canonDirEdge u).toUndirEdge 1 := by
        rw [canonDirEdge_toUndirEdge]; exact edgeEndpoint_ne u
      exact Prod.ext (canonDirEdge_toUndirEdge u) (decide_eq_false hne)
    · have heq : (canonDirEdge u).symm.src = edgeEndpoint (canonDirEdge u).symm.toUndirEdge 1 := by
        rw [DirEdge.toUndirEdge_symm, canonDirEdge_toUndirEdge]; rfl
      refine Prod.ext ?_ (decide_eq_true heq)
      change (canonDirEdge u).symm.toUndirEdge = u
      rw [DirEdge.toUndirEdge_symm, canonDirEdge_toUndirEdge]

/-- The net holonomy `tr_tot = ∏_F tr_F` in `Circle` over all 2-faces of a finite complex. -/
def netHolonomy [Finite ι] (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) : Circle :=
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  ∏ F : SimplexFaces K 2, faceHolonomyCircle B₁ P F

/-- Expression for `netHolonomy` with respect to any `Fintype (SimplexFaces K 2)` instance. -/
theorem netHolonomy_eq_prod [Finite ι] [inst : Fintype (SimplexFaces K 2)]
    (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O) :
    netHolonomy B₁ P = ∏ F : SimplexFaces K 2, faceHolonomyCircle B₁ P F := by
  change @Finset.prod _ _ _ (@Finset.univ _ (Fintype.ofFinite (SimplexFaces K 2)))
      (fun F ↦ faceHolonomyCircle B₁ P F) = _
  rw [Subsingleton.elim (Fintype.ofFinite (SimplexFaces K 2)) inst]

/-- The total flatness path `flat_tot : 1 ⇝ tr_tot` in `Circle`, defined as the finite product of
the face flatness paths. -/
def totalFlatness [Finite ι] {P : PointedOrientedFaces K O}
    (B₂ : CircleTwoConnection B₁ P) : Path (1 : Circle) (netHolonomy B₁ P) :=
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ (B₂.flat F).toCircle)).cast
    Finset.prod_const_one.symm (netHolonomy_eq_prod B₁ P)

/-- Pointwise evaluation of `totalFlatness` for any `Fintype (SimplexFaces K 2)` instance. -/
theorem totalFlatness_apply [Finite ι] [inst : Fintype (SimplexFaces K 2)]
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) (t : I) :
    totalFlatness B₂ t = ∏ F : SimplexFaces K 2, (B₂.flat F).toCircle t := by
  change @Finset.prod _ _ _ (@Finset.univ _ (Fintype.ofFinite (SimplexFaces K 2)))
      (fun F ↦ (B₂.flat F).toCircle t) = _
  rw [Subsingleton.elim (Fintype.ofFinite (SimplexFaces K 2)) inst]

/-- The total swirling path `σ_tot^X : tr_tot ⇝ 1` in `Circle`, defined as the finite product of
the face swirling paths. -/
def totalSwirling [Finite ι] (X : VectorField B₁)
    (P : PointedOrientedFaces K O) : Path (netHolonomy B₁ P) (1 : Circle) :=
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ faceSwirlCircle X P F)).cast
    (netHolonomy_eq_prod B₁ P) Finset.prod_const_one.symm

/-- Pointwise evaluation of `totalSwirling` for any `Fintype (SimplexFaces K 2)` instance. -/
theorem totalSwirling_apply [Finite ι] [inst : Fintype (SimplexFaces K 2)]
    (X : VectorField B₁) (P : PointedOrientedFaces K O) (t : I) :
    totalSwirling X P t = ∏ F : SimplexFaces K 2, faceSwirlCircle X P F t := by
  change @Finset.prod _ _ _ (@Finset.univ _ (Fintype.ofFinite (SimplexFaces K 2)))
      (fun F ↦ faceSwirlCircle X P F t) = _
  rw [Subsingleton.elim (Fintype.ofFinite (SimplexFaces K 2)) inst]

/-- The total index `I_tot^X = ∑_F I_F^X` of a vector field `X` over all 2-faces. -/
def totalIndex [Finite ι] {P : PointedOrientedFaces K O}
    (B₂ : CircleTwoConnection B₁ P) (X : VectorField B₁) : ℤ :=
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  ∑ F : SimplexFaces K 2, faceIndex B₂ X F

/-- Expression for `totalIndex` with respect to any `Fintype (SimplexFaces K 2)` instance. -/
theorem totalIndex_eq_sum [Finite ι] [inst : Fintype (SimplexFaces K 2)]
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) (X : VectorField B₁) :
    totalIndex B₂ X = ∑ F : SimplexFaces K 2, faceIndex B₂ X F := by
  change @Finset.sum _ _ _ (@Finset.univ _ (Fintype.ofFinite (SimplexFaces K 2)))
      (fun F ↦ faceIndex B₂ X F) = _
  rw [Subsingleton.elim (Fintype.ofFinite (SimplexFaces K 2)) inst]

private theorem prod_faces_eq_prod_undir [Finite ι] (hwb : WithoutBoundary K O)
    (P : PointedOrientedFaces K O) (f : DirEdge K → Circle) :
    let _ := Fintype.ofFinite (SimplexFaces K 2)
    let _ := Fintype.ofFinite (SimplexFaces K 1)
    (∏ F : SimplexFaces K 2, f (P.edge12 F) * f (P.edge23 F) * f (P.edge31 F)) =
      ∏ u : SimplexFaces K 1, f (canonDirEdge u) * f (canonDirEdge u).symm := by
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  let _ := Fintype.ofFinite (SimplexFaces K 1)
  let _ := Fintype.ofFinite (DirEdge K)
  calc
    (∏ F : SimplexFaces K 2, f (P.edge12 F) * f (P.edge23 F) * f (P.edge31 F))
      = ∏ F : SimplexFaces K 2, ∏ i : Fin 3, f (P.faceEdges F i) := by
          refine Finset.prod_congr rfl fun F _ ↦ ?_
          rw [Fin.prod_univ_three, PointedOrientedFaces.faceEdges_zero,
            PointedOrientedFaces.faceEdges_one, PointedOrientedFaces.faceEdges_two]
    _ = ∏ p : SimplexFaces K 2 × Fin 3, f (P.faceEdges p.1 p.2) :=
          (Fintype.prod_prod_type (fun p : SimplexFaces K 2 × Fin 3 ↦ f (P.faceEdges p.1 p.2))).symm
    _ = ∏ e : DirEdge K, f e := by
          refine (Fintype.prod_equiv (hwb.dirEdgeEquivFaceEdge P)
            (fun e ↦ f e) (fun p ↦ f (P.faceEdges p.1 p.2)) fun e ↦ ?_).symm
          have h : P.faceEdges (hwb.dirEdgeEquivFaceEdge P e).1
              (hwb.dirEdgeEquivFaceEdge P e).2 = e := by
            rw [← WithoutBoundary.dirEdgeEquivFaceEdge_symm_apply hwb P]
            exact (hwb.dirEdgeEquivFaceEdge P).symm_apply_apply e
          rw [h]
    _ = ∏ p : SimplexFaces K 1 × Bool, f ((dirEdgeEquivUndirEdgeBool K).symm p) :=
          Fintype.prod_equiv (dirEdgeEquivUndirEdgeBool K) _ _ fun e ↦ by simp
    _ = ∏ u : SimplexFaces K 1, ∏ b : Bool, f ((dirEdgeEquivUndirEdgeBool K).symm (u, b)) :=
          Fintype.prod_prod_type _
    _ = ∏ u : SimplexFaces K 1, f (canonDirEdge u) * f (canonDirEdge u).symm := by
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [Fintype.prod_bool, mul_comm]
          rfl

/-- On a finite oriented simplicial complex without boundary, the net holonomy is `1` in
`Circle`. -/
theorem netHolonomy_eq_one [Finite ι] (hwb : WithoutBoundary K O) (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) : netHolonomy B₁ P = 1 := by
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  let _ := Fintype.ofFinite (SimplexFaces K 1)
  let X₀ : ∀ v : ι, B₀.Fiber v :=
    fun v ↦ (_root_.Torsor.nonempty (G := Circle) (P := B₀.Fiber v)).some
  rw [netHolonomy_eq_prod]
  calc
    (∏ F : SimplexFaces K 2, faceHolonomyCircle B₁ P F)
      = ∏ F : SimplexFaces K 2,
          edgeRotation X₀ B₁ (P.edge12 F) * edgeRotation X₀ B₁ (P.edge23 F) *
            edgeRotation X₀ B₁ (P.edge31 F) :=
        Finset.prod_congr rfl fun F _ ↦ faceHolonomyCircle_eq_prod_edgeRotation X₀ B₁ P F
    _ = ∏ u : SimplexFaces K 1,
          edgeRotation X₀ B₁ (canonDirEdge u) * edgeRotation X₀ B₁ (canonDirEdge u).symm :=
        prod_faces_eq_prod_undir hwb P (edgeRotation X₀ B₁)
    _ = ∏ _u : SimplexFaces K 1, (1 : Circle) :=
        Finset.prod_congr rfl fun u _ ↦ edgeRotation_mul_symm X₀ B₁ (canonDirEdge u)
    _ = 1 := Finset.prod_const_one

/-- On a finite oriented complex without boundary, total flatness is a loop at `1 : Circle`. -/
def totalFlatnessLoop [Finite ι] (hwb : WithoutBoundary K O)
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) : Path (1 : Circle) 1 :=
  (totalFlatness B₂).cast rfl (netHolonomy_eq_one hwb B₁ P).symm

/-- Definitional formula for `totalFlatnessLoop`. -/
theorem totalFlatnessLoop_def [Finite ι] (hwb : WithoutBoundary K O)
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) :
    totalFlatnessLoop hwb B₂ = (totalFlatness B₂).cast rfl (netHolonomy_eq_one hwb B₁ P).symm := by
  rfl

/-- Pointwise evaluation of `totalFlatnessLoop`. -/
@[simp, grind =]
theorem totalFlatnessLoop_apply [Finite ι] (hwb : WithoutBoundary K O)
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) (t : I) :
    totalFlatnessLoop hwb B₂ t = totalFlatness B₂ t := by rfl

/-- On a finite oriented complex without boundary, total swirling is a loop at `1 : Circle`. -/
def totalSwirlingLoop [Finite ι] (hwb : WithoutBoundary K O)
    (X : VectorField B₁) (P : PointedOrientedFaces K O) : Path (1 : Circle) 1 :=
  (totalSwirling X P).cast (netHolonomy_eq_one hwb B₁ P).symm rfl

/-- Definitional formula for `totalSwirlingLoop`. -/
theorem totalSwirlingLoop_def [Finite ι] (hwb : WithoutBoundary K O)
    (X : VectorField B₁) (P : PointedOrientedFaces K O) :
    totalSwirlingLoop hwb X P = (totalSwirling X P).cast (netHolonomy_eq_one hwb B₁ P).symm rfl :=
  by rfl

/-- Pointwise evaluation of `totalSwirlingLoop`. -/
@[simp, grind =]
theorem totalSwirlingLoop_apply [Finite ι] (hwb : WithoutBoundary K O)
    (X : VectorField B₁) (P : PointedOrientedFaces K O) (t : I) :
    totalSwirlingLoop hwb X P t = totalSwirling X P t := by rfl

/-- On a finite oriented simplicial complex without boundary, the total swirling loop is homotopic
rel endpoints to `Path.refl 1`. -/
theorem totalSwirling_homotopic_refl [Finite ι] (hwb : WithoutBoundary K O)
    (X : VectorField B₁) (P : PointedOrientedFaces K O) :
    (totalSwirlingLoop hwb X P).Homotopic (Path.refl 1) := by
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  let _ := Fintype.ofFinite (SimplexFaces K 1)
  have hnet : (1 : Circle) = ∏ F : SimplexFaces K 2, faceHolonomyCircle B₁ P F :=
    (netHolonomy_eq_one hwb B₁ P).symm.trans (netHolonomy_eq_prod B₁ P)
  let faceProd :
      ∀ F : SimplexFaces K 2, Path (faceHolonomyCircle B₁ P F) (1 : Circle) := fun F ↦
    (((edgeSwirl X (P.edge12 F)).mul (edgeSwirl X (P.edge23 F))).mul
        (edgeSwirl X (P.edge31 F))).cast
      (faceHolonomyCircle_eq_prod_edgeRotation X.val B₁ P F)
      ((mul_one (1 * 1 : Circle)).trans (mul_one 1)).symm
  let pairLoop : ∀ u : SimplexFaces K 1, Path (1 : Circle) 1 := fun u ↦
    ((edgeSwirl X (canonDirEdge u)).mul (edgeSwirl X (canonDirEdge u).symm)).cast
      (edgeRotation_mul_symm X.val B₁ (canonDirEdge u)).symm (mul_one 1).symm
  have h1 :
      (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ faceSwirlCircle X P F)).Homotopic
        (pathProd Finset.univ faceProd) :=
    pathProd_homotopic Finset.univ fun F _ ↦ faceSwirlCircle_homotopic_mul_edgeSwirl X P F
  have h1' :
      (totalSwirlingLoop hwb X P).Homotopic
        ((pathProd Finset.univ faceProd).cast hnet Finset.prod_const_one.symm) := by
    have hEq :
        totalSwirlingLoop hwb X P =
          (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ faceSwirlCircle X P F)).cast
            hnet Finset.prod_const_one.symm := by
      apply Path.ext; funext t; exact totalSwirling_apply X P t
    rw [hEq]
    exact path_cast_homotopic h1 hnet Finset.prod_const_one.symm
  have hreindex :
      (pathProd Finset.univ faceProd).cast hnet Finset.prod_const_one.symm =
        (pathProd Finset.univ pairLoop).cast
          Finset.prod_const_one.symm Finset.prod_const_one.symm := by
    apply Path.ext; funext t
    exact prod_faces_eq_prod_undir hwb P (fun e ↦ edgeSwirl X e t)
  have h2 :
      (pathProd Finset.univ pairLoop).Homotopic
        (pathProd Finset.univ (fun _ : SimplexFaces K 1 ↦ Path.refl (1 : Circle))) :=
    pathProd_homotopic Finset.univ fun u _ ↦ edgeSwirl_cancellation_mul X (canonDirEdge u)
  have h2' := path_cast_homotopic h2 Finset.prod_const_one.symm Finset.prod_const_one.symm
  have hrefl :
      (pathProd Finset.univ (fun _ : SimplexFaces K 1 ↦ Path.refl (1 : Circle))).cast
          Finset.prod_const_one.symm Finset.prod_const_one.symm = Path.refl 1 := by
    apply Path.ext; funext t; simp
  rw [hrefl] at h2'
  exact h1'.trans (hreindex ▸ h2')

/-- The winding number of the total swirling loop vanishes. -/
theorem degree_totalSwirlingLoop [Finite ι] (hwb : WithoutBoundary K O)
    (X : VectorField B₁) (P : PointedOrientedFaces K O) :
    Circle.degree (totalSwirlingLoop hwb X P) = 0 :=
  (Circle.degree_eq_of_homotopic (totalSwirling_homotopic_refl hwb X P)).trans
    (Circle.degree_refl 1)

/-- On a finite oriented simplicial complex without boundary, the winding number of total flatness
equals the total index of any vector field. -/
theorem degree_totalFlatness_eq_totalIndex [Finite ι] (hwb : WithoutBoundary K O)
    {P : PointedOrientedFaces K O} (B₂ : CircleTwoConnection B₁ P) (X : VectorField B₁) :
    Circle.degree (totalFlatnessLoop hwb B₂) = totalIndex B₂ X := by
  let _ := Fintype.ofFinite (SimplexFaces K 2)
  have hswirl : Circle.degree (totalSwirlingLoop hwb X P) = 0 :=
    degree_totalSwirlingLoop hwb X P
  have hconcat :
      Circle.degree ((totalFlatnessLoop hwb B₂).trans (totalSwirlingLoop hwb X P)) =
        Circle.degree (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ faceIndexLoop B₂ X F)) := by
    refine Circle.degree_congr _ _ fun t ↦ ?_
    have htrans := pathProd_trans Finset.univ
      (fun F : SimplexFaces K 2 ↦ (B₂.flat F).toCircle)
      (fun F : SimplexFaces K 2 ↦ faceSwirlCircle X P F)
    have hpt := congrArg (fun γ : Path _ _ ↦ γ t) htrans
    simp only [Path.trans_apply, totalFlatnessLoop_apply, totalSwirlingLoop_apply,
      totalFlatness_apply, totalSwirling_apply, faceIndexLoop_def] at hpt ⊢
    exact hpt
  calc
    Circle.degree (totalFlatnessLoop hwb B₂)
      = Circle.degree (totalFlatnessLoop hwb B₂) + Circle.degree (totalSwirlingLoop hwb X P) := by
          rw [hswirl, add_zero]
    _ = Circle.degree ((totalFlatnessLoop hwb B₂).trans (totalSwirlingLoop hwb X P)) :=
          (Circle.degree_trans _ _).symm
    _ = Circle.degree (pathProd Finset.univ (fun F : SimplexFaces K 2 ↦ faceIndexLoop B₂ X F)) :=
          hconcat
    _ = ∑ F : SimplexFaces K 2, Circle.degree (faceIndexLoop B₂ X F) :=
          degree_pathProd Finset.univ _
    _ = totalIndex B₂ X := by
          rw [totalIndex_eq_sum]
          rfl

end Totals

end

end

end Papers.arxiv_2504_20363
