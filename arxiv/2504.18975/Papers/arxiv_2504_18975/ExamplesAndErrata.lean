module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18975.SourceErrata
public import TauCeti.Geometry.Manifold.Instances.Comap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Sphere.Connected

/-!
# Joint Intended-Domain Witness for Theorem `\ref{main}` on $(\mathbb{S}_1^2, \mathrm{O}(2))$

This module constructs the compact $1$-dimensional Lie group
$\mathrm{O}(2) \cong \mathrm{SO}(2) \rtimes \mathbb{Z}/2\mathbb{Z}$ acting smoothly by
isometries on the unit round $2$-sphere $\mathbb{S}_1^2 \subset \mathbb{R}^3$ with cohomogeneity
$1$, verifies every hypothesis of `Papers.«arxiv-2504.18975».main_theorem` (including the
isotropy hypotheses on principal orbits and fixed-point-freeness at the two singular poles), and
instantiates Theorem `\ref{main}` on $(\mathbb{S}_1^2, \mathrm{O}(2))$
(`unitTwoSphere_cohomogeneityOne_witness`).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module
  Riemannian Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2504_18975

section CohomogeneityOneWitness

private instance instFactFinrankAmb2Witness : Fact (Module.finrank ℝ Amb2 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private instance instFactFinrankComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- The orthogonal group $\mathrm{O}(2) \cong \mathrm{SO}(2) \rtimes \mathbb{Z}/2\mathbb{Z}$,
realized on `Circle × Bool` with semidirect product multiplication. -/
structure O2Group where
  /-- Rotation component in $\mathrm{SO}(2) \cong \mathbb{S}^1$. -/
  rot : Circle
  /-- Reflection parity in $\mathbb{Z}/2\mathbb{Z}$. -/
  refl : Bool

private lemma O2Group.ext {g₁ g₂ : O2Group} (h1 : g₁.rot = g₂.rot) (h2 : g₁.refl = g₂.refl) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr

/-- Canonical equivalence $\mathrm{O}(2) \simeq \mathbb{S}^1 \times \mathrm{Bool}$. -/
@[expose] def o2EquivProd : O2Group ≃ Circle × Bool where
  toFun g := (g.rot, g.refl)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace O2Group :=
  TopologicalSpace.induced o2EquivProd inferInstance

/-- Canonical homeomorphism $\mathrm{O}(2) \simeq_t \mathbb{S}^1 \times \mathrm{Bool}$. -/
@[expose] def o2HomeoProd : O2Group ≃ₜ Circle × Bool where
  toEquiv := o2EquivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace O2Group := o2HomeoProd.symm.compactSpace
instance : T2Space O2Group := o2HomeoProd.symm.t2Space
instance : SecondCountableTopology O2Group := o2HomeoProd.isInducing.secondCountableTopology
instance : MeasurableSpace O2Group := borel O2Group
instance : BorelSpace O2Group := ⟨rfl⟩

/-- Discrete `0`-dimensional manifold chart on `Bool` for the two components of $\mathrm{O}(2)$. -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Bool :=
  ChartedSpace.ofDiscreteTopology

local instance : IsManifold (𝓡 0) ∞ Bool :=
  IsManifold.of_discreteTopology ∞

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0)))
    O2Group :=
  o2HomeoProd.isLocalHomeomorph.chartedSpaceComap

instance : IsManifold ((𝓡 1).prod (𝓡 0)) ∞ O2Group :=
  o2HomeoProd.isLocalHomeomorph.isManifold_chartedSpaceComap

/-- Semidirect product multiplication on $\mathrm{O}(2) \cong \mathrm{SO}(2) \rtimes
$\mathbb{Z}/2\mathbb{Z}$. -/
@[expose] def o2Mul (g₁ g₂ : O2Group) : O2Group :=
  ⟨g₁.rot * (if g₁.refl then g₂.rot⁻¹ else g₂.rot), xor g₁.refl g₂.refl⟩

/-- Identity element of $\mathrm{O}(2)$. -/
@[expose] def o2One : O2Group :=
  ⟨1, false⟩

/-- Group inverse in $\mathrm{O}(2)$. -/
@[expose] def o2Inv (g : O2Group) : O2Group :=
  ⟨if g.refl then g.rot else g.rot⁻¹, g.refl⟩

/-- Associativity of multiplication in $\mathrm{O}(2)$. -/
lemma o2Mul_assoc (g₁ g₂ g₃ : O2Group) :
    o2Mul (o2Mul g₁ g₂) g₃ = o2Mul g₁ (o2Mul g₂ g₃) := by
  rcases g₁ with ⟨z₁, b₁⟩; rcases g₂ with ⟨z₂, b₂⟩; rcases g₃ with ⟨z₃, b₃⟩
  apply O2Group.ext
  · cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [o2Mul, mul_inv_rev] <;> ac_rfl
  · cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [o2Mul]

/-- Left identity law in $\mathrm{O}(2)$. -/
lemma o2One_mul (g : O2Group) : o2Mul o2One g = g := by
  rcases g with ⟨z, b⟩
  apply O2Group.ext <;> cases b <;> simp [o2Mul, o2One]

/-- Right identity law in $\mathrm{O}(2)$. -/
lemma o2Mul_one (g : O2Group) : o2Mul g o2One = g := by
  rcases g with ⟨z, b⟩
  apply O2Group.ext <;> cases b <;> simp [o2Mul, o2One]

/-- Left inverse law in $\mathrm{O}(2)$. -/
lemma o2Inv_mul_cancel (g : O2Group) : o2Mul (o2Inv g) g = o2One := by
  rcases g with ⟨z, b⟩
  apply O2Group.ext <;> cases b <;> simp [o2Mul, o2One, o2Inv]

instance : Group O2Group where
  mul := o2Mul
  one := o2One
  inv := o2Inv
  mul_assoc := o2Mul_assoc
  one_mul := o2One_mul
  mul_one := o2Mul_one
  inv_mul_cancel := o2Inv_mul_cancel

private lemma contMDiff_o2HomeoProd :
    ContMDiff ((𝓡 1).prod (𝓡 0)) ((𝓡 1).prod (𝓡 0)) ∞ o2HomeoProd :=
  o2HomeoProd.isLocalHomeomorph.contMDiff_chartedSpaceComap

private lemma contMDiff_o2HomeoProd_symm :
    ContMDiff ((𝓡 1).prod (𝓡 0)) ((𝓡 1).prod (𝓡 0)) ∞ o2HomeoProd.symm :=
  o2HomeoProd.isLocalHomeomorph.contMDiff_chartedSpaceComap_iff.mpr
    ⟨o2HomeoProd.symm.continuous, by
      have hcomp : (o2HomeoProd ∘ o2HomeoProd.symm) = id := funext o2HomeoProd.apply_symm_apply
      rw [hcomp]
      exact contMDiff_id⟩

instance : LieGroup ((𝓡 1).prod (𝓡 0)) ∞ O2Group where
  contMDiff_mul := by
    rintro ⟨g₁, g₂⟩
    have hopen : IsOpen {p : O2Group × O2Group | p.1.refl = g₁.refl ∧ p.2.refl = g₂.refl} :=
      ((isOpen_discrete {g₁.refl}).preimage
          (continuous_snd.comp (o2HomeoProd.continuous.comp continuous_fst))).inter
        ((isOpen_discrete {g₂.refl}).preimage
          (continuous_snd.comp (o2HomeoProd.continuous.comp continuous_snd)))
    let φ_loc : O2Group × O2Group → O2Group := fun p ↦
      ⟨p.1.rot * (if g₁.refl then p.2.rot⁻¹ else p.2.rot), xor g₁.refl g₂.refl⟩
    have hrot1 : ContMDiff (((𝓡 1).prod (𝓡 0)).prod ((𝓡 1).prod (𝓡 0))) (𝓡 1) ∞
        (fun p : O2Group × O2Group ↦ p.1.rot) :=
      contMDiff_fst.comp (contMDiff_o2HomeoProd.comp contMDiff_fst)
    have hrot2 : ContMDiff (((𝓡 1).prod (𝓡 0)).prod ((𝓡 1).prod (𝓡 0))) (𝓡 1) ∞
        (fun p : O2Group × O2Group ↦ p.2.rot) :=
      contMDiff_fst.comp (contMDiff_o2HomeoProd.comp contMDiff_snd)
    have hrot_mul : ContMDiff (((𝓡 1).prod (𝓡 0)).prod ((𝓡 1).prod (𝓡 0))) (𝓡 1) ∞
        (fun p : O2Group × O2Group ↦ p.1.rot * (if g₁.refl then p.2.rot⁻¹ else p.2.rot)) := by
      cases g₁.refl
      · exact hrot1.mul hrot2
      · exact hrot1.mul hrot2.inv
    have hloc_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod ((𝓡 1).prod (𝓡 0)))
        ((𝓡 1).prod (𝓡 0)) ∞ φ_loc :=
      contMDiff_o2HomeoProd_symm.comp (hrot_mul.prodMk contMDiff_const)
    refine (hloc_cd (g₁, g₂)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨rfl, rfl⟩] with p ⟨hb1, hb2⟩
    apply O2Group.ext <;> simp [φ_loc, HMul.hMul, Mul.mul, o2Mul, hb1, hb2]
  contMDiff_inv := by
    intro g
    have hopen : IsOpen {p : O2Group | p.refl = g.refl} :=
      (isOpen_discrete {g.refl}).preimage (continuous_snd.comp o2HomeoProd.continuous)
    let ψ_loc : O2Group → O2Group := fun p ↦
      ⟨if g.refl then p.rot else p.rot⁻¹, g.refl⟩
    have hrot : ContMDiff ((𝓡 1).prod (𝓡 0)) (𝓡 1) ∞ (fun p : O2Group ↦ p.rot) :=
      contMDiff_fst.comp contMDiff_o2HomeoProd
    have hrot_inv : ContMDiff ((𝓡 1).prod (𝓡 0)) (𝓡 1) ∞
        (fun p : O2Group ↦ if g.refl then p.rot else p.rot⁻¹) := by
      cases g.refl
      · exact hrot.inv
      · exact hrot
    have hloc_cd : ContMDiff ((𝓡 1).prod (𝓡 0)) ((𝓡 1).prod (𝓡 0)) ∞ ψ_loc :=
      contMDiff_o2HomeoProd_symm.comp (hrot_inv.prodMk contMDiff_const)
    refine (hloc_cd g).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds rfl] with p hb
    apply O2Group.ext <;> simp [ψ_loc, Inv.inv, o2Inv, hb]

instance : IsTopologicalGroup O2Group where
  continuous_mul :=
    (contMDiff_mul (I := (𝓡 1).prod (𝓡 0)) (n := ∞) (G := O2Group)).continuous
  continuous_inv :=
    (contMDiff_inv (I := (𝓡 1).prod (𝓡 0)) (n := ∞) (G := O2Group)).continuous

private def reflSign (b : Bool) : ℝ := if b then -1 else 1

private lemma reflSign_sq (b : Bool) : reflSign b ^ 2 = 1 := by
  cases b <;> norm_num [reflSign]

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere z
  rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) zero_le_one] at h
  simpa [Complex.normSq_apply, sq] using h

private def o2LinearMap (g : O2Group) : Amb2 →ₗ[ℝ] Amb2 where
  toFun x :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
      x 0,
      (g.rot : ℂ).re * x 1 - reflSign g.refl * (g.rot : ℂ).im * x 2,
      (g.rot : ℂ).im * x 1 + reflSign g.refl * (g.rot : ℂ).re * x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma o2LinearMap_one : o2LinearMap 1 = LinearMap.id := by
  ext x i
  have hone : ((1 : O2Group).rot : ℂ) = 1 := rfl
  have hrefl : (1 : O2Group).refl = false := rfl
  fin_cases i <;> simp [o2LinearMap, reflSign, hone, hrefl,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma o2LinearMap_mul (g₁ g₂ : O2Group) (x : Amb2) :
    o2LinearMap (g₁ * g₂) x = o2LinearMap g₁ (o2LinearMap g₂ x) := by
  rcases g₁ with ⟨z₁, b₁⟩; rcases g₂ with ⟨z₂, b₂⟩
  have hmul_o2 (a b : O2Group) : a * b = o2Mul a b := rfl
  have hmul_coe (u v : Circle) : ((u * v : Circle) : ℂ) = (u : ℂ) * (v : ℂ) := rfl
  have hinv_coe (u : Circle) : ((u⁻¹ : Circle) : ℂ) = star (u : ℂ) := Circle.coe_inv_eq_conj u
  rw [hmul_o2]
  ext i
  fin_cases i <;> cases b₁ <;> cases b₂ <;>
    simp [o2LinearMap, reflSign, o2Mul, hmul_coe, hinv_coe, Complex.mul_re,
      Complex.mul_im, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma o2LinearMap_inner (g : O2Group) (x y : Amb2) :
    inner ℝ (o2LinearMap g x) (o2LinearMap g y) = inner ℝ x y := by
  have hz := circle_re_sq_add_im_sq g.rot
  have hs := reflSign_sq g.refl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    o2LinearMap, LinearMap.coe_mk, AddHom.coe_mk, star_trivial]
  calc
    y 0 * x 0 +
        ((g.rot : ℂ).re * y 1 - reflSign g.refl * (g.rot : ℂ).im * y 2) *
          ((g.rot : ℂ).re * x 1 - reflSign g.refl * (g.rot : ℂ).im * x 2) +
        ((g.rot : ℂ).im * y 1 + reflSign g.refl * (g.rot : ℂ).re * y 2) *
          ((g.rot : ℂ).im * x 1 + reflSign g.refl * (g.rot : ℂ).re * x 2)
      = y 0 * x 0 + ((g.rot : ℂ).re ^ 2 + (g.rot : ℂ).im ^ 2) * (y 1 * x 1) +
          reflSign g.refl ^ 2 * ((g.rot : ℂ).re ^ 2 + (g.rot : ℂ).im ^ 2) * (y 2 * x 2) := by
        ring
    _ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by rw [hz, hs]; ring

private def o2AmbientLIE (g : O2Group) : Amb2 ≃ₗᵢ[ℝ] Amb2 where
  toLinearMap := o2LinearMap g
  invFun := o2LinearMap g⁻¹
  left_inv x := by
    change o2LinearMap g⁻¹ (o2LinearMap g x) = x
    rw [← o2LinearMap_mul, inv_mul_cancel, o2LinearMap_one, LinearMap.id_apply]
  right_inv x := by
    change o2LinearMap g (o2LinearMap g⁻¹ x) = x
    rw [← o2LinearMap_mul, mul_inv_cancel, o2LinearMap_one, LinearMap.id_apply]
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (o2LinearMap_inner g x x)

/-- Isometric action $\mathrm{O}(2) \to \mathrm{Iso}(\mathbb{S}_1^2)$ on the unit $2$-sphere
by rotations and reflections fixing the $x_0$-axis. -/
def o2SphereIsom : O2Group →* TauCeti.Isom (𝓡 2) Sphere2 where
  toFun g := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 2) (k := 2) (o2AmbientLIE g)
  map_one' := by
    ext p : 1
    apply Subtype.ext
    simp only [RiemannianIsometry.one_apply,
      LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
    exact DFunLike.congr_fun o2LinearMap_one (p : Amb2)
  map_mul' g₁ g₂ := by
    ext p : 1
    apply Subtype.ext
    simp only [RiemannianIsometry.mul_apply,
      LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
    exact o2LinearMap_mul g₁ g₂ (p : Amb2)

private lemma coe_o2SphereIsom_apply (g : O2Group) (p : Sphere2) :
    ((o2SphereIsom g p : Sphere2) : Amb2) = o2LinearMap g (p : Amb2) :=
  LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply (o2AmbientLIE g) p

private lemma mvfderiv_coe_tangentSpaceCast {p q : Sphere2} (h : q = p)
    (w : TangentSpace (𝓡 2) q) :
    mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (tangentSpaceCast (𝓡 2) h w) =
      mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) q w := by
  subst h
  rfl

private lemma contMDiff_o2SphereIsom :
    ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : O2Group × Sphere2 ↦ (o2SphereIsom q.1 q.2 : Sphere2)) := by
  rintro ⟨g₀, p₀⟩
  have hopen : IsOpen {q : O2Group × Sphere2 | q.1.refl = g₀.refl} :=
    (isOpen_discrete {g₀.refl}).preimage
      (continuous_snd.comp (o2HomeoProd.continuous.comp continuous_fst))
  let F_amb : O2Group × Sphere2 → Amb2 := fun q ↦
    o2LinearMap ⟨q.1.rot, g₀.refl⟩ (q.2 : Amb2)
  have hrot_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) (𝓡 1) ∞
      (fun q : O2Group × Sphere2 ↦ q.1.rot) :=
    contMDiff_fst.comp (contMDiff_o2HomeoProd.comp contMDiff_fst)
  have hcoe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    (contMDiff_coe_sphere (n := 1)).of_le le_top
  have hre_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : O2Group × Sphere2 ↦ (q.1.rot : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp (hcoe_circle.comp hrot_cd)
  have him_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : O2Group × Sphere2 ↦ (q.1.rot : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp (hcoe_circle.comp hrot_cd)
  have hx_cd (i : Fin 3) : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : O2Group × Sphere2 ↦ (q.2 : Amb2) i) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff).comp
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)
  let b0 : Amb2 := EuclideanSpace.single 0 1
  let b1 : Amb2 := EuclideanSpace.single 1 1
  let b2 : Amb2 := EuclideanSpace.single 2 1
  have hF_eq : F_amb = fun q ↦
      (q.2 : Amb2) 0 • b0 +
        (((q.1.rot : ℂ).re * (q.2 : Amb2) 1 -
          reflSign g₀.refl * (q.1.rot : ℂ).im * (q.2 : Amb2) 2) • b1 +
        ((q.1.rot : ℂ).im * (q.2 : Amb2) 1 +
          reflSign g₀.refl * (q.1.rot : ℂ).re * (q.2 : Amb2) 2) • b2) := by
    ext q i
    fin_cases i <;>
      simp [F_amb, o2LinearMap, b0, b1, b2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
  have hF_amb_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) 𝓘(ℝ, Amb2) ∞ F_amb := by
    rw [hF_eq]
    exact ((hx_cd 0).smul contMDiff_const).add
      ((((hre_cd.mul (hx_cd 1)).sub ((contMDiff_const.mul him_cd).mul (hx_cd 2))).smul
          contMDiff_const).add
        (((him_cd.mul (hx_cd 1)).add ((contMDiff_const.mul hre_cd).mul (hx_cd 2))).smul
          contMDiff_const))
  let F_sph : O2Group × Sphere2 → Sphere2 := fun q ↦
    ⟨F_amb q, by
      rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, o2LinearMap_inner,
        ← norm_eq_sqrt_real_inner, norm_eq_of_mem_sphere q.2]⟩
  have hF_sph_cd : ContMDiff (((𝓡 1).prod (𝓡 0)).prod (𝓡 2)) (𝓡 2) ∞ F_sph :=
    hF_amb_cd.codRestrict_sphere _
  refine (hF_sph_cd (g₀, p₀)).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds rfl] with q hq
  ext i
  simp only [F_sph, F_amb, coe_o2SphereIsom_apply]
  rw [← hq]

private def principalSphere2 : Set Sphere2 :=
  {p : Sphere2 | |(p : Amb2) 0| < 1}

private def signedDistSphere2 (p : Sphere2) : ℝ :=
  Real.arccos ((p : Amb2) 0)

private lemma signedDistSphere2_invariant (g : O2Group) (p : Sphere2) :
    signedDistSphere2 (o2SphereIsom g p) = signedDistSphere2 p := by
  simp [signedDistSphere2, coe_o2SphereIsom_apply, o2LinearMap]

private lemma sphere2_coord0_sq_add_rest (p : Sphere2) :
    (p : Amb2) 0 ^ 2 + ((p : Amb2) 1 ^ 2 + (p : Amb2) 2 ^ 2) = 1 := by
  have h := norm_eq_of_mem_sphere p
  rw [norm_eq_sqrt_real_inner,
    Real.sqrt_eq_iff_eq_sq real_inner_self_nonneg zero_le_one] at h
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    star_trivial] at h
  linarith

private lemma sphere2_abs_coord0_le_one (p : Sphere2) : |(p : Amb2) 0| ≤ 1 := by
  have h := sphere2_coord0_sq_add_rest p
  have hsq : (p : Amb2) 0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p : Amb2) 1), sq_nonneg ((p : Amb2) 2)]
  nlinarith [abs_nonneg ((p : Amb2) 0), sq_abs ((p : Amb2) 0)]

private lemma not_mem_principalSphere2_coords {p : Sphere2} (hp : p ∉ principalSphere2) :
    |(p : Amb2) 0| = 1 ∧ (p : Amb2) 1 = 0 ∧ (p : Amb2) 2 = 0 := by
  have h_abs_eq : |(p : Amb2) 0| = 1 :=
    le_antisymm (sphere2_abs_coord0_le_one p) (not_lt.mp hp)
  have hsq := sphere2_coord0_sq_add_rest p
  rw [← sq_abs, h_abs_eq, one_pow] at hsq
  exact ⟨h_abs_eq, sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((p : Amb2) 2)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((p : Amb2) 1)])⟩

private lemma sin_sq_half_eq (θ : ℝ) : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul]
  have h2 := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

private lemma arccos_le_pi_div_two_mul_norm_sub_north (q : Sphere2) :
    Real.arccos ((q : Amb2) 0) ≤ (Real.pi / 2) * ‖(q : Amb2) - e0‖ := by
  have hq0 := sphere2_abs_coord0_le_one q
  have hq0_le : (q : Amb2) 0 ≤ 1 := (abs_le.mp hq0).2
  have hq0_ge : -1 ≤ (q : Amb2) 0 := (abs_le.mp hq0).1
  let θ := Real.arccos ((q : Amb2) 0)
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hhalf_nonneg : 0 ≤ θ / 2 := by linarith
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by linarith
  have hjordan := Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 - (q : Amb2) 0) / 2 := by
    rw [sin_sq_half_eq, Real.cos_arccos hq0_ge hq0_le]
  have hnorm_sq : ‖(q : Amb2) - e0‖ ^ 2 = 2 * (1 - (q : Amb2) 0) := by
    have hq_norm := sphere2_coord0_sq_add_rest q
    rw [← real_inner_self_eq_norm_sq, e0_def]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      PiLp.sub_apply, star_trivial]
    norm_num
    linarith
  have hsin_le : Real.sin (θ / 2) ≤ (1 / 2) * ‖(q : Amb2) - e0‖ := by
    have hsq : Real.sin (θ / 2) ^ 2 ≤ ((1 / 2) * ‖(q : Amb2) - e0‖) ^ 2 := by
      rw [hsin_sq, mul_pow, hnorm_sq]; ring_nf; exact le_rfl
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nonneg (by linarith)
    nlinarith [norm_nonneg ((q : Amb2) - e0)]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul : θ ≤ Real.pi * Real.sin (θ / 2) := by
    have h1 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [hpi_pos.ne']
    rw [h1] at hjordan
    exact (div_le_iff₀ hpi_pos).mp hjordan |>.trans_eq (mul_comm _ _)
  nlinarith

private lemma pi_sub_arccos_le_pi_div_two_mul_norm_sub_south (q : Sphere2) :
    Real.pi - Real.arccos ((q : Amb2) 0) ≤ (Real.pi / 2) * ‖(q : Amb2) - (-e0)‖ := by
  have hq0 := sphere2_abs_coord0_le_one q
  have hq0_le : (q : Amb2) 0 ≤ 1 := (abs_le.mp hq0).2
  have hq0_ge : -1 ≤ (q : Amb2) 0 := (abs_le.mp hq0).1
  have harc : Real.pi - Real.arccos ((q : Amb2) 0) = Real.arccos (-((q : Amb2) 0)) := by
    rw [Real.arccos_neg]
  rw [harc]
  let θ := Real.arccos (-((q : Amb2) 0))
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hhalf_nonneg : 0 ≤ θ / 2 := by linarith
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by linarith
  have hjordan := Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 + (q : Amb2) 0) / 2 := by
    rw [sin_sq_half_eq, Real.cos_arccos (by linarith) (by linarith)]; ring
  have hnorm_sq : ‖(q : Amb2) - (-e0)‖ ^ 2 = 2 * (1 + (q : Amb2) 0) := by
    have hq_norm := sphere2_coord0_sq_add_rest q
    rw [← real_inner_self_eq_norm_sq, e0_def]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      PiLp.sub_apply, PiLp.neg_apply, star_trivial]
    norm_num
    linarith
  have hsin_le : Real.sin (θ / 2) ≤ (1 / 2) * ‖(q : Amb2) - (-e0)‖ := by
    have hsq : Real.sin (θ / 2) ^ 2 ≤ ((1 / 2) * ‖(q : Amb2) - (-e0)‖) ^ 2 := by
      rw [hsin_sq, mul_pow, hnorm_sq]; ring_nf; exact le_rfl
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nonneg (by linarith)
    nlinarith [norm_nonneg ((q : Amb2) - (-e0))]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul : θ ≤ Real.pi * Real.sin (θ / 2) := by
    have h1 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [hpi_pos.ne']
    rw [h1] at hjordan
    exact (div_le_iff₀ hpi_pos).mp hjordan |>.trans_eq (mul_comm _ _)
  nlinarith

private lemma contMDiffOn_signedDistSphere2 :
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ signedDistSphere2 principalSphere2 := by
  intro p hp
  have h0_mem : (p : Amb2) 0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have h0_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun q : Sphere2 ↦ (q : Amb2) 0) :=
    ((EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff).comp
      (contMDiff_coe_sphere (m := ∞) (n := 2))
  have harc_cd : ContDiffAt ℝ ∞ Real.arccos ((p : Amb2) 0) :=
    Real.contDiffAt_arccos h0_mem.1.ne' h0_mem.2.ne
  exact (harc_cd.contMDiffAt.comp p (h0_cd p)).contMDiffWithinAt

private lemma locallyLipschitz_signedDistSphere2 (p : Sphere2) :
    ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p,
      |signedDistSphere2 q - signedDistSphere2 p| ≤
        (C : ℝ) * ‖extChartAt (𝓡 2) p q - extChartAt (𝓡 2) p p‖ := by
  let ψ := extChartAt (𝓡 2) p
  have hψ_symm_cd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ ψ.symm (ψ p) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 2) p).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 2) p)
  have hψ_left : ψ.symm (ψ p) = p := ψ.left_inv (mem_extChartAt_source p)
  by_cases hp : p ∈ principalSphere2
  · have hsd_at : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ signedDistSphere2 (ψ.symm (ψ p)) := by
      rw [hψ_left]
      exact (contMDiffOn_signedDistSphere2 p hp).contMDiffAt
        (((isOpen_lt continuous_abs continuous_const).preimage
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)).mem_nhds hp)
    have hchart_cd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
        (signedDistSphere2 ∘ ψ.symm) (ψ p) :=
      hsd_at.comp (ψ p) hψ_symm_cd
    have hfd : HasFDerivAt (signedDistSphere2 ∘ ψ.symm)
        (fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p)) (ψ p) :=
      (hchart_cd.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
    have hlo := hfd.isLittleO.bound zero_lt_one
    let C : ℝ≥0 := ⟨‖fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p)‖ + 1, by positivity⟩
    refine ⟨C, ?_⟩
    filter_upwards [(continuousAt_extChartAt p).eventually hlo,
      extChartAt_source_mem_nhds (I := 𝓡 2) p] with q h1 hq_src
    rw [Function.comp_apply, Function.comp_apply, ψ.left_inv hq_src, hψ_left,
      Real.norm_eq_abs, one_mul] at h1
    change |signedDistSphere2 q - signedDistSphere2 p -
      fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p) (ψ q - ψ p)| ≤ ‖ψ q - ψ p‖ at h1
    have h2 := norm_sub_norm_le
      (signedDistSphere2 q - signedDistSphere2 p)
      (fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p) (ψ q - ψ p))
    rw [Real.norm_eq_abs (signedDistSphere2 q - signedDistSphere2 p),
      Real.norm_eq_abs (signedDistSphere2 q - signedDistSphere2 p - _)] at h2
    have h3 := (fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p)).le_opNorm (ψ q - ψ p)
    change |signedDistSphere2 q - signedDistSphere2 p| ≤
      (‖fderiv ℝ (signedDistSphere2 ∘ ψ.symm) (ψ p)‖ + 1) * ‖ψ q - ψ p‖
    linarith
  · have h_amb_cd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Amb2) ∞
        (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p) :=
      (contMDiff_coe_sphere (m := ∞) (n := 2) (ψ.symm (ψ p))).comp (ψ p) hψ_symm_cd
    have hfd : HasFDerivAt (((↑) : Sphere2 → Amb2) ∘ ψ.symm)
        (fderiv ℝ (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p)) (ψ p) :=
      (h_amb_cd.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
    have hlo := hfd.isLittleO.bound zero_lt_one
    let C₁ : ℝ := ‖fderiv ℝ (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p)‖ + 1
    let C : ℝ≥0 := ⟨(Real.pi / 2) * C₁, by positivity⟩
    refine ⟨C, ?_⟩
    obtain ⟨h_abs_eq, hp_rest⟩ := not_mem_principalSphere2_coords hp
    filter_upwards [(continuousAt_extChartAt p).eventually hlo,
      extChartAt_source_mem_nhds (I := 𝓡 2) p] with q h1 hq_src
    rw [Function.comp_apply, Function.comp_apply, ψ.left_inv hq_src, hψ_left, one_mul] at h1
    change ‖(q : Amb2) - (p : Amb2) -
      fderiv ℝ (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p) (ψ q - ψ p)‖ ≤ ‖ψ q - ψ p‖ at h1
    have h2 := norm_sub_norm_le ((q : Amb2) - (p : Amb2))
      (fderiv ℝ (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p) (ψ q - ψ p))
    have h3 := (fderiv ℝ (((↑) : Sphere2 → Amb2) ∘ ψ.symm) (ψ p)).le_opNorm (ψ q - ψ p)
    have hnorm_qp : ‖(q : Amb2) - (p : Amb2)‖ ≤ C₁ * ‖ψ q - ψ p‖ := by
      dsimp only [C₁]; linarith
    have harc_bound : |signedDistSphere2 q - signedDistSphere2 p| ≤
        (Real.pi / 2) * ‖(q : Amb2) - (p : Amb2)‖ := by
      rcases abs_eq zero_le_one |>.mp h_abs_eq with hp0 | hp0
      · have hp_eq : (p : Amb2) = e0 := by
          rw [e0_def]; ext i; fin_cases i <;> simp [hp0, hp_rest.1, hp_rest.2]
        have hsd_p : signedDistSphere2 p = 0 := by simp [signedDistSphere2, hp0]
        rw [hsd_p, signedDistSphere2, sub_zero, abs_of_nonneg (Real.arccos_nonneg _), hp_eq]
        exact arccos_le_pi_div_two_mul_norm_sub_north q
      · have hp_eq : (p : Amb2) = -e0 := by
          rw [e0_def]; ext i; fin_cases i <;> simp [hp0, hp_rest.1, hp_rest.2]
        have hsd_p : signedDistSphere2 p = Real.pi := by simp [signedDistSphere2, hp0]
        rw [hsd_p, signedDistSphere2, abs_of_nonpos (sub_nonpos.mpr (Real.arccos_le_pi _)),
          neg_sub, hp_eq]
        exact pi_sub_arccos_le_pi_div_two_mul_norm_sub_south q
    change |signedDistSphere2 q - signedDistSphere2 p| ≤ (Real.pi / 2 * C₁) * ‖ψ q - ψ p‖
    calc |signedDistSphere2 q - signedDistSphere2 p|
        ≤ (Real.pi / 2) * ‖(q : Amb2) - (p : Amb2)‖ := harc_bound
      _ ≤ (Real.pi / 2) * (C₁ * ‖ψ q - ψ p‖) :=
        mul_le_mul_of_nonneg_left hnorm_qp (by positivity)
      _ = (Real.pi / 2 * C₁) * ‖ψ q - ψ p‖ := by ring

private lemma mgradient_signedDistSphere2_eq {p : Sphere2} (hp : p ∈ principalSphere2) :
    TauCeti.Manifold.mgradient (𝓡 2) signedDistSphere2 p =
      (-(Real.sqrt (1 - ((p : Amb2) 0) ^ 2))⁻¹) •
        TauCeti.Manifold.mgradient (𝓡 2) height0 p := by
  have h0_mem : (p : Amb2) 0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have hh_eq : height0 = fun q : Sphere2 ↦ (q : Amb2) 0 := by
    ext q
    rw [height0_def, e0_def]
    simp [EuclideanSpace.inner_single_left]
  have hsd_eq : signedDistSphere2 = Real.arccos ∘ height0 := by
    ext q; simp [signedDistSphere2, hh_eq]
  have hh_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ height0 := by
    rw [hh_eq]
    exact ((EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff).comp
      (contMDiff_coe_sphere (m := ∞) (n := 2))
  have harc_deriv : HasDerivAt Real.arccos
      (-(Real.sqrt (1 - height0 p ^ 2))⁻¹) (height0 p) := by
    rw [hh_eq]
    simpa [one_div] using Real.hasDerivAt_arccos h0_mem.1.ne' h0_mem.2.ne
  have hcomp : HasMFDerivAt (𝓡 2) 𝓘(ℝ) signedDistSphere2 p
      ((-(Real.sqrt (1 - height0 p ^ 2))⁻¹) • mvfderiv (𝓡 2) height0 p) := by
    rw [hsd_eq]
    have h1 := harc_deriv.hasFDerivAt.hasMFDerivAt.comp p
      ((hh_cd p).mdifferentiableAt (by simp)).hasMFDerivAt
    refine h1.congr_mfderiv ?_
    ext v
    let x : ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) height0 p v
    exact mul_comm x (-(Real.sqrt (1 - height0 p ^ 2))⁻¹)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient, real_inner_smul_left, inner_mgradient,
    mvfderiv_apply_eq_mfderiv_apply, hcomp.mfderiv,
    mvfderiv_apply_eq_mfderiv_apply, hh_eq]
  rfl

private lemma norm_mgradient_signedDistSphere2 {p : Sphere2} (hp : p ∈ principalSphere2) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) signedDistSphere2 p‖ = 1 := by
  have h0_mem : (p : Amb2) 0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have hpos : 0 < 1 - ((p : Amb2) 0) ^ 2 := by nlinarith [h0_mem.1, h0_mem.2]
  have hnorm_h : ‖TauCeti.Manifold.mgradient (𝓡 2) height0 p‖ =
      Real.sqrt (1 - ((p : Amb2) 0) ^ 2) := by
    have hsq : ‖TauCeti.Manifold.mgradient (𝓡 2) height0 p‖ ^ 2 = 1 - ((p : Amb2) 0) ^ 2 := by
      have h1 : TauCeti.Manifold.mgradient (𝓡 2) height0 = unitSphereConstProjField e0 := rfl
      rw [h1, norm_unitSphereConstProjField_sq, e0_def]
      simp [EuclideanSpace.inner_single_left]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [mgradient_signedDistSphere2_eq hp, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnorm_h,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

private lemma mfderiv_tangentSpaceCast_left {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {p q : M} (h : q = p)
    (f : M → ℝ) (w : TangentSpace (𝓡 2) q) :
    mfderiv (𝓡 2) 𝓘(ℝ) f p (tangentSpaceCast (𝓡 2) h w) =
      mfderiv (𝓡 2) 𝓘(ℝ) f q w := by
  subst h
  rfl

private lemma mgradient_signedDistSphere2_mem_orthogonal {p : Sphere2} (hp : p ∈ principalSphere2) :
    TauCeti.Manifold.mgradient (𝓡 2) signedDistSphere2 p ∈
      (orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro v ⟨w, rfl⟩
  have h1 : o2SphereIsom 1 p = p := by rw [map_one, RiemannianIsometry.one_apply]
  have hsd_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ) signedDistSphere2 p := by
    have h0_mem : (p : Amb2) 0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hp
    have h0_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun q : Sphere2 ↦ (q : Amb2) 0) :=
      ((EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff).comp
        (contMDiff_coe_sphere (m := ∞) (n := 2))
    exact ((Real.contDiffAt_arccos h0_mem.1.ne' h0_mem.2.ne).contMDiffAt.comp p
      (h0_cd p)).mdifferentiableAt (by simp)
  have horb_md : MDifferentiableAt ((𝓡 1).prod (𝓡 0)) (𝓡 2)
      (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) 1 :=
    (contMDiff_o2SphereIsom.comp
      (contMDiff_id.prodMk (contMDiff_const (c := p) (I := (𝓡 1).prod (𝓡 0)) (I' := 𝓡 2) (n := ∞)))
      (1 : O2Group)).mdifferentiableAt (by simp)
  have hcomp_const : (signedDistSphere2 ∘ fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) =
      fun _ : O2Group ↦ signedDistSphere2 p :=
    funext fun g ↦ signedDistSphere2_invariant g p
  have h0 : mfderiv ((𝓡 1).prod (𝓡 0)) 𝓘(ℝ)
      (signedDistSphere2 ∘ fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) 1 w = 0 := by
    rw [hcomp_const, mfderiv_const]
    simp
  have hchain := DFunLike.congr_fun
    (mfderiv_comp (I := (𝓡 1).prod (𝓡 0)) (I' := 𝓡 2) (I'' := 𝓘(ℝ)) (1 : O2Group)
      (by simpa [h1] using hsd_md) horb_md) w
  rw [h0] at hchain
  rw [real_inner_comm, inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, LinearMap.coe_comp,
    Function.comp_apply, mfderiv_tangentSpaceCast_left h1]
  exact hchain.symm

private def rotCurve (t : ℝ) : O2Group :=
  ⟨Circle.exp t, false⟩

private lemma rotCurve_zero : rotCurve 0 = 1 :=
  O2Group.ext (by simp [rotCurve]; rfl) rfl

private lemma contMDiff_rotCurve :
    ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 0)) ∞ rotCurve :=
  contMDiff_o2HomeoProd_symm.comp
    (contMDiff_circleExp.prodMk (contMDiff_const (c := false) (I := 𝓘(ℝ)) (I' := 𝓡 0) (n := ∞)))

private def principalOrbVec (p : Sphere2) : TangentSpace (𝓡 2) p :=
  mfderiv (M' := Sphere2) 𝓘(ℝ) (𝓡 2) (fun t : ℝ ↦ (o2SphereIsom (rotCurve t) p : Sphere2)) 0 1

private lemma mfderiv_orbit_tangentSpaceCast {g₀ g₁ : O2Group} (hg : g₀ = g₁)
    (p : Sphere2) (w : TangentSpace ((𝓡 1).prod (𝓡 0)) g₀) :
    (mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 2) (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) g₁ :
        TangentSpace ((𝓡 1).prod (𝓡 0)) g₁ →ₗ[ℝ] TangentSpace (𝓡 2) (o2SphereIsom g₁ p))
      (tangentSpaceCast ((𝓡 1).prod (𝓡 0)) hg w) =
    tangentSpaceCast (𝓡 2) (congrArg (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) hg)
      ((mfderiv ((𝓡 1).prod (𝓡 0)) (𝓡 2)
        (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) g₀ :
          TangentSpace ((𝓡 1).prod (𝓡 0)) g₀ →ₗ[ℝ] TangentSpace (𝓡 2) (o2SphereIsom g₀ p)) w) := by
  subst hg
  rfl

private lemma tangentSpaceCast_eq_of_eq {p₁ p₂ : Sphere2} (h : p₁ = p₂)
    (v : TangentSpace (𝓡 2) p₁) (w : TangentSpace (𝓡 2) p₂)
    (hvw : (v : EuclideanSpace ℝ (Fin 2)) = (w : EuclideanSpace ℝ (Fin 2))) :
    tangentSpaceCast (𝓡 2) h v = w := by
  subst h
  exact hvw

private lemma tangentSpaceCast_trans {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {p₁ p₂ p₃ : M} (h1 : p₁ = p₂) (h2 : p₂ = p₃)
    (v : TangentSpace (𝓡 2) p₁) :
    tangentSpaceCast (𝓡 2) h2 (tangentSpaceCast (𝓡 2) h1 v) =
      tangentSpaceCast (𝓡 2) (h1.trans h2) v := by
  subst h1
  subst h2
  rfl

private lemma principalOrbVec_mem_orbitTangentSubmodule (p : Sphere2) :
    principalOrbVec p ∈ orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p := by
  have horb_md : MDifferentiableAt ((𝓡 1).prod (𝓡 0)) (𝓡 2)
      (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) (rotCurve 0) :=
    (contMDiff_o2SphereIsom.comp
      (contMDiff_id.prodMk (contMDiff_const (c := p) (I := (𝓡 1).prod (𝓡 0)) (I' := 𝓡 2) (n := ∞)))
      (rotCurve 0)).mdifferentiableAt (by simp)
  have hrc_md : MDifferentiableAt 𝓘(ℝ) ((𝓡 1).prod (𝓡 0)) rotCurve 0 :=
    (contMDiff_rotCurve 0).mdifferentiableAt (by simp)
  have hcomp : (fun t : ℝ ↦ (o2SphereIsom (rotCurve t) p : Sphere2)) =
      (fun g : O2Group ↦ (o2SphereIsom g p : Sphere2)) ∘ rotCurve := rfl
  have hd := DFunLike.congr_fun
    (mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡 1).prod (𝓡 0)) (I'' := 𝓡 2) 0 horb_md hrc_md) 1
  rw [← hcomp] at hd
  refine ⟨tangentSpaceCast ((𝓡 1).prod (𝓡 0)) rotCurve_zero
    (mfderiv 𝓘(ℝ) ((𝓡 1).prod (𝓡 0)) rotCurve 0 1), ?_⟩
  rw [LinearMap.coe_comp, Function.comp_apply, mfderiv_orbit_tangentSpaceCast rotCurve_zero,
    tangentSpaceCast_trans]
  exact tangentSpaceCast_eq_of_eq _ _ _ hd.symm

private lemma coe_o2SphereIsom_rotCurve (p : Sphere2) (t : ℝ) :
    ((o2SphereIsom (rotCurve t) p : Sphere2) : Amb2) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
        (p : Amb2) 0,
        Real.cos t * (p : Amb2) 1 - Real.sin t * (p : Amb2) 2,
        Real.sin t * (p : Amb2) 1 + Real.cos t * (p : Amb2) 2] := by
  rw [coe_o2SphereIsom_apply]
  have hre : ((Circle.exp t : ℂ)).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : ℂ)).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  dsimp only [rotCurve]
  generalize hz : Circle.exp t = z at hre him ⊢
  ext i
  fin_cases i <;>
    simp [o2LinearMap, reflSign, hre, him,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]

private lemma mvfderiv_coe_principalOrbVec (p : Sphere2) :
    mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (principalOrbVec p) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -(p : Amb2) 2, (p : Amb2) 1] := by
  have h0 : o2SphereIsom (rotCurve 0) p = p := by
    rw [rotCurve_zero, map_one, RiemannianIsometry.one_apply]
  have hγ_cd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun t : ℝ ↦ (o2SphereIsom (rotCurve t) p : Sphere2)) := by
    change ContMDiff 𝓘(ℝ) (𝓡 2) ∞
      ((fun x : O2Group × Sphere2 ↦ (o2SphereIsom x.1 x.2 : Sphere2)) ∘ fun t : ℝ ↦ (rotCurve t, p))
    exact contMDiff_o2SphereIsom.comp (contMDiff_rotCurve.prodMk contMDiff_const)
  have hcomp : (fun t : ℝ ↦ ((o2SphereIsom (rotCurve t) p : Sphere2) : Amb2)) =
      fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
        (p : Amb2) 0,
        Real.cos t * (p : Amb2) 1 - Real.sin t * (p : Amb2) 2,
        Real.sin t * (p : Amb2) 1 + Real.cos t * (p : Amb2) 2] :=
    funext (coe_o2SphereIsom_rotCurve p)
  have hd_amb : HasDerivAt
      (((↑) : Sphere2 → Amb2) ∘ fun t : ℝ ↦ o2SphereIsom (rotCurve t) p)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -(p : Amb2) 2, (p : Amb2) 1]) 0 := by
    change HasDerivAt (fun t : ℝ ↦ ((o2SphereIsom (rotCurve t) p : Sphere2) : Amb2)) _ 0
    rw [hcomp]
    let b0 : Amb2 := EuclideanSpace.single 0 1
    let b1 : Amb2 := EuclideanSpace.single 1 1
    let b2 : Amb2 := EuclideanSpace.single 2 1
    have hfun : (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
        (p : Amb2) 0,
        Real.cos t * (p : Amb2) 1 - Real.sin t * (p : Amb2) 2,
        Real.sin t * (p : Amb2) 1 + Real.cos t * (p : Amb2) 2]) =
        fun t : ℝ ↦ (p : Amb2) 0 • b0 +
          ((Real.cos t * (p : Amb2) 1 - Real.sin t * (p : Amb2) 2) • b1 +
           (Real.sin t * (p : Amb2) 1 + Real.cos t * (p : Amb2) 2) • b2) := by
      ext t i
      fin_cases i <;> simp [b0, b1, b2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
    have hvec : -(p : Amb2) 2 • b1 + (p : Amb2) 1 • b2 =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -(p : Amb2) 2, (p : Amb2) 1] := by
      ext i
      fin_cases i <;> simp [b1, b2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
    rw [hfun, ← hvec]
    have h1 := (hasDerivAt_const (0 : ℝ) ((p : Amb2) 0)).smul_const b0
    have h2 := (((Real.hasDerivAt_cos 0).mul_const ((p : Amb2) 1)).sub
      ((Real.hasDerivAt_sin 0).mul_const ((p : Amb2) 2))).smul_const b1
    have h3 := (((Real.hasDerivAt_sin 0).mul_const ((p : Amb2) 1)).add
      ((Real.hasDerivAt_cos 0).mul_const ((p : Amb2) 2))).smul_const b2
    exact (h1.add (h2.add h3)).congr_deriv (by simp)
  have hchain := DFunLike.congr_fun
    (mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, Amb2)) 0
      ((contMDiff_coe_sphere (m := 1) (n := 2) _).mdifferentiableAt one_ne_zero)
      ((hγ_cd 0).mdifferentiableAt (by simp))) 1
  have hchain' : (mfderiv 𝓘(ℝ) 𝓘(ℝ, Amb2)
      (((↑) : Sphere2 → Amb2) ∘ fun t : ℝ ↦ o2SphereIsom (rotCurve t) p) 0) 1 =
      (mfderiv (𝓡 2) 𝓘(ℝ, Amb2) ((↑) : Sphere2 → Amb2) p) (principalOrbVec p) := by
    generalize hy : o2SphereIsom (rotCurve 0) p = y at h0 hchain
    subst h0
    exact hchain
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change (mfderiv (𝓡 2) 𝓘(ℝ, Amb2) ((↑) : Sphere2 → Amb2) p) (principalOrbVec p) = _
  rw [← hchain', ← HasDerivAt.deriv hd_amb,
    HasMFDerivAt.mfderiv hd_amb.hasFDerivAt.hasMFDerivAt]
  simp only [hd_amb.deriv]
  exact one_smul ℝ _

private lemma principalOrbVec_ne_zero {p : Sphere2} (hp : p ∈ principalSphere2) :
    principalOrbVec p ≠ 0 := by
  intro h0
  have h := congrArg (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p) h0
  rw [map_zero, mvfderiv_coe_principalOrbVec] at h
  have h1 : (0 : ℝ) = -(p : Amb2) 2 := by
    have := congrFun (congrArg WithLp.ofLp h) 1
    simpa [Matrix.cons_val_one, Matrix.head_cons] using this.symm
  have h2 : (0 : ℝ) = (p : Amb2) 1 := by
    have := congrFun (congrArg WithLp.ofLp h) 2
    simpa [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons] using this.symm
  have h0_mem : (p : Amb2) 0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have hsq := sphere2_coord0_sq_add_rest p
  rw [← h2, ← neg_eq_zero.mp h1.symm] at hsq
  nlinarith [h0_mem.1, h0_mem.2]

private lemma finrank_orbitTangentSubmodule_principal {p : Sphere2} (hp : p ∈ principalSphere2) :
    Module.finrank ℝ (orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p) = 1 ∧
      Module.finrank ℝ (orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p)ᗮ = 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 2) p)
  set K := orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p
  have hdim_tot : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = 2 := by
    rw [Submodule.finrank_add_finrank_orthogonal K, hdim_tot]
  have hK_nt : Nontrivial K :=
    ⟨⟨⟨principalOrbVec p, principalOrbVec_mem_orbitTangentSubmodule p⟩, 0,
      fun h ↦ principalOrbVec_ne_zero hp (congrArg Subtype.val h)⟩⟩
  have hK_pos : 0 < Module.finrank ℝ K := Module.finrank_pos
  have hN_ne : TauCeti.Manifold.mgradient (𝓡 2) signedDistSphere2 p ≠ 0 := by
    intro h0
    have hn := norm_mgradient_signedDistSphere2 hp
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hN_nt : Nontrivial Kᗮ :=
    ⟨⟨⟨TauCeti.Manifold.mgradient (𝓡 2) signedDistSphere2 p,
      mgradient_signedDistSphere2_mem_orthogonal hp⟩, 0,
      fun h ↦ hN_ne (congrArg Subtype.val h)⟩⟩
  have hN_pos : 0 < Module.finrank ℝ Kᗮ := Module.finrank_pos
  exact ⟨by omega, by omega⟩

private lemma o2_isCohomogeneityOnePrincipalSet :
    IsCohomogeneityOnePrincipalSet (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom principalSphere2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_abs continuous_const).preimage
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
  · rw [Metric.dense_iff]
    intro p r hr
    by_cases hp : p ∈ principalSphere2
    · exact ⟨p, Metric.mem_ball_self hr, hp⟩
    · obtain ⟨h_abs_eq, hp_rest⟩ := not_mem_principalSphere2_coords hp
      let t : ℝ := min (1 / 2) (r / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_lt_pi_div_two : t < Real.pi / 2 := by linarith [Real.two_le_pi]
      let s : ℝ := (p : Amb2) 0
      have hs_sq : s ^ 2 = 1 := by dsimp [s]; rw [← sq_abs, h_abs_eq, one_pow]
      let q_amb : Amb2 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![s * Real.cos t, Real.sin t, 0]
      have hq_norm : ‖q_amb‖ = 1 := by
        rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one]
        simp only [q_amb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial]
        calc
          (s * Real.cos t) * (s * Real.cos t) + Real.sin t * Real.sin t + 0 * 0
            = s ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
          _ = 1 * Real.cos t ^ 2 + Real.sin t ^ 2 := by rw [hs_sq]
          _ = 1 := by rw [one_mul]; exact Real.cos_sq_add_sin_sq t
      let q : Sphere2 := ⟨q_amb, mem_sphere_zero_iff_norm.mpr hq_norm⟩
      have hcos_lt : Real.cos t < 1 := by
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ht_pos
        simpa using h1
      have hcos_gt : -1 < Real.cos t := by
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl
          (show t < Real.pi by linarith [Real.two_le_pi])
        simpa using h1
      have hq_mem : q ∈ principalSphere2 := by
        change |(q_amb) 0| < 1
        have hq0 : q_amb 0 = s * Real.cos t := by simp [q_amb, Matrix.cons_val_zero]
        rw [hq0, abs_mul]
        have habs_s : |s| = 1 := h_abs_eq
        rw [habs_s, one_mul, abs_lt]
        exact ⟨hcos_gt, hcos_lt⟩
      have hdist : dist q p < r := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hnorm_sq : ‖q_amb - (p : Amb2)‖ ^ 2 = 2 * (1 - Real.cos t) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
            PiLp.sub_apply, star_trivial, hp_rest.1, hp_rest.2]
          change (s * Real.cos t - (p : Amb2) 0) * (s * Real.cos t - (p : Amb2) 0) +
              (Real.sin t - 0) * (Real.sin t - 0) + (0 - 0) * (0 - 0) =
            2 * (1 - Real.cos t)
          have h1 : (s * Real.cos t - (p : Amb2) 0) * (s * Real.cos t - (p : Amb2) 0) +
              (Real.sin t - 0) * (Real.sin t - 0) + (0 - 0) * (0 - 0) =
              s ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2 - 2 * s ^ 2 * Real.cos t + s ^ 2 := by
            dsimp [s]; ring
          rw [h1, hs_sq]
          have hcs := Real.cos_sq_add_sin_sq t
          linarith
        have h1_sub_cos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
          have hhalf : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
            rw [sin_sq_half_eq]; ring
          have hsin_h := Real.sin_lt (half_pos ht_pos)
          have hsin_nn : 0 ≤ Real.sin (t / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (half_pos ht_pos).le (by linarith)
          nlinarith
        have hnorm_le_t : ‖q_amb - (p : Amb2)‖ ≤ t := by
          nlinarith [norm_nonneg (q_amb - (p : Amb2))]
        have ht_le_r2 : t ≤ r / 2 := min_le_right _ _
        linarith
      exact ⟨q, hdist, hq_mem⟩
  · intro g p hp
    have hp0 : |(p : Amb2) 0| < 1 := hp
    change |(o2SphereIsom g p : Amb2) 0| < 1
    simpa [coe_o2SphereIsom_apply, o2LinearMap] using hp0
  · exact fun _ hp ↦ (finrank_orbitTangentSubmodule_principal hp).2

private lemma o2_isSeparatingPrincipalDistance :
    IsSeparatingPrincipalDistance (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom
      principalSphere2 signedDistSphere2 0 Real.pi := by
  refine ⟨Real.pi_pos, ?_, locallyLipschitz_signedDistSphere2, contMDiffOn_signedDistSphere2,
    signedDistSphere2_invariant, ?_, fun _ hp ↦ norm_mgradient_signedDistSphere2 hp,
    fun _ hp ↦ mgradient_signedDistSphere2_mem_orthogonal hp, ?_, ?_⟩
  · exact Real.continuous_arccos.comp
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
  · intro p q hp hq hsd
    have hp0_mem := abs_lt.mp (show |(p : Amb2) 0| < 1 from hp)
    have hq0_mem := abs_lt.mp (show |(q : Amb2) 0| < 1 from hq)
    have h0_eq : (p : Amb2) 0 = (q : Amb2) 0 :=
      (Real.arccos_inj (by linarith [hp0_mem.1]) (by linarith [hp0_mem.2])
        (by linarith [hq0_mem.1]) (by linarith [hq0_mem.2])).mp hsd
    let rSq : ℝ := (p : Amb2) 1 ^ 2 + (p : Amb2) 2 ^ 2
    have hrSq_pos : 0 < rSq := by
      have h := sphere2_coord0_sq_add_rest p
      nlinarith [hp0_mem.1, hp0_mem.2]
    have hq_rSq : (q : Amb2) 1 ^ 2 + (q : Amb2) 2 ^ 2 = rSq := by
      have hp_s := sphere2_coord0_sq_add_rest p
      have hq_s := sphere2_coord0_sq_add_rest q
      rw [← h0_eq] at hq_s
      dsimp [rSq]; linarith
    let cVal : ℝ := ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) / rSq
    let sVal : ℝ := ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) / rSq
    have hcs_norm : ‖(⟨cVal, sVal⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) zero_le_one]
      simp only [Complex.normSq_apply, one_pow, cVal, sVal]
      have hnum : ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) ^ 2 +
          ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) ^ 2 =
          ((q : Amb2) 1 ^ 2 + (q : Amb2) 2 ^ 2) * rSq := by
        dsimp [rSq]; ring
      rw [← sq, ← sq, div_pow, div_pow, ← add_div, hnum, hq_rSq]
      field_simp [hrSq_pos.ne']
    let z : Circle := ⟨⟨cVal, sVal⟩, mem_sphere_zero_iff_norm.mpr hcs_norm⟩
    refine ⟨⟨z, false⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · simp [coe_o2SphereIsom_apply, o2LinearMap, h0_eq]
    · simp only [coe_o2SphereIsom_apply, o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
        z, cVal, sVal]
      have hnum : ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) * (p : Amb2) 1 -
          1 * ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 2 =
          (q : Amb2) 1 * rSq := by dsimp [rSq]; ring
      calc
        ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) / rSq * (p : Amb2) 1 -
            (if false = true then (-1 : ℝ) else 1) *
              (((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) / rSq) *
              (p : Amb2) 2
          = (((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) * (p : Amb2) 1 -
              1 * ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) *
                (p : Amb2) 2) / rSq := by simp; ring
        _ = ((q : Amb2) 1 * rSq) / rSq := by rw [hnum]
        _ = (q : Amb2) 1 := mul_div_cancel_right₀ _ hrSq_pos.ne'
    · simp only [coe_o2SphereIsom_apply, o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
        z, cVal, sVal]
      have hnum : ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1 +
          1 * ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) * (p : Amb2) 2 =
          (q : Amb2) 2 * rSq := by dsimp [rSq]; ring
      calc
        ((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) / rSq * (p : Amb2) 1 +
            (if false = true then (-1 : ℝ) else 1) *
              (((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) / rSq) *
              (p : Amb2) 2
          = (((q : Amb2) 2 * (p : Amb2) 1 - (q : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1 +
              1 * ((q : Amb2) 1 * (p : Amb2) 1 + (q : Amb2) 2 * (p : Amb2) 2) *
                (p : Amb2) 2) / rSq := by simp; ring
        _ = ((q : Amb2) 2 * rSq) / rSq := by rw [hnum]
        _ = (q : Amb2) 2 := mul_div_cancel_right₀ _ hrSq_pos.ne'
  · ext t
    simp only [Set.mem_range, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    · rintro ⟨ht0, htpi⟩
      let q_amb : Amb2 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![Real.cos t, Real.sin t, 0]
      have hq_norm : ‖q_amb‖ = 1 := by
        rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial]
        change Real.cos t * Real.cos t + Real.sin t * Real.sin t + 0 * 0 = 1
        have hcs := Real.cos_sq_add_sin_sq t
        linarith
      refine ⟨⟨q_amb, mem_sphere_zero_iff_norm.mpr hq_norm⟩, ?_⟩
      simp [signedDistSphere2, q_amb, Matrix.cons_val_zero, Real.arccos_cos ht0 htpi]
  · ext p
    have hp0 := sphere2_abs_coord0_le_one p
    have hp0_le : (p : Amb2) 0 ≤ 1 := (abs_le.mp hp0).2
    have hp0_ge : -1 ≤ (p : Amb2) 0 := (abs_le.mp hp0).1
    simp only [principalSphere2, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo,
      signedDistSphere2, abs_lt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos hp0_ge h2 le_rfl
    · rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos le_rfl h1 hp0_le
    · by_contra hle
      have hle' : (p : Amb2) 0 ≤ -1 := not_lt.mp hle
      have heq : (p : Amb2) 0 = -1 := le_antisymm hle' hp0_ge
      rw [heq, Real.arccos_neg_one] at h2
      exact lt_irrefl _ h2
    · by_contra hge
      have hge' : 1 ≤ (p : Amb2) 0 := not_lt.mp hge
      have heq : (p : Amb2) 0 = 1 := le_antisymm hp0_le hge'
      rw [heq, Real.arccos_one] at h1
      exact lt_irrefl _ h1

private lemma o2_isotropyTangentiallyFixedPointFree :
    IsIsotropyTangentiallyFixedPointFree (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom
      principalSphere2 := by
  intro p hp v hv hfix
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p
  have hp0_mem := abs_lt.mp (show |(p : Amb2) 0| < 1 from hp)
  let rSq : ℝ := (p : Amb2) 1 ^ 2 + (p : Amb2) 2 ^ 2
  have hrSq_pos : 0 < rSq := by
    have h := sphere2_coord0_sq_add_rest p
    nlinarith [hp0_mem.1, hp0_mem.2]
  let cRefl : ℝ := ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) / rSq
  let sRefl : ℝ := (2 * (p : Amb2) 1 * (p : Amb2) 2) / rSq
  have hcs_norm : ‖(⟨cRefl, sRefl⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) zero_le_one]
    simp only [Complex.normSq_apply, one_pow, cRefl, sRefl]
    have hnum : ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) ^ 2 +
        (2 * (p : Amb2) 1 * (p : Amb2) 2) ^ 2 = rSq ^ 2 := by
      dsimp [rSq]; ring
    rw [← sq, ← sq, div_pow, div_pow, ← add_div, hnum]
    field_simp [hrSq_pos.ne']
  let gRefl : O2Group := ⟨⟨⟨cRefl, sRefl⟩, mem_sphere_zero_iff_norm.mpr hcs_norm⟩, true⟩
  have hgRefl_fix : o2SphereIsom gRefl p = p := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [coe_o2SphereIsom_apply, o2LinearMap]
    · simp only [coe_o2SphereIsom_apply, o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
        gRefl, cRefl, sRefl]
      have hnum : ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 1 -
          -1 * (2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 2 =
          (p : Amb2) 1 * rSq := by dsimp [rSq]; ring
      calc
        ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) / rSq * (p : Amb2) 1 -
            (if true = true then (-1 : ℝ) else 1) *
              ((2 * (p : Amb2) 1 * (p : Amb2) 2) / rSq) * (p : Amb2) 2
          = (((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 1 -
              -1 * (2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 2) / rSq := by simp; ring
        _ = ((p : Amb2) 1 * rSq) / rSq := by rw [hnum]
        _ = (p : Amb2) 1 := mul_div_cancel_right₀ _ hrSq_pos.ne'
    · simp only [coe_o2SphereIsom_apply, o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
        gRefl, cRefl, sRefl]
      have hnum : (2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1 +
          -1 * ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 2 =
          (p : Amb2) 2 * rSq := by dsimp [rSq]; ring
      calc
        (2 * (p : Amb2) 1 * (p : Amb2) 2) / rSq * (p : Amb2) 1 +
            (if true = true then (-1 : ℝ) else 1) *
              (((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) / rSq) * (p : Amb2) 2
          = ((2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1 +
              -1 * ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 2) / rSq := by simp; ring
        _ = ((p : Amb2) 2 * rSq) / rSq := by rw [hnum]
        _ = (p : Amb2) 2 := mul_div_cancel_right₀ _ hrSq_pos.ne'
  have hcast_vOrb :
      tangentSpaceCast (𝓡 2) hgRefl_fix
        (mfderiv (𝓡 2) (𝓡 2) (o2SphereIsom gRefl) p (principalOrbVec p)) =
      -principalOrbVec p := by
    apply injective_mvfderiv_subtypeVal_sphere p
    have hcomp : ((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom gRefl) =
        (o2LinearMap gRefl).toContinuousLinearMap ∘ ((↑) : Sphere2 → Amb2) := by
      ext q i
      simp [coe_o2SphereIsom_apply]
    have h1 := DFunLike.congr_fun
      (mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, Amb2)) p
        ((contMDiff_coe_sphere (m := 1) (n := 2)
          (o2SphereIsom gRefl p)).mdifferentiableAt one_ne_zero)
        ((o2SphereIsom gRefl).isLocalRiemannianIsometry.mdifferentiableAt p))
      (principalOrbVec p)
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, Amb2) (((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom gRefl)) p
        (principalOrbVec p) =
        o2LinearMap gRefl (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (principalOrbVec p)) := by
      rw [hcomp]
      have h3 := DFunLike.congr_fun
        (mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, Amb2)) (I'' := 𝓘(ℝ, Amb2)) p
          (o2LinearMap gRefl).toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt
          ((contMDiff_coe_sphere (m := 1) (n := 2) p).mdifferentiableAt one_ne_zero))
        (principalOrbVec p)
      rw [h3, ContinuousLinearMap.comp_apply,
        (o2LinearMap gRefl).toContinuousLinearMap.hasMFDerivAt.mfderiv,
        mvfderiv_apply_eq_mfderiv_apply]
      rfl
    have h_amb_neg :
        o2LinearMap gRefl (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (principalOrbVec p)) =
        -(mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (principalOrbVec p)) := by
      rw [mvfderiv_coe_principalOrbVec]
      ext i
      fin_cases i
      · simp [o2LinearMap, Matrix.cons_val_zero]
      · simp only [o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.neg_apply, gRefl, cRefl, sRefl]
        have hnum : ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * -(p : Amb2) 2 -
            -1 * (2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1 =
            (p : Amb2) 2 * rSq := by dsimp [rSq]; ring
        calc
          ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) / rSq * -(p : Amb2) 2 -
              (if true = true then (-1 : ℝ) else 1) *
                ((2 * (p : Amb2) 1 * (p : Amb2) 2) / rSq) * (p : Amb2) 1
            = (((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * -(p : Amb2) 2 -
                -1 * (2 * (p : Amb2) 1 * (p : Amb2) 2) * (p : Amb2) 1) / rSq := by simp; ring
          _ = ((p : Amb2) 2 * rSq) / rSq := by rw [hnum]
          _ = (p : Amb2) 2 := mul_div_cancel_right₀ _ hrSq_pos.ne'
          _ = -(-(p : Amb2) 2) := by ring
      · simp only [o2LinearMap, reflSign, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.neg_apply, gRefl, cRefl, sRefl]
        have hnum : (2 * (p : Amb2) 1 * (p : Amb2) 2) * -(p : Amb2) 2 +
            -1 * ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 1 =
            -(p : Amb2) 1 * rSq := by dsimp [rSq]; ring
        calc
          (2 * (p : Amb2) 1 * (p : Amb2) 2) / rSq * -(p : Amb2) 2 +
              (if true = true then (-1 : ℝ) else 1) *
                (((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) / rSq) * (p : Amb2) 1
            = ((2 * (p : Amb2) 1 * (p : Amb2) 2) * -(p : Amb2) 2 +
                -1 * ((p : Amb2) 1 ^ 2 - (p : Amb2) 2 ^ 2) * (p : Amb2) 1) / rSq := by simp; ring
          _ = (-(p : Amb2) 1 * rSq) / rSq := by rw [hnum]
          _ = -(p : Amb2) 1 := mul_div_cancel_right₀ _ hrSq_pos.ne'
    rw [mvfderiv_coe_tangentSpaceCast, map_neg, ← h_amb_neg, ← h2, h1,
      ContinuousLinearMap.comp_apply]
    rfl
  set K := orbitTangentSubmodule (𝓡 2) ((𝓡 1).prod (𝓡 0)) o2SphereIsom p
  have hK_dim : Module.finrank ℝ K = 1 := (finrank_orbitTangentSubmodule_principal hp).1
  have hspan : Submodule.span ℝ ({principalOrbVec p} : Set (TangentSpace (𝓡 2) p)) = K := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (principalOrbVec_mem_orbitTangentSubmodule p))) ?_
    rw [finrank_span_singleton (principalOrbVec_ne_zero hp), hK_dim]
  rw [← hspan, Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  have hact := hfix gRefl hgRefl_fix
  rw [map_smul, map_smul, hcast_vOrb, smul_neg] at hact
  have ha0 : a = 0 := by
    have hsum : (a + a) • principalOrbVec p = 0 := by
      rw [add_smul]
      exact eq_neg_iff_add_eq_zero.mp hact.symm
    have hmul : a + a = 0 :=
      (smul_eq_zero.mp hsum).resolve_right (principalOrbVec_ne_zero hp)
    linarith
  rw [ha0, zero_smul]

private lemma o2_isotropyFixedPointFreeAt_singular (p : Sphere2)
    (hp : p ∉ principalSphere2) :
    IsIsotropyFixedPointFreeAt (𝓡 2) o2SphereIsom p := by
  intro v hfix
  obtain ⟨h_abs_eq, hp_rest⟩ := not_mem_principalSphere2_coords hp
  let gPi : O2Group := ⟨⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩, false⟩
  have hgPi_fix : o2SphereIsom gPi p = p := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [coe_o2SphereIsom_apply, o2LinearMap]
    · simp [coe_o2SphereIsom_apply, o2LinearMap, reflSign, gPi, hp_rest.1, hp_rest.2,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
    · simp [coe_o2SphereIsom_apply, o2LinearMap, reflSign, gPi, hp_rest.1, hp_rest.2,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
  have hv0 : mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v 0 = 0 := by
    have horth := inner_coe_mvfderiv_subtypeVal_sphere p v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      hp_rest.1, hp_rest.2, star_trivial] at horth
    have hmul0 : (p : Amb2) 0 * mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v 0 = 0 := by
      linarith
    have hp0_ne : (p : Amb2) 0 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h_abs_eq; norm_num at h_abs_eq
    exact (mul_eq_zero.mp hmul0).resolve_left hp0_ne
  have hcast_v :
      tangentSpaceCast (𝓡 2) hgPi_fix (mfderiv (𝓡 2) (𝓡 2) (o2SphereIsom gPi) p v) = -v := by
    apply injective_mvfderiv_subtypeVal_sphere p
    have hcomp : ((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom gPi) =
        (o2LinearMap gPi).toContinuousLinearMap ∘ ((↑) : Sphere2 → Amb2) := by
      ext q i
      simp [coe_o2SphereIsom_apply]
    have h1 := DFunLike.congr_fun
      (mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, Amb2)) p
        ((contMDiff_coe_sphere (m := 1) (n := 2)
          (o2SphereIsom gPi p)).mdifferentiableAt one_ne_zero)
        ((o2SphereIsom gPi).isLocalRiemannianIsometry.mdifferentiableAt p)) v
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, Amb2) (((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom gPi)) p v =
        o2LinearMap gPi (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v) := by
      rw [hcomp]
      have h3 := DFunLike.congr_fun
        (mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, Amb2)) (I'' := 𝓘(ℝ, Amb2)) p
          (o2LinearMap gPi).toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt
          ((contMDiff_coe_sphere (m := 1) (n := 2) p).mdifferentiableAt one_ne_zero)) v
      rw [h3, ContinuousLinearMap.comp_apply,
        (o2LinearMap gPi).toContinuousLinearMap.hasMFDerivAt.mfderiv,
        mvfderiv_apply_eq_mfderiv_apply]
      rfl
    have h_amb_neg : o2LinearMap gPi (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v) =
        -(mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v) := by
      ext i
      fin_cases i
      · simp only [o2LinearMap, reflSign, gPi, LinearMap.coe_mk, AddHom.coe_mk]
        change (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v 0) =
          -(mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p v 0)
        rw [hv0, neg_zero]
      · simp [o2LinearMap, reflSign, gPi,
          Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
        rfl
      · simp [o2LinearMap, reflSign, gPi,
          Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
        rfl
    rw [mvfderiv_coe_tangentSpaceCast, map_neg, ← h_amb_neg, ← h2, h1,
      ContinuousLinearMap.comp_apply]
    rfl
  have hact := hfix gPi hgPi_fix
  rw [hcast_v] at hact
  have hsum : v + v = 0 := eq_neg_iff_add_eq_zero.mp hact.symm
  have h2v : (2 : ℝ) • v = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero

private instance instConnectedSpaceSphere2 : ConnectedSpace Sphere2 :=
  TauCeti.connectedSpace_euclideanSphere (by norm_num)

private instance instFactFinrankAmb2Succ :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 2))) = (1 + 1) + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Joint intended-domain non-vacuity witness for Theorem `\ref{main}`**:
On the unit round $2$-sphere $\mathbb{S}_1^2 \subset \mathbb{R}^3$ ($d = 1$, $n = 2$, $k = 1$), the
compact $1$-dimensional Lie group $\mathrm{O}(2)$ acts smoothly by isometries with cohomogeneity
$1$, satisfying every hypothesis of `Papers.«arxiv-2504.18975».main_theorem`, and the
$\mathrm{O}(2)$-invariant gradient field $V = \mathrm{unitSphereConstProjField } e_0$ attains the
sharp lower bound $F(V) = 1^2 = 1 = \inf_{X \in \Xi(\mathbb{S}_1^2) \setminus \{0\}} F(X)$. -/
theorem unitTwoSphere_cohomogeneityOne_witness :
    let V : Π x : Sphere2, TangentSpace (𝓡 2) x := unitSphereConstProjField e0
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) ∧
      IsInvariantVectorField (𝓡 2) o2SphereIsom V ∧
      (∃ p : Sphere2, V p ≠ 0) ∧
      Riemannian.vectorFieldEnergy (𝓡 2) V = (1 : ℝ) ^ 2 ∧
      sInf {E_val : ℝ | ∃ X : Π x : Sphere2, TangentSpace (𝓡 2) x,
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X) ∧ (∃ x : Sphere2, X x ≠ 0) ∧
        E_val = Riemannian.vectorFieldEnergy (𝓡 2) X} = (1 : ℝ) ^ 2 := by
  intro V
  have he0 : e0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0
    rw [e0_def] at h1
    simp at h1
  have hV_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) :=
    contMDiff_unitSphereConstProjField e0
  have hV_ne : ∃ p : Sphere2, V p ≠ 0 :=
    unitSphereConstProjField_ne_zero (d := 1) le_rfl he0
  have hV_inv : IsInvariantVectorField (𝓡 2) o2SphereIsom V := by
    intro g p
    apply injective_mvfderiv_subtypeVal_sphere (o2SphereIsom g p)
    have hcomp : ((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom g) =
        (o2LinearMap g).toContinuousLinearMap ∘ ((↑) : Sphere2 → Amb2) := by
      ext q i
      simp [coe_o2SphereIsom_apply]
    have h1 := DFunLike.congr_fun
      (mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, Amb2)) p
        ((contMDiff_coe_sphere (m := 1) (n := 2) (o2SphereIsom g p)).mdifferentiableAt one_ne_zero)
        ((o2SphereIsom g).isLocalRiemannianIsometry.mdifferentiableAt p)) (V p)
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, Amb2) (((↑) : Sphere2 → Amb2) ∘ ⇑(o2SphereIsom g)) p (V p) =
        o2LinearMap g (mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) p (V p)) := by
      rw [hcomp]
      have h3 := DFunLike.congr_fun
        (mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, Amb2)) (I'' := 𝓘(ℝ, Amb2)) p
          (o2LinearMap g).toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt
          ((contMDiff_coe_sphere (m := 1) (n := 2) p).mdifferentiableAt one_ne_zero)) (V p)
      rw [h3, ContinuousLinearMap.comp_apply,
        (o2LinearMap g).toContinuousLinearMap.hasMFDerivAt.mfderiv,
        mvfderiv_apply_eq_mfderiv_apply]
      rfl
    have h_e0_fix : o2LinearMap g e0 = e0 := by
      rw [e0_def]
      ext i; fin_cases i <;> simp [o2LinearMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons]
    have h_inner_p : inner ℝ e0 ((o2SphereIsom g p : Sphere2) : Amb2) = inner ℝ e0 (p : Amb2) := by
      rw [coe_o2SphereIsom_apply, ← h_e0_fix, o2LinearMap_inner, h_e0_fix]
    change (mfderiv (𝓡 2) 𝓘(ℝ, Amb2) ((↑) : Sphere2 → Amb2) ((o2SphereIsom g) p))
        ((mfderiv (𝓡 2) (𝓡 2) (⇑(o2SphereIsom g)) p) (V p)) =
      mvfderiv (𝓡 2) ((↑) : Sphere2 → Amb2) ((o2SphereIsom g) p) (V ((o2SphereIsom g) p))
    rw [← ContinuousLinearMap.comp_apply, ← h1, h2,
      mvfderiv_coe_unitSphereConstProjField, mvfderiv_coe_unitSphereConstProjField,
      map_sub, map_smul, h_e0_fix, h_inner_p, coe_o2SphereIsom_apply]
  have hE_eq : Riemannian.vectorFieldEnergy (𝓡 2) V = (1 : ℝ) ^ 2 := by
    rw [vectorFieldEnergy_unitSphereConstProjField_eq_one he0, one_pow]
  have hRic : ∀ (x : Sphere2) (v : TangentSpace (𝓡 2) x),
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (1 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x v v := by
    intro x v
    rw [TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq]
    norm_num
  have hmain := main_theorem (𝓡 2) contMDiff_o2SphereIsom
    o2_isCohomogeneityOnePrincipalSet o2_isSeparatingPrincipalDistance (d := 1) le_rfl
    (finrank_euclideanSpace_fin) o2_isotropyTangentiallyFixedPointFree
    o2_isotropyFixedPointFreeAt_singular zero_lt_one hRic
  obtain ⟨_, hrig, _⟩ := hmain
  obtain ⟨_, hsInf⟩ := hrig V hV_cd hV_inv hV_ne hE_eq
  exact ⟨hV_cd, hV_inv, hV_ne, hE_eq, hsInf.symm.trans hE_eq⟩

end CohomogeneityOneWitness

end Papers.arxiv_2504_18975
end
