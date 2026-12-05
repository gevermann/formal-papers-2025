module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Wensrich, Sean Holman, William
   Lionheart, Vladimir Luzin, Dylan Cuskelly, Oliver Kirstein, Filomena Salvemini,
   "Well-posedness and trivial solutions to inverse eigenstrain problems", arXiv:2502.14873
   (v1), https://arxiv.org/abs/2502.14873. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Three-Dimensional Tensor Algebra, Differential Operators, and Hooke's Law

This module establishes the foundational three-dimensional linear elasticity carriers, spatial
differential operators, and constitutive laws used throughout the formalization of Wensrich et al.
(`arXiv:2502.14873v1`, Section 2) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Vectors and rank-2 tensors**: `Vec3 := EuclideanSpace ℝ (Fin 3)`,
  `Tensor3 := Matrix (Fin 3) (Fin 3) ℝ`, double contraction `tensorContract` ($A : B$),
  matrix-vector action `tensorMulVec` ($\sigma \cdot v$), and dyadic outer product `outerProd`
  ($u \otimes v$).
* **Spatial differential operators**: coordinate partial derivative `partialDeriv` with Schwarz
  symmetry `partialDeriv_comm`, symmetric gradient `symmGrad` ($\nabla_s U$, `\eqref{StrainDisp}`),
  row-wise tensor divergence `tensorDiv` ($\mathrm{Div}\,\sigma$, `\eqref{Equilibrium}`), scalar
  vector divergence `vecDiv`, and the product rule `vecDiv_tensorMulVec_eq`.
* **Hooke's law**: `ElasticityLaw` bundling invertible, self-adjoint, coercive rank-4 stiffness
  and compliance linear maps $(C, S)$, together with `isotropicElasticityLaw` ($E > 0$,
  $-1 < \nu < 1/2$) and `identityElasticityLaw`.

## Main declarations

* `Vec3`, `Tensor3`, `mkVec3`, `basisVec3`, `tensorContract`, `tensorMulVec`, `outerProd`
* `partialDeriv`, `symmGrad`, `tensorDiv`, `vecDiv`, `vecDiv_tensorMulVec_eq`
* `ElasticityLaw`, `isotropicStiffness`, `isotropicCompliance`, `isotropicElasticityLaw`,
  `identityElasticityLaw`

## Source correspondence

* Formalized version: `arXiv:2502.14873v1` (`manuscript.tex`).
* Equations `\eqref{NoTraction}`, `\eqref{StrainDisp}`, `\eqref{Equilibrium}`, and Hooke's law
  (Section 2, lines 102–154): `tensorMulVec`, `symmGrad`, `tensorDiv`, `ElasticityLaw`,
  `isotropicStiffness`, `isotropicStiffness_apply_symm`, `isotropicCompliance`,
  `isotropicElasticityLaw`.
-/

public section

namespace Papers.arxiv_2502_14873

open scoped Matrix

/-! ### 1. Vectors, Rank-2 Tensors, and Contractions -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Space of real $3 \times 3$ rank-2 tensors on $\mathbb{R}^3$. -/
abbrev Tensor3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Construct a `Vec3` from its three Cartesian coordinate values. -/
@[expose] noncomputable def mkVec3 (v₀ v₁ v₂ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![v₀, v₁, v₂]

theorem mkVec3_def (v₀ v₁ v₂ : ℝ) : mkVec3 v₀ v₁ v₂ = WithLp.toLp 2 ![v₀, v₁, v₂] := rfl

@[simp]
theorem mkVec3_apply_zero (v₀ v₁ v₂ : ℝ) : mkVec3 v₀ v₁ v₂ 0 = v₀ := rfl

@[simp]
theorem mkVec3_apply_one (v₀ v₁ v₂ : ℝ) : mkVec3 v₀ v₁ v₂ 1 = v₁ := rfl

@[simp]
theorem mkVec3_apply_two (v₀ v₁ v₂ : ℝ) : mkVec3 v₀ v₁ v₂ 2 = v₂ := rfl

/-- Standard unit basis vector $e_i \in \mathbb{R}^3$. -/
@[expose] noncomputable def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i 1

theorem basisVec3_def (i : Fin 3) : basisVec3 i = EuclideanSpace.single i 1 := rfl

theorem basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then 1 else 0 := by
  simp [basisVec3, PiLp.single_apply]

/-- Double contraction $A : B = \sum_{i,j=1}^3 A_{ij} B_{ij}$ of two rank-2 tensors. -/
@[expose] def tensorContract (A B : Tensor3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

theorem tensorContract_def (A B : Tensor3) :
    tensorContract A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := rfl

theorem tensorContract_comm (A B : Tensor3) :
    tensorContract A B = tensorContract B A := by
  simp only [tensorContract, mul_comm]

@[simp]
theorem tensorContract_zero_left (B : Tensor3) : tensorContract 0 B = 0 := by
  simp [tensorContract]

@[simp]
theorem tensorContract_zero_right (A : Tensor3) : tensorContract A 0 = 0 := by
  simp [tensorContract]

theorem tensorContract_add_left (A₁ A₂ B : Tensor3) :
    tensorContract (A₁ + A₂) B = tensorContract A₁ B + tensorContract A₂ B := by
  simp [tensorContract, add_mul, Finset.sum_add_distrib]

theorem tensorContract_sub_left (A₁ A₂ B : Tensor3) :
    tensorContract (A₁ - A₂) B = tensorContract A₁ B - tensorContract A₂ B := by
  simp [tensorContract, sub_mul, Finset.sum_sub_distrib]

theorem tensorContract_smul_left (c : ℝ) (A B : Tensor3) :
    tensorContract (c • A) B = c * tensorContract A B := by
  simp [tensorContract, mul_assoc, Finset.mul_sum]

theorem tensorContract_self_nonneg (A : Tensor3) : 0 ≤ tensorContract A A := by
  unfold tensorContract
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_self_nonneg (A i j)

theorem tensorContract_self_eq_zero_iff (A : Tensor3) :
    tensorContract A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin 3, A i j' * A i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => mul_self_nonneg (A i' j'))).mp h i (Finset.mem_univ i)
    have hj : A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_self_nonneg (A i j'))).mp hi j
        (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    exact tensorContract_zero_left 0

/-- Matrix-vector action $(\sigma \cdot v)_i = \sum_{j=1}^3 \sigma_{ij} v_j$
(`\eqref{NoTraction}`). -/
@[expose] noncomputable def tensorMulVec (σ : Tensor3) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 3, σ i j * v j)

theorem tensorMulVec_def (σ : Tensor3) (v : Vec3) :
    tensorMulVec σ v = WithLp.toLp 2 (fun i => ∑ j : Fin 3, σ i j * v j) := rfl

theorem tensorMulVec_apply (σ : Tensor3) (v : Vec3) (i : Fin 3) :
    tensorMulVec σ v i = ∑ j : Fin 3, σ i j * v j := rfl

@[simp]
theorem tensorMulVec_zero_left (v : Vec3) : tensorMulVec 0 v = 0 := by
  ext i
  simp [tensorMulVec]

@[simp]
theorem tensorMulVec_zero_right (σ : Tensor3) : tensorMulVec σ 0 = 0 := by
  ext i
  simp [tensorMulVec]

theorem tensorMulVec_add_left (σ₁ σ₂ : Tensor3) (v : Vec3) :
    tensorMulVec (σ₁ + σ₂) v = tensorMulVec σ₁ v + tensorMulVec σ₂ v := by
  ext i
  simp [tensorMulVec, add_mul, Finset.sum_add_distrib]

theorem tensorMulVec_sub_left (σ₁ σ₂ : Tensor3) (v : Vec3) :
    tensorMulVec (σ₁ - σ₂) v = tensorMulVec σ₁ v - tensorMulVec σ₂ v := by
  ext i
  simp [tensorMulVec, sub_mul, Finset.sum_sub_distrib]

theorem tensorMulVec_smul_left (c : ℝ) (σ : Tensor3) (v : Vec3) :
    tensorMulVec (c • σ) v = c • tensorMulVec σ v := by
  ext i
  simp [tensorMulVec, mul_assoc, Finset.mul_sum]

theorem inner_tensorMulVec_symm (σ : Tensor3) (hσ : σ.IsSymm) (u v : Vec3) :
    inner ℝ (tensorMulVec σ u) v = inner ℝ (tensorMulVec σ v) u := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    tensorMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : σ j i = σ i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hσ i) j
  rw [hij]
  ring

/-- Dyadic outer product $(u \otimes v)_{ij} = u_i v_j$. -/
@[expose] def outerProd (u v : Vec3) : Tensor3 :=
  Matrix.of fun i j => u i * v j

theorem outerProd_def (u v : Vec3) : outerProd u v = Matrix.of fun i j => u i * v j := rfl

@[simp]
theorem outerProd_apply (u v : Vec3) (i j : Fin 3) :
    outerProd u v i j = u i * v j := rfl

theorem outerProd_self_isSymm (v : Vec3) : (outerProd v v).IsSymm := by
  ext i j
  simp [outerProd, mul_comm]

theorem tensorContract_outerProd (A : Tensor3) (u v : Vec3) :
    tensorContract A (outerProd u v) = inner ℝ (tensorMulVec A v) u := by
  simp only [tensorContract, outerProd_apply, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, tensorMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### 2. Differential Operators on $\mathbb{R}^3$ -/

/-- Directional partial derivative $\partial_i f(x)$ in Cartesian coordinate $i \in \{0,1,2\}$. -/
@[expose] noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec3 i)

theorem partialDeriv_def (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    partialDeriv i f x = fderiv ℝ f x (basisVec3 i) := rfl

theorem differentiableAt_vec3_coord {U : Vec3 → Vec3} {x : Vec3}
    (hU : DifferentiableAt ℝ U x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => U y i) x := by
  have hproj : DifferentiableAt ℝ (fun v : Vec3 => v i) (U x) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).differentiableAt
  exact hproj.comp x hU

theorem contDiff_vec3_coord {n : WithTop ℕ∞} {U : Vec3 → Vec3}
    (hU : ContDiff ℝ n U) (i : Fin 3) :
    ContDiff ℝ n (fun y => U y i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff.comp hU

theorem contDiff_vec3_of_coords {n : WithTop ℕ∞} {U : Vec3 → Vec3}
    (h : ∀ i : Fin 3, ContDiff ℝ n (fun y => U y i)) :
    ContDiff ℝ n U := by
  have hpi : ContDiff ℝ n (fun y i => U y i) := contDiff_pi.mpr h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hpi

theorem partialDeriv_add {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  have hfg : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add hf hg
  rw [hfg, add_apply]

theorem partialDeriv_sub {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  have hfg : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    fderiv_sub hf hg
  rw [hfg, sub_apply]

theorem partialDeriv_smul {i : Fin 3} (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  have hcf : fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x := fderiv_const_smul hf c
  simpa [smul_eq_mul] using congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) hcf

theorem partialDeriv_neg {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3} :
    partialDeriv i (fun y => -f y) x = -partialDeriv i f x := by
  unfold partialDeriv
  have hfn : (fun y => -f y) = -f := rfl
  rw [hfn, fderiv_neg]
  simp

theorem partialDeriv_const (i : Fin 3) (c : ℝ) (x : Vec3) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_comm {i j : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiff ℝ 2 f) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  unfold partialDeriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => fderiv ℝ f y (basisVec3 j)) x (basisVec3 i) =
      fderiv ℝ (fderiv ℝ f) x (basisVec3 i) (basisVec3 j) := by
    rw [fderiv_clm_apply hf' (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun y => fderiv ℝ f y (basisVec3 i)) x (basisVec3 j) =
      fderiv ℝ (fderiv ℝ f) x (basisVec3 j) (basisVec3 i) := by
    rw [fderiv_clm_apply hf' (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Symmetric gradient $[\nabla_s U]_{ij} = \frac{1}{2}(\partial_j U_i + \partial_i U_j)$
(`\eqref{StrainDisp}`). -/
@[expose] noncomputable def symmGrad (U : Vec3 → Vec3) (x : Vec3) : Tensor3 :=
  Matrix.of fun i j =>
    (1 / 2 : ℝ) * (partialDeriv j (fun y => U y i) x + partialDeriv i (fun y => U y j) x)

theorem symmGrad_def (U : Vec3 → Vec3) (x : Vec3) :
    symmGrad U x = Matrix.of fun i j =>
      (1 / 2 : ℝ) * (partialDeriv j (fun y => U y i) x + partialDeriv i (fun y => U y j) x) := rfl

theorem symmGrad_apply (U : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    symmGrad U x i j =
      (1 / 2 : ℝ) * (partialDeriv j (fun y => U y i) x + partialDeriv i (fun y => U y j) x) := rfl

theorem symmGrad_isSymm (U : Vec3 → Vec3) (x : Vec3) : (symmGrad U x).IsSymm := by
  ext i j
  simp [symmGrad, add_comm]

theorem symmGrad_zero (x : Vec3) : symmGrad (fun _ => 0) x = 0 := by
  ext i j
  simp [symmGrad, partialDeriv_const]

theorem symmGrad_add {U V : Vec3 → Vec3} {x : Vec3}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    symmGrad (fun y => U y + V y) x = symmGrad U x + symmGrad V x := by
  ext i j
  simp only [symmGrad_apply, PiLp.add_apply, Matrix.add_apply]
  rw [partialDeriv_add (differentiableAt_vec3_coord hU i) (differentiableAt_vec3_coord hV i),
    partialDeriv_add (differentiableAt_vec3_coord hU j) (differentiableAt_vec3_coord hV j)]
  ring

theorem symmGrad_sub {U V : Vec3 → Vec3} {x : Vec3}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    symmGrad (fun y => U y - V y) x = symmGrad U x - symmGrad V x := by
  ext i j
  simp only [symmGrad_apply, PiLp.sub_apply, Matrix.sub_apply]
  rw [partialDeriv_sub (differentiableAt_vec3_coord hU i) (differentiableAt_vec3_coord hV i),
    partialDeriv_sub (differentiableAt_vec3_coord hU j) (differentiableAt_vec3_coord hV j)]
  ring

theorem symmGrad_neg {U : Vec3 → Vec3} {x : Vec3} (hU : DifferentiableAt ℝ U x) :
    symmGrad (fun y => -U y) x = -symmGrad U x := by
  have h0 : symmGrad (fun y => (0 : Vec3) - U y) x = symmGrad (fun _ => 0) x - symmGrad U x :=
    symmGrad_sub (differentiableAt_const 0) hU
  simpa [symmGrad_zero] using h0

/-- Row-wise divergence $(\mathrm{Div}\,\sigma)_i = \sum_{j=1}^3 \partial_j \sigma_{ij}$ of a
rank-2 tensor field (`\eqref{Equilibrium}`). -/
@[expose] noncomputable def tensorDiv (σ : Vec3 → Tensor3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 3, partialDeriv j (fun y => σ y i j) x)

theorem tensorDiv_def (σ : Vec3 → Tensor3) (x : Vec3) :
    tensorDiv σ x = WithLp.toLp 2 (fun i => ∑ j : Fin 3, partialDeriv j (fun y => σ y i j) x) := rfl

theorem tensorDiv_apply (σ : Vec3 → Tensor3) (x : Vec3) (i : Fin 3) :
    tensorDiv σ x i = ∑ j : Fin 3, partialDeriv j (fun y => σ y i j) x := rfl

theorem tensorDiv_zero (x : Vec3) : tensorDiv (fun _ => 0) x = 0 := by
  ext i
  simp [tensorDiv, partialDeriv_const]

theorem tensorDiv_add {σ₁ σ₂ : Vec3 → Tensor3} {x : Vec3}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun y => σ₁ y i j) x)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun y => σ₂ y i j) x) :
    tensorDiv (fun y => σ₁ y + σ₂ y) x = tensorDiv σ₁ x + tensorDiv σ₂ x := by
  ext i
  simp only [tensorDiv_apply, PiLp.add_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => partialDeriv_add (h₁ i j) (h₂ i j)

theorem tensorDiv_sub {σ₁ σ₂ : Vec3 → Tensor3} {x : Vec3}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun y => σ₁ y i j) x)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun y => σ₂ y i j) x) :
    tensorDiv (fun y => σ₁ y - σ₂ y) x = tensorDiv σ₁ x - tensorDiv σ₂ x := by
  ext i
  simp only [tensorDiv_apply, PiLp.sub_apply, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => partialDeriv_sub (h₁ i j) (h₂ i j)

theorem tensorDiv_neg {σ : Vec3 → Tensor3} {x : Vec3} :
    tensorDiv (fun y => -σ y) x = -tensorDiv σ x := by
  ext i
  simp [tensorDiv_apply, partialDeriv_neg, Finset.sum_neg_distrib]

/-- Scalar divergence $\mathrm{div}\,F = \sum_{j=1}^3 \partial_j F_j$ of a vector field. -/
@[expose] noncomputable def vecDiv (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, partialDeriv j (fun y => F y j) x

theorem vecDiv_def (F : Vec3 → Vec3) (x : Vec3) :
    vecDiv F x = ∑ j : Fin 3, partialDeriv j (fun y => F y j) x := rfl

/-- Pointwise Leibniz identity $\mathrm{div}(\tau \cdot U) = \mathrm{Div}(\tau) \cdot U +
\tau : \nabla_s U$ for a symmetric tensor field $\tau$ and vector field $U$. -/
theorem vecDiv_tensorMulVec_eq (τ : Vec3 → Tensor3) (hτ_symm : ∀ x, (τ x).IsSymm)
    (U : Vec3 → Vec3) (x : Vec3)
    (hτ_diff : ∀ i j, DifferentiableAt ℝ (fun y => τ y i j) x)
    (hU_diff : DifferentiableAt ℝ U x) :
    vecDiv (fun y => tensorMulVec (τ y) (U y)) x =
      inner ℝ (tensorDiv τ x) (U x) + tensorContract (τ x) (symmGrad U x) := by
  unfold vecDiv
  simp only [tensorMulVec_apply]
  have hprod : ∀ j : Fin 3,
      partialDeriv j (fun y => ∑ k : Fin 3, τ y j k * U y k) x =
        ∑ k : Fin 3, (partialDeriv j (fun y => τ y j k) x * U x k +
          τ x j k * partialDeriv j (fun y => U y k) x) := by
    intro j
    have hsum : (fun y => ∑ k : Fin 3, τ y j k * U y k) =
        (∑ k : Fin 3, fun y => τ y j k * U y k) := by
      ext y; simp
    unfold partialDeriv
    rw [hsum, fderiv_sum]
    · simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hUk : DifferentiableAt ℝ (fun y => U y k) x := differentiableAt_vec3_coord hU_diff k
      have hmul := fderiv_mul (hτ_diff j k) hUk
      have hmul_apply := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 j)) hmul
      have hfn_mul : (fun y => τ y j k * U y k) = ((fun y => τ y j k) * (fun y => U y k)) := rfl
      have hmul_simp : fderiv ℝ (fun y => τ y j k * U y k) x (basisVec3 j) =
          τ x j k * fderiv ℝ (fun y => U y k) x (basisVec3 j) +
            U x k * fderiv ℝ (fun y => τ y j k) x (basisVec3 j) := by
        rw [hfn_mul]
        simpa [smul_eq_mul] using hmul_apply
      rw [hmul_simp]
      ring
    · intro k _
      exact (hτ_diff j k).mul (differentiableAt_vec3_coord hU_diff k)
  simp_rw [hprod, Finset.sum_add_distrib]
  congr 1
  · simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      tensorDiv_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hfn : (fun y => τ y j k) = (fun y => τ y k j) :=
      funext fun y => by simpa [Matrix.IsSymm] using congr_fun (congr_fun (hτ_symm y) k) j
    rw [hfn]
    ring
  · simp only [tensorContract, symmGrad_apply]
    have hswap : ∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv j (fun y => U y k) x =
        ∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv k (fun y => U y j) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hkj : τ x k j = τ x j k := by
        simpa [Matrix.IsSymm] using congr_fun (congr_fun (hτ_symm x) j) k
      rw [hkj]
    have htwice : 2 * (∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv j (fun y => U y k) x) =
        2 * (∑ j : Fin 3, ∑ k : Fin 3, τ x j k *
          ((1 / 2 : ℝ) * (partialDeriv k (fun y => U y j) x +
            partialDeriv j (fun y => U y k) x))) := by
      calc 2 * (∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv j (fun y => U y k) x)
          = (∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv k (fun y => U y j) x) +
              (∑ j : Fin 3, ∑ k : Fin 3, τ x j k * partialDeriv j (fun y => U y k) x) := by
            rw [← hswap]; ring
        _ = ∑ j : Fin 3, ∑ k : Fin 3,
              (τ x j k * partialDeriv k (fun y => U y j) x +
               τ x j k * partialDeriv j (fun y => U y k) x) := by
            simp only [← Finset.sum_add_distrib]
        _ = 2 * (∑ j : Fin 3, ∑ k : Fin 3, τ x j k *
              ((1 / 2 : ℝ) * (partialDeriv k (fun y => U y j) x +
                partialDeriv j (fun y => U y k) x))) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    linarith

/-! ### 3. Hooke's Law: Anisotropic and Isotropic Elasticity -/

/-- Linear anisotropic elasticity and compliance tensors $(C, S)$ acting on symmetric rank-2
tensors (Hooke's law, Section 2, lines 134–142). -/
structure ElasticityLaw where
  /-- Rank-4 stiffness tensor $C : \mathcal{S}^2 \to \mathcal{S}^2$. -/
  stiffness : Tensor3 →ₗ[ℝ] Tensor3
  /-- Rank-4 compliance tensor $S : \mathcal{S}^2 \to \mathcal{S}^2$. -/
  compliance : Tensor3 →ₗ[ℝ] Tensor3
  /-- $C$ preserves symmetry of rank-2 tensors. -/
  stiffness_symm : ∀ A, A.IsSymm → (stiffness A).IsSymm
  /-- $S$ preserves symmetry of rank-2 tensors. -/
  compliance_symm : ∀ σ, σ.IsSymm → (compliance σ).IsSymm
  /-- $C \circ S = \mathrm{id}$ on symmetric tensors. -/
  stiffness_compliance : ∀ σ, σ.IsSymm → stiffness (compliance σ) = σ
  /-- $S \circ C = \mathrm{id}$ on symmetric tensors. -/
  compliance_stiffness : ∀ A, A.IsSymm → compliance (stiffness A) = A
  /-- Major symmetry $(C : A) : B = A : (C : B)$ on symmetric tensors. -/
  stiffness_selfAdjoint : ∀ A B, A.IsSymm → B.IsSymm →
    tensorContract (stiffness A) B = tensorContract A (stiffness B)
  /-- Positive coercivity constant $c > 0$. -/
  coercivityConst : ℝ
  /-- Strict positivity of the coercivity constant. -/
  coercivityConst_pos : 0 < coercivityConst
  /-- Strain-energy coercivity $(C : A) : A \ge c (A : A)$ on symmetric tensors. -/
  coercive : ∀ A, A.IsSymm → coercivityConst * tensorContract A A ≤ tensorContract (stiffness A) A

theorem ElasticityLaw.stiffness_eq_zero_iff (C : ElasticityLaw) {A : Tensor3} (hA : A.IsSymm) :
    C.stiffness A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h1 := C.compliance_stiffness A hA
    rw [h, map_zero] at h1
    exact h1.symm
  · rintro rfl
    exact map_zero C.stiffness

/-- Isotropic stiffness tensor $C_{\mathrm{iso}}(E,\nu)(\epsilon) = \frac{E}{1+\nu}
(\epsilon + \frac{\nu}{1-2\nu}(\mathrm{tr}\,\epsilon)\mathbf{I})$ (line 140). -/
noncomputable def isotropicStiffness (E ν : ℝ) : Tensor3 →ₗ[ℝ] Tensor3 where
  toFun ε := (E / (1 + ν)) • (ε + (ν / (1 - 2 * ν) * ε.trace) • (1 : Tensor3))
  map_add' ε₁ ε₂ := by
    simp only [Matrix.trace_add, mul_add, add_smul]
    module
  map_smul' c ε := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    module

/-- Entrywise expansion $C_{ijkl}\epsilon_{kl} = \frac{E}{1+\nu}(\frac{\nu}{1-2\nu}\delta_{ij}
\mathrm{tr}\,\epsilon + \frac{1}{2}(\epsilon_{ij} + \epsilon_{ji}))$ matching line 140. -/
theorem isotropicStiffness_apply_symm (E ν : ℝ) {ε : Tensor3} (hε : ε.IsSymm) (i j : Fin 3) :
    isotropicStiffness E ν ε i j =
      (E / (1 + ν)) * ((ν / (1 - 2 * ν)) * (if i = j then 1 else 0) * ε.trace +
        (1 / 2 : ℝ) * (ε i j + ε j i)) := by
  have hji : ε j i = ε i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hε i) j
  simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hji]
  ring

/-- Isotropic compliance tensor $S_{\mathrm{iso}}(E,\nu)(\sigma) = \frac{1+\nu}{E}\sigma -
\frac{\nu}{E}(\mathrm{tr}\,\sigma)\mathbf{I}$. -/
noncomputable def isotropicCompliance (E ν : ℝ) : Tensor3 →ₗ[ℝ] Tensor3 where
  toFun σ := ((1 + ν) / E) • σ - ((ν / E) * σ.trace) • (1 : Tensor3)
  map_add' σ₁ σ₂ := by
    simp only [Matrix.trace_add, mul_add, add_smul]
    module
  map_smul' c σ := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    module

theorem isotropicStiffness_compliance (E ν : ℝ) (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) (σ : Tensor3) :
    isotropicStiffness E ν (isotropicCompliance E ν σ) = σ := by
  have hν2' : 1 - ν * 2 ≠ 0 := fun h => hν2 (by linarith)
  have htr1 : (1 : Tensor3).trace = 3 := by simp [Matrix.trace]
  have htr : (isotropicCompliance E ν σ).trace = ((1 - 2 * ν) / E) * σ.trace := by
    simp only [isotropicCompliance, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, htr1]
    field_simp [hE]
    ring
  ext i j
  simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, htr]
  simp only [isotropicCompliance, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  field_simp [hE, hν1, hν2, hν2']
  ring

theorem isotropicCompliance_stiffness (E ν : ℝ) (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) (ε : Tensor3) :
    isotropicCompliance E ν (isotropicStiffness E ν ε) = ε := by
  have hν2' : 1 - ν * 2 ≠ 0 := fun h => hν2 (by linarith)
  have htr1 : (1 : Tensor3).trace = 3 := by simp [Matrix.trace]
  have htr : (isotropicStiffness E ν ε).trace = (E / (1 - 2 * ν)) * ε.trace := by
    simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul, htr1]
    field_simp [hν1, hν2, hν2']
    ring
  ext i j
  simp only [isotropicCompliance, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, htr]
  simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  field_simp [hE, hν1, hν2, hν2']
  ring

/-- Complete `ElasticityLaw` structure for an isotropic material with Young's modulus $E > 0$
and Poisson's ratio $-1 < \nu < 1/2$. -/
noncomputable def isotropicElasticityLaw (E ν : ℝ) (hE : 0 < E) (hν_low : -1 < ν)
    (hν_high : ν < 1 / 2) : ElasticityLaw where
  stiffness := isotropicStiffness E ν
  compliance := isotropicCompliance E ν
  stiffness_symm A hA := by
    ext i j
    have hij : A j i = A i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) j
    simp [isotropicStiffness, Matrix.one_apply, hij, eq_comm]
  compliance_symm σ hσ := by
    ext i j
    have hij : σ j i = σ i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hσ i) j
    simp [isotropicCompliance, Matrix.one_apply, hij, eq_comm]
  stiffness_compliance σ _ :=
    isotropicStiffness_compliance E ν hE.ne' (by linarith) (by linarith) σ
  compliance_stiffness A _ :=
    isotropicCompliance_stiffness E ν hE.ne' (by linarith) (by linarith) A
  stiffness_selfAdjoint A B _ _ := by
    have htr_l : ∀ Y : Tensor3, tensorContract (1 : Tensor3) Y = Y.trace := fun Y => by
      simp [tensorContract, Matrix.trace, Matrix.one_apply]
    have htr_r : ∀ X : Tensor3, tensorContract X (1 : Tensor3) = X.trace := fun X => by
      simp [tensorContract, Matrix.trace, Matrix.one_apply]
    simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, tensorContract_smul_left,
      tensorContract_add_left, htr_l]
    rw [tensorContract_comm A (_ • _), tensorContract_smul_left, tensorContract_add_left,
      tensorContract_smul_left, htr_l, tensorContract_comm B A]
    ring
  coercivityConst := min (E / (1 + ν)) (E / (1 - 2 * ν))
  coercivityConst_pos := lt_min (div_pos hE (by linarith)) (div_pos hE (by linarith))
  coercive A _ := by
    have h1ν : 0 < 1 + ν := by linarith
    have h2ν : 0 < 1 - 2 * ν := by linarith
    have h2ν' : 1 - ν * 2 ≠ 0 := fun h => h2ν.ne' (by linarith)
    have htr1 : tensorContract (1 : Tensor3) A = A.trace := by
      simp [tensorContract, Matrix.trace, Matrix.one_apply]
    have hquad : tensorContract (isotropicStiffness E ν A) A =
        (E / (1 + ν)) * tensorContract A A +
          (E * ν / ((1 + ν) * (1 - 2 * ν))) * (A.trace) ^ 2 := by
      simp only [isotropicStiffness, LinearMap.coe_mk, AddHom.coe_mk, tensorContract_smul_left,
        tensorContract_add_left, htr1]
      field_simp [h1ν.ne', h2ν.ne', h2ν']
    have hcs : (A.trace) ^ 2 ≤ 3 * tensorContract A A := by
      simp only [Matrix.trace, Matrix.diag, tensorContract, Fin.sum_univ_three]
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 1 - A 2 2), sq_nonneg (A 0 0 - A 2 2),
        sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 1 0), sq_nonneg (A 1 2),
        sq_nonneg (A 2 0), sq_nonneg (A 2 1)]
    rw [hquad]
    by_cases hν0 : 0 ≤ ν
    · have hmin : min (E / (1 + ν)) (E / (1 - 2 * ν)) ≤ E / (1 + ν) := min_le_left _ _
      have hnonneg : 0 ≤ (E * ν / ((1 + ν) * (1 - 2 * ν))) * (A.trace) ^ 2 := by
        positivity
      have hself := tensorContract_self_nonneg A
      nlinarith
    · push Not at hν0
      have hmin : min (E / (1 + ν)) (E / (1 - 2 * ν)) ≤ E / (1 - 2 * ν) := min_le_right _ _
      have hneg : E * ν / ((1 + ν) * (1 - 2 * ν)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hE hν0) (mul_pos h1ν h2ν)
      have hbound : (E * ν / ((1 + ν) * (1 - 2 * ν))) * (3 * tensorContract A A) ≤
          (E * ν / ((1 + ν) * (1 - 2 * ν))) * (A.trace) ^ 2 :=
        mul_le_mul_of_nonpos_left hcs hneg.le
      have hid : E / (1 + ν) + (E * ν / ((1 + ν) * (1 - 2 * ν))) * 3 = E / (1 - 2 * ν) := by
        field_simp [h1ν.ne', h2ν.ne', h2ν']
        ring
      nlinarith [tensorContract_self_nonneg A]

/-- Identity elasticity law ($C = S = \mathrm{id}$) used for the $L^2$ Helmholtz decomposition in
Section 6 (`\eqref{HelmholtzDecomp}`). -/
def identityElasticityLaw : ElasticityLaw where
  stiffness := LinearMap.id
  compliance := LinearMap.id
  stiffness_symm _ h := h
  compliance_symm _ h := h
  stiffness_compliance _ _ := rfl
  compliance_stiffness _ _ := rfl
  stiffness_selfAdjoint _ _ _ _ := rfl
  coercivityConst := 1
  coercivityConst_pos := zero_lt_one
  coercive A _ := by simp

end Papers.arxiv_2502_14873
