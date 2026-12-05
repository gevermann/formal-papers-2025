module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Core Definitions for Special Relativistic Two-Moment Radiation Transport

This module defines the Minkowski geometry, Lorentz boost tetrad formalism, angular radiation
moments on the unit sphere $\mathbb{S}^2$, the realizable moment cone $\mathcal{R}$, the algebraic
Minerbo closure, and the conserved-to-primitive and implicit collision fixed-point maps from
Hunter, Endeve, Laiu, and Xing (`arXiv:2501.06388`, Sections 2–3).

All four-vectors are stored in contravariant components `Fin 4 → ℝ` with metric signature
$\eta_{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$, and `lowerIdx` lowers indices via $\eta_{\mu\nu}$.
Angular integration $\frac{1}{4\pi}\int_{\mathbb{S}^2}(\cdot)\,d\omega$ uses the canonical uniform
probability measure `TauCeti.Probability.uniformSphereMeasure` on `Metric.sphere (0 : Vec3) 1`.
-/

namespace Papers.arxiv_2501_06388

open scoped RealInnerProductSpace
open MeasureTheory

/-- Three-dimensional Euclidean space for spatial vectors and fluid three-velocities. -/
public abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Contravariant four-vectors in Minkowski spacetime with index `0` time and `1, 2, 3` space. -/
public abbrev Vec4 := Fin 4 → ℝ

/-- The unit two-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ of comoving momentum directions. -/
public noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1

/-- A two-moment pair $(\mathscr{J}, \mathscr{H}^\mu)$ (zeroth scalar moment and first
contravariant four-vector moment). -/
public abbrev MomentPair := ℝ × Vec4

public section
noncomputable section

/-! ### Minkowski Metric and Four-Vector Operations -/

/-- Diagonal entries of the Minkowski metric $\eta_{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$. -/
def minkowskiSign (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

lemma minkowskiSign_def : minkowskiSign = fun μ => if μ = 0 then -1 else 1 := by rfl

@[simp] lemma minkowskiSign_zero : minkowskiSign 0 = -1 := by rfl

@[simp] lemma minkowskiSign_succ (i : Fin 3) : minkowskiSign i.succ = 1 := by
  simp [minkowskiSign]

@[simp] lemma minkowskiSign_sq (μ : Fin 4) : minkowskiSign μ ^ 2 = 1 := by
  fin_cases μ <;> simp [minkowskiSign]

/-- Lower (or equivalently raise) the index of a four-vector with $\eta_{\mu\nu}$. -/
def lowerIdx (a : Vec4) : Vec4 :=
  fun μ => minkowskiSign μ * a μ

lemma lowerIdx_def : lowerIdx = fun a μ => minkowskiSign μ * a μ := by rfl

@[simp] lemma lowerIdx_apply (a : Vec4) (μ : Fin 4) :
    lowerIdx a μ = minkowskiSign μ * a μ := by rfl

lemma lowerIdx_zero (a : Vec4) : lowerIdx a 0 = -a 0 := by
  simp [lowerIdx]

lemma lowerIdx_succ (a : Vec4) (i : Fin 3) : lowerIdx a i.succ = a i.succ := by
  simp [lowerIdx]

@[simp] lemma lowerIdx_lowerIdx (a : Vec4) : lowerIdx (lowerIdx a) = a := by
  ext μ
  fin_cases μ <;> simp [lowerIdx, minkowskiSign]

/-- Construct a four-vector from its temporal component and spatial `Vec3` part. -/
def mkVec4 (t : ℝ) (x : Vec3) : Vec4 :=
  Fin.cons t (fun i => x i)

lemma mkVec4_def : mkVec4 = fun (t : ℝ) (x : Vec3) => Fin.cons t (fun i : Fin 3 => x i) := by
  rfl

@[simp] lemma mkVec4_zero (t : ℝ) (x : Vec3) : mkVec4 t x 0 = t := by rfl

@[simp] lemma mkVec4_succ (t : ℝ) (x : Vec3) (i : Fin 3) : mkVec4 t x i.succ = x i := by rfl

/-- Extract the spatial three-vector part $(a^1, a^2, a^3)$ of a four-vector. -/
def spatialPart (a : Vec4) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 => a i.succ)

lemma spatialPart_def : spatialPart = fun a => WithLp.toLp 2 (fun i : Fin 3 => a i.succ) := by rfl

@[simp] lemma spatialPart_apply (a : Vec4) (i : Fin 3) : spatialPart a i = a i.succ := by rfl

@[simp] lemma spatialPart_mkVec4 (t : ℝ) (x : Vec3) : spatialPart (mkVec4 t x) = x := by
  ext i; rfl

@[simp] lemma mkVec4_spatialPart (a : Vec4) : mkVec4 (a 0) (spatialPart a) = a := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · rfl
  · intro i; rfl

@[simp] lemma spatialPart_zero : spatialPart 0 = 0 := by
  ext i; rfl

@[simp] lemma spatialPart_add (a b : Vec4) :
    spatialPart (a + b) = spatialPart a + spatialPart b := by
  ext i; rfl

@[simp] lemma spatialPart_sub (a b : Vec4) :
    spatialPart (a - b) = spatialPart a - spatialPart b := by
  ext i; rfl

@[simp] lemma spatialPart_smul (c : ℝ) (a : Vec4) :
    spatialPart (c • a) = c • spatialPart a := by
  ext i; rfl

@[simp] lemma mkVec4_add (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    mkVec4 t₁ x₁ + mkVec4 t₂ x₂ = mkVec4 (t₁ + t₂) (x₁ + x₂) := by
  ext μ
  refine Fin.cases rfl (fun i => rfl) μ

@[simp] lemma mkVec4_smul (c t : ℝ) (x : Vec3) :
    c • mkVec4 t x = mkVec4 (c * t) (c • x) := by
  ext μ
  refine Fin.cases rfl (fun i => rfl) μ

/-- Minkowski inner product $\eta_{\mu\nu} a^\mu b^\nu = -a^0 b^0 + \sum_{i=1}^3 a^i b^i$. -/
def minkowskiInner (a b : Vec4) : ℝ :=
  ∑ μ : Fin 4, minkowskiSign μ * a μ * b μ

lemma minkowskiInner_def :
    minkowskiInner = fun a b => ∑ μ : Fin 4, minkowskiSign μ * a μ * b μ := by rfl

lemma minkowskiInner_eq (a b : Vec4) :
    minkowskiInner a b = -a 0 * b 0 + ⟪spatialPart a, spatialPart b⟫ := by
  rw [minkowskiInner, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [minkowskiSign_zero, minkowskiSign_succ, one_mul, neg_mul, one_mul,
    RCLike.inner_apply, conj_trivial, spatialPart_apply]
  refine congrArg (-(a 0 * b 0) + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

lemma minkowskiInner_comm (a b : Vec4) : minkowskiInner a b = minkowskiInner b a := by
  simp only [minkowskiInner]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

@[simp] lemma minkowskiInner_zero_left (b : Vec4) : minkowskiInner 0 b = 0 := by
  simp [minkowskiInner]

@[simp] lemma minkowskiInner_zero_right (a : Vec4) : minkowskiInner a 0 = 0 := by
  simp [minkowskiInner]

lemma minkowskiInner_add_left (a₁ a₂ b : Vec4) :
    minkowskiInner (a₁ + a₂) b = minkowskiInner a₁ b + minkowskiInner a₂ b := by
  simp only [minkowskiInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => by ring

lemma minkowskiInner_add_right (a b₁ b₂ : Vec4) :
    minkowskiInner a (b₁ + b₂) = minkowskiInner a b₁ + minkowskiInner a b₂ := by
  rw [minkowskiInner_comm, minkowskiInner_add_left, minkowskiInner_comm, minkowskiInner_comm b₂]

lemma minkowskiInner_smul_left (c : ℝ) (a b : Vec4) :
    minkowskiInner (c • a) b = c * minkowskiInner a b := by
  simp only [minkowskiInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by ring

lemma minkowskiInner_smul_right (c : ℝ) (a b : Vec4) :
    minkowskiInner a (c • b) = c * minkowskiInner a b := by
  rw [minkowskiInner_comm, minkowskiInner_smul_left, minkowskiInner_comm]

/-- Minkowski squared norm $\eta_{\mu\nu} a^\mu a^\nu = -(a^0)^2 + \|a_{\mathrm{sp}}\|_2^2$. -/
def minkowskiNormSq (a : Vec4) : ℝ :=
  minkowskiInner a a

lemma minkowskiNormSq_def : minkowskiNormSq = fun a => minkowskiInner a a := by rfl

lemma minkowskiNormSq_eq (a : Vec4) :
    minkowskiNormSq a = -(a 0) ^ 2 + ‖spatialPart a‖ ^ 2 := by
  rw [minkowskiNormSq, minkowskiInner_eq, real_inner_self_eq_norm_sq]
  ring

@[simp] lemma minkowskiNormSq_zero : minkowskiNormSq 0 = 0 := by
  simp [minkowskiNormSq]

@[simp] lemma minkowskiNormSq_smul (c : ℝ) (a : Vec4) :
    minkowskiNormSq (c • a) = c ^ 2 * minkowskiNormSq a := by
  rw [minkowskiNormSq, minkowskiInner_smul_left, minkowskiInner_smul_right, ← minkowskiNormSq]
  ring

@[simp] lemma minkowskiNormSq_lowerIdx (a : Vec4) :
    minkowskiNormSq (lowerIdx a) = minkowskiNormSq a := by
  rw [minkowskiNormSq_eq, minkowskiNormSq_eq, lowerIdx_zero, neg_sq]
  have hsp : spatialPart (lowerIdx a) = spatialPart a := by
    ext i; simp [spatialPart, lowerIdx]
  rw [hsp]

/-! ### Fluid Four-Velocity, Lorentz Factor, Projectors, and Tetrad Boost -/

/-- Eulerian observer four-velocity $n^\mu = (1, 0, 0, 0)$ (Eq. 264). -/
def nFourVec : Vec4 := mkVec4 1 0

lemma nFourVec_def : nFourVec = mkVec4 1 0 := by rfl

@[simp] lemma nFourVec_zero : nFourVec 0 = 1 := by rfl

@[simp] lemma nFourVec_succ (i : Fin 3) : nFourVec i.succ = 0 := by rfl

@[simp] lemma spatialPart_nFourVec : spatialPart nFourVec = 0 :=
  spatialPart_mkVec4 1 0

@[simp] lemma minkowskiNormSq_nFourVec : minkowskiNormSq nFourVec = -1 := by
  simp [minkowskiNormSq_eq]

/-- Four-vector embedding $v^\mu = (0, v^1, v^2, v^3)$ of the fluid three-velocity. -/
def vFourVec (v : Vec3) : Vec4 := mkVec4 0 v

lemma vFourVec_def : vFourVec = fun v => mkVec4 0 v := by rfl

@[simp] lemma vFourVec_zero (v : Vec3) : vFourVec v 0 = 0 := by rfl

@[simp] lemma vFourVec_succ (v : Vec3) (i : Fin 3) : vFourVec v i.succ = v i := by rfl

@[simp] lemma spatialPart_vFourVec (v : Vec3) : spatialPart (vFourVec v) = v :=
  spatialPart_mkVec4 0 v

lemma minkowskiInner_nFourVec_vFourVec (v : Vec3) :
    minkowskiInner nFourVec (vFourVec v) = 0 := by
  simp [minkowskiInner_eq]

/-- Lorentz factor $W = (1 - \|v\|_2^2)^{-1/2}$ (Eq. 274). -/
def lorentzW (v : Vec3) : ℝ :=
  (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹

lemma lorentzW_def : lorentzW = fun v => (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ := by rfl

lemma one_sub_norm_sq_pos {v : Vec3} (hv : ‖v‖ < 1) : 0 < 1 - ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith

lemma lorentzW_pos {v : Vec3} (hv : ‖v‖ < 1) : 0 < lorentzW v := by
  rw [lorentzW]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_norm_sq_pos hv))

lemma lorentzW_sq {v : Vec3} (hv : ‖v‖ < 1) : lorentzW v ^ 2 = (1 - ‖v‖ ^ 2)⁻¹ := by
  rw [lorentzW, inv_pow, Real.sq_sqrt (le_of_lt (one_sub_norm_sq_pos hv))]

lemma lorentzW_sq_mul_one_sub {v : Vec3} (hv : ‖v‖ < 1) :
    lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := by
  rw [lorentzW_sq hv]
  exact inv_mul_cancel₀ (ne_of_gt (one_sub_norm_sq_pos hv))

lemma one_le_lorentzW {v : Vec3} (hv : ‖v‖ < 1) : 1 ≤ lorentzW v := by
  rw [lorentzW]
  have hpos : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.mpr (one_sub_norm_sq_pos hv)
  have hle : Real.sqrt (1 - ‖v‖ ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - ‖v‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])
      _ = 1 := Real.sqrt_one
  exact (one_le_inv₀ hpos).mpr hle

lemma lorentzW_sq_sub_one {v : Vec3} (hv : ‖v‖ < 1) :
    lorentzW v ^ 2 - 1 = lorentzW v ^ 2 * ‖v‖ ^ 2 := by
  have h := lorentzW_sq_mul_one_sub hv
  linarith

lemma lorentzW_zero : lorentzW 0 = 1 := by
  simp [lorentzW]

/-- Fluid four-velocity $u^\mu = W (1, v^1, v^2, v^3)$ (Eq. 259). -/
def uFourVec (v : Vec3) : Vec4 :=
  lorentzW v • mkVec4 1 v

lemma uFourVec_def : uFourVec = fun v => lorentzW v • mkVec4 1 v := by rfl

@[simp] lemma uFourVec_zero (v : Vec3) : uFourVec v 0 = lorentzW v := by
  simp [uFourVec]

@[simp] lemma uFourVec_succ (v : Vec3) (i : Fin 3) : uFourVec v i.succ = lorentzW v * v i := by
  simp [uFourVec]

@[simp] lemma spatialPart_uFourVec (v : Vec3) : spatialPart (uFourVec v) = lorentzW v • v := by
  simp [uFourVec]

lemma minkowskiNormSq_uFourVec {v : Vec3} (hv : ‖v‖ < 1) :
    minkowskiNormSq (uFourVec v) = -1 := by
  rw [minkowskiNormSq_eq, uFourVec_zero, spatialPart_uFourVec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (lorentzW_pos hv), mul_pow]
  have h := lorentzW_sq_mul_one_sub hv
  linarith

/-- Spatial projector orthogonal to $n^\mu$: $\gamma^\mu_{\ \nu} = \delta^\mu_\nu + n^\mu n_\nu$
(Eq. 287). -/
def eulerianProj : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then 1 else 0) + nFourVec μ * lowerIdx nFourVec ν

lemma eulerianProj_def :
    eulerianProj =
      Matrix.of fun μ ν => (if μ = ν then 1 else 0) + nFourVec μ * lowerIdx nFourVec ν := by rfl

@[simp] lemma eulerianProj_apply (μ ν : Fin 4) :
    eulerianProj μ ν = (if μ = ν then 1 else 0) + nFourVec μ * lowerIdx nFourVec ν := by rfl

/-- Spatial projector orthogonal to $u^\mu$: $h^\mu_{\ \nu} = \delta^\mu_\nu + u^\mu u_\nu$
(Eq. 289). -/
def lagrangianProj (v : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then 1 else 0) + uFourVec v μ * lowerIdx (uFourVec v) ν

lemma lagrangianProj_def :
    lagrangianProj = fun v =>
      Matrix.of fun μ ν =>
        (if μ = ν then 1 else 0) + uFourVec v μ * lowerIdx (uFourVec v) ν := by rfl

@[simp] lemma lagrangianProj_apply (v : Vec3) (μ ν : Fin 4) :
    lagrangianProj v μ ν =
      (if μ = ν then 1 else 0) + uFourVec v μ * lowerIdx (uFourVec v) ν := by rfl

/-- Contravariant Lagrangian projector $h^{\mu\nu} = \eta^{\mu\nu} + u^\mu u^\nu$. -/
def lagrangianProjContra (v : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then minkowskiSign μ else 0) + uFourVec v μ * uFourVec v ν

lemma lagrangianProjContra_def :
    lagrangianProjContra = fun v =>
      Matrix.of fun μ ν =>
        (if μ = ν then minkowskiSign μ else 0) + uFourVec v μ * uFourVec v ν := by rfl

@[simp] lemma lagrangianProjContra_apply (v : Vec3) (μ ν : Fin 4) :
    lagrangianProjContra v μ ν =
      (if μ = ν then minkowskiSign μ else 0) + uFourVec v μ * uFourVec v ν := by rfl

/-- Lorentz boost tetrad matrix $\mathcal{L}^\mu_{\ \hat{\mu}}$ from the orthonormal comoving frame
to the Eulerian coordinate frame (Eq. 574), written in the singularity-free form
$\delta^i_{\hat\imath} + \frac{W^2}{W+1} v^i v_{\hat\imath}$ (identical to
$\delta^i_{\hat\imath} + \frac{W-1}{v^2} v^i v_{\hat\imath}$ for $v \neq 0$). -/
def lorentzBoost (v : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    Fin.cases
      (Fin.cases (lorentzW v) (fun j => lorentzW v * v j) ν)
      (fun i => Fin.cases (lorentzW v * v i)
        (fun j => (if i = j then (1 : ℝ) else 0) +
          lorentzW v ^ 2 / (lorentzW v + 1) * v i * v j) ν)
      μ

lemma lorentzBoost_def :
    lorentzBoost = fun v =>
      Matrix.of fun μ ν =>
        Fin.cases
          (Fin.cases (lorentzW v) (fun j => lorentzW v * v j) ν)
          (fun i => Fin.cases (lorentzW v * v i)
            (fun j => (if i = j then (1 : ℝ) else 0) +
              lorentzW v ^ 2 / (lorentzW v + 1) * v i * v j) ν)
          μ := by rfl

@[simp] lemma lorentzBoost_zero_zero (v : Vec3) : lorentzBoost v 0 0 = lorentzW v := by rfl

@[simp] lemma lorentzBoost_zero_succ (v : Vec3) (j : Fin 3) :
    lorentzBoost v 0 j.succ = lorentzW v * v j := by rfl

@[simp] lemma lorentzBoost_succ_zero (v : Vec3) (i : Fin 3) :
    lorentzBoost v i.succ 0 = lorentzW v * v i := by rfl

@[simp] lemma lorentzBoost_succ_succ (v : Vec3) (i j : Fin 3) :
    lorentzBoost v i.succ j.succ =
      (if i = j then (1 : ℝ) else 0) + lorentzW v ^ 2 / (lorentzW v + 1) * v i * v j := by rfl

/-- Inverse Lorentz boost $\mathcal{L}^{\hat{\mu}}_{\ \mu} = \mathcal{L}(-v)$. -/
def lorentzBoostInv (v : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  lorentzBoost (-v)

lemma lorentzBoostInv_def : lorentzBoostInv = fun v => lorentzBoost (-v) := by rfl

lemma lorentzBoost_mulVec_zero (v : Vec3) (a : Vec4) :
    (lorentzBoost v).mulVec a 0 = lorentzW v * (a 0 + ⟪v, spatialPart a⟫) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [lorentzBoost_zero_zero, lorentzBoost_zero_succ, RCLike.inner_apply,
    conj_trivial, spatialPart_apply]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma lorentzBoost_mulVec_succ (v : Vec3) (a : Vec4) (i : Fin 3) :
    (lorentzBoost v).mulVec a i.succ =
      lorentzW v * v i * a 0 + a i.succ +
        lorentzW v ^ 2 / (lorentzW v + 1) * ⟪v, spatialPart a⟫ * v i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [lorentzBoost_succ_zero, lorentzBoost_succ_succ, RCLike.inner_apply,
    conj_trivial, spatialPart_apply]
  have hsum :
      ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) +
            lorentzW v ^ 2 / (lorentzW v + 1) * v i * v j) * a j.succ =
        a i.succ +
          lorentzW v ^ 2 / (lorentzW v + 1) * (∑ j : Fin 3, a j.succ * v j) * v i := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

lemma minkowskiInner_lorentzBoost {v : Vec3} (hv : ‖v‖ < 1) (a b : Vec4) :
    minkowskiInner ((lorentzBoost v).mulVec a) ((lorentzBoost v).mulVec b) =
      minkowskiInner a b := by
  set W := lorentzW v
  have hWpos : 0 < W := lorentzW_pos hv
  have hWp : W + 1 ≠ 0 := by linarith
  have hWsq : W ^ 2 * ‖v‖ ^ 2 = W ^ 2 - 1 := (lorentzW_sq_sub_one hv).symm
  have hvn : ∑ i : Fin 3, v i * v i = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  have hsp :
      ⟪spatialPart ((lorentzBoost v).mulVec a), spatialPart ((lorentzBoost v).mulVec b)⟫ =
        ∑ i : Fin 3,
          (W * v i * a 0 + a i.succ + W ^ 2 / (W + 1) * ⟪v, spatialPart a⟫ * v i) *
          (W * v i * b 0 + b i.succ + W ^ 2 / (W + 1) * ⟪v, spatialPart b⟫ * v i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply, lorentzBoost_mulVec_succ]
    ring
  rw [minkowskiInner_eq, lorentzBoost_mulVec_zero, lorentzBoost_mulVec_zero, hsp,
    minkowskiInner_eq]
  set va := ⟪v, spatialPart a⟫
  set vb := ⟪v, spatialPart b⟫
  set ab := ⟪spatialPart a, spatialPart b⟫
  have hva : ∑ i : Fin 3, v i * a i.succ = va := by
    dsimp only [va]; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply]; ring
  have hvb : ∑ i : Fin 3, v i * b i.succ = vb := by
    dsimp only [vb]; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply]; ring
  have hab : ∑ i : Fin 3, a i.succ * b i.succ = ab := by
    dsimp only [ab]; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply]; ring
  set ca := W * a 0 + W ^ 2 / (W + 1) * va
  set cb := W * b 0 + W ^ 2 / (W + 1) * vb
  have hexpand :
      ∑ i : Fin 3,
          (W * v i * a 0 + a i.succ + W ^ 2 / (W + 1) * va * v i) *
          (W * v i * b 0 + b i.succ + W ^ 2 / (W + 1) * vb * v i) =
        ca * cb * ‖v‖ ^ 2 + ca * vb + cb * va + ab := by
    have hterm : ∀ i : Fin 3,
        (W * v i * a 0 + a i.succ + W ^ 2 / (W + 1) * va * v i) *
        (W * v i * b 0 + b i.succ + W ^ 2 / (W + 1) * vb * v i) =
          ca * cb * (v i * v i) + ca * (v i * b i.succ) +
          cb * (v i * a i.succ) + a i.succ * b i.succ := fun i => by
      simp only [ca, cb]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hvn, hvb, hva, hab]
  rw [hexpand]
  have hkey :
      -(W * (a 0 + va)) * (W * (b 0 + vb)) + (ca * cb * ‖v‖ ^ 2 + ca * vb + cb * va + ab) -
        (-a 0 * b 0 + ab) = 0 := by
    simp only [ca, cb]
    have h1 : W ^ 2 * ‖v‖ ^ 2 = (W - 1) * (W + 1) := by linarith
    field_simp [hWp]
    linear_combination
      (a 0 * b 0 * (W + 1) ^ 2 + (a 0 * vb + b 0 * va) * W * (W + 1) + va * vb * W ^ 2) * hWsq
  linarith

lemma minkowskiNormSq_lorentzBoost {v : Vec3} (hv : ‖v‖ < 1) (a : Vec4) :
    minkowskiNormSq ((lorentzBoost v).mulVec a) = minkowskiNormSq a :=
  minkowskiInner_lorentzBoost hv a a

lemma lorentzBoost_mulVec_inv {v : Vec3} (hv : ‖v‖ < 1) (a : Vec4) :
    (lorentzBoost v).mulVec ((lorentzBoostInv v).mulVec a) = a := by
  have hnegW : lorentzW (-v) = lorentzW v := by simp [lorentzW]
  set W := lorentzW v
  have hWp : W + 1 ≠ 0 := by linarith [lorentzW_pos hv]
  have hWsq : W ^ 2 * ‖v‖ ^ 2 = W ^ 2 - 1 := (lorentzW_sq_sub_one hv).symm
  have hvn : ∑ i : Fin 3, v i * v i = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  have hva : ∑ i : Fin 3, v i * a i.succ = ⟪v, spatialPart a⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply]; ring
  set b := (lorentzBoostInv v).mulVec a
  have hb0 : b 0 = W * (a 0 - ⟪v, spatialPart a⟫) := by
    simp only [b, lorentzBoostInv, lorentzBoost_mulVec_zero, hnegW, inner_neg_left]
    ring
  have hbi : ∀ i : Fin 3,
      b i.succ = -W * v i * a 0 + a i.succ + W ^ 2 / (W + 1) * ⟪v, spatialPart a⟫ * v i := by
    intro i
    simp only [b, lorentzBoostInv, lorentzBoost_mulVec_succ, hnegW, PiLp.neg_apply,
      inner_neg_left]
    ring
  have hvb : ⟪v, spatialPart b⟫ =
      -W * ‖v‖ ^ 2 * a 0 + (1 + W ^ 2 / (W + 1) * ‖v‖ ^ 2) * ⟪v, spatialPart a⟫ := by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin 3,
        b i.succ * v i =
          (-W * a 0 + W ^ 2 / (W + 1) * ⟪v, spatialPart a⟫) * (v i * v i) +
            v i * a i.succ := fun i => by
      rw [hbi i]; ring
    simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hvn, hva]
    ring
  ext μ
  refine Fin.cases ?_ ?_ μ
  · rw [lorentzBoost_mulVec_zero, hb0, hvb]
    have hgoal :
        W * (W * (a 0 - ⟪v, spatialPart a⟫) +
          (-W * ‖v‖ ^ 2 * a 0 + (1 + W ^ 2 / (W + 1) * ‖v‖ ^ 2) * ⟪v, spatialPart a⟫)) -
          a 0 = 0 := by
      field_simp [hWp]
      linear_combination (-(W + 1) * a 0 + W * ⟪v, spatialPart a⟫) * hWsq
    linarith
  · intro i
    rw [lorentzBoost_mulVec_succ, hb0, hbi i, hvb]
    have hgoal :
        W * v i * (W * (a 0 - ⟪v, spatialPart a⟫)) +
          (-W * v i * a 0 + a i.succ + W ^ 2 / (W + 1) * ⟪v, spatialPart a⟫ * v i) +
          W ^ 2 / (W + 1) *
            (-W * ‖v‖ ^ 2 * a 0 + (1 + W ^ 2 / (W + 1) * ‖v‖ ^ 2) * ⟪v, spatialPart a⟫) *
            v i - a i.succ = 0 := by
      field_simp [hWp]
      linear_combination
        v i * (-(W + 1) * W * a 0 + W ^ 2 * ⟪v, spatialPart a⟫) * hWsq
    linarith

lemma lorentzBoostInv_mulVec_self {v : Vec3} (hv : ‖v‖ < 1) (a : Vec4) :
    (lorentzBoostInv v).mulVec ((lorentzBoost v).mulVec a) = a := by
  have hneg : ‖-v‖ < 1 := by simpa using hv
  have h := lorentzBoost_mulVec_inv hneg a
  simpa [lorentzBoostInv] using h

lemma lorentzBoost_mulVec_nFourVec (v : Vec3) :
    (lorentzBoost v).mulVec nFourVec = uFourVec v := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [lorentzBoost_mulVec_zero]
  · intro i; simp [lorentzBoost_mulVec_succ]

/-! ### Momentum-Space Directions and Energies on $\mathbb{S}^2$ -/

/-- Normalized uniform spherical probability measure $\frac{1}{4\pi}\,d\omega$ on $\mathbb{S}^2$. -/
def sphereMeasure : Measure Sphere2 :=
  TauCeti.Probability.uniformSphereMeasure Vec3

lemma sphereMeasure_def :
    sphereMeasure = TauCeti.Probability.uniformSphereMeasure Vec3 := by rfl

lemma isProbabilityMeasure_sphereMeasure : IsProbabilityMeasure sphereMeasure := by
  rw [sphereMeasure_def]
  infer_instance

/-- Unit direction four-vector $\ell^{\hat{\mu}} = (0, \omega)$ in the orthonormal comoving frame
(Eq. 558). -/
def comovingDir (ω : Sphere2) : Vec4 :=
  mkVec4 0 (ω : Vec3)

lemma comovingDir_def : comovingDir = fun (ω : Sphere2) => mkVec4 0 (ω : Vec3) := by rfl

@[simp] lemma comovingDir_zero (ω : Sphere2) : comovingDir ω 0 = 0 := by rfl

@[simp] lemma comovingDir_succ (ω : Sphere2) (i : Fin 3) :
    comovingDir ω i.succ = (ω : Vec3) i := by rfl

@[simp] lemma spatialPart_comovingDir (ω : Sphere2) : spatialPart (comovingDir ω) = (ω : Vec3) :=
  spatialPart_mkVec4 0 (ω : Vec3)

lemma norm_sphere2 (ω : Sphere2) : ‖(ω : Vec3)‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp ω.2

@[simp] lemma minkowskiNormSq_comovingDir (ω : Sphere2) :
    minkowskiNormSq (comovingDir ω) = 1 := by
  simp [minkowskiNormSq_eq]

/-- Unit spacelike four-vector $\ell^\mu = \mathcal{L}^\mu_{\ \hat{\mu}} \ell^{\hat{\mu}}$ in the
Eulerian coordinate basis (Eq. 593). -/
def lagrangianDir (v : Vec3) (ω : Sphere2) : Vec4 :=
  (lorentzBoost v).mulVec (comovingDir ω)

lemma lagrangianDir_def :
    lagrangianDir = fun v ω => (lorentzBoost v).mulVec (comovingDir ω) := by rfl

lemma lagrangianDir_zero (v : Vec3) (ω : Sphere2) :
    lagrangianDir v ω 0 = lorentzW v * ⟪v, (ω : Vec3)⟫ := by
  simp [lagrangianDir, lorentzBoost_mulVec_zero]

lemma lagrangianDir_succ (v : Vec3) (ω : Sphere2) (i : Fin 3) :
    lagrangianDir v ω i.succ =
      (ω : Vec3) i + lorentzW v ^ 2 / (lorentzW v + 1) * ⟪v, (ω : Vec3)⟫ * v i := by
  simp [lagrangianDir, lorentzBoost_mulVec_succ]

lemma minkowskiNormSq_lagrangianDir {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    minkowskiNormSq (lagrangianDir v ω) = 1 := by
  rw [lagrangianDir, minkowskiNormSq_lorentzBoost hv, minkowskiNormSq_comovingDir]

lemma minkowskiInner_uFourVec_lagrangianDir {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    minkowskiInner (uFourVec v) (lagrangianDir v ω) = 0 := by
  rw [← lorentzBoost_mulVec_nFourVec v, lagrangianDir, minkowskiInner_lorentzBoost hv]
  simp [minkowskiInner_eq]

lemma inner_v_spatialPart_lagrangianDir {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    ⟪v, spatialPart (lagrangianDir v ω)⟫ = lagrangianDir v ω 0 := by
  have h := minkowskiInner_uFourVec_lagrangianDir hv ω
  rw [minkowskiInner_eq, uFourVec_zero, spatialPart_uFourVec, inner_smul_left] at h
  simp only [conj_trivial] at h
  have hW : 0 < lorentzW v := lorentzW_pos hv
  nlinarith

lemma lagrangianDir_zero_abs_le {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    |lagrangianDir v ω 0| ≤ lorentzW v * ‖v‖ := by
  rw [lagrangianDir_zero, abs_mul, abs_of_pos (lorentzW_pos hv)]
  have hcs := abs_real_inner_le_norm v (ω : Vec3)
  rw [norm_sphere2, mul_one] at hcs
  exact mul_le_mul_of_nonneg_left hcs (le_of_lt (lorentzW_pos hv))

/-- Particle energy $E = \varepsilon(W + v_\mu \ell^\mu) = \varepsilon W(1+\langle v,\omega\rangle)$
measured by an Eulerian observer (Eq. 314). -/
def eulerianEnergy (v : Vec3) (ε : ℝ) (ω : Sphere2) : ℝ :=
  ε * (lorentzW v + lagrangianDir v ω 0)

lemma eulerianEnergy_def :
    eulerianEnergy = fun v ε ω => ε * (lorentzW v + lagrangianDir v ω 0) := by rfl

lemma eulerianEnergy_eq (v : Vec3) (ε : ℝ) (ω : Sphere2) :
    eulerianEnergy v ε ω = ε * lorentzW v * (1 + ⟪v, (ω : Vec3)⟫) := by
  rw [eulerianEnergy, lagrangianDir_zero]
  ring

lemma eulerianEnergy_div_eps_bounds {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    lorentzW v * (1 - ‖v‖) ≤ lorentzW v + lagrangianDir v ω 0 ∧
      lorentzW v + lagrangianDir v ω 0 ≤ lorentzW v * (1 + ‖v‖) := by
  have h := abs_le.mp (lagrangianDir_zero_abs_le hv ω)
  constructor <;> linarith

lemma eulerianEnergy_pos {v : Vec3} (hv : ‖v‖ < 1) {ε : ℝ} (hε : 0 < ε) (ω : Sphere2) :
    0 < eulerianEnergy v ε ω := by
  rw [eulerianEnergy]
  have hlb := (eulerianEnergy_div_eps_bounds hv ω).1
  have hpos : 0 < lorentzW v * (1 - ‖v‖) := mul_pos (lorentzW_pos hv) (by linarith)
  exact mul_pos hε (lt_of_lt_of_le hpos hlb)

/-- Particle four-momentum $p^\mu = \varepsilon(u^\mu + \ell^\mu)$ (Eq. 278). -/
def fourMomentum (v : Vec3) (ε : ℝ) (ω : Sphere2) : Vec4 :=
  ε • (uFourVec v + lagrangianDir v ω)

lemma fourMomentum_def :
    fourMomentum = fun v ε ω => ε • (uFourVec v + lagrangianDir v ω) := by rfl

lemma fourMomentum_zero (v : Vec3) (ε : ℝ) (ω : Sphere2) :
    fourMomentum v ε ω 0 = eulerianEnergy v ε ω := by
  simp [fourMomentum, eulerianEnergy]

/-- Unit spatial direction $L^\mu = \gamma^\mu_{\ \nu} p^\nu / E$ in the Eulerian frame
(Eq. 316). -/
def eulerianDir (v : Vec3) (ω : Sphere2) : Vec4 :=
  mkVec4 0 ((lorentzW v + lagrangianDir v ω 0)⁻¹ •
    (spatialPart (lagrangianDir v ω) + lorentzW v • v))

lemma eulerianDir_def :
    eulerianDir = fun v ω =>
      mkVec4 0 ((lorentzW v + lagrangianDir v ω 0)⁻¹ •
        (spatialPart (lagrangianDir v ω) + lorentzW v • v)) := by rfl

@[simp] lemma eulerianDir_zero (v : Vec3) (ω : Sphere2) : eulerianDir v ω 0 = 0 := by rfl

lemma eulerianDir_succ (v : Vec3) (ω : Sphere2) (i : Fin 3) :
    eulerianDir v ω i.succ =
      (lagrangianDir v ω i.succ + lorentzW v * v i) / (lorentzW v + lagrangianDir v ω 0) := by
  simp [eulerianDir, div_eq_inv_mul]; ring

lemma norm_spatialPart_eulerianDir {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    ‖spatialPart (eulerianDir v ω)‖ = 1 := by
  have hden : 0 < lorentzW v + lagrangianDir v ω 0 :=
    lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith)) (eulerianEnergy_div_eps_bounds hv ω).1
  have hl : ‖spatialPart (lagrangianDir v ω)‖ ^ 2 = 1 + (lagrangianDir v ω 0) ^ 2 := by
    have h := minkowskiNormSq_lagrangianDir hv ω
    rw [minkowskiNormSq_eq] at h
    linarith
  have hvl : ⟪spatialPart (lagrangianDir v ω), v⟫ = lagrangianDir v ω 0 := by
    rw [real_inner_comm]
    exact inner_v_spatialPart_lagrangianDir hv ω
  have hsq :
      ‖spatialPart (lagrangianDir v ω) + lorentzW v • v‖ ^ 2 =
        (lorentzW v + lagrangianDir v ω 0) ^ 2 := by
    rw [norm_add_sq_real, hl, inner_smul_right, hvl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lorentzW_pos hv), mul_pow, ← lorentzW_sq_sub_one hv]
    ring
  rw [eulerianDir, spatialPart_mkVec4, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
  have hnorm : ‖spatialPart (lagrangianDir v ω) + lorentzW v • v‖ =
      lorentzW v + lagrangianDir v ω 0 := by
    nlinarith [norm_nonneg (spatialPart (lagrangianDir v ω) + lorentzW v • v)]
  rw [hnorm, inv_mul_cancel₀ (ne_of_gt hden)]

lemma minkowskiNormSq_eulerianDir {v : Vec3} (hv : ‖v‖ < 1) (ω : Sphere2) :
    minkowskiNormSq (eulerianDir v ω) = 1 := by
  rw [minkowskiNormSq_eq, eulerianDir_zero, norm_spatialPart_eulerianDir hv ω]
  norm_num

lemma fourMomentum_eq_eulerian {v : Vec3} (hv : ‖v‖ < 1) (ε : ℝ) (ω : Sphere2) :
    fourMomentum v ε ω = eulerianEnergy v ε ω • (nFourVec + eulerianDir v ω) := by
  have hden : lorentzW v + lagrangianDir v ω 0 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith))
      (eulerianEnergy_div_eps_bounds hv ω).1)
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [fourMomentum, eulerianEnergy]
  · intro i
    simp only [fourMomentum, Pi.smul_apply, Pi.add_apply, smul_eq_mul, uFourVec_succ,
      eulerianEnergy, nFourVec_succ, zero_add, eulerianDir_succ]
    field_simp [hden]
    ring

/-! ### Realizable Distributions and Realizable Moment Cone $\mathcal{R}$ -/

/-- Set $\mathfrak{R}$ of integrable nonnegative distribution functions on $\mathbb{S}^2$ with
strictly positive zeroth angular moment (Eq. 613). -/
def IsRealizableDist (f : Sphere2 → ℝ) : Prop :=
  Integrable f sphereMeasure ∧ (∀ ω : Sphere2, 0 ≤ f ω) ∧ 0 < ∫ ω : Sphere2, f ω ∂sphereMeasure

lemma isRealizableDist_def :
    IsRealizableDist = fun f =>
      Integrable f sphereMeasure ∧ (∀ ω : Sphere2, 0 ≤ f ω) ∧
        0 < ∫ ω : Sphere2, f ω ∂sphereMeasure := by rfl

/-- Realizability gap $\gamma(\mathscr{M}) = \mathscr{J} - \sqrt{\mathscr{H}_\mu \mathscr{H}^\mu}$
(Eq. 629). -/
def realizabilityGap (M : MomentPair) : ℝ :=
  M.1 - Real.sqrt (minkowskiNormSq M.2)

lemma realizabilityGap_def :
    realizabilityGap = fun M => M.1 - Real.sqrt (minkowskiNormSq M.2) := by rfl

/-- Realizable moment cone $\mathcal{R} = \{\mathscr{M} = (\mathscr{J}, \mathscr{H}^\mu) \mid
\mathscr{J} > 0,\ \mathscr{H}_\mu\mathscr{H}^\mu \ge 0,\ \gamma(\mathscr{M}) \ge 0\}$
(Eq. 626). -/
def IsRealizable (M : MomentPair) : Prop :=
  0 < M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ Real.sqrt (minkowskiNormSq M.2) ≤ M.1

lemma isRealizable_def :
    IsRealizable = fun M =>
      0 < M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ Real.sqrt (minkowskiNormSq M.2) ≤ M.1 := by rfl

lemma isRealizable_iff_gap {M : MomentPair} :
    IsRealizable M ↔ 0 < M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ 0 ≤ realizabilityGap M := by
  simp only [IsRealizable, realizabilityGap, sub_nonneg]

lemma isRealizable_iff_sq {M : MomentPair} :
    IsRealizable M ↔ 0 < M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ minkowskiNormSq M.2 ≤ M.1 ^ 2 := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
  · have := mul_self_le_mul_self (Real.sqrt_nonneg _) h3
    rwa [Real.mul_self_sqrt h2, ← sq] at this
  · rw [← Real.sqrt_sq (le_of_lt h1)]
    exact Real.sqrt_le_sqrt h3

/-- Closed realizable cone $\overline{\mathcal{R}}$ allowing the zero state $(0, 0)$. -/
def IsClosureRealizable (M : MomentPair) : Prop :=
  0 ≤ M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ Real.sqrt (minkowskiNormSq M.2) ≤ M.1

lemma isClosureRealizable_def :
    IsClosureRealizable = fun M =>
      0 ≤ M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ Real.sqrt (minkowskiNormSq M.2) ≤ M.1 := by rfl

lemma IsRealizable.toClosure {M : MomentPair} (hM : IsRealizable M) : IsClosureRealizable M :=
  ⟨le_of_lt hM.1, hM.2.1, hM.2.2⟩

lemma isClosureRealizable_zero : IsClosureRealizable (0 : MomentPair) := by
  simp [IsClosureRealizable]

/-- Frame predicate for Eulerian (or orthonormal comoving) moments: $\mathscr{H}^0 = 0$. -/
def IsEulerianMoment (M : MomentPair) : Prop :=
  M.2 0 = 0

lemma isEulerianMoment_def : IsEulerianMoment = fun M => M.2 0 = 0 := by rfl

lemma minkowskiNormSq_of_isEulerianMoment {M : MomentPair} (h : IsEulerianMoment M) :
    minkowskiNormSq M.2 = ‖spatialPart M.2‖ ^ 2 := by
  rw [minkowskiNormSq_eq, h]
  ring

lemma isRealizable_eulerian_iff {M : MomentPair} (h : IsEulerianMoment M) :
    IsRealizable M ↔ 0 < M.1 ∧ ‖spatialPart M.2‖ ≤ M.1 := by
  rw [IsRealizable, minkowskiNormSq_of_isEulerianMoment h, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, sq_nonneg _, h3⟩⟩

/-- Frame predicate for Lagrangian (comoving-orthogonal) moments: $u_\mu \mathscr{H}^\mu = 0$. -/
def IsLagrangianMoment (v : Vec3) (M : MomentPair) : Prop :=
  minkowskiInner (uFourVec v) M.2 = 0

lemma isLagrangianMoment_def :
    IsLagrangianMoment = fun v M => minkowskiInner (uFourVec v) M.2 = 0 := by rfl

lemma isLagrangianMoment_iff {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair} :
    IsLagrangianMoment v M ↔ M.2 0 = ⟪v, spatialPart M.2⟫ := by
  rw [IsLagrangianMoment, minkowskiInner_eq, uFourVec_zero, spatialPart_uFourVec,
    inner_smul_left]
  simp only [conj_trivial]
  have hW : 0 < lorentzW v := lorentzW_pos hv
  constructor <;> intro h <;> nlinarith

lemma minkowskiNormSq_nonneg_of_isLagrangianMoment {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (h : IsLagrangianMoment v M) : 0 ≤ minkowskiNormSq M.2 := by
  rw [minkowskiNormSq_eq, (isLagrangianMoment_iff hv).mp h]
  have hcs := abs_real_inner_le_norm v (spatialPart M.2)
  have hsq : ⟪v, spatialPart M.2⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖spatialPart M.2‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hcs
    simpa [sq, mul_mul_mul_comm] using this
  have hv1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  nlinarith [sq_nonneg ‖spatialPart M.2‖]

/-! ### Angular Moments and Fluxes from a Distribution Function $f$ -/

/-- Zeroth Lagrangian angular moment $\mathcal{J} = \frac{\varepsilon}{4\pi}\int_{\mathbb{S}^2}
f\,d\omega$ (Eq. 339). -/
def momentJ (ε : ℝ) (f : Sphere2 → ℝ) : ℝ :=
  ε * ∫ ω : Sphere2, f ω ∂sphereMeasure

lemma momentJ_def : momentJ = fun ε f => ε * ∫ ω : Sphere2, f ω ∂sphereMeasure := by rfl

/-- First orthonormal comoving angular moment $\mathcal{H}^{\hat{\mu}} =
\frac{\varepsilon}{4\pi}\int_{\mathbb{S}^2} f\ell^{\hat{\mu}}\,d\omega$ (Eq. 603). -/
def momentHHat (ε : ℝ) (f : Sphere2 → ℝ) : Vec4 :=
  fun μ => ε * ∫ ω : Sphere2, f ω * comovingDir ω μ ∂sphereMeasure

lemma momentHHat_def :
    momentHHat = fun ε f μ => ε * ∫ ω : Sphere2, f ω * comovingDir ω μ ∂sphereMeasure := by rfl

/-- First Lagrangian angular moment $\mathcal{H}^\mu =
\frac{\varepsilon}{4\pi}\int_{\mathbb{S}^2} f\ell^\mu\,d\omega$ (Eq. 340). -/
def momentH (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : Vec4 :=
  fun μ => ε * ∫ ω : Sphere2, f ω * lagrangianDir v ω μ ∂sphereMeasure

lemma momentH_def :
    momentH = fun v ε f μ => ε * ∫ ω : Sphere2, f ω * lagrangianDir v ω μ ∂sphereMeasure := by rfl

/-- Second Lagrangian angular moment (pressure tensor) $\mathcal{K}^{\mu\nu} =
\frac{\varepsilon}{4\pi}\int_{\mathbb{S}^2} f\ell^\mu\ell^\nu\,d\omega$ (Eq. 342). -/
def momentK (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ε * ∫ ω : Sphere2, f ω * lagrangianDir v ω μ * lagrangianDir v ω ν
    ∂sphereMeasure

lemma momentK_def :
    momentK = fun v ε f => Matrix.of fun μ ν =>
      ε * ∫ ω : Sphere2, f ω * lagrangianDir v ω μ * lagrangianDir v ω ν ∂sphereMeasure := by rfl

/-- Hat energy moment $\widehat{\mathcal{E}} = \frac{1}{4\pi}\int_{\mathbb{S}^2} E f\,d\omega$
(Eq. 705). -/
def momentEHat (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : ℝ :=
  ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω ∂sphereMeasure

lemma momentEHat_def :
    momentEHat = fun v ε f => ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω ∂sphereMeasure := by rfl

/-- Hat momentum moment $\widehat{\mathcal{F}}^\mu =
\frac{1}{4\pi}\int_{\mathbb{S}^2} E f \ell^\mu\,d\omega$ (Eq. 709). -/
def momentFHat (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : Vec4 :=
  fun μ => ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω * lagrangianDir v ω μ ∂sphereMeasure

lemma momentFHat_def :
    momentFHat = fun v ε f μ =>
      ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω * lagrangianDir v ω μ ∂sphereMeasure := by rfl

/-- Eulerian energy moment $\mathcal{E} = \frac{1}{4\pi}\int_{\mathbb{S}^2} (E^2/\varepsilon)
f\,d\omega$ (Eq. 734). -/
def momentE (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : ℝ :=
  ∫ ω : Sphere2, (eulerianEnergy v ε ω ^ 2 / ε) * f ω ∂sphereMeasure

lemma momentE_def :
    momentE = fun v ε f =>
      ∫ ω : Sphere2, (eulerianEnergy v ε ω ^ 2 / ε) * f ω ∂sphereMeasure := by rfl

/-- Eulerian momentum moment $\mathcal{F}^\mu = \frac{1}{4\pi}\int_{\mathbb{S}^2}
(E^2/\varepsilon) f L^\mu\,d\omega$ (Eq. 738). -/
def momentF (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : Vec4 :=
  fun μ => ∫ ω : Sphere2, (eulerianEnergy v ε ω ^ 2 / ε) * f ω * eulerianDir v ω μ ∂sphereMeasure

lemma momentF_def :
    momentF = fun v ε f μ =>
      ∫ ω : Sphere2,
        (eulerianEnergy v ε ω ^ 2 / ε) * f ω * eulerianDir v ω μ ∂sphereMeasure := by rfl

/-- Eulerian stress tensor $\mathcal{S}^{\mu\nu} = \frac{1}{4\pi}\int_{\mathbb{S}^2}
(E^2/\varepsilon) f L^\mu L^\nu\,d\omega$ (Eq. 355). -/
def momentS (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    ∫ ω : Sphere2, (eulerianEnergy v ε ω ^ 2 / ε) * f ω *
      eulerianDir v ω μ * eulerianDir v ω ν ∂sphereMeasure

lemma momentS_def :
    momentS = fun v ε f => Matrix.of fun μ ν =>
      ∫ ω : Sphere2, (eulerianEnergy v ε ω ^ 2 / ε) * f ω *
        eulerianDir v ω μ * eulerianDir v ω ν ∂sphereMeasure := by rfl

/-- Conserved Eulerian moment pair $\mathbf{U} = (\mathcal{E}, \mathcal{F}^\mu)$ (Eq. 807). -/
def momentU (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : MomentPair :=
  (momentE v ε f, momentF v ε f)

lemma momentU_def : momentU = fun v ε f => (momentE v ε f, momentF v ε f) := by rfl

/-- Auxiliary Eulerian moment pair $\widetilde{\mathbf{U}} = (\widetilde{\mathcal{E}},
\widetilde{\mathcal{F}}^\mu)$ for the energy numerical flux (Eq. 863). -/
def momentUTilde (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) : MomentPair :=
  (∫ ω : Sphere2, eulerianEnergy v ε ω * f ω ∂sphereMeasure,
   fun μ => ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω * eulerianDir v ω μ ∂sphereMeasure)

lemma momentUTilde_def :
    momentUTilde = fun v ε f =>
      (∫ ω : Sphere2, eulerianEnergy v ε ω * f ω ∂sphereMeasure,
       fun μ =>
        ∫ ω : Sphere2, eulerianEnergy v ε ω * f ω * eulerianDir v ω μ ∂sphereMeasure) := by rfl

/-- Spatial physical flux $\mathbf{F}^i = (\mathcal{F}^i, \mathcal{S}^{i\mu})$ for $i \in \{1,2,3\}$
(Eq. 809). -/
def spatialFlux (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) (i : Fin 3) : MomentPair :=
  (momentF v ε f i.succ, fun μ => momentS v ε f i.succ μ)

lemma spatialFlux_def :
    spatialFlux = fun v ε f i => (momentF v ε f i.succ, fun μ => momentS v ε f i.succ μ) := by rfl

/-- Energy-shift contraction $q(\omega) = k^\nu k^\rho \partial_\nu u_\rho$ (Eq. 880), where
`du ν ρ` represents $\partial_\nu u_\rho$ and $k^\mu = u^\mu + \ell^\mu$. -/
def energyShiftQ (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) (ω : Sphere2) : ℝ :=
  ∑ ν : Fin 4, ∑ ρ : Fin 4,
    (uFourVec v ν + lagrangianDir v ω ν) * (uFourVec v ρ + lagrangianDir v ω ρ) * du ν ρ

lemma energyShiftQ_def :
    energyShiftQ = fun v du ω =>
      ∑ ν : Fin 4, ∑ ρ : Fin 4,
        (uFourVec v ν + lagrangianDir v ω ν) * (uFourVec v ρ + lagrangianDir v ω ρ) * du ν ρ := by
  rfl

/-- Energy-space physical flux $\mathbf{F}^\varepsilon$ (Eq. 813), written via $q(\omega)$ as
$(-\frac{1}{4\pi}\int E q f\,d\omega,\ -\frac{1}{4\pi}\int E q f L^\mu\,d\omega)$. -/
def energyFlux (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (f : Sphere2 → ℝ) : MomentPair :=
  (-∫ ω : Sphere2, eulerianEnergy v ε ω * energyShiftQ v du ω * f ω ∂sphereMeasure,
   fun μ => -∫ ω : Sphere2,
     eulerianEnergy v ε ω * energyShiftQ v du ω * f ω * eulerianDir v ω μ ∂sphereMeasure)

lemma energyFlux_def :
    energyFlux = fun v du ε f =>
      (-∫ ω : Sphere2, eulerianEnergy v ε ω * energyShiftQ v du ω * f ω ∂sphereMeasure,
       fun μ => -∫ ω : Sphere2,
         eulerianEnergy v ε ω * energyShiftQ v du ω * f ω *
           eulerianDir v ω μ ∂sphereMeasure) := by rfl

/-! ### Algebraic Minerbo Closure and Iterative Solver Maps -/

/-- Algebraic approximation to the Minerbo Eddington factor (Eq. 538):
$\mathsf{k}(\mathsf{h}) = \frac{1}{3}+\frac{2}{15}(3\mathsf{h}^2-\mathsf{h}^3+3\mathsf{h}^4)$. -/
def eddingtonFactor (h : ℝ) : ℝ :=
  (1 : ℝ) / 3 + (2 : ℝ) / 15 * (3 * h ^ 2 - h ^ 3 + 3 * h ^ 4)

lemma eddingtonFactor_def :
    eddingtonFactor =
      fun h => (1 : ℝ) / 3 + (2 : ℝ) / 15 * (3 * h ^ 2 - h ^ 3 + 3 * h ^ 4) := by rfl

/-- Algebraic approximation to the Minerbo heat-flux factor (Eq. 541). -/
def heatFluxFactor (h : ℝ) : ℝ :=
  h / 75 * (45 + 10 * h - 12 * h ^ 2 - 12 * h ^ 3 + 38 * h ^ 4 - 12 * h ^ 5 + 18 * h ^ 6)

lemma heatFluxFactor_def :
    heatFluxFactor = fun h =>
      h / 75 * (45 + 10 * h - 12 * h ^ 2 - 12 * h ^ 3 +
        38 * h ^ 4 - 12 * h ^ 5 + 18 * h ^ 6) := by rfl

/-- Singularity-free algebraic pressure tensor $\mathcal{K}^{\mu\nu}(\mathbf{M})$ (Eq. 440 with
Eq. 538): since $3\mathsf{k}(\mathsf{h})-1 = \frac{2}{5}\mathsf{h}^2(3-\mathsf{h}+3\mathsf{h}^2)$,
the denominator $\mathcal{H}^2$ cancels identically, yielding a $C^1$ expression on all of
$\mathcal{R}$ including $\mathcal{H} = 0$. -/
def algebraicPressureTensor (v : Vec3) (M : MomentPair) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let Hnorm := Real.sqrt (minkowskiNormSq M.2)
  let h := Hnorm / M.1
  let k := eddingtonFactor h
  Matrix.of fun μ ν =>
    ((1 - k) / 2) * M.1 * lagrangianProjContra v μ ν +
      ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (M.2 μ * M.2 ν / M.1)

lemma algebraicPressureTensor_apply (v : Vec3) (M : MomentPair) (μ ν : Fin 4) :
    algebraicPressureTensor v M μ ν =
      ((1 - eddingtonFactor (Real.sqrt (minkowskiNormSq M.2) / M.1)) / 2) * M.1 *
        lagrangianProjContra v μ ν +
      ((1 : ℝ) / 5) * (3 - Real.sqrt (minkowskiNormSq M.2) / M.1 +
        3 * (Real.sqrt (minkowskiNormSq M.2) / M.1) ^ 2) * (M.2 μ * M.2 ν / M.1) := by rfl

lemma algebraicPressureTensor_eq_standard (v : Vec3) {M : MomentPair}
    (hJ : M.1 ≠ 0) (hH : 0 < minkowskiNormSq M.2) (μ ν : Fin 4) :
    let Hnorm := Real.sqrt (minkowskiNormSq M.2)
    let h := Hnorm / M.1
    let k := eddingtonFactor h
    let hhat := fun α => M.2 α / Hnorm
    algebraicPressureTensor v M μ ν =
      (1 / 2 : ℝ) * ((1 - k) * lagrangianProjContra v μ ν +
        (3 * k - 1) * hhat μ * hhat ν) * M.1 := by
  dsimp only
  rw [algebraicPressureTensor_apply]
  set Hnorm := Real.sqrt (minkowskiNormSq M.2)
  have hHpos : 0 < Hnorm := Real.sqrt_pos.mpr hH
  have hHne : Hnorm ≠ 0 := ne_of_gt hHpos
  have h3k : 3 * eddingtonFactor (Hnorm / M.1) - 1 =
      (2 : ℝ) / 5 * (Hnorm / M.1) ^ 2 * (3 - Hnorm / M.1 + 3 * (Hnorm / M.1) ^ 2) := by
    rw [eddingtonFactor]; ring
  rw [h3k]
  field_simp [hJ, hHne]

/-- Linear map $A(\mathbf{v})$ converting hat moments $\widehat{\mathbf{U}}$ to conserved Eulerian
moments $\mathbf{U}$ (Eq. 1166 / Eq. 1184). -/
def hatToConserved (v : Vec3) (Uhat : MomentPair) : MomentPair :=
  (lorentzW v * Uhat.1 + ⟪v, spatialPart Uhat.2⟫,
   mkVec4 0 (spatialPart Uhat.2 + (lorentzW v * Uhat.1) • v))

lemma hatToConserved_def :
    hatToConserved = fun v Uhat =>
      (lorentzW v * Uhat.1 + ⟪v, spatialPart Uhat.2⟫,
       mkVec4 0 (spatialPart Uhat.2 + (lorentzW v * Uhat.1) • v)) := by rfl

/-- Inverse linear map $A(\mathbf{v})^{-1}$ converting conserved Eulerian moments $\mathbf{U}$ to
hat moments $\widehat{\mathbf{U}}$ (Eq. 1174), setting $\widehat{\mathcal{F}}^0 =
\langle v, \widehat{\mathcal{F}}_{\mathrm{sp}}\rangle$ so $u_\mu \widehat{\mathcal{F}}^\mu = 0$. -/
def conservedToHat (v : Vec3) (U : MomentPair) : MomentPair :=
  let Ehat := lorentzW v * (U.1 - ⟪v, spatialPart U.2⟫)
  let FhatSp := spatialPart U.2 - (lorentzW v * Ehat) • v
  (Ehat, mkVec4 ⟪v, FhatSp⟫ FhatSp)

lemma conservedToHat_def :
    conservedToHat = fun v U =>
      let Ehat := lorentzW v * (U.1 - ⟪v, spatialPart U.2⟫)
      let FhatSp := spatialPart U.2 - (lorentzW v * Ehat) • v
      (Ehat, mkVec4 ⟪v, FhatSp⟫ FhatSp) := by rfl

/-- Nonlinear map $\mathbf{M} \mapsto \widehat{\mathbf{U}}(\mathbf{M})$ given a pressure tensor
$K^{\mu\nu}$ (Eq. 1196): $\widehat{\mathcal{E}} = W\mathcal{J} + v^i \mathcal{H}_i$ and
$\widehat{\mathcal{F}}_j = W\mathcal{H}_j + v^i K_{ij}$, with $\widehat{\mathcal{F}}^0$ fixed by
$u_\mu \widehat{\mathcal{F}}^\mu = 0$. -/
def primToHat (v : Vec3) (K : Matrix (Fin 4) (Fin 4) ℝ) (M : MomentPair) : MomentPair :=
  let Ehat := lorentzW v * M.1 + ⟪v, spatialPart M.2⟫
  let FhatSp : Vec3 := WithLp.toLp 2 fun j : Fin 3 =>
    lorentzW v * M.2 j.succ + ∑ i : Fin 3, v i * K j.succ i.succ
  (Ehat, mkVec4 ⟪v, FhatSp⟫ FhatSp)

lemma primToHat_def :
    primToHat = fun v K M =>
      let Ehat := lorentzW v * M.1 + ⟪v, spatialPart M.2⟫
      let FhatSp : Vec3 := WithLp.toLp 2 fun j : Fin 3 =>
        lorentzW v * M.2 j.succ + ∑ i : Fin 3, v i * K j.succ i.succ
      (Ehat, mkVec4 ⟪v, FhatSp⟫ FhatSp) := by rfl

/-- Modified Richardson fixed-point map $\mathbf{H}_{\widehat{\mathbf{U}}}(\mathbf{M})$ for
conserved-to-primitive moment conversion (Eq. 1210 / Eq. 1222). -/
def momentConvMap (v : Vec3) (K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ)
    (lam : ℝ) (Uhat M : MomentPair) : MomentPair :=
  let UhatM := primToHat v (K M) M
  let Jnew := M.1 - (lam / lorentzW v) * (UhatM.1 - Uhat.1)
  let HspNew : Vec3 :=
    spatialPart M.2 - (lam / lorentzW v) • (spatialPart UhatM.2 - spatialPart Uhat.2)
  (Jnew, mkVec4 ⟪v, HspNew⟫ HspNew)

lemma momentConvMap_def :
    momentConvMap = fun v K lam Uhat M =>
      let UhatM := primToHat v (K M) M
      let Jnew := M.1 - (lam / lorentzW v) * (UhatM.1 - Uhat.1)
      let HspNew : Vec3 :=
        spatialPart M.2 - (lam / lorentzW v) • (spatialPart UhatM.2 - spatialPart Uhat.2)
      (Jnew, mkVec4 ⟪v, HspNew⟫ HspNew) := by rfl

/-- Modified Richardson fixed-point map $\mathbf{Q}_{\widehat{\mathbf{U}}}(\mathbf{M})$ for the
implicit collision update (Eq. 1290 / Eq. 1303). -/
def collisionMap (v : Vec3) (K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ)
    (lam dtau chi kappa JEq : ℝ) (UhatStar M : MomentPair) : MomentPair :=
  let UhatM := primToHat v (K M) M
  let muChi := (lorentzW v + lam * dtau * chi)⁻¹
  let muKappa := (lorentzW v + lam * dtau * kappa)⁻¹
  let Jnew := M.1 - lam * muChi * (UhatM.1 - (UhatStar.1 + dtau * chi * (JEq - M.1)))
  let HspNew : Vec3 :=
    spatialPart M.2 -
      (lam * muKappa) •
        (spatialPart UhatM.2 - (spatialPart UhatStar.2 - (dtau * kappa) • spatialPart M.2))
  (Jnew, mkVec4 ⟪v, HspNew⟫ HspNew)

lemma collisionMap_def :
    collisionMap = fun v K lam dtau chi kappa JEq UhatStar M =>
      let UhatM := primToHat v (K M) M
      let muChi := (lorentzW v + lam * dtau * chi)⁻¹
      let muKappa := (lorentzW v + lam * dtau * kappa)⁻¹
      let Jnew := M.1 - lam * muChi * (UhatM.1 - (UhatStar.1 + dtau * chi * (JEq - M.1)))
      let HspNew : Vec3 :=
        spatialPart M.2 -
          (lam * muKappa) •
            (spatialPart UhatM.2 - (spatialPart UhatStar.2 - (dtau * kappa) • spatialPart M.2))
      (Jnew, mkVec4 ⟪v, HspNew⟫ HspNew) := by rfl

end
end

end Papers.arxiv_2501_06388
