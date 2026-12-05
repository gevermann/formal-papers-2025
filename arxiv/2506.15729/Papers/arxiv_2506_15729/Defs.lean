module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Core Definitions and General Transpositional Rule (`arXiv:2506.15729v1`, §§1.1–1.2.2)

This module formalizes the foundational kinematic spaces, partial and Lagrangian derivatives,
Jacobian non-singularity condition (`\label{gind}`), Četaev variation (`\label{dcdef}`),
frozen-time first variation (`\label{dvdef}`), and the general transpositional identity
(`\label{transprule}`, `\label{transpruleg}`) of Federico Talamucci, *On the transpositional
relation for nonholonomic systems* (`arXiv:2506.15729v1`).

## Main declarations

- `Papers.«arxiv-2506.15729».ConfigSpace`, `Papers.«arxiv-2506.15729».StateFunc`,
  `Papers.«arxiv-2506.15729».ConfigFunc`: Euclidean configuration space `ℝ^n`, time-dependent
  functions `F(t, q, v)` on state space, and configuration-time functions `f(t, q)`.
- `Papers.«arxiv-2506.15729».coordDeriv`, `Papers.«arxiv-2506.15729».velDeriv`,
  `Papers.«arxiv-2506.15729».timeDeriv`: partial derivatives with respect to `q_i`, `v_i`,
  and `t`.
- `Papers.«arxiv-2506.15729».coordJacobian`, `Papers.«arxiv-2506.15729».velJacobian`,
  `Papers.«arxiv-2506.15729».IsRegularConstraintSystem`: Jacobian matrices `A` and `B` and the
  maximal-rank regularity condition `rank B = κ` (`\label{gind}`).
- `Papers.«arxiv-2506.15729».cetaevVar`, `Papers.«arxiv-2506.15729».firstVar`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv`: the Četaev variation `δ^(c) F` (`\label{dcdef}`),
  first variation `δ^(v) F` (`\label{dvdef}`), and Lagrangian derivative `𝒟_i F`
  (`\label{derlagr}`).
- `Papers.«arxiv-2506.15729».transpositional_rule`,
  `Papers.«arxiv-2506.15729».transpositional_rule_constraints`: the general transpositional
  identity (`\label{transprule}`, `\label{transpruleg}`).

## Source correspondence

- `transp3arxive.tex:178-206` (`\label{vincg}`, `\label{gind}`, `\label{glin}`, `\label{gint}`):
  mechanical system, kinematic constraints, and Jacobian regularity.
- `transp3arxive.tex:226-334` (`\label{dcdef}`, `\label{dvdef}`, `\label{taylor}`,
  `\label{transprule}`, `\label{derlagr}`, `\label{tr}`, `\label{cr}`, `\label{transpruleg}`):
  variations, Lagrangian derivatives, and general transpositional rules.
-/

@[expose] public section

namespace Papers.arxiv_2506_15729

open scoped InnerProductSpace

/-! ### 1.1 Configuration Space, State Functions, and Coordinate Partial Derivatives -/

/-- Euclidean configuration space `ℝ^n` of generalized coordinates or velocities. -/
abbrev ConfigSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A time-dependent scalar function `F(t, q, v)` on mechanical state space `ℝ × (ℝ^n × ℝ^n)`,
matching the domain convention of `TauCeti.lagrangianAction`. -/
abbrev StateFunc (n : ℕ) : Type := ℝ → ConfigSpace n × ConfigSpace n → ℝ

/-- A time-dependent scalar function `f(t, q)` on configuration-time space `ℝ × ℝ^n`. -/
abbrev ConfigFunc (n : ℕ) : Type := ℝ → ConfigSpace n → ℝ

/-- Partial derivative `∂F / ∂q_i` of a state function `F(t, q, v)` with respect to the `i`-th
generalized coordinate `q_i`. -/
noncomputable def coordDeriv {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n)
    (i : Fin n) : ℝ :=
  fderiv ℝ (fun x : ConfigSpace n ↦ F t (x, v)) q (EuclideanSpace.single i 1)

lemma coordDeriv_def {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    coordDeriv F t q v i =
      fderiv ℝ (fun x : ConfigSpace n ↦ F t (x, v)) q (EuclideanSpace.single i 1) :=
  rfl

/-- Partial derivative `∂F / ∂v_i` of a state function `F(t, q, v)` with respect to the `i`-th
generalized velocity `v_i`. -/
noncomputable def velDeriv {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n)
    (i : Fin n) : ℝ :=
  fderiv ℝ (fun u : ConfigSpace n ↦ F t (q, u)) v (EuclideanSpace.single i 1)

lemma velDeriv_def {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    velDeriv F t q v i =
      fderiv ℝ (fun u : ConfigSpace n ↦ F t (q, u)) v (EuclideanSpace.single i 1) :=
  rfl

/-- Partial derivative `∂F / ∂t` of a state function `F(t, q, v)` with respect to time `t`. -/
noncomputable def timeDeriv {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) : ℝ :=
  deriv (fun s : ℝ ↦ F s (q, v)) t

lemma timeDeriv_def {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) :
    timeDeriv F t q v = deriv (fun s : ℝ ↦ F s (q, v)) t :=
  rfl

/-- Partial derivative `∂f / ∂q_i` of a configuration-time function `f(t, q)`. -/
noncomputable def configCoordDeriv {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q : ConfigSpace n)
    (i : Fin n) : ℝ :=
  fderiv ℝ (f t) q (EuclideanSpace.single i 1)

lemma configCoordDeriv_def {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q : ConfigSpace n) (i : Fin n) :
    configCoordDeriv f t q i = fderiv ℝ (f t) q (EuclideanSpace.single i 1) :=
  rfl

/-- Partial derivative `∂f / ∂t` of a configuration-time function `f(t, q)`. -/
noncomputable def configTimeDeriv {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q : ConfigSpace n) : ℝ :=
  deriv (fun s : ℝ ↦ f s q) t

lemma configTimeDeriv_def {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q : ConfigSpace n) :
    configTimeDeriv f t q = deriv (fun s : ℝ ↦ f s q) t :=
  rfl

/-- Gradient vector `∇_v F(t, q, v) ∈ ℝ^n` with coordinates `∂F / ∂v_i`. -/
noncomputable def velGrad {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) :
    ConfigSpace n :=
  WithLp.toLp 2 fun i ↦ velDeriv F t q v i

@[simp]
lemma velGrad_apply {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    velGrad F t q v i = velDeriv F t q v i :=
  rfl

/-- Gradient vector `∇_q F(t, q, v) ∈ ℝ^n` with coordinates `∂F / ∂q_i`. -/
noncomputable def coordGrad {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) :
    ConfigSpace n :=
  WithLp.toLp 2 fun i ↦ coordDeriv F t q v i

@[simp]
lemma coordGrad_apply {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    coordGrad F t q v i = coordDeriv F t q v i :=
  rfl

/-- Every vector `w : ConfigSpace n` decomposes into the standard orthonormal basis
`EuclideanSpace.single i 1`. -/
lemma configSpace_eq_sum_single {n : ℕ} (w : ConfigSpace n) :
    w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- Applying a continuous linear functional `L : ConfigSpace n →L[ℝ] ℝ` to `w` expands in
coordinates along `EuclideanSpace.single i 1`. -/
lemma clm_apply_eq_sum_single {n : ℕ} (L : ConfigSpace n →L[ℝ] ℝ) (w : ConfigSpace n) :
    L w = ∑ i : Fin n, L (EuclideanSpace.single i 1) * w i := by
  conv_lhs => rw [configSpace_eq_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Decomposition of `fderiv` in `q` into `coordDeriv` coordinates. -/
lemma fderiv_coord_apply_eq_sum {n : ℕ} (F : StateFunc n) (t : ℝ) (q v w : ConfigSpace n) :
    fderiv ℝ (fun x : ConfigSpace n ↦ F t (x, v)) q w = ∑ i : Fin n, coordDeriv F t q v i * w i :=
  clm_apply_eq_sum_single (fderiv ℝ (fun x : ConfigSpace n ↦ F t (x, v)) q) w

/-- Decomposition of `fderiv` in `v` into `velDeriv` coordinates. -/
lemma fderiv_vel_apply_eq_sum {n : ℕ} (F : StateFunc n) (t : ℝ) (q v w : ConfigSpace n) :
    fderiv ℝ (fun u : ConfigSpace n ↦ F t (q, u)) v w = ∑ i : Fin n, velDeriv F t q v i * w i :=
  clm_apply_eq_sum_single (fderiv ℝ (fun u : ConfigSpace n ↦ F t (q, u)) v) w

@[simp]
lemma coordDeriv_zero (n : ℕ) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    coordDeriv (fun _ _ ↦ 0) t q v i = 0 := by
  simp [coordDeriv]

@[simp]
lemma velDeriv_zero (n : ℕ) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    velDeriv (fun _ _ ↦ 0) t q v i = 0 := by
  simp [velDeriv]

lemma coordDeriv_add {n : ℕ} {F G : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun x ↦ F t (x, v)) q)
    (hG : DifferentiableAt ℝ (fun x ↦ G t (x, v)) q) (i : Fin n) :
    coordDeriv (fun s p ↦ F s p + G s p) t q v i = coordDeriv F t q v i + coordDeriv G t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_add hF hG)

lemma velDeriv_add {n : ℕ} {F G : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun u ↦ F t (q, u)) v)
    (hG : DifferentiableAt ℝ (fun u ↦ G t (q, u)) v) (i : Fin n) :
    velDeriv (fun s p ↦ F s p + G s p) t q v i = velDeriv F t q v i + velDeriv G t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_add hF hG)

lemma coordDeriv_sub {n : ℕ} {F G : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun x ↦ F t (x, v)) q)
    (hG : DifferentiableAt ℝ (fun x ↦ G t (x, v)) q) (i : Fin n) :
    coordDeriv (fun s p ↦ F s p - G s p) t q v i = coordDeriv F t q v i - coordDeriv G t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_sub hF hG)

lemma velDeriv_sub {n : ℕ} {F G : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun u ↦ F t (q, u)) v)
    (hG : DifferentiableAt ℝ (fun u ↦ G t (q, u)) v) (i : Fin n) :
    velDeriv (fun s p ↦ F s p - G s p) t q v i = velDeriv F t q v i - velDeriv G t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_sub hF hG)

lemma coordDeriv_const_mul {n : ℕ} (c : ℝ) {F : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun x ↦ F t (x, v)) q) (i : Fin n) :
    coordDeriv (fun s p ↦ c * F s p) t q v i = c * coordDeriv F t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_const_smul hF c)

lemma velDeriv_const_mul {n : ℕ} (c : ℝ) {F : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (fun u ↦ F t (q, u)) v) (i : Fin n) :
    velDeriv (fun s p ↦ c * F s p) t q v i = c * velDeriv F t q v i :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (fderiv_const_smul hF c)

lemma coordDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → StateFunc n)
    (t : ℝ) (q v : ConfigSpace n)
    (hF : ∀ ν ∈ s, DifferentiableAt ℝ (fun x ↦ F ν t (x, v)) q) (i : Fin n) :
    coordDeriv (fun r p ↦ ∑ ν ∈ s, F ν r p) t q v i =
      ∑ ν ∈ s, coordDeriv (F ν) t q v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv]
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (fun x ↦ F a t (x, v)) q :=
      hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun x ↦ ∑ ν ∈ s, F ν t (x, v)) q :=
      DifferentiableAt.fun_sum fun ν hν ↦ hF ν (Finset.mem_insert_of_mem hν)
    have heq : (fun r (p : ConfigSpace n × ConfigSpace n) ↦ ∑ ν ∈ insert a s, F ν r p) =
        fun r p ↦ F a r p + ∑ ν ∈ s, F ν r p := by
      ext r p
      exact Finset.sum_insert ha
    rw [heq, coordDeriv_add ha_diff hs_diff, Finset.sum_insert ha,
      ih (fun ν hν ↦ hF ν (Finset.mem_insert_of_mem hν))]

lemma velDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → StateFunc n)
    (t : ℝ) (q v : ConfigSpace n)
    (hF : ∀ ν ∈ s, DifferentiableAt ℝ (fun u ↦ F ν t (q, u)) v) (i : Fin n) :
    velDeriv (fun r p ↦ ∑ ν ∈ s, F ν r p) t q v i =
      ∑ ν ∈ s, velDeriv (F ν) t q v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [velDeriv]
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (fun u ↦ F a t (q, u)) v :=
      hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun u ↦ ∑ ν ∈ s, F ν t (q, u)) v :=
      DifferentiableAt.fun_sum fun ν hν ↦ hF ν (Finset.mem_insert_of_mem hν)
    have heq : (fun r (p : ConfigSpace n × ConfigSpace n) ↦ ∑ ν ∈ insert a s, F ν r p) =
        fun r p ↦ F a r p + ∑ ν ∈ s, F ν r p := by
      ext r p
      exact Finset.sum_insert ha
    rw [heq, velDeriv_add ha_diff hs_diff, Finset.sum_insert ha,
      ih (fun ν hν ↦ hF ν (Finset.mem_insert_of_mem hν))]

lemma velDeriv_proj {n : ℕ} (j i : Fin n) (t : ℝ) (q v : ConfigSpace n) :
    velDeriv (fun _ p ↦ p.2 j) t q v i = if i = j then 1 else 0 := by
  let proj : ConfigSpace n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
  have h : (fun u : ConfigSpace n ↦ u j) = proj := rfl
  simp only [velDeriv, h, proj.fderiv, proj, PiLp.proj_apply, PiLp.single_apply, eq_comm]

lemma coordDeriv_proj_vel {n : ℕ} (j i : Fin n) (t : ℝ) (q v : ConfigSpace n) :
    coordDeriv (fun _ p ↦ p.2 j) t q v i = 0 := by
  simp [coordDeriv]

/-- Coordinate derivative of a curve `δq : ℝ → ConfigSpace n` equals the derivative of its `i`-th
component when `δq` is differentiable at `t`. -/
lemma deriv_coord_apply {n : ℕ} {δq : ℝ → ConfigSpace n} {t : ℝ}
    (hδq : DifferentiableAt ℝ δq t) (i : Fin n) :
    deriv (fun s ↦ δq s i) t = (deriv δq t) i := by
  let proj : ConfigSpace n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have h : (fun s ↦ δq s i) = proj ∘ δq := rfl
  rw [h, (proj.hasFDerivAt.comp_hasDerivAt t hδq.hasDerivAt).deriv]
  rfl

/-! ### 1.2 Constraint Jacobians and Non-Singularity (`\label{vincg}`, `\label{gind}`) -/

/-- The `κ × n` coordinate Jacobian matrix `A_{ν, j}(t, q, v) = ∂g_ν / ∂q_j` (`\label{matrab}`). -/
noncomputable def coordJacobian {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν j ↦ coordDeriv (g ν) t q v j

@[simp]
lemma coordJacobian_apply {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) (ν : Fin κ) (j : Fin n) :
    coordJacobian g t q v ν j = coordDeriv (g ν) t q v j :=
  rfl

/-- The `κ × n` velocity Jacobian matrix `B_{ν, j}(t, q, v) = ∂g_ν / ∂v_j` (`\label{gind}`,
`\label{matrab}`). -/
noncomputable def velJacobian {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν j ↦ velDeriv (g ν) t q v j

@[simp]
lemma velJacobian_apply {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) (ν : Fin κ) (j : Fin n) :
    velJacobian g t q v ν j = velDeriv (g ν) t q v j :=
  rfl

/-- Non-singularity condition (`\label{gind}`, `transp3arxive.tex:188-191`): a system of `κ < n`
constraints has full velocity-Jacobian rank `rank (∂g / ∂v) = κ` at `(t, q, v)`. -/
def IsRegularConstraintSystem {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) : Prop :=
  κ < n ∧ (velJacobian g t q v).rank = κ

@[simp]
lemma isRegularConstraintSystem_iff {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v : ConfigSpace n} :
    IsRegularConstraintSystem g t q v ↔ κ < n ∧ (velJacobian g t q v).rank = κ :=
  Iff.rfl

/-- Under `rank B = κ`, the rows of the velocity Jacobian `B` are linearly independent over `ℝ`. -/
theorem IsRegularConstraintSystem.linearIndependent_velGrad {n κ : ℕ}
    {g : Fin κ → StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hreg : IsRegularConstraintSystem g t q v) :
    LinearIndependent ℝ (fun ν : Fin κ ↦ velGrad (g ν) t q v) := by
  have hrank : (velJacobian g t q v).rank = Fintype.card (Fin κ) := by
    simpa using hreg.2
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  let S := Submodule.span ℝ (Set.range (velJacobian g t q v).row)
  let rS : Fin κ → S := fun ν ↦ ⟨(velJacobian g t q v).row ν, Submodule.subset_span ⟨ν, rfl⟩⟩
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range rS) := by
    intro x _
    have hxS : (x : Fin n → ℝ) ∈ Submodule.map S.subtype (Submodule.span ℝ (Set.range rS)) := by
      have hmap : Submodule.map S.subtype (Submodule.span ℝ (Set.range rS)) = S := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      exact hmap.symm ▸ x.2
    rw [Submodule.mem_map] at hxS
    rcases hxS with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  have hrow_li : LinearIndependent ℝ (velJacobian g t q v).row :=
    (linearIndependent_of_top_le_span_of_card_eq_finrank hspan hrank.symm).map'
      S.subtype (Submodule.ker_subtype S)
  let iso : (Fin n → ℝ) ≃ₗ[ℝ] ConfigSpace n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have heq : (fun ν : Fin κ ↦ velGrad (g ν) t q v) = iso ∘ (velJacobian g t q v).row := by
    ext ν j
    rfl
  rw [heq]
  exact hrow_li.map' iso.toLinearMap iso.ker

/-! ### 1.3 Četaev Variation, First Variation, Lagrangian Derivative, and Transpositional Rule -/

/-- The Četaev variation `δ^(c) F = ∑_{i=1}^n (∂F / ∂v_i) δq_i` (`\label{dcdef}`,
`transp3arxive.tex:231-233`). -/
noncomputable def cetaevVar {n : ℕ} (F : StateFunc n) (t : ℝ) (q v δq : ConfigSpace n) : ℝ :=
  ∑ i : Fin n, velDeriv F t q v i * δq i

lemma cetaevVar_def {n : ℕ} (F : StateFunc n) (t : ℝ) (q v δq : ConfigSpace n) :
    cetaevVar F t q v δq = ∑ i : Fin n, velDeriv F t q v i * δq i :=
  rfl

/-- The Četaev variation equals the Euclidean inner product `⟪∇_v F, δq⟫_ℝ`. -/
lemma cetaevVar_eq_inner {n : ℕ} (F : StateFunc n) (t : ℝ) (q v δq : ConfigSpace n) :
    cetaevVar F t q v δq = ⟪velGrad F t q v, δq⟫_ℝ := by
  simp [cetaevVar, PiLp.inner_apply, mul_comm]

@[simp]
lemma cetaevVar_zero_right {n : ℕ} (F : StateFunc n) (t : ℝ) (q v : ConfigSpace n) :
    cetaevVar F t q v 0 = 0 := by
  simp [cetaevVar]

/-- The frozen-time first variation `δ^(v) F = ∑_i (∂F/∂q_i) δq_i + ∑_i (∂F/∂v_i) δv_i`
(`\label{dvdef}`, `transp3arxive.tex:236-240`). -/
noncomputable def firstVar {n : ℕ} (F : StateFunc n) (t : ℝ) (q v δq δv : ConfigSpace n) : ℝ :=
  (∑ i : Fin n, coordDeriv F t q v i * δq i) + ∑ i : Fin n, velDeriv F t q v i * δv i

lemma firstVar_def {n : ℕ} (F : StateFunc n) (t : ℝ) (q v δq δv : ConfigSpace n) :
    firstVar F t q v δq δv =
      (∑ i : Fin n, coordDeriv F t q v i * δq i) + ∑ i : Fin n, velDeriv F t q v i * δv i :=
  rfl

/-- Frozen-time Fréchet differential equivalence (`\label{taylor}`, `transp3arxive.tex:245-252`):
when `F t` is Fréchet differentiable at `(q, v)`, `firstVar` coincides with `fderiv ℝ (F t) (q, v)`
evaluated on `(δq, δv)`. -/
theorem firstVar_eq_fderiv {n : ℕ} {F : StateFunc n} {t : ℝ} {q v : ConfigSpace n}
    (hF : DifferentiableAt ℝ (F t) (q, v)) (δq δv : ConfigSpace n) :
    firstVar F t q v δq δv = fderiv ℝ (F t) (q, v) (δq, δv) := by
  have h1 : fderiv ℝ (fun x ↦ F t (x, v)) q =
      (fderiv ℝ (F t) (q, v)).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)) :=
    (hF.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q v)).fderiv
  have h2 : fderiv ℝ (fun u ↦ F t (q, u)) v =
      (fderiv ℝ (F t) (q, v)).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)) :=
    (hF.hasFDerivAt.comp v (hasFDerivAt_prodMk_right q v)).fderiv
  rw [firstVar, ← fderiv_coord_apply_eq_sum, ← fderiv_vel_apply_eq_sum, h1, h2]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- First variation `δ^(v) f = ∑_i (∂f / ∂q_i) δq_i` of a configuration-time function `f(t, q)`
(`\label{dvol}`, `transp3arxive.tex:1096-1098`). -/
noncomputable def configFirstVar {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q δq : ConfigSpace n) : ℝ :=
  ∑ i : Fin n, configCoordDeriv f t q i * δq i

lemma configFirstVar_def {n : ℕ} (f : ConfigFunc n) (t : ℝ) (q δq : ConfigSpace n) :
    configFirstVar f t q δq = ∑ i : Fin n, configCoordDeriv f t q i * δq i :=
  rfl

/-- The `i`-th Lagrangian derivative `𝒟_i F = d/dt (∂F / ∂v_i) - ∂F / ∂q_i` along a trajectory `q`
(`\label{derlagr}`, `transp3arxive.tex:298-300`). -/
noncomputable def lagrangianDeriv {n : ℕ} (F : StateFunc n) (q : ℝ → ConfigSpace n) (t : ℝ)
    (i : Fin n) : ℝ :=
  deriv (fun s : ℝ ↦ velDeriv F s (q s) (deriv q s) i) t -
    coordDeriv F t (q t) (deriv q t) i

lemma lagrangianDeriv_def {n : ℕ} (F : StateFunc n) (q : ℝ → ConfigSpace n) (t : ℝ) (i : Fin n) :
    lagrangianDeriv F q t i =
      deriv (fun s : ℝ ↦ velDeriv F s (q s) (deriv q s) i) t -
        coordDeriv F t (q t) (deriv q t) i :=
  rfl

/-- The `κ × n` Lagrangian-derivative matrix `D_{ν, i}(t) = 𝒟_i g_ν`
(`transp3arxive.tex:748-751`). -/
noncomputable def lagrangianMatrix {n κ : ℕ} (g : Fin κ → StateFunc n) (q : ℝ → ConfigSpace n)
    (t : ℝ) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν i ↦ lagrangianDeriv (g ν) q t i

@[simp]
lemma lagrangianMatrix_apply {n κ : ℕ} (g : Fin κ → StateFunc n) (q : ℝ → ConfigSpace n)
    (t : ℝ) (ν : Fin κ) (i : Fin n) :
    lagrangianMatrix g q t ν i = lagrangianDeriv (g ν) q t i :=
  rfl

/-- Transpositional discrepancy vector `δv_i - d/dt (δq_i)` (`\label{tr}`,
`transp3arxive.tex:315-317`). -/
noncomputable def transpositionDiff {n : ℕ} (δq δv : ℝ → ConfigSpace n) (t : ℝ) : ConfigSpace n :=
  δv t - deriv δq t

@[simp]
lemma transpositionDiff_apply {n : ℕ} {δq δv : ℝ → ConfigSpace n} {t : ℝ}
    (hδq : DifferentiableAt ℝ δq t) (i : Fin n) :
    transpositionDiff δq δv t i = δv t i - deriv (fun s ↦ δq s i) t := by
  simp [transpositionDiff, deriv_coord_apply hδq]

/-- **The Transpositional Rule** (`\label{transprule}`, `transp3arxive.tex:291-295`):
for any differentiable virtual displacement curve `δq` and differentiable momentum curve
`s ↦ ∂F / ∂v_i (s, q(s), q'(s))`,
`δ^(v) F - d/dt (δ^(c) F) = ∑_i (∂F / ∂v_i)(δv_i - d/dt δq_i) - ∑_i (𝒟_i F) δq_i`. -/
theorem transpositional_rule {n : ℕ} (F : StateFunc n) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velDeriv F s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t) :
    firstVar F t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar F s (q s) (deriv q s) (δq s)) t =
      (∑ i : Fin n, velDeriv F t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) -
        ∑ i : Fin n, lagrangianDeriv F q t i * δq t i := by
  have hδqi : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t := fun i ↦
    ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hδq.hasDerivAt).differentiableAt
  have hderiv_sum : deriv (fun s ↦ cetaevVar F s (q s) (deriv q s) (δq s)) t =
      ∑ i : Fin n, (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i +
        velDeriv F t (q t) (deriv q t) i * deriv (fun s ↦ δq s i) t) := by
    have hsum : HasDerivAt (fun s ↦ cetaevVar F s (q s) (deriv q s) (δq s))
        (∑ i : Fin n, (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i +
          velDeriv F t (q t) (deriv q t) i * deriv (fun s ↦ δq s i) t)) t := by
      simpa only [cetaevVar] using
        HasDerivAt.fun_sum fun i _ ↦ (hMom i).hasDerivAt.fun_mul (hδqi i).hasDerivAt
    exact hsum.deriv
  rw [hderiv_sum, firstVar, Finset.sum_add_distrib]
  simp only [lagrangianDeriv]
  have h_alg :
      ∀ i : Fin n,
        coordDeriv F t (q t) (deriv q t) i * δq t i +
            velDeriv F t (q t) (deriv q t) i * δv t i -
          (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i +
            velDeriv F t (q t) (deriv q t) i * deriv (fun s ↦ δq s i) t) =
        velDeriv F t (q t) (deriv q t) i * (δv t i - deriv (fun s ↦ δq s i) t) -
          (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t -
            coordDeriv F t (q t) (deriv q t) i) * δq t i := fun _ ↦ by ring
  calc
    ((∑ i, coordDeriv F t (q t) (deriv q t) i * δq t i) +
        ∑ i, velDeriv F t (q t) (deriv q t) i * δv t i) -
      ((∑ i, deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i) +
        ∑ i, velDeriv F t (q t) (deriv q t) i * deriv (fun s ↦ δq s i) t)
      = ∑ i, (coordDeriv F t (q t) (deriv q t) i * δq t i +
          velDeriv F t (q t) (deriv q t) i * δv t i -
          (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i +
            velDeriv F t (q t) (deriv q t) i * deriv (fun s ↦ δq s i) t)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ i, (velDeriv F t (q t) (deriv q t) i * (δv t i - deriv (fun s ↦ δq s i) t) -
          (deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t -
            coordDeriv F t (q t) (deriv q t) i) * δq t i) :=
        Finset.sum_congr rfl fun i _ ↦ h_alg i
    _ = _ := Finset.sum_sub_distrib _ _

/-- **Transpositional Rule for Constraint Functions** (`\label{transpruleg}`,
`transp3arxive.tex:328-332`). -/
theorem transpositional_rule_constraints {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t) (ν : Fin κ) :
    firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)) t =
      (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) -
        ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i :=
  transpositional_rule (g ν) q δq δv t (hMom ν) hδq

end Papers.arxiv_2506_15729
