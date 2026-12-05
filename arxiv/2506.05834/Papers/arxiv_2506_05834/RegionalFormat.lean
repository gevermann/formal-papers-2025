module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Preto, Marcelo Finger, "Regional,
   Lattice and Logical Representations of Neural Networks", arXiv:2506.05834,
   https://arxiv.org/abs/2506.05834, DOI: https://doi.org/10.4204/EPTCS.421.4. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.McNaughton
public import PaperLib.Optimization.PiecewiseLinear.MaxMinLattice
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Geometry.Neuromanifold.Activation

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.ProjIcc

/-!
# Regional and Lattice Representations of Piecewise-Linear and Rational McNaughton Functions

This module formalizes the regional and min-max lattice representation framework from Preto and
Finger, *Regional, Lattice and Logical Representations of Neural Networks* (`arXiv:2506.05834v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_05834.relu`, `Papers.arxiv_2506_05834.tid`,
  `Papers.arxiv_2506_05834.activation_relu_eq_reluActivation`: ReLU and truncated identity
  activations, piecewise evaluations, continuity, monotonicity, lattice laws, and `TauCeti` bridge.
- `Papers.arxiv_2506_05834.affinePieceOfCoeffs`, `Papers.arxiv_2506_05834.IsRationalAffine`,
  `Papers.arxiv_2506_05834.eq_of_eqOn_nonempty_open`, `Papers.arxiv_2506_05834.compAffineTuple`:
  affine pieces on `Fin n → ℝ`, coefficient equivalence, open-set identity principle, and rational
  closure laws.
- `Papers.arxiv_2506_05834.IsPiecewiseAffineOnCube`,
  `Papers.arxiv_2506_05834.IsRationalMcNaughton`,
  `Papers.arxiv_2506_05834.isRationalMcNaughton_of_isMcNaughtonFunction`: piecewise affine and
  rational McNaughton functions on `[0, 1]^n` strictly extending integer McNaughton functions.
- `Papers.arxiv_2506_05834.CubePolyhedron`, `Papers.arxiv_2506_05834.IsRationalPolyhedron`,
  `Papers.arxiv_2506_05834.cubeInterior`,
  `Papers.arxiv_2506_05834.disjoint_cubeInterior_iff_disjoint_interior`: polyhedral regions in
  `[0, 1]^n` and equivalence of subspace and ambient interior disjointness for all `n : ℕ`.
- `Papers.arxiv_2506_05834.RegionalEncoding`, `Papers.arxiv_2506_05834.RegionalSet`,
  `Papers.arxiv_2506_05834.RegionalEncoding.eq_sup'_regionMinFun_of_isClosedRegionalFor`,
  `Papers.arxiv_2506_05834.exists_isClosedRegionalFor_of_isPreClosedRegionalFor`: pre-closed and
  closed regional formats, complexity and lattice-violation counts, min-max lattice representation,
  and region splitting.
- `Papers.arxiv_2506_05834.fig2Encoding`, `Papers.arxiv_2506_05834.fig3Encoding`: concrete 1D
  closed regional benchmark and 2D 5-region counterexample to the lattice property and min-max
  formula prior to splitting.

## Source correspondence

All anchors refer to `latlognn.tex`:
- Section 2 (`\label{sec:preliminaries}`, lines 95–109):
  `relu`, `tid`, piecewise/lattice laws, and `activation_relu_eq_reluActivation`.
- Section 2 (`\label{eq:region}`, lines 165–195, 300–302) and Section 3 (line 406):
  `affinePieceOfCoeffs`, `IsRationalAffine`, `IsRationalMcNaughton`, `CubePolyhedron`,
  `cubeInterior`, `RegionalEncoding`, `RegionalSet`, and
  `eq_sup'_regionMinFun_of_isClosedRegionalFor`.
- Section 2 (`\label{fig:example-lattice}`, lines 192–285):
  `exists_isClosedRegionalFor_of_isPreClosedRegionalFor`, `fig2Encoding`, and `fig3Encoding`.
- Section 4 (`\label{sec:experiments}`, lines 556–559): `nonemptyRegionCount` and
  `latticeViolationCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05834

/-! ### Part 1: ReLU and Truncated Identity Activation Functions -/

/-- The rectified linear unit activation $\mathrm{ReLU}(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ := max 0 x
/-- Definitional unfolding of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := rfl
/-- The truncated identity activation $\mathrm{TId}(x) = \max(0, \min(1, x))$. -/
def tid (x : ℝ) : ℝ := max 0 (min 1 x)
/-- Definitional unfolding of `tid`. -/
theorem tid_def (x : ℝ) : tid x = max 0 (min 1 x) := rfl
/-- `relu` vanishes on strictly negative inputs. -/
@[simp, grind =] theorem relu_of_lt {x : ℝ} (hx : x < 0) : relu x = 0 := max_eq_left hx.le
/-- `relu` vanishes on nonpositive inputs. -/
@[simp, grind =] theorem relu_of_le {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx
/-- `relu` acts as the identity on nonnegative inputs. -/
@[simp, grind =] theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx
/-- `relu` is nonnegative for every real input. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x
/-- `tid` vanishes on strictly negative inputs. -/
@[simp, grind =] theorem tid_of_lt {x : ℝ} (hx : x < 0) : tid x = 0 := by
  rw [tid_def, min_eq_right (hx.le.trans zero_le_one), max_eq_left hx.le]
/-- `tid` vanishes on nonpositive inputs. -/
@[simp, grind =] theorem tid_of_nonpos {x : ℝ} (hx : x ≤ 0) : tid x = 0 := by
  rw [tid_def, min_eq_right (hx.trans zero_le_one), max_eq_left hx]
/-- `tid` acts as the identity on `[0, 1]`. -/
@[simp, grind =] theorem tid_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tid x = x := by
  rw [tid_def, min_eq_right hx.2, max_eq_right hx.1]
/-- `tid` evaluates to `1` on inputs strictly above `1`. -/
@[simp, grind =] theorem tid_of_gt {x : ℝ} (hx : 1 < x) : tid x = 1 := by
  rw [tid_def, min_eq_left hx.le, max_eq_right zero_le_one]
/-- `tid` evaluates to `1` on inputs at least `1`. -/
@[simp, grind =] theorem tid_of_one_le {x : ℝ} (hx : 1 ≤ x) : tid x = 1 := by
  rw [tid_def, min_eq_left hx, max_eq_right zero_le_one]
/-- Every output of `tid` lies in the closed unit interval `[0, 1]`. -/
theorem tid_mem_Icc (x : ℝ) : tid x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
/-- Continuity of the rectified linear unit `relu`. -/
@[fun_prop] theorem continuous_relu : Continuous relu := continuous_const.max continuous_id
/-- Continuity of the truncated identity `tid`. -/
@[fun_prop] theorem continuous_tid : Continuous tid :=
  continuous_const.max (continuous_const.min continuous_id)
/-- Monotonicity of `relu`. -/
theorem monotone_relu : Monotone relu := fun _ _ hxy ↦ max_le_max_left 0 hxy
/-- Monotonicity of `tid`. -/
theorem monotone_tid : Monotone tid := fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_left 1 hxy)
/-- `tid` distributes over binary `max`. -/
theorem tid_max (x y : ℝ) : tid (max x y) = max (tid x) (tid y) := monotone_tid.map_max
/-- `tid` distributes over binary `min`. -/
theorem tid_min (x y : ℝ) : tid (min x y) = min (tid x) (tid y) := monotone_tid.map_min
/-- `tid` commutes with `Finset.sup'` over any nonempty finite index set. -/
theorem tid_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    tid (s.sup' hs g) = s.sup' hs (fun i ↦ tid (g i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ hne ih => simp only [Finset.sup'_cons hne, tid_max, ih]
/-- `tid` commutes with `Finset.inf'` over any nonempty finite index set. -/
theorem tid_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    tid (s.inf' hs g) = s.inf' hs (fun i ↦ tid (g i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ hne ih => simp only [Finset.inf'_cons hne, tid_min, ih]
/-- Coordinatewise `TauCeti.Neuromanifold.activation relu` coincides with
`TauCeti.Neuromanifold.reluActivation`. -/
theorem activation_relu_eq_reluActivation {ι : Type*} :
    TauCeti.Neuromanifold.activation (ι := ι) relu =
      TauCeti.Neuromanifold.reluActivation (ι := ι) :=
  (TauCeti.Neuromanifold.reluActivation_def (ι := ι)).symm

/-! ### Part 2: Affine Pieces on `Fin n → ℝ` and Rationality -/

/-- Affine map on `Fin n → ℝ` with constant term `γ₀` and linear coefficients `γ`, realizing
$x \mapsto \gamma_0 + \sum_{r=0}^{n-1} \gamma_r x_r$. -/
noncomputable def affinePieceOfCoeffs {n : ℕ} (γ₀ : ℝ) (γ : Fin n → ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Fin n → ℝ) γ₀ + ∑ r : Fin n, γ r • AffineMap.proj (k := ℝ) (P := fun _ ↦ ℝ) r
/-- Definitional unfolding of `affinePieceOfCoeffs`. -/
theorem affinePieceOfCoeffs_def {n : ℕ} (γ₀ : ℝ) (γ : Fin n → ℝ) :
    affinePieceOfCoeffs γ₀ γ =
      AffineMap.const ℝ (Fin n → ℝ) γ₀ +
        ∑ r : Fin n, γ r • AffineMap.proj (k := ℝ) (P := fun _ ↦ ℝ) r := rfl
private lemma finset_sum_affine_apply {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (F : ι → (V →ᵃ[ℝ] ℝ)) (x : V) : (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
      Finset.sum_insert ha]
private lemma finset_sum_affine_linear {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (F : ι → (V →ᵃ[ℝ] ℝ)) : (∑ i ∈ s, F i).linear = ∑ i ∈ s, (F i).linear := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, AffineMap.add_linear, ih, Finset.sum_insert ha]
/-- Pointwise evaluation of `affinePieceOfCoeffs γ₀ γ` at `x : Fin n → ℝ`. -/
@[simp, grind =] theorem affinePieceOfCoeffs_apply {n : ℕ} (γ₀ : ℝ) (γ x : Fin n → ℝ) :
    affinePieceOfCoeffs γ₀ γ x = γ₀ + ∑ r : Fin n, γ r * x r := by
  rw [affinePieceOfCoeffs_def, FunLike.coe_add, Pi.add_apply, AffineMap.const_apply,
    finset_sum_affine_apply]; rfl
/-- Action of the linear part of `affinePieceOfCoeffs γ₀ γ` on a vector `v : Fin n → ℝ`. -/
@[simp, grind =] theorem affinePieceOfCoeffs_linear_apply {n : ℕ} (γ₀ : ℝ) (γ v : Fin n → ℝ) :
    (affinePieceOfCoeffs γ₀ γ).linear v = ∑ r : Fin n, γ r * v r := by
  rw [affinePieceOfCoeffs_def, AffineMap.add_linear, AffineMap.const_linear, zero_add,
    finset_sum_affine_linear, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]
/-- Every affine map `p : (Fin n → ℝ) →ᵃ[ℝ] ℝ` expands in the standard basis as
`p x = p 0 + ∑ r, p.linear (Pi.single r 1) * x r`. -/
theorem affinePiece_eq_sum_single {n : ℕ} (p : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    p x = p 0 + ∑ r : Fin n, p.linear (Pi.single r 1) * x r := by
  have hx : x = ∑ r : Fin n, x r • Pi.single r (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hmap := p.map_vadd 0 x
  rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at hmap; rw [hmap]; congr 1
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
/-- Bijection between affine pieces `(Fin n → ℝ) →ᵃ[ℝ] ℝ` and coefficient pairs
`(γ₀, γ) : ℝ × (Fin n → ℝ)` sending `p` to `(p 0, fun r ↦ p.linear (Pi.single r 1))`. -/
noncomputable def affinePieceEquivCoeffs {n : ℕ} :
    ((Fin n → ℝ) →ᵃ[ℝ] ℝ) ≃ ℝ × (Fin n → ℝ) where
  toFun p := (p 0, fun r ↦ p.linear (Pi.single r 1))
  invFun c := affinePieceOfCoeffs c.1 c.2
  left_inv p := by ext x; rw [affinePieceOfCoeffs_apply, ← affinePiece_eq_sum_single]
  right_inv := by rintro ⟨γ₀, γ⟩; ext <;> simp [Pi.single_apply]
/-- Forward evaluation of `affinePieceEquivCoeffs`. -/
@[simp, grind =] theorem affinePieceEquivCoeffs_apply {n : ℕ} (p : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    affinePieceEquivCoeffs p = (p 0, fun r ↦ p.linear (Pi.single r 1)) := rfl
/-- Inverse evaluation of `affinePieceEquivCoeffs`. -/
@[simp, grind =] theorem affinePieceEquivCoeffs_symm_apply {n : ℕ} (c : ℝ × (Fin n → ℝ)) :
    affinePieceEquivCoeffs.symm c = affinePieceOfCoeffs c.1 c.2 := rfl
/-- Continuity of any affine piece `p : (Fin n → ℝ) →ᵃ[ℝ] ℝ`. -/
@[fun_prop] theorem continuous_affinePiece {n : ℕ} (p : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Continuous p := by
  rw [show (p : (Fin n → ℝ) → ℝ) = fun x ↦ p 0 + ∑ r : Fin n, p.linear (Pi.single r 1) * x r from
    funext (affinePiece_eq_sum_single p)]
  exact continuous_const.add
    (continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r))
/-- Identity principle for affine pieces on `Fin n → ℝ`: if `p₁` and `p₂` agree on a nonempty
open subset `U ⊆ (Fin n → ℝ)`, then `p₁ = p₂` (valid in every dimension `n : ℕ`, including
`n = 0`). -/
theorem eq_of_eqOn_nonempty_open {n : ℕ} {p₁ p₂ : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    {U : Set (Fin n → ℝ)} (hUopen : IsOpen U) (hUne : U.Nonempty) (hEq : Set.EqOn p₁ p₂ U) :
    p₁ = p₂ := by
  rcases hUne with ⟨x₀, hx₀⟩
  rcases Metric.mem_nhds_iff.mp (hUopen.mem_nhds hx₀) with ⟨ε, hε, hball⟩
  refine AffineMap.ext_linear (LinearMap.pi_ext fun r c ↦ ?_) (hEq hx₀)
  have hyU : (ε / 2) • Pi.single r (1 : ℝ) + x₀ ∈ U := hball <|
    (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun i ↦ by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, add_sub_cancel_right]
      by_cases hir : i = r
      · subst hir; rw [Pi.single_eq_same, mul_one, abs_of_pos (half_pos hε)]; linarith
      · rw [Pi.single_eq_of_ne hir, mul_zero, abs_zero]; exact hε
  have hm₁ := p₁.map_vadd x₀ ((ε / 2) • Pi.single r (1 : ℝ))
  have hm₂ := p₂.map_vadd x₀ ((ε / 2) • Pi.single r (1 : ℝ))
  rw [vadd_eq_add, vadd_eq_add, LinearMap.map_smul, smul_eq_mul] at hm₁ hm₂
  have hr1 : p₁.linear (Pi.single r 1) = p₂.linear (Pi.single r 1) :=
    mul_left_cancel₀ (half_pos hε).ne' (by linarith [hEq hx₀, hEq hyU])
  have hc : Pi.single r c = c • Pi.single r (1 : ℝ) := by ext j; simp [Pi.single_apply]
  rw [hc, LinearMap.map_smul, LinearMap.map_smul, hr1]
/-- Predicate asserting that an affine piece `p : (Fin n → ℝ) →ᵃ[ℝ] ℝ` has rational coefficients:
$p(x) = \gamma_0 + \sum_{r=0}^{n-1} \gamma_r x_r$ with $\gamma_0, \gamma_r \in \mathbb{Q}$. -/
def IsRationalAffine {n : ℕ} (p : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  ∃ (γ₀ : ℚ) (γ : Fin n → ℚ), ∀ x : Fin n → ℝ, p x = (γ₀ : ℝ) + ∑ r : Fin n, (γ r : ℝ) * x r
/-- Definitional unfolding of `IsRationalAffine`. -/
theorem isRationalAffine_def {n : ℕ} (p : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsRationalAffine p =
      ∃ (γ₀ : ℚ) (γ : Fin n → ℚ), ∀ x : Fin n → ℝ,
        p x = (γ₀ : ℝ) + ∑ r : Fin n, (γ r : ℝ) * x r := rfl
/-- Characterization of `IsRationalAffine p` by rationality of `p 0` and all basis directional
derivatives `p.linear (Pi.single r 1)`. -/
@[simp] theorem isRationalAffine_iff_mem_range_ratCast {n : ℕ} {p : (Fin n → ℝ) →ᵃ[ℝ] ℝ} :
    IsRationalAffine p ↔
      p 0 ∈ Set.range ((↑) : ℚ → ℝ) ∧
        ∀ r : Fin n, p.linear (Pi.single r 1) ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine ⟨?_, fun ⟨⟨γ₀, hγ₀⟩, hlin⟩ ↦ ?_⟩
  · rintro ⟨γ₀, γ, hp⟩
    have hpeq : p = affinePieceOfCoeffs (γ₀ : ℝ) (fun r ↦ (γ r : ℝ)) := by
      ext x; rw [hp x, affinePieceOfCoeffs_apply]
    refine ⟨⟨γ₀, by rw [hpeq]; simp⟩, fun r ↦ ⟨γ r, ?_⟩⟩
    rw [hpeq, affinePieceOfCoeffs_linear_apply]; simp [Pi.single_apply]
  · choose γ hγ using hlin
    refine ⟨γ₀, γ, fun x ↦ ?_⟩
    rw [affinePiece_eq_sum_single p x, ← hγ₀]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hγ r]
/-- Constant zero affine piece $\kappa_0^n : (\mathrm{Fin}\,n \to \mathbb{R}) \to^{\mathrm{a}}
\mathbb{R}$. -/
def constAffine0 (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin n → ℝ) 0
/-- Definitional unfolding of `constAffine0`. -/
theorem constAffine0_def (n : ℕ) : constAffine0 n = AffineMap.const ℝ (Fin n → ℝ) 0 := rfl
/-- Pointwise evaluation of `constAffine0 n`. -/
@[simp, grind =] theorem constAffine0_apply (n : ℕ) (x : Fin n → ℝ) : constAffine0 n x = 0 := rfl
/-- Constant one affine piece $\kappa_1^n : (\mathrm{Fin}\,n \to \mathbb{R}) \to^{\mathrm{a}}
\mathbb{R}$. -/
def constAffine1 (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin n → ℝ) 1
/-- Definitional unfolding of `constAffine1`. -/
theorem constAffine1_def (n : ℕ) : constAffine1 n = AffineMap.const ℝ (Fin n → ℝ) 1 := rfl
/-- Pointwise evaluation of `constAffine1 n`. -/
@[simp, grind =] theorem constAffine1_apply (n : ℕ) (x : Fin n → ℝ) : constAffine1 n x = 1 := rfl
/-- Coordinate projection affine piece $\pi_r^n(x) = x_r$. -/
def projAffine (n : ℕ) (r : Fin n) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.proj (k := ℝ) (P := fun _ : Fin n ↦ ℝ) r
/-- Definitional unfolding of `projAffine`. -/
theorem projAffine_def (n : ℕ) (r : Fin n) :
    projAffine n r = AffineMap.proj (k := ℝ) (P := fun _ : Fin n ↦ ℝ) r := rfl
/-- Pointwise evaluation of `projAffine n r`. -/
@[simp, grind =] theorem projAffine_apply (n : ℕ) (r : Fin n) (x : Fin n → ℝ) :
    projAffine n r x = x r := rfl
/-- Composition $g \circ \langle f_1, \dots, f_m \rangle$ of an $m$-ary affine piece `g` with an
$m$-tuple `f` of $n$-ary affine pieces. -/
def compAffineTuple {m n : ℕ} (g : (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (f : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : (Fin n → ℝ) →ᵃ[ℝ] ℝ := g.comp (AffineMap.pi f)
/-- Definitional unfolding of `compAffineTuple`. -/
theorem compAffineTuple_def {m n : ℕ} (g : (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (f : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : compAffineTuple g f = g.comp (AffineMap.pi f) := rfl
/-- Pointwise evaluation of `compAffineTuple g f` at `x : Fin n → ℝ`. -/
@[simp, grind =] theorem compAffineTuple_apply {m n : ℕ} (g : (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (f : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) (x : Fin n → ℝ) :
    compAffineTuple g f x = g (fun j ↦ f j x) := rfl
/-- The zero affine map has rational coefficients. -/
theorem IsRationalAffine.zero (n : ℕ) : IsRationalAffine (0 : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
  ⟨0, 0, fun _ ↦ by simp⟩
/-- `constAffine0 n` has rational coefficients. -/
theorem IsRationalAffine.constAffine0 (n : ℕ) :
    IsRationalAffine (Papers.arxiv_2506_05834.constAffine0 n) := ⟨0, 0, fun _ ↦ by simp⟩
/-- `constAffine1 n` has rational coefficients. -/
theorem IsRationalAffine.constAffine1 (n : ℕ) :
    IsRationalAffine (Papers.arxiv_2506_05834.constAffine1 n) := ⟨1, 0, fun _ ↦ by simp⟩
/-- Every coordinate projection `projAffine n r` has rational coefficients. -/
theorem IsRationalAffine.projAffine (n : ℕ) (r : Fin n) :
    IsRationalAffine (Papers.arxiv_2506_05834.projAffine n r) :=
  ⟨0, Pi.single r 1, fun x ↦ by simp [Pi.single_apply, apply_ite]⟩
/-- Rational affine pieces are closed under addition. -/
theorem IsRationalAffine.add {n : ℕ} {p q : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hp : IsRationalAffine p) (hq : IsRationalAffine q) : IsRationalAffine (p + q) := by
  rw [isRationalAffine_iff_mem_range_ratCast] at hp hq ⊢
  rcases hp with ⟨⟨a₀, ha₀⟩, ha⟩; rcases hq with ⟨⟨b₀, hb₀⟩, hb⟩
  refine ⟨⟨a₀ + b₀, by push_cast; rw [ha₀, hb₀]; rfl⟩, fun r ↦ ?_⟩
  rcases ha r with ⟨ar, har⟩; rcases hb r with ⟨br, hbr⟩
  exact ⟨ar + br, by push_cast; rw [har, hbr]; rfl⟩
/-- Rational affine pieces are closed under negation. -/
theorem IsRationalAffine.neg {n : ℕ} {p : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hp : IsRationalAffine p) : IsRationalAffine (-p) := by
  rw [isRationalAffine_iff_mem_range_ratCast] at hp ⊢
  rcases hp with ⟨⟨a₀, ha₀⟩, ha⟩
  refine ⟨⟨-a₀, by push_cast; rw [ha₀]; rfl⟩, fun r ↦ ?_⟩
  rcases ha r with ⟨ar, har⟩; exact ⟨-ar, by push_cast; rw [har]; rfl⟩
/-- Rational affine pieces are closed under subtraction. -/
theorem IsRationalAffine.sub {n : ℕ} {p q : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hp : IsRationalAffine p) (hq : IsRationalAffine q) : IsRationalAffine (p - q) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg
/-- Rational affine pieces are closed under multiplication by rational scalars. -/
theorem IsRationalAffine.ratSmul {n : ℕ} (q : ℚ) {p : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hp : IsRationalAffine p) : IsRationalAffine ((q : ℝ) • p) := by
  rw [isRationalAffine_iff_mem_range_ratCast] at hp ⊢
  rcases hp with ⟨⟨a₀, ha₀⟩, ha⟩
  refine ⟨⟨q * a₀, by push_cast; rw [ha₀]; rfl⟩, fun r ↦ ?_⟩
  rcases ha r with ⟨ar, har⟩; exact ⟨q * ar, by push_cast; rw [har]; rfl⟩
/-- Rational affine pieces are closed under `compAffineTuple`. -/
theorem IsRationalAffine.compAffineTuple {m n : ℕ} {g : (Fin m → ℝ) →ᵃ[ℝ] ℝ}
    {f : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} (hg : IsRationalAffine g)
    (hf : ∀ j : Fin m, IsRationalAffine (f j)) :
    IsRationalAffine (Papers.arxiv_2506_05834.compAffineTuple g f) := by
  rw [isRationalAffine_iff_mem_range_ratCast] at hg ⊢
  rcases hg with ⟨⟨γ₀, hγ₀⟩, hglin⟩; choose γ hγ using hglin
  have hf' : ∀ j, ∃ (β₀ : ℚ) (β : Fin n → ℚ),
      f j 0 = β₀ ∧ ∀ r, (f j).linear (Pi.single r 1) = β r := fun j ↦ by
    rcases isRationalAffine_iff_mem_range_ratCast.mp (hf j) with ⟨⟨β₀, hβ₀⟩, hflin⟩
    choose β hβ using hflin; exact ⟨β₀, β, hβ₀.symm, fun r ↦ (hβ r).symm⟩
  choose β₀ β hβ₀ hβ using hf'
  refine ⟨⟨γ₀ + ∑ j : Fin m, γ j * β₀ j, ?_⟩, fun r ↦ ⟨∑ j : Fin m, γ j * β j r, ?_⟩⟩
  · symm; rw [compAffineTuple_apply, affinePiece_eq_sum_single g (fun j ↦ f j 0), ← hγ₀]
    push_cast; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hγ j, hβ₀ j]
  · symm; change g.linear ((AffineMap.pi f).linear (Pi.single r 1)) = _
    have hpi : (AffineMap.pi f).linear (Pi.single r 1) =
        ∑ j : Fin m, ((f j).linear (Pi.single r 1)) • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hpi, map_sum]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.map_smul, smul_eq_mul, ← hγ j, hβ j r, mul_comm]

/-! ### Part 3: Piecewise-Affine and Rational McNaughton Functions -/

/-- A function `f : (Fin n → ℝ) → ℝ` is piecewise affine into `[0, 1]` on `McNaughton.unitCube n`
if it is continuous on `unitCube n`, maps `unitCube n` into `[0, 1]`, and agrees at every point of
`unitCube n` with one of finitely many real affine pieces. -/
def IsPiecewiseAffineOnCube (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn f (McNaughton.unitCube n) ∧
    (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ), ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x
/-- Definitional unfolding of `IsPiecewiseAffineOnCube`. -/
theorem isPiecewiseAffineOnCube_def (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    IsPiecewiseAffineOnCube n f =
      (ContinuousOn f (McNaughton.unitCube n) ∧
        (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
        ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
          ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x) := rfl
/-- Logical equivalence unfolding `IsPiecewiseAffineOnCube`. -/
@[simp, grind =] theorem isPiecewiseAffineOnCube_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsPiecewiseAffineOnCube n f ↔
      ContinuousOn f (McNaughton.unitCube n) ∧
        (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
        ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
          ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x := Iff.rfl
/-- A function `f : (Fin n → ℝ) → ℝ` is a rational McNaughton function on `McNaughton.unitCube n`
if it is continuous on `unitCube n`, maps `unitCube n` into `[0, 1]`, and agrees at every point of
`unitCube n` with one of finitely many rational-coefficient affine pieces. -/
def IsRationalMcNaughton (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn f (McNaughton.unitCube n) ∧
    (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
      (∀ p ∈ P, IsRationalAffine p) ∧ ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x
/-- Definitional unfolding of `IsRationalMcNaughton`. -/
theorem isRationalMcNaughton_def (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    IsRationalMcNaughton n f =
      (ContinuousOn f (McNaughton.unitCube n) ∧
        (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
        ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
          (∀ p ∈ P, IsRationalAffine p) ∧ ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x) := rfl
/-- Logical equivalence unfolding `IsRationalMcNaughton`. -/
@[simp, grind =] theorem isRationalMcNaughton_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsRationalMcNaughton n f ↔
      ContinuousOn f (McNaughton.unitCube n) ∧
        (∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) ∧
        ∃ P : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
          (∀ p ∈ P, IsRationalAffine p) ∧
            ∀ x ∈ McNaughton.unitCube n, ∃ p ∈ P, f x = p x := Iff.rfl
/-- Every rational McNaughton function on `unitCube n` is piecewise affine on `unitCube n`. -/
theorem IsRationalMcNaughton.isPiecewiseAffineOnCube {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsRationalMcNaughton n f) : IsPiecewiseAffineOnCube n f :=
  let ⟨hc, hb, P, _, hcov⟩ := hf; ⟨hc, hb, P, hcov⟩
private noncomputable def affinePieceOfIntForm {n : ℕ} (h : McNaughton.IntAffineForm n) :
    (Fin n → ℝ) →ᵃ[ℝ] ℝ := affinePieceOfCoeffs (h.const : ℝ) (fun r ↦ (h.coeffs r : ℝ))
/-- Every integer-coefficient McNaughton function (`McNaughton.IsMcNaughtonFunction n f`) is a
rational McNaughton function. -/
theorem isRationalMcNaughton_of_isMcNaughtonFunction {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : McNaughton.IsMcNaughtonFunction n f) : IsRationalMcNaughton n f := by
  classical
  rcases hf with ⟨H, hc, hb, hcov⟩
  refine ⟨hc, hb, H.image affinePieceOfIntForm, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩
    exact ⟨h.const, fun r ↦ h.coeffs r, fun _ ↦ by simp [affinePieceOfIntForm]⟩
  · rcases hcov x hx with ⟨h, hh, hfx⟩
    exact ⟨affinePieceOfIntForm h, Finset.mem_image_of_mem _ hh,
      by simp [affinePieceOfIntForm, McNaughton.IntAffineForm.evalReal_def, hfx]⟩
/-- Strictness of `IsRationalMcNaughton` over `McNaughton.IsMcNaughtonFunction`: the constant
function `1 / 2` on `[0, 1]^1` is a rational McNaughton function that is not an integer-coefficient
McNaughton function. -/
theorem exists_isRationalMcNaughton_not_isMcNaughtonFunction :
    ∃ f : (Fin 1 → ℝ) → ℝ, IsRationalMcNaughton 1 f ∧ ¬ McNaughton.IsMcNaughtonFunction 1 f := by
  refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_, ?_⟩
  · refine ⟨continuousOn_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      {affinePieceOfCoeffs (1 / 2 : ℝ) 0}, fun p hp ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hp]; exact ⟨1 / 2, 0, fun _ ↦ by simp⟩
    · exact ⟨affinePieceOfCoeffs (1 / 2 : ℝ) 0, Finset.mem_singleton_self _, by simp⟩
  · rintro ⟨H, _, _, hcov⟩
    rcases hcov 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩) with ⟨h, _, hh0⟩
    simp only [McNaughton.IntAffineForm.evalReal_def, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero] at hh0
    have h2 : (1 : ℤ) = 2 * h.const := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega

/-! ### Part 4: Cube Polyhedra and Subspace Interior -/

/-- Polyhedron in `McNaughton.unitCube n` cut out by finite affine linear inequalities
`{x ∈ unitCube n | ∀ g ∈ H, 0 ≤ g x}`. -/
def polyhedronOfConstraints {n : ℕ} (H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ McNaughton.unitCube n | ∀ g ∈ H, 0 ≤ g x}
/-- Definitional unfolding of `polyhedronOfConstraints`. -/
theorem polyhedronOfConstraints_def {n : ℕ} (H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    polyhedronOfConstraints H = {x ∈ McNaughton.unitCube n | ∀ g ∈ H, 0 ≤ g x} := rfl
/-- Membership characterization for `polyhedronOfConstraints H`. -/
@[simp, grind =] theorem mem_polyhedronOfConstraints_iff {n : ℕ}
    {H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} {x : Fin n → ℝ} :
    x ∈ polyhedronOfConstraints H ↔ x ∈ McNaughton.unitCube n ∧ ∀ g ∈ H, 0 ≤ g x := Iff.rfl
/-- Union of constraint sets corresponds to intersecting `polyhedronOfConstraints` inside
`unitCube n`. -/
theorem polyhedronOfConstraints_union {n : ℕ} [DecidableEq ((Fin n → ℝ) →ᵃ[ℝ] ℝ)]
    (H₁ H₂ : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    polyhedronOfConstraints (H₁ ∪ H₂) =
      polyhedronOfConstraints H₁ ∩ {x : Fin n → ℝ | ∀ g ∈ H₂, 0 ≤ g x} := by
  ext x
  simp only [mem_polyhedronOfConstraints_iff, Finset.mem_union, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨hx, fun g hg ↦ h g (Or.inl hg)⟩, fun g hg ↦ h g (Or.inr hg)⟩,
    fun ⟨⟨hx, h₁⟩, h₂⟩ ↦ ⟨hx, fun g hg ↦ hg.elim (h₁ g) (h₂ g)⟩⟩

/-- Bundled polyhedral region inside the $n$-dimensional unit cube `[0, 1]^n`, cut out by finitely
many affine linear half-space constraints `0 ≤ g x`. -/
@[ext]
structure CubePolyhedron (n : ℕ) where
  /-- Underlying subset of `Fin n → ℝ`. -/
  carrier : Set (Fin n → ℝ)
  /-- Existence of a finite set of affine inequalities cutting out `carrier` in `unitCube n`. -/
  exists_constraints : ∃ H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
    carrier = polyhedronOfConstraints H

namespace CubePolyhedron
variable {n : ℕ}
/-- `SetLike` coercion from `CubePolyhedron n` to `Set (Fin n → ℝ)`. -/
instance instSetLike : SetLike (CubePolyhedron n) (Fin n → ℝ) where
  coe := carrier
  coe_injective p q h := by cases p; cases q; congr
/-- Membership in `Ω : CubePolyhedron n` coincides with membership in `Ω.carrier`. -/
@[simp] theorem mem_carrier {Ω : CubePolyhedron n} {x : Fin n → ℝ} :
    x ∈ Ω.carrier ↔ x ∈ Ω := Iff.rfl
/-- Coercion of `CubePolyhedron.mk s hs` to `Set (Fin n → ℝ)` equals `s`. -/
@[simp] theorem coe_mk (s : Set (Fin n → ℝ)) (hs) :
    ((⟨s, hs⟩ : CubePolyhedron n) : Set (Fin n → ℝ)) = s := rfl
/-- Construct a `CubePolyhedron n` directly from a finite constraint set `H`. -/
def ofConstraints (H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : CubePolyhedron n :=
  ⟨polyhedronOfConstraints H, ⟨H, by rfl⟩⟩
/-- Underlying set of `ofConstraints H`. -/
@[simp, grind =] theorem coe_ofConstraints (H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    (ofConstraints H : Set (Fin n → ℝ)) = polyhedronOfConstraints H := rfl
/-- Membership in `ofConstraints H`. -/
@[simp, grind =] theorem mem_ofConstraints_iff {H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}
    {x : Fin n → ℝ} :
    x ∈ ofConstraints H ↔ x ∈ McNaughton.unitCube n ∧ ∀ g ∈ H, 0 ≤ g x := Iff.rfl
/-- The full unit cube `[0, 1]^n` as a `CubePolyhedron n` cut out by `∅`. -/
def unitCube (n : ℕ) : CubePolyhedron n := ⟨McNaughton.unitCube n, by exact ⟨∅, by ext x; simp⟩⟩
/-- Underlying set of `CubePolyhedron.unitCube n`. -/
@[simp, grind =] theorem coe_unitCube (n : ℕ) :
    (unitCube n : Set (Fin n → ℝ)) = McNaughton.unitCube n := rfl
/-- Membership in `CubePolyhedron.unitCube n`. -/
@[simp, grind =] theorem mem_unitCube_iff {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ x ∈ McNaughton.unitCube n := Iff.rfl
/-- Extension of `Ω : CubePolyhedron n` by an additional finite set `H'` of affine constraints
`0 ≤ g x`. -/
def extend (Ω : CubePolyhedron n) (H' : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : CubePolyhedron n where
  carrier := (Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | ∀ g ∈ H', 0 ≤ g x}
  exists_constraints := by
    classical
    rcases Ω.exists_constraints with ⟨H, hH⟩
    exact ⟨H ∪ H', by rw [polyhedronOfConstraints_union, ← hH]; rfl⟩
/-- Underlying set of `Ω.extend H'`. -/
@[simp, grind =] theorem coe_extend (Ω : CubePolyhedron n)
    (H' : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    (Ω.extend H' : Set (Fin n → ℝ)) =
      (Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | ∀ g ∈ H', 0 ≤ g x} := rfl
/-- Membership in `Ω.extend H'`. -/
@[simp, grind =] theorem mem_extend_iff {Ω : CubePolyhedron n}
    {H' : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} {x : Fin n → ℝ} :
    x ∈ Ω.extend H' ↔ x ∈ Ω ∧ ∀ g ∈ H', 0 ≤ g x := Iff.rfl
/-- Every `CubePolyhedron n` is contained in `McNaughton.unitCube n`. -/
theorem subset_unitCube (Ω : CubePolyhedron n) :
    (Ω : Set (Fin n → ℝ)) ⊆ McNaughton.unitCube n := by
  rcases Ω.exists_constraints with ⟨H, hH⟩
  intro x hx; exact ((Set.ext_iff.mp hH x).mp hx).1
/-- Every `CubePolyhedron n` is closed in `Fin n → ℝ`. -/
theorem isClosed (Ω : CubePolyhedron n) : IsClosed (Ω : Set (Fin n → ℝ)) := by
  rcases Ω.exists_constraints with ⟨H, hH⟩
  have heq : Ω.carrier = McNaughton.unitCube n ∩ ⋂ g ∈ H, {x : Fin n → ℝ | 0 ≤ g x} := by
    rw [hH]; ext x; simp
  change IsClosed Ω.carrier; rw [heq]
  exact (McNaughton.isClosed_unitCube n).inter
    (isClosed_biInter fun g _ ↦ isClosed_le continuous_const (continuous_affinePiece g))
/-- Every `CubePolyhedron n` is compact in `Fin n → ℝ`. -/
theorem isCompact (Ω : CubePolyhedron n) : IsCompact (Ω : Set (Fin n → ℝ)) :=
  (McNaughton.isCompact_unitCube n).of_isClosed_subset Ω.isClosed Ω.subset_unitCube
/-- Every `CubePolyhedron n` is convex over `ℝ`. -/
theorem convex (Ω : CubePolyhedron n) : Convex ℝ (Ω : Set (Fin n → ℝ)) := by
  rcases Ω.exists_constraints with ⟨H, hH⟩
  change Convex ℝ Ω.carrier; rw [hH]
  intro x hx y hy a b ha hb hab
  refine ⟨McNaughton.convex_unitCube n hx.1 hy.1 ha hb hab, fun g hg ↦ ?_⟩
  rw [Convex.combo_affine_apply hab]
  exact add_nonneg (mul_nonneg ha (hx.2 g hg)) (mul_nonneg hb (hy.2 g hg))
end CubePolyhedron

/-- Predicate asserting that `Ω : CubePolyhedron n` can be cut out in `unitCube n` by finitely many
rational-coefficient affine inequalities. -/
def IsRationalPolyhedron {n : ℕ} (Ω : CubePolyhedron n) : Prop :=
  ∃ H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
    (Ω : Set (Fin n → ℝ)) = polyhedronOfConstraints H ∧ ∀ g ∈ H, IsRationalAffine g
/-- Definitional unfolding of `IsRationalPolyhedron`. -/
theorem isRationalPolyhedron_def {n : ℕ} (Ω : CubePolyhedron n) :
    IsRationalPolyhedron Ω =
      (∃ H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
        (Ω : Set (Fin n → ℝ)) = polyhedronOfConstraints H ∧ ∀ g ∈ H, IsRationalAffine g) := rfl
/-- `CubePolyhedron.ofConstraints H` is rational whenever all `g ∈ H` are rational affine. -/
theorem IsRationalPolyhedron.ofConstraints {n : ℕ} {H : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}
    (hH : ∀ g ∈ H, IsRationalAffine g) :
    IsRationalPolyhedron (CubePolyhedron.ofConstraints H) := ⟨H, rfl, hH⟩
/-- The unit cube `CubePolyhedron.unitCube n` is a rational polyhedron. -/
theorem IsRationalPolyhedron.unitCube (n : ℕ) :
    IsRationalPolyhedron (CubePolyhedron.unitCube n) :=
  ⟨∅, by ext x; simp, fun _ hg ↦ absurd hg (Finset.notMem_empty _)⟩
/-- Extending a rational polyhedron by rational affine constraints yields a rational polyhedron. -/
theorem IsRationalPolyhedron.extend {n : ℕ} {Ω : CubePolyhedron n}
    {H' : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} (hΩ : IsRationalPolyhedron Ω)
    (hH' : ∀ g ∈ H', IsRationalAffine g) : IsRationalPolyhedron (Ω.extend H') := by
  classical
  rcases hΩ with ⟨H, hH, hHrat⟩
  refine ⟨H ∪ H', ?_, fun g hg ↦ (Finset.mem_union.mp hg).elim (hHrat g) (hH' g)⟩
  rw [CubePolyhedron.coe_extend, hH, polyhedronOfConstraints_union]

/-- Topological interior $\Omega^\circ$ of $\Omega \subseteq \mathbb{R}^n$ relative to the subspace
topology on `[0, 1]^n` (`McNaughton.unitCube n`). -/
def cubeInterior {n : ℕ} (Ω : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  Subtype.val '' interior ((Subtype.val : McNaughton.unitCube n → (Fin n → ℝ)) ⁻¹' Ω)
/-- Definitional unfolding of `cubeInterior`. -/
theorem cubeInterior_def {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    cubeInterior Ω =
      Subtype.val '' interior ((Subtype.val : McNaughton.unitCube n → (Fin n → ℝ)) ⁻¹' Ω) := rfl
/-- `cubeInterior Ω` is contained in both `Ω` and `McNaughton.unitCube n`. -/
theorem cubeInterior_subset {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    cubeInterior Ω ⊆ Ω ∩ McNaughton.unitCube n := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨Set.mem_preimage.mp (interior_subset hu), u.2⟩
/-- Monotonicity of `cubeInterior`. -/
theorem cubeInterior_mono {n : ℕ} {Ω₁ Ω₂ : Set (Fin n → ℝ)} (h : Ω₁ ⊆ Ω₂) :
    cubeInterior Ω₁ ⊆ cubeInterior Ω₂ := Set.image_mono (interior_mono (Set.preimage_mono h))
private def openCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ r : Fin n, 0 < x r ∧ x r < 1}
private lemma isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  rw [show openCube n = ⋂ r : Fin n, {x : Fin n → ℝ | 0 < x r ∧ x r < 1} by ext x; simp [openCube]]
  exact isOpen_iInter_of_finite fun r ↦
    (isOpen_lt continuous_const (continuous_apply r)).inter
      (isOpen_lt (continuous_apply r) continuous_const)
private lemma openCube_subset_unitCube (n : ℕ) : openCube n ⊆ McNaughton.unitCube n :=
  fun _ hx r ↦ ⟨(hx r).1.le, (hx r).2.le⟩
private lemma unitCube_subset_closure_openCube (n : ℕ) :
    McNaughton.unitCube n ⊆ closure (openCube n) := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_ltε : t < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨fun r ↦ (1 - t) * x r + t * (1 / 2), fun r ↦ ?_, (dist_pi_lt_iff hε).mpr fun r ↦ ?_⟩
  · have hxr := hx r; have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1; exact ⟨by nlinarith, by nlinarith⟩
  · rw [Real.dist_eq, show x r - ((1 - t) * x r + t * (1 / 2)) = t * (x r - 1 / 2) by ring,
      abs_mul, abs_of_pos ht_pos]
    have hxr := hx r
    have habs : |x r - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
/-- Ambient interior is contained in `cubeInterior` for any subset `Ω ⊆ McNaughton.unitCube n`. -/
theorem interior_subset_cubeInterior {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : Ω ⊆ McNaughton.unitCube n) : interior Ω ⊆ cubeInterior Ω := fun x hx ↦
  let hxcube : x ∈ McNaughton.unitCube n := hΩ (interior_subset hx)
  ⟨⟨x, hxcube⟩, mem_interior.mpr ⟨Subtype.val ⁻¹' interior Ω, Set.preimage_mono interior_subset,
    isOpen_interior.preimage continuous_subtype_val, hx⟩, rfl⟩
/-- For any subsets `Ω₁, Ω₂ ⊆ McNaughton.unitCube n` (in every dimension `n : ℕ`, including
`n = 0`), disjointness of subspace interiors `cubeInterior Ω₁` and `cubeInterior Ω₂` is equivalent
to disjointness of ambient interiors `interior Ω₁` and `interior Ω₂`. -/
theorem disjoint_cubeInterior_iff_disjoint_interior {n : ℕ} {Ω₁ Ω₂ : Set (Fin n → ℝ)}
    (h₁ : Ω₁ ⊆ McNaughton.unitCube n) (h₂ : Ω₂ ⊆ McNaughton.unitCube n) :
    Disjoint (cubeInterior Ω₁) (cubeInterior Ω₂) ↔ Disjoint (interior Ω₁) (interior Ω₂) := by
  refine ⟨fun hdisj ↦ hdisj.mono (interior_subset_cubeInterior h₁)
    (interior_subset_cubeInterior h₂), fun hdisj ↦ ?_⟩
  rw [Set.disjoint_left] at hdisj ⊢
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  obtain rfl : u₁ = u₂ := Subtype.ext heq.symm
  let U₁ : Set (McNaughton.unitCube n) := interior (Subtype.val ⁻¹' Ω₁)
  let U₂ : Set (McNaughton.unitCube n) := interior (Subtype.val ⁻¹' Ω₂)
  rcases isOpen_induced_iff.mp ((isOpen_interior : IsOpen U₁).inter (isOpen_interior : IsOpen U₂))
    with ⟨W, hWopen, hWpre⟩
  have huW : u₁.1 ∈ W := by change u₁ ∈ Subtype.val ⁻¹' W; rw [hWpre]; exact ⟨hu₁, hu₂⟩
  rcases mem_closure_iff.mp (unitCube_subset_closure_openCube n u₁.2) W hWopen huW with
    ⟨y, hyW, hyOpen⟩
  have hsub : W ∩ openCube n ⊆ Ω₁ ∩ Ω₂ := fun z ⟨hzW, hzOpen⟩ ↦ by
    have hzmem : (⟨z, openCube_subset_unitCube n hzOpen⟩ : McNaughton.unitCube n) ∈ U₁ ∩ U₂ :=
      hWpre ▸ hzW
    exact ⟨Set.mem_preimage.mp (interior_subset hzmem.1),
      Set.mem_preimage.mp (interior_subset hzmem.2)⟩
  exact hdisj
    (mem_interior.mpr ⟨W ∩ openCube n, fun z hz ↦ (hsub hz).1,
      hWopen.inter (isOpen_openCube n), hyW, hyOpen⟩)
    (mem_interior.mpr ⟨W ∩ openCube n, fun z hz ↦ (hsub hz).2,
      hWopen.inter (isOpen_openCube n), hyW, hyOpen⟩)
/-- Subspace interior disjointness and ambient interior disjointness coincide for any two cube
polyhedra `Ω₁, Ω₂ : CubePolyhedron n`. -/
theorem CubePolyhedron.disjoint_cubeInterior_iff_disjoint_interior {n : ℕ}
    (Ω₁ Ω₂ : CubePolyhedron n) :
    Disjoint (cubeInterior (Ω₁ : Set (Fin n → ℝ))) (cubeInterior (Ω₂ : Set (Fin n → ℝ))) ↔
      Disjoint (interior (Ω₁ : Set (Fin n → ℝ))) (interior (Ω₂ : Set (Fin n → ℝ))) :=
  Papers.arxiv_2506_05834.disjoint_cubeInterior_iff_disjoint_interior
    Ω₁.subset_unitCube Ω₂.subset_unitCube

/-! ### Part 5: Regional Formats, Lattice Property, Lattice Representation, and Splitting -/

/-- Function `p` is above `q` over region `Ω` if `q x ≤ p x` for every `x ∈ Ω`. -/
def IsAboveOn {n : ℕ} (p q : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : Prop := ∀ x ∈ Ω, q x ≤ p x
/-- Definitional unfolding of `IsAboveOn`. -/
theorem isAboveOn_def {n : ℕ} (p q : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) :
    IsAboveOn p q Ω = (∀ x ∈ Ω, q x ≤ p x) := rfl
/-- Logical equivalence unfolding `IsAboveOn`. -/
@[simp, grind =] theorem isAboveOn_iff {n : ℕ} {p q : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} : IsAboveOn p q Ω ↔ ∀ x ∈ Ω, q x ≤ p x := Iff.rfl
/-- Reflexivity of `IsAboveOn`. -/
theorem IsAboveOn.refl {n : ℕ} (p : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) :
    IsAboveOn p p Ω := fun _ _ ↦ le_rfl

/-- Indexed regional representation of an $n$-variable function by `m` pairs `(piece i, region i)`
of affine linear pieces and cube polyhedra. -/
structure RegionalEncoding (n m : ℕ) where
  /-- The $i$-th affine linear piece $p_i : (\mathrm{Fin}\,n \to \mathbb{R}) \to^{\mathrm{a}}
  \mathbb{R}$. -/
  piece : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)
  /-- The $i$-th polyhedral region $\Omega_i \subseteq [0, 1]^n$. -/
  region : Fin m → CubePolyhedron n

namespace RegionalEncoding
variable {n m : ℕ}
/-- `E` encodes `f` in the pre-closed regional format if each `E.piece i` agrees with `f` on
`E.region i`, the regions cover `McNaughton.unitCube n`, and distinct indices have disjoint
subspace interiors `cubeInterior`. -/
def IsPreClosedRegionalFor (E : RegionalEncoding n m) (f : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i : Fin m, ∀ x ∈ E.region i, f x = E.piece i x) ∧
    (⋃ i : Fin m, (E.region i : Set (Fin n → ℝ))) = McNaughton.unitCube n ∧
    Pairwise (fun i j : Fin m ↦
      Disjoint (cubeInterior (E.region i : Set (Fin n → ℝ)))
        (cubeInterior (E.region j : Set (Fin n → ℝ))))
/-- Definitional unfolding of `IsPreClosedRegionalFor`. -/
theorem isPreClosedRegionalFor_def (E : RegionalEncoding n m) (f : (Fin n → ℝ) → ℝ) :
    E.IsPreClosedRegionalFor f =
      ((∀ i : Fin m, ∀ x ∈ E.region i, f x = E.piece i x) ∧
        (⋃ i : Fin m, (E.region i : Set (Fin n → ℝ))) = McNaughton.unitCube n ∧
        Pairwise (fun i j : Fin m ↦
          Disjoint (cubeInterior (E.region i : Set (Fin n → ℝ)))
            (cubeInterior (E.region j : Set (Fin n → ℝ))))) := rfl
/-- Any pre-closed regional encoding on `unitCube n` has at least one region (`Finset.univ` is
nonempty), witnessed by covering `0 ∈ McNaughton.unitCube n`. -/
theorem IsPreClosedRegionalFor.univ_nonempty {E : RegionalEncoding n m} {f : (Fin n → ℝ) → ℝ}
    (hE : E.IsPreClosedRegionalFor f) : (Finset.univ : Finset (Fin m)).Nonempty := by
  have h0 : (0 : Fin n → ℝ) ∈ ⋃ i : Fin m, (E.region i : Set (Fin n → ℝ)) := by
    rw [hE.2.1]; exact fun _ ↦ ⟨le_rfl, zero_le_one⟩
  rcases Set.mem_iUnion.mp h0 with ⟨i, _⟩; exact ⟨i, Finset.mem_univ i⟩
/-- Any function `f` admitting a pre-closed regional encoding `E` is continuous on
`McNaughton.unitCube n`. -/
theorem IsPreClosedRegionalFor.continuousOn {E : RegionalEncoding n m} {f : (Fin n → ℝ) → ℝ}
    (hE : E.IsPreClosedRegionalFor f) : ContinuousOn f (McNaughton.unitCube n) := by
  rw [continuousOn_iff_isClosed]; intro s hs
  refine ⟨⋃ i : Fin m, (E.region i : Set (Fin n → ℝ)) ∩ (E.piece i) ⁻¹' s,
    isClosed_iUnion_of_finite fun i ↦
      (E.region i).isClosed.inter (hs.preimage (continuous_affinePiece (E.piece i))), ?_⟩
  ext x; constructor
  · rintro ⟨hxPre, hxCube⟩
    rcases Set.mem_iUnion.mp (hE.2.1.symm ▸ hxCube) with ⟨i, hxi⟩
    exact ⟨Set.mem_iUnion.mpr ⟨i, hxi, by change E.piece i x ∈ s; rwa [← hE.1 i x hxi]⟩,
      (E.region i).subset_unitCube hxi⟩
  · rintro ⟨hxU, hxCube⟩
    rcases Set.mem_iUnion.mp hxU with ⟨i, hxi, hxps⟩
    exact ⟨by change f x ∈ s; rw [hE.1 i x hxi]; exact hxps, hxCube⟩
/-- `E` has rational pieces and rational polyhedral regions. -/
def IsRationalRegional (E : RegionalEncoding n m) : Prop :=
  (∀ i : Fin m, IsRationalAffine (E.piece i)) ∧ ∀ i : Fin m, IsRationalPolyhedron (E.region i)
/-- Definitional unfolding of `IsRationalRegional`. -/
theorem isRationalRegional_def (E : RegionalEncoding n m) :
    E.IsRationalRegional =
      ((∀ i : Fin m, IsRationalAffine (E.piece i)) ∧
        ∀ i : Fin m, IsRationalPolyhedron (E.region i)) := rfl
/-- Any `[0, 1]`-valued function encoded by a rational pre-closed regional encoding is a rational
McNaughton function. -/
theorem IsPreClosedRegionalFor.isRationalMcNaughton {E : RegionalEncoding n m}
    {f : (Fin n → ℝ) → ℝ} (hE : E.IsPreClosedRegionalFor f) (hRat : E.IsRationalRegional)
    (hb : ∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1) : IsRationalMcNaughton n f := by
  classical
  refine ⟨hE.continuousOn, hb, Finset.univ.image E.piece, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hRat.1 i
  · rcases Set.mem_iUnion.mp (hE.2.1.symm ▸ hx) with ⟨i, hxi⟩
    exact ⟨E.piece i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hE.1 i x hxi⟩
/-- The lattice property for `E`: for all `i ≠ j`, there exists `k` such that `E.piece i` is above
`E.piece k` on `E.region i` and `E.piece k` is above `E.piece j` on `E.region j`. -/
def HasLatticeProperty (E : RegionalEncoding n m) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∃ k : Fin m,
    IsAboveOn (E.piece i) (E.piece k) (E.region i) ∧
      IsAboveOn (E.piece k) (E.piece j) (E.region j)
/-- Definitional unfolding of `HasLatticeProperty`. -/
theorem hasLatticeProperty_def (E : RegionalEncoding n m) :
    E.HasLatticeProperty =
      (∀ i j : Fin m, i ≠ j → ∃ k : Fin m,
        IsAboveOn (E.piece i) (E.piece k) (E.region i) ∧
          IsAboveOn (E.piece k) (E.piece j) (E.region j)) := rfl
/-- `E` encodes `f` in the closed regional format if it encodes `f` in the pre-closed regional
format and satisfies the lattice property. -/
def IsClosedRegionalFor (E : RegionalEncoding n m) (f : (Fin n → ℝ) → ℝ) : Prop :=
  E.IsPreClosedRegionalFor f ∧ E.HasLatticeProperty
/-- Definitional unfolding of `IsClosedRegionalFor`. -/
theorem isClosedRegionalFor_def (E : RegionalEncoding n m) (f : (Fin n → ℝ) → ℝ) :
    E.IsClosedRegionalFor f = (E.IsPreClosedRegionalFor f ∧ E.HasLatticeProperty) := rfl
/-- Number of nonempty polyhedral regions in `E` (regional complexity metric). -/
noncomputable def nonemptyRegionCount (E : RegionalEncoding n m) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ (E.region i : Set (Fin n → ℝ)).Nonempty).card
/-- Number of distinct ordered region pairs `(i, j)` (`i ≠ j`) that violate the lattice property in
`E` (degree of falsification of the lattice property). -/
noncomputable def latticeViolationCount (E : RegionalEncoding n m) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun ij ↦
    ij.1 ≠ ij.2 ∧ ¬ ∃ k : Fin m,
      IsAboveOn (E.piece ij.1) (E.piece k) (E.region ij.1) ∧
        IsAboveOn (E.piece k) (E.piece ij.2) (E.region ij.2)).card
/-- `E.latticeViolationCount = 0` if and only if `E` satisfies `HasLatticeProperty`. -/
@[simp] theorem latticeViolationCount_eq_zero_iff (E : RegionalEncoding n m) :
    E.latticeViolationCount = 0 ↔ E.HasLatticeProperty := by
  classical
  unfold latticeViolationCount HasLatticeProperty
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i j hij ↦ by
      by_contra hno
      exact @h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) ⟨hij, hno⟩,
    fun h ⟨i, j⟩ _ ⟨hij, hno⟩ ↦ hno (h i j hij)⟩
/-- Indices `k : Fin m` whose affine piece `E.piece k` is above `E.piece j` over `E.region j`. -/
noncomputable def aboveIndices (E : RegionalEncoding n m) (j : Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun k : Fin m ↦ IsAboveOn (E.piece k) (E.piece j) (E.region j)
/-- Membership characterization for `E.aboveIndices j`. -/
@[simp] theorem mem_aboveIndices_iff (E : RegionalEncoding n m) (j k : Fin m) :
    k ∈ E.aboveIndices j ↔ IsAboveOn (E.piece k) (E.piece j) (E.region j) := by
  classical simp [aboveIndices]
/-- `j` always belongs to `E.aboveIndices j`. -/
theorem mem_aboveIndices_self (E : RegionalEncoding n m) (j : Fin m) : j ∈ E.aboveIndices j :=
  (E.mem_aboveIndices_iff j j).mpr (IsAboveOn.refl _ _)
/-- `E.aboveIndices j` is always nonempty, witnessed by `j`. -/
theorem aboveIndices_nonempty (E : RegionalEncoding n m) (j : Fin m) :
    (E.aboveIndices j).Nonempty := ⟨j, E.mem_aboveIndices_self j⟩
/-- Region minimum function $f_{\Omega_j}(x) = \min \{ p_k(x) \mid p_k \text{ is above } p_j
\text{ over } \Omega_j \}$. -/
noncomputable def regionMinFun (E : RegionalEncoding n m) (j : Fin m) (x : Fin n → ℝ) : ℝ :=
  (E.aboveIndices j).inf' (E.aboveIndices_nonempty j) (fun k ↦ E.piece k x)
/-- Definitional unfolding of `regionMinFun`. -/
theorem regionMinFun_def (E : RegionalEncoding n m) (j : Fin m) (x : Fin n → ℝ) :
    E.regionMinFun j x =
      (E.aboveIndices j).inf' (E.aboveIndices_nonempty j) (fun k ↦ E.piece k x) := rfl
/-- On `E.region j`, `E.regionMinFun j` coincides with `E.piece j`. -/
theorem regionMinFun_eq_piece_of_mem (E : RegionalEncoding n m) (j : Fin m) {x : Fin n → ℝ}
    (hx : x ∈ E.region j) : E.regionMinFun j x = E.piece j x :=
  le_antisymm (Finset.inf'_le (fun k ↦ E.piece k x) (E.mem_aboveIndices_self j))
    (Finset.le_inf' (E.aboveIndices_nonempty j) _ fun k hk ↦
      (E.mem_aboveIndices_iff j k).mp hk x hx)
/-- Under `E.IsClosedRegionalFor f`, every `E.regionMinFun j` bounds `f` from below across the
entire unit cube `[0, 1]^n`. -/
theorem regionMinFun_le_of_isClosedRegionalFor {E : RegionalEncoding n m} {f : (Fin n → ℝ) → ℝ}
    (hE : E.IsClosedRegionalFor f) (j : Fin m) {x : Fin n → ℝ} (hx : x ∈ McNaughton.unitCube n) :
    E.regionMinFun j x ≤ f x := by
  rcases Set.mem_iUnion.mp (hE.1.2.1.symm ▸ hx) with ⟨i, hxi⟩; rw [hE.1.1 i x hxi]
  by_cases hij : i = j
  · subst hij; exact (E.regionMinFun_eq_piece_of_mem i hxi).le
  · rcases hE.2 i j hij with ⟨k, hik, hkj⟩
    exact (Finset.inf'_le (fun r ↦ E.piece r x) ((E.mem_aboveIndices_iff j k).mpr hkj)).trans
      (hik x hxi)
/-- Min-max lattice representation theorem for closed regional encodings: if `E` encodes `f` in
the closed regional format, then `f x = max_{j} f_{\Omega_j}(x)` for all `x ∈ [0, 1]^n`. -/
theorem eq_sup'_regionMinFun_of_isClosedRegionalFor {E : RegionalEncoding n m}
    {f : (Fin n → ℝ) → ℝ} (hE : E.IsClosedRegionalFor f) {x : Fin n → ℝ}
    (hx : x ∈ McNaughton.unitCube n) :
    f x = Finset.univ.sup' hE.1.univ_nonempty (fun j ↦ E.regionMinFun j x) := by
  refine le_antisymm ?_
    (Finset.sup'_le hE.1.univ_nonempty _ fun j _ ↦ E.regionMinFun_le_of_isClosedRegionalFor hE j hx)
  rcases Set.mem_iUnion.mp (hE.1.2.1.symm ▸ hx) with ⟨i, hxi⟩
  rw [hE.1.1 i x hxi, ← E.regionMinFun_eq_piece_of_mem i hxi]
  exact Finset.le_sup' (fun j ↦ E.regionMinFun j x) (Finset.mem_univ i)
end RegionalEncoding

/-- Finite-set regional representation $\Xi$ consisting of pairs $\langle p, \Omega \rangle$ of
affine pieces and cube polyhedra. -/
abbrev RegionalSet (n : ℕ) : Type := Finset (((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n)

namespace RegionalSet
variable {n : ℕ}
/-- `Ξ` encodes `f` in the pre-closed regional format as a finite set of `(piece, region)` pairs. -/
def IsPreClosedRegionalSetFor (Ξ : RegionalSet n) (f : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ pr ∈ Ξ, ∀ x ∈ pr.2, f x = pr.1 x) ∧
    (⋃ pr ∈ Ξ, (pr.2 : Set (Fin n → ℝ))) = McNaughton.unitCube n ∧
    (Ξ : Set (((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n)).Pairwise fun pr₁ pr₂ ↦
      Disjoint (cubeInterior (pr₁.2 : Set (Fin n → ℝ))) (cubeInterior (pr₂.2 : Set (Fin n → ℝ)))
/-- Every pair in `Ξ` has a rational affine piece and a rational cube polyhedron. -/
def IsRationalRegionalSet (Ξ : RegionalSet n) : Prop :=
  ∀ pr ∈ Ξ, IsRationalAffine pr.1 ∧ IsRationalPolyhedron pr.2
/-- Set-indexed lattice property for `Ξ : RegionalSet n`. -/
def HasSetLatticeProperty (Ξ : RegionalSet n) : Prop :=
  ∀ pr₁ ∈ Ξ, ∀ pr₂ ∈ Ξ, pr₁ ≠ pr₂ → ∃ pr₃ ∈ Ξ,
    IsAboveOn pr₁.1 pr₃.1 pr₁.2 ∧ IsAboveOn pr₃.1 pr₂.1 pr₂.2
/-- `Ξ` encodes `f` in the closed regional format as a finite set of `(piece, region)` pairs. -/
def IsClosedRegionalSetFor (Ξ : RegionalSet n) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsPreClosedRegionalSetFor Ξ f ∧ HasSetLatticeProperty Ξ
/-- Any pre-closed regional set `Ξ` on `unitCube n` is nonempty. -/
theorem IsPreClosedRegionalSetFor.nonempty {Ξ : RegionalSet n} {f : (Fin n → ℝ) → ℝ}
    (hΞ : IsPreClosedRegionalSetFor Ξ f) : Ξ.Nonempty := by
  have h0 : (0 : Fin n → ℝ) ∈ ⋃ pr ∈ Ξ, (pr.2 : Set (Fin n → ℝ)) :=
    hΞ.2.1.symm ▸ fun _ ↦ ⟨le_rfl, zero_le_one⟩
  rcases Set.mem_iUnion₂.mp h0 with ⟨pr, hpr, _⟩; exact ⟨pr, hpr⟩
/-- Number of pairs in `Ξ` with nonempty polyhedral region. -/
noncomputable def nonemptyRegionCount (Ξ : RegionalSet n) : ℕ := by
  classical exact (Ξ.filter fun pr ↦ (pr.2 : Set (Fin n → ℝ)).Nonempty).card
/-- Number of distinct ordered pairs `(pr₁, pr₂)` in `Ξ` violating `HasSetLatticeProperty`. -/
noncomputable def latticeViolationCount (Ξ : RegionalSet n) : ℕ := by
  classical exact ((Ξ ×ˢ Ξ).filter fun pq ↦
    pq.1 ≠ pq.2 ∧ ¬ ∃ r ∈ Ξ, IsAboveOn pq.1.1 r.1 pq.1.2 ∧ IsAboveOn r.1 pq.2.1 pq.2.2).card
/-- `RegionalSet.latticeViolationCount Ξ = 0` iff `HasSetLatticeProperty Ξ`. -/
@[simp] theorem latticeViolationCount_eq_zero_iff (Ξ : RegionalSet n) :
    latticeViolationCount Ξ = 0 ↔ HasSetLatticeProperty Ξ := by
  classical
  unfold latticeViolationCount HasSetLatticeProperty
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h pr₁ h₁ pr₂ h₂ hne ↦ by
      by_contra hno; exact @h (pr₁, pr₂) (Finset.mem_product.mpr ⟨h₁, h₂⟩) ⟨hne, hno⟩,
    fun h ⟨pr₁, pr₂⟩ hmem ⟨hne, hno⟩ ↦
      let ⟨h₁, h₂⟩ := Finset.mem_product.mp hmem; hno (h pr₁ h₁ pr₂ h₂ hne)⟩
/-- Pairs `r ∈ Ξ` whose affine piece `r.1` is above `pr.1` over `pr.2`. -/
noncomputable def aboveSet (Ξ : RegionalSet n)
    (pr : ((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n) : RegionalSet n := by
  classical exact Ξ.filter fun r ↦ IsAboveOn r.1 pr.1 pr.2
/-- If `pr ∈ Ξ`, then `pr ∈ aboveSet Ξ pr`, so `aboveSet Ξ pr` is nonempty. -/
theorem aboveSet_nonempty {Ξ : RegionalSet n}
    {pr : ((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n} (hpr : pr ∈ Ξ) :
    (aboveSet Ξ pr).Nonempty := by
  classical exact ⟨pr, Finset.mem_filter.mpr ⟨hpr, IsAboveOn.refl _ _⟩⟩
/-- Region minimum function $f_\Omega(x)$ for a pair `pr = (p, Ω) ∈ Ξ`. -/
noncomputable def setRegionMinFun (Ξ : RegionalSet n)
    {pr : ((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n} (hpr : pr ∈ Ξ) (x : Fin n → ℝ) : ℝ :=
  (aboveSet Ξ pr).inf' (aboveSet_nonempty hpr) (fun r ↦ r.1 x)
/-- Min-max lattice representation for a closed `RegionalSet`: for all `x ∈ [0, 1]^n`,
`f x` equals the maximum of `setRegionMinFun Ξ` over `Ξ.attach`. -/
theorem eq_sup'_setRegionMinFun_of_isClosedRegionalSetFor {Ξ : RegionalSet n}
    {f : (Fin n → ℝ) → ℝ} (hΞ : IsClosedRegionalSetFor Ξ f) {x : Fin n → ℝ}
    (hx : x ∈ McNaughton.unitCube n) :
    f x = Ξ.attach.sup' hΞ.1.nonempty.attach (fun pr ↦ setRegionMinFun Ξ pr.2 x) := by
  classical
  rcases Set.mem_iUnion₂.mp (hΞ.1.2.1.symm ▸ hx) with ⟨pri, hpri, hxi⟩
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun ⟨prj, hprj⟩ _ ↦ ?_)
  · have hmin_eq : setRegionMinFun Ξ hpri x = pri.1 x :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hpri, IsAboveOn.refl _ _⟩))
        (Finset.le_inf' _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2 x hxi)
    rw [hΞ.1.1 pri hpri x hxi, ← hmin_eq]
    exact Finset.le_sup' (fun pr : {r // r ∈ Ξ} ↦ setRegionMinFun Ξ pr.2 x)
      (Finset.mem_attach Ξ ⟨pri, hpri⟩)
  · rw [hΞ.1.1 pri hpri x hxi]
    by_cases hij : pri = prj
    · subst hij; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hpri, IsAboveOn.refl _ _⟩)
    · rcases hΞ.2 pri hpri prj hprj hij with ⟨prk, hprk, hik, hkj⟩
      exact (Finset.inf'_le (fun r : ((Fin n → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron n ↦ r.1 x)
        (Finset.mem_filter.mpr ⟨hprk, hkj⟩)).trans (hik x hxi)
end RegionalSet

private lemma avg_mem_cubePolyhedron {n : ℕ} {ι : Type*} (Ω : CubePolyhedron n)
    {S : Finset ι} (hS : S.Nonempty) {z : ι → (Fin n → ℝ)} (hz : ∀ i ∈ S, z i ∈ Ω) :
    (S.card : ℝ)⁻¹ • (∑ i ∈ S, z i) ∈ Ω := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hz a (Finset.mem_singleton_self a)
  | cons a T haT hTne ih =>
    have hc : (0 : ℝ) < ((Finset.cons a T haT).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.cons_nonempty haT).card_pos
    have hT : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    rw [show ((Finset.cons a T haT).card : ℝ)⁻¹ • (∑ i ∈ Finset.cons a T haT, z i) =
        ((Finset.cons a T haT).card : ℝ)⁻¹ • z a +
          ((T.card : ℝ) / ((Finset.cons a T haT).card : ℝ)) • ((T.card : ℝ)⁻¹ • ∑ i ∈ T, z i) by
      rw [Finset.sum_cons, smul_add, smul_smul,
        show (T.card : ℝ) / ((Finset.cons a T haT).card : ℝ) * (T.card : ℝ)⁻¹ =
          ((Finset.cons a T haT).card : ℝ)⁻¹ by field_simp [hT.ne']]]
    refine Ω.convex (hz a (Finset.mem_cons_self a T))
      (ih fun i hi ↦ hz i (Finset.mem_cons_of_mem hi))
      (inv_nonneg.mpr hc.le) (div_nonneg hT.le hc.le) ?_
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one]; field_simp [hc.ne']; ring
private lemma affinePiece_avg_apply {n : ℕ} {ι : Type*} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    {S : Finset ι} (hS : S.Nonempty) (z : ι → (Fin n → ℝ)) :
    g ((S.card : ℝ)⁻¹ • ∑ i ∈ S, z i) = (S.card : ℝ)⁻¹ * ∑ i ∈ S, g (z i) := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hmap := g.map_vadd 0 ((S.card : ℝ)⁻¹ • ∑ i ∈ S, z i)
  rw [vadd_eq_add, add_zero, vadd_eq_add, LinearMap.map_smul, map_sum, smul_eq_mul] at hmap
  rw [hmap, show ∑ i ∈ S, g (z i) = ∑ i ∈ S, (g.linear (z i) + g 0) from
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := g.map_vadd 0 (z i); rwa [vadd_eq_add, add_zero, vadd_eq_add] at hi,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hcard]
private lemma exists_strict_witness_in_polyhedron {n m : ℕ} (Ω : CubePolyhedron n)
    (hΩne : (Ω : Set (Fin n → ℝ)).Nonempty) (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ))
    (hsign : ∀ k : Fin m, (∀ x ∈ Ω, g k x ≤ 0) ∨ (∀ x ∈ Ω, 0 ≤ g k x)) :
    ∃ x₀ ∈ Ω, ∀ k : Fin m, g k x₀ ≤ 0 → ∀ x ∈ Ω, g k x ≤ 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ ∃ x ∈ Ω, g k x ≠ 0
  by_cases hSne : S.Nonempty
  · have hz_ex : ∀ k : Fin m, ∃ z ∈ Ω, k ∈ S → g k z ≠ 0 := fun k ↦ by
      by_cases hkS : k ∈ S
      · rcases (Finset.mem_filter.mp hkS).2 with ⟨z, hzΩ, hgz⟩; exact ⟨z, hzΩ, fun _ ↦ hgz⟩
      · rcases hΩne with ⟨z, hzΩ⟩; exact ⟨z, hzΩ, fun h ↦ absurd h hkS⟩
    choose z hzΩ hgz using hz_ex
    refine ⟨(S.card : ℝ)⁻¹ • ∑ i ∈ S, z i, avg_mem_cubePolyhedron Ω hSne (fun i _ ↦ hzΩ i),
      fun k hkx₀ x hx ↦ (hsign k).elim (fun hle ↦ hle x hx) fun hge ↦ ?_⟩
    by_cases hkS : k ∈ S
    · have hsum_pos : 0 < ∑ i ∈ S, g k (z i) := Finset.sum_pos' (fun i _ ↦ hge (z i) (hzΩ i))
        ⟨k, hkS, lt_of_le_of_ne (hge (z k) (hzΩ k)) (hgz k hkS).symm⟩
      have hx₀_pos : 0 < g k ((S.card : ℝ)⁻¹ • ∑ i ∈ S, z i) := by
        rw [affinePiece_avg_apply (g k) hSne z]
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)) hsum_pos
      linarith
    · exact (by by_contra hne; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hx, hne⟩) :
        g k x = 0).le
  · rcases hΩne with ⟨x₀, hx₀⟩
    refine ⟨x₀, hx₀, fun k _ x hx ↦ (?_ : g k x = 0).le⟩
    by_contra hne; exact hSne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hx, hne⟩⟩

/-- Region-splitting theorem: every pre-closed regional encoding `E` of `f` on
`McNaughton.unitCube n` can be refined by splitting regions along nonzero pairwise differences of
linear pieces (and keeping nonempty cells) into a closed regional encoding `E'` of `f`, preserving
rationality whenever `E.IsRationalRegional` holds. -/
theorem exists_isClosedRegionalFor_of_isPreClosedRegionalFor {n m : ℕ}
    {E : RegionalEncoding n m} {f : (Fin n → ℝ) → ℝ} (hE : E.IsPreClosedRegionalFor f) :
    ∃ (m' : ℕ) (E' : RegionalEncoding n m'),
      E'.IsClosedRegionalFor f ∧ (E.IsRationalRegional → E'.IsRationalRegional) := by
  classical
  let Pairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ab ↦ E.piece ab.1 ≠ E.piece ab.2
  let cellConstraints (B : Finset (Fin m × Fin m)) : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
    B.image (fun ab ↦ E.piece ab.2 - E.piece ab.1) ∪
      (Pairs \ B).image (fun ab ↦ E.piece ab.1 - E.piece ab.2)
  let cell (i : Fin m) (B : Finset (Fin m × Fin m)) : CubePolyhedron n :=
    (E.region i).extend (cellConstraints B)
  let Cells : Finset (Fin m × Finset (Fin m × Fin m)) :=
    (Finset.univ ×ˢ Pairs.powerset).filter fun iB ↦ (cell iB.1 iB.2 : Set (Fin n → ℝ)).Nonempty
  let m' : ℕ := Cells.card
  let e : Fin m' ≃ {iB // iB ∈ Cells} := Cells.equivFin.symm
  let E' : RegionalEncoding n m' :=
    ⟨fun α ↦ E.piece (e α).1.1, fun α ↦ cell (e α).1.1 (e α).1.2⟩
  have hCover : ∀ x ∈ McNaughton.unitCube n,
      ∃ α : Fin m', x ∈ E'.region α ∧ E'.piece α = E.piece (e α).1.1 := by
    intro x hx; rcases Set.mem_iUnion.mp (hE.2.1.symm ▸ hx) with ⟨i, hxi⟩
    let Bx : Finset (Fin m × Fin m) := Pairs.filter fun ab ↦ E.piece ab.1 x ≤ E.piece ab.2 x
    have hxCell : x ∈ cell i Bx := by
      rw [CubePolyhedron.mem_extend_iff]; refine ⟨hxi, fun g hg ↦ ?_⟩
      rcases Finset.mem_union.mp hg with hg₁ | hg₂
      · rcases Finset.mem_image.mp hg₁ with ⟨ab, hab, rfl⟩
        exact sub_nonneg.mpr (Finset.mem_filter.mp hab).2
      · rcases Finset.mem_image.mp hg₂ with ⟨ab, hab, rfl⟩
        rcases Finset.mem_sdiff.mp hab with ⟨habP, habNot⟩
        rw [Finset.mem_filter, not_and] at habNot
        exact sub_nonneg.mpr (le_of_not_ge (habNot habP))
    have hmemCells : (i, Bx) ∈ Cells := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ i, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ⟨x, hxCell⟩⟩
    exact ⟨e.symm ⟨(i, Bx), hmemCells⟩, by simpa [E', e] using hxCell, rfl⟩
  have hPre : E'.IsPreClosedRegionalFor f := by
    refine ⟨fun α x hx ↦ hE.1 (e α).1.1 x (CubePolyhedron.mem_extend_iff.mp hx).1,
      Set.Subset.antisymm (Set.iUnion_subset fun α ↦ (E'.region α).subset_unitCube)
        (fun x hx ↦ let ⟨α, hα, _⟩ := hCover x hx; Set.mem_iUnion.mpr ⟨α, hα⟩), fun α β hαβ ↦ ?_⟩
    dsimp only; have hne : (e α).1 ≠ (e β).1 := fun h ↦ hαβ (e.injective (Subtype.ext h))
    by_cases hi : (e α).1.1 ≠ (e β).1.1
    · exact (hE.2.2 hi).mono
        (cubeInterior_mono fun _ hx ↦ (CubePolyhedron.mem_extend_iff.mp hx).1)
        (cubeInterior_mono fun _ hx ↦ (CubePolyhedron.mem_extend_iff.mp hx).1)
    · push Not at hi
      have hBne : (e α).1.2 ≠ (e β).1.2 := fun hB ↦ hne (Prod.ext hi hB)
      have hBα : (e α).1.2 ⊆ Pairs :=
        Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (e α).2).1).2
      have hBβ : (e β).1.2 ⊆ Pairs :=
        Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (e β).2).1).2
      have hexDiff : ∃ ab ∈ Pairs, (ab ∈ (e α).1.2 ∧ ab ∉ (e β).1.2) ∨
          (ab ∈ (e β).1.2 ∧ ab ∉ (e α).1.2) := by
        by_contra hno; push Not at hno
        exact hBne (Finset.ext fun ab ↦
          ⟨fun h1 ↦ (hno ab (hBα h1)).1 h1, fun h2 ↦ (hno ab (hBβ h2)).2 h2⟩)
      rcases hexDiff with ⟨ab, habPairs, hcases⟩
      rw [CubePolyhedron.disjoint_cubeInterior_iff_disjoint_interior,
        Set.disjoint_iff_inter_eq_empty]
      by_contra hIntNe; rcases Set.nonempty_iff_ne_empty.mpr hIntNe with ⟨z, hz⟩
      refine (Finset.mem_filter.mp habPairs).2
        (eq_of_eqOn_nonempty_open (isOpen_interior.inter isOpen_interior) ⟨z, hz⟩
          fun y ⟨hyα, hyβ⟩ ↦ ?_)
      have hmα := (CubePolyhedron.mem_extend_iff.mp (interior_subset hyα)).2
      have hmβ := (CubePolyhedron.mem_extend_iff.mp (interior_subset hyβ)).2
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hle1 := hmα _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1))
        have hle2 := hmβ _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨habPairs, h2⟩)))
        simp only [FunLike.coe_sub, Pi.sub_apply] at hle1 hle2; linarith
      · have hle1 := hmβ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1))
        have hle2 := hmα _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨habPairs, h2⟩)))
        simp only [FunLike.coe_sub, Pi.sub_apply] at hle1 hle2; linarith
  have hSignCell : ∀ (α : Fin m') (a b : Fin m),
      (∀ x ∈ E'.region α, (E.piece a - E.piece b) x ≤ 0) ∨
      (∀ x ∈ E'.region α, 0 ≤ (E.piece a - E.piece b) x) := fun α a b ↦ by
    by_cases hab : E.piece a = E.piece b
    · exact Or.inl fun x _ ↦ by simp [hab]
    · have habP : (a, b) ∈ Pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩
      by_cases hmem : (a, b) ∈ (e α).1.2
      · refine Or.inl fun x hx ↦ ?_
        have h0 := (CubePolyhedron.mem_extend_iff.mp hx).2 _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem))
        simp only [FunLike.coe_sub, Pi.sub_apply] at h0 ⊢; linarith
      · exact Or.inr fun x hx ↦ (CubePolyhedron.mem_extend_iff.mp hx).2 _
          (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨habP, hmem⟩)))
  have hLat : E'.HasLatticeProperty := fun α β _ ↦ by
    rcases exists_strict_witness_in_polyhedron (E'.region α) (Finset.mem_filter.mp (e α).2).2
        (fun k ↦ E.piece k - E'.piece α) (fun k ↦ hSignCell α k (e α).1.1) with ⟨xα, hxα, hxα_imp⟩
    rcases exists_strict_witness_in_polyhedron (E'.region β) (Finset.mem_filter.mp (e β).2).2
        (fun k ↦ E'.piece β - E.piece k) (fun k ↦ hSignCell β (e β).1.1 k) with ⟨yβ, hyβ, hyβ_imp⟩
    have hcov𝒜 : ∀ x ∈ McNaughton.unitCube n,
        ∃ φ ∈ Finset.univ.image E'.piece, f x = φ x := fun x hx ↦
      let ⟨γ, hxγ, _⟩ := hCover x hx
      ⟨E'.piece γ, Finset.mem_image_of_mem _ (Finset.mem_univ γ), hPre.1 γ x hxγ⟩
    rcases Optimization.exists_affine_separator_of_continuousOn_convex
        (McNaughton.convex_unitCube n) hPre.continuousOn hcov𝒜
        ((E'.region α).subset_unitCube hxα) ((E'.region β).subset_unitCube hyβ) with
      ⟨φ, hφ, hφxα, hφyβ⟩
    rcases Finset.mem_image.mp hφ with ⟨γ, _, rfl⟩
    refine ⟨γ, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hle := hxα_imp (e γ).1.1
        (by simp only [FunLike.coe_sub, Pi.sub_apply]; linarith [hPre.1 α xα hxα, hφxα]) x hx
      simp only [FunLike.coe_sub, Pi.sub_apply] at hle; linarith
    · have hle := hyβ_imp (e γ).1.1
        (by simp only [FunLike.coe_sub, Pi.sub_apply]; linarith [hPre.1 β yβ hyβ, hφyβ]) y hy
      simp only [FunLike.coe_sub, Pi.sub_apply] at hle; linarith
  refine ⟨m', E', ⟨hPre, hLat⟩, fun hRat ↦ ⟨fun α ↦ hRat.1 (e α).1.1, fun α ↦ ?_⟩⟩
  refine (hRat.2 (e α).1.1).extend fun g hg ↦ ?_
  rcases Finset.mem_union.mp hg with hg₁ | hg₂
  · rcases Finset.mem_image.mp hg₁ with ⟨ab, _, rfl⟩; exact (hRat.1 ab.2).sub (hRat.1 ab.1)
  · rcases Finset.mem_image.mp hg₂ with ⟨ab, _, rfl⟩; exact (hRat.1 ab.1).sub (hRat.1 ab.2)

end Papers.arxiv_2506_05834
end

public section
namespace Papers.arxiv_2506_05834

/-! ### Part 6: Concrete Regional Benchmarks and Lattice Counterexample -/

private noncomputable def ratAffine1 (c₀ c₁ : ℚ) : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
  affinePieceOfCoeffs (c₀ : ℝ) ![(c₁ : ℝ)]
@[simp] private lemma ratAffine1_apply (c₀ c₁ : ℚ) (x : Fin 1 → ℝ) :
    ratAffine1 c₀ c₁ x = (c₀ : ℝ) + (c₁ : ℝ) * x 0 := by simp [ratAffine1]
private lemma isRationalAffine_ratAffine1 (c₀ c₁ : ℚ) : IsRationalAffine (ratAffine1 c₀ c₁) :=
  ⟨c₀, ![c₁], fun _ ↦ by simp [ratAffine1]⟩
private noncomputable def ratAffine2 (c₀ c₁ c₂ : ℚ) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  affinePieceOfCoeffs (c₀ : ℝ) ![(c₁ : ℝ), (c₂ : ℝ)]
@[simp] private lemma ratAffine2_apply (c₀ c₁ c₂ : ℚ) (x : Fin 2 → ℝ) :
    ratAffine2 c₀ c₁ c₂ x = (c₀ : ℝ) + (c₁ : ℝ) * x 0 + (c₂ : ℝ) * x 1 := by
  simp [ratAffine2, Fin.sum_univ_two, add_assoc]
private lemma isRationalAffine_ratAffine2 (c₀ c₁ c₂ : ℚ) :
    IsRationalAffine (ratAffine2 c₀ c₁ c₂) :=
  ⟨c₀, ![c₁, c₂], fun _ ↦ by simp [ratAffine2, Fin.sum_univ_two]⟩
private noncomputable def polyOfList {n : ℕ} (L : List ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    CubePolyhedron n := by classical exact CubePolyhedron.ofConstraints L.toFinset
@[simp] private lemma mem_polyOfList_iff {n : ℕ} {L : List ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}
    {x : Fin n → ℝ} : x ∈ polyOfList L ↔ x ∈ McNaughton.unitCube n ∧ ∀ g ∈ L, 0 ≤ g x := by
  classical simp [polyOfList]
private lemma isRationalPolyhedron_polyOfList {n : ℕ} {L : List ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}
    (hL : ∀ g ∈ L, IsRationalAffine g) : IsRationalPolyhedron (polyOfList L) := by
  classical exact IsRationalPolyhedron.ofConstraints fun g hg ↦ hL g (List.mem_toFinset.mp hg)
private lemma disjoint_cubeInterior_of_sep {n : ℕ} (Ω₁ Ω₂ : CubePolyhedron n)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (w : Fin n → ℝ) (hgw : g w ≠ 0)
    (h₁ : ∀ x ∈ Ω₁, g x ≤ 0) (h₂ : ∀ x ∈ Ω₂, 0 ≤ g x) :
    Disjoint (cubeInterior (Ω₁ : Set (Fin n → ℝ))) (cubeInterior (Ω₂ : Set (Fin n → ℝ))) := by
  rw [CubePolyhedron.disjoint_cubeInterior_iff_disjoint_interior, Set.disjoint_iff_inter_eq_empty]
  by_contra hne; rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨z, hz₁, hz₂⟩
  have heq : g = 0 := eq_of_eqOn_nonempty_open (isOpen_interior.inter isOpen_interior)
    ⟨z, hz₁, hz₂⟩ fun y ⟨hy₁, hy₂⟩ ↦ le_antisymm (h₁ y (interior_subset hy₁))
      (h₂ y (interior_subset hy₂))
  exact hgw (by simp [heq])

/-- Four-region 1D closed regional encoding on `[0, 1]` with pieces $p_1(x) = \frac{1}{4} +
\frac{3}{10}x$, $p_2(x) = \frac{1}{40} + \frac{6}{5}x$, $p_3(x) = \frac{11}{8} - \frac{3}{2}x$,
and $p_4(x) = -\frac{13}{8} + \frac{5}{2}x$ over `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 3/4]`, and
`[3/4, 1]`. -/
noncomputable def fig2Encoding : RegionalEncoding 1 4 where
  piece i :=
    if i = 0 then ratAffine1 (1 / 4) (3 / 10) else if i = 1 then ratAffine1 (1 / 40) (6 / 5)
    else if i = 2 then ratAffine1 (11 / 8) (-3 / 2) else ratAffine1 (-13 / 8) (5 / 2)
  region i :=
    if i = 0 then polyOfList [ratAffine1 (1 / 4) (-1)]
    else if i = 1 then polyOfList [ratAffine1 (-1 / 4) 1, ratAffine1 (1 / 2) (-1)]
    else if i = 2 then polyOfList [ratAffine1 (-1 / 2) 1, ratAffine1 (3 / 4) (-1)]
    else polyOfList [ratAffine1 (-3 / 4) 1]
/-- Continuous rational McNaughton function on `[0, 1]^1` represented by `fig2Encoding`. -/
noncomputable def fig2Fun (x : Fin 1 → ℝ) : ℝ :=
  if x 0 ≤ 1 / 4 then fig2Encoding.piece 0 x else if x 0 ≤ 1 / 2 then fig2Encoding.piece 1 x
  else if x 0 ≤ 3 / 4 then fig2Encoding.piece 2 x else fig2Encoding.piece 3 x
/-- `fig2Encoding` is a rational regional encoding. -/
theorem fig2Encoding_isRationalRegional : fig2Encoding.IsRationalRegional := by
  refine ⟨fun i ↦ by dsimp only [fig2Encoding]; split_ifs <;> exact isRationalAffine_ratAffine1 _ _,
    fun i ↦ ?_⟩
  dsimp only [fig2Encoding]; split_ifs <;>
    refine isRationalPolyhedron_polyOfList fun g hg ↦ ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl <;> exact isRationalAffine_ratAffine1 _ _
private lemma mem_poly1 {n : ℕ} {x : Fin n → ℝ} {g₁ : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hx : x ∈ McNaughton.unitCube n) (h₁ : 0 ≤ g₁ x) : x ∈ polyOfList [g₁] :=
  mem_polyOfList_iff.mpr ⟨hx, fun _ hg ↦ (List.mem_singleton.mp hg) ▸ h₁⟩
private lemma mem_poly2 {n : ℕ} {x : Fin n → ℝ} {g₁ g₂ : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hx : x ∈ McNaughton.unitCube n) (h₁ : 0 ≤ g₁ x) (h₂ : 0 ≤ g₂ x) : x ∈ polyOfList [g₁, g₂] :=
  mem_polyOfList_iff.mpr ⟨hx, fun _ hg ↦
    (List.mem_cons.mp hg).elim (fun h ↦ h ▸ h₁) fun h ↦ (List.mem_singleton.mp h) ▸ h₂⟩

/-- `fig2Encoding` encodes `fig2Fun` in the closed regional format (including
`HasLatticeProperty`). -/
theorem fig2Encoding_isClosedRegionalFor : fig2Encoding.IsClosedRegionalFor fig2Fun := by
  refine ⟨⟨fun i x hx ↦ ?_, Set.Subset.antisymm
      (Set.iUnion_subset fun i ↦ (fig2Encoding.region i).subset_unitCube) fun x hx ↦ ?_,
      fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · (fin_cases i <;> dsimp only [fig2Fun] <;> split_ifs <;>
      simp [-one_div, fig2Encoding] at hx ⊢) <;> linarith
  · rw [Set.mem_iUnion]
    by_cases h1 : x 0 ≤ 1 / 4
    · exact ⟨0, mem_poly1 hx (by simp [-one_div]; linarith)⟩
    · by_cases h2 : x 0 ≤ 1 / 2
      · exact ⟨1, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
      · by_cases h3 : x 0 ≤ 3 / 4
        · exact ⟨2, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
        · exact ⟨3, mem_poly1 hx (by simp [-one_div]; linarith)⟩
  · suffices ∀ a b : Fin 4, a < b →
        Disjoint (cubeInterior (fig2Encoding.region a : Set (Fin 1 → ℝ)))
          (cubeInterior (fig2Encoding.region b : Set (Fin 1 → ℝ))) from
      hij.lt_or_gt.elim (this i j) fun h ↦ (this j i h).symm
    intro a b hab
    let q : ℚ := if a = 0 then 1 / 4 else if a = 1 then 1 / 2 else 3 / 4
    refine disjoint_cubeInterior_of_sep (fig2Encoding.region a) (fig2Encoding.region b)
      (ratAffine1 (-q) 1) ![((q : ℝ) + 1)] (by simp) ?_ ?_
    · (fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)) <;>
        (intro x hx; simp [-one_div, q, fig2Encoding] at hx ⊢; linarith)
    · (fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)) <;>
        (intro x hx; simp [-one_div, q, fig2Encoding] at hx ⊢; linarith)
  · let wit (a b : Fin 4) : Fin 4 :=
      if a ≤ 1 then (if b = 0 then 0 else 1) else (if b = 3 then 3 else 2)
    refine ⟨wit i j, ?_⟩
    (fin_cases i <;> fin_cases j <;> try exact absurd rfl hij) <;>
      constructor <;> intro x hx <;> simp [-one_div, wit, fig2Encoding] at hx ⊢ <;> linarith

/-- Explicit evaluation of all four region minimum functions `fig2Encoding.regionMinFun j`. -/
theorem fig2Encoding_regionMinFun (x : Fin 1 → ℝ) :
    fig2Encoding.regionMinFun 0 x = min (fig2Encoding.piece 0 x) (fig2Encoding.piece 2 x) ∧
      fig2Encoding.regionMinFun 1 x = min (fig2Encoding.piece 1 x) (fig2Encoding.piece 2 x) ∧
      fig2Encoding.regionMinFun 2 x = min (fig2Encoding.piece 1 x) (fig2Encoding.piece 2 x) ∧
      fig2Encoding.regionMinFun 3 x = min (fig2Encoding.piece 1 x) (fig2Encoding.piece 3 x) := by
  have no {j k : Fin 4} {w : Fin 1 → ℝ} (hw : w ∈ fig2Encoding.region j)
      (hlt : fig2Encoding.piece k w < fig2Encoding.piece j w) :
      ¬ IsAboveOn (fig2Encoding.piece k) (fig2Encoding.piece j) (fig2Encoding.region j) :=
    fun h ↦ not_le_of_gt hlt (h w hw)
  have yes {j k : Fin 4} {S : Finset (Fin 4)} (hk : k ∈ S)
      (h : ∀ y ∈ fig2Encoding.region j, fig2Encoding.piece j y ≤ fig2Encoding.piece k y) :
      IsAboveOn (fig2Encoding.piece k) (fig2Encoding.piece j) (fig2Encoding.region j) ↔ k ∈ S :=
    iff_of_true h hk
  have hm0 : (0 : Fin 1 → ℝ) ∈ fig2Encoding.region 0 := by simp [fig2Encoding]
  have hm1 : ![1 / 2] ∈ fig2Encoding.region 1 := by simp [fig2Encoding]; norm_num
  have hm2 : ![1 / 2] ∈ fig2Encoding.region 2 := by simp [fig2Encoding]; norm_num
  have hm3 : ![1] ∈ fig2Encoding.region 3 := by simp [fig2Encoding]; norm_num
  have hab : fig2Encoding.aboveIndices 0 = {0, 2} ∧ fig2Encoding.aboveIndices 1 = {1, 2} ∧
      fig2Encoding.aboveIndices 2 = {1, 2} ∧ fig2Encoding.aboveIndices 3 = {1, 3} := by
    refine ⟨Finset.ext fun k ↦ ?_, Finset.ext fun k ↦ ?_, Finset.ext fun k ↦ ?_,
      Finset.ext fun k ↦ ?_⟩ <;> rw [RegionalEncoding.mem_aboveIndices_iff]
    · fin_cases k
      · exact iff_of_true (IsAboveOn.refl _ _) (by decide)
      · exact iff_of_false (no hm0 (by simp [fig2Encoding]; norm_num)) (by decide)
      · exact yes (by decide) fun y hy ↦ by simp [-one_div, fig2Encoding] at hy ⊢; linarith
      · exact iff_of_false (no hm0 (by simp [fig2Encoding]; norm_num)) (by decide)
    · fin_cases k
      · exact iff_of_false (no hm1 (by simp [fig2Encoding]; norm_num)) (by decide)
      · exact iff_of_true (IsAboveOn.refl _ _) (by decide)
      · exact yes (by decide) fun y hy ↦ by simp [-one_div, fig2Encoding] at hy ⊢; linarith
      · exact iff_of_false (no hm1 (by simp [fig2Encoding]; norm_num)) (by decide)
    · fin_cases k
      · exact iff_of_false (no hm2 (by simp [fig2Encoding]; norm_num)) (by decide)
      · exact yes (by decide) fun y hy ↦ by simp [-one_div, fig2Encoding] at hy ⊢; linarith
      · exact iff_of_true (IsAboveOn.refl _ _) (by decide)
      · exact iff_of_false (no hm2 (by simp [fig2Encoding]; norm_num)) (by decide)
    · fin_cases k
      · exact iff_of_false (no hm3 (by simp [fig2Encoding]; norm_num)) (by decide)
      · exact yes (by decide) fun y hy ↦ by simp [-one_div, fig2Encoding] at hy ⊢; linarith
      · exact iff_of_false (no hm3 (by simp [fig2Encoding]; norm_num)) (by decide)
      · exact iff_of_true (IsAboveOn.refl _ _) (by decide)
  have hpair (j a b : Fin 4) (hEq : fig2Encoding.aboveIndices j = {a, b}) :
      fig2Encoding.regionMinFun j x = min (fig2Encoding.piece a x) (fig2Encoding.piece b x) := by
    rw [RegionalEncoding.regionMinFun,
      Finset.inf'_congr (fig2Encoding.aboveIndices_nonempty j) hEq (fun _ _ ↦ rfl)]; simp
  exact ⟨hpair 0 0 2 hab.1, hpair 1 1 2 hab.2.1, hpair 2 1 2 hab.2.2.1, hpair 3 1 3 hab.2.2.2⟩

/-- Five-region 2D pre-closed regional encoding on `[0, 1]^2` that fails the lattice property
prior to region splitting. -/
noncomputable def fig3Encoding : RegionalEncoding 2 5 where
  piece i :=
    if i = 0 then ratAffine2 0 0 1 else if i = 1 then ratAffine2 1 (-1) 0
    else if i = 2 then ratAffine2 0 1 0 else if i = 3 then ratAffine2 0 0 1
    else ratAffine2 (1 / 4) 0 (1 / 2)
  region i :=
    if i = 0 then polyOfList [ratAffine2 (-1 / 2) 0 1, ratAffine2 1 (-1) (-1)]
    else if i = 1 then polyOfList [ratAffine2 (1 / 2) (-1) 0, ratAffine2 (-1) 1 1]
    else if i = 2 then polyOfList [ratAffine2 (-1 / 2) 1 0, ratAffine2 0 (-1) 1]
    else if i = 3 then polyOfList [ratAffine2 (-1 / 2) 0 1, ratAffine2 0 1 (-1)]
    else polyOfList [ratAffine2 (1 / 2) 0 (-1)]
/-- Continuous rational McNaughton function on `[0, 1]^2` encoded by `fig3Encoding`. -/
noncomputable def fig3Fun (x : Fin 2 → ℝ) : ℝ :=
  if x 1 ≤ 1 / 2 then fig3Encoding.piece 4 x
  else if x 0 ≤ 1 / 2 then
    if x 0 + x 1 ≤ 1 then fig3Encoding.piece 0 x else fig3Encoding.piece 1 x
  else if x 0 ≤ x 1 then fig3Encoding.piece 2 x else fig3Encoding.piece 3 x
/-- Interior witness point `(11 / 20, 9 / 10)` in `fig3Encoding.region 2` (`Ω₃`) where the unsplit
min-max lattice formula strictly overestimates `fig3Fun`. -/
noncomputable def fig3WitnessPoint : Fin 2 → ℝ := ![11 / 20, 9 / 10]
/-- `fig3Encoding` is a rational regional encoding. -/
theorem fig3Encoding_isRationalRegional : fig3Encoding.IsRationalRegional := by
  refine ⟨fun i ↦ by
    dsimp only [fig3Encoding]; split_ifs <;> exact isRationalAffine_ratAffine2 _ _ _, fun i ↦ ?_⟩
  dsimp only [fig3Encoding]; split_ifs <;>
    refine isRationalPolyhedron_polyOfList fun g hg ↦ ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl <;> exact isRationalAffine_ratAffine2 _ _ _

/-- `fig3Encoding` encodes `fig3Fun` in the pre-closed regional format. -/
theorem fig3Encoding_isPreClosedRegionalFor : fig3Encoding.IsPreClosedRegionalFor fig3Fun := by
  refine ⟨fun i x hx ↦ ?_, Set.Subset.antisymm
      (Set.iUnion_subset fun i ↦ (fig3Encoding.region i).subset_unitCube) fun x hx ↦ ?_,
      fun i j hij ↦ ?_⟩
  · (fin_cases i <;> dsimp only [fig3Fun] <;> split_ifs <;>
      simp [-one_div, fig3Encoding] at hx ⊢) <;> linarith
  · rw [Set.mem_iUnion]
    by_cases h5 : x 1 ≤ 1 / 2
    · exact ⟨4, mem_poly1 hx (by simp [-one_div]; linarith)⟩
    · by_cases h12 : x 0 ≤ 1 / 2
      · by_cases hsum : x 0 + x 1 ≤ 1
        · exact ⟨0, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
        · exact ⟨1, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
      · by_cases hord : x 0 ≤ x 1
        · exact ⟨2, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
        · exact ⟨3, mem_poly2 hx (by simp [-one_div]; linarith) (by simp [-one_div]; linarith)⟩
  · suffices ∀ a b : Fin 5, a < b →
        Disjoint (cubeInterior (fig3Encoding.region a : Set (Fin 2 → ℝ)))
          (cubeInterior (fig3Encoding.region b : Set (Fin 2 → ℝ))) from
      hij.lt_or_gt.elim (this i j) fun h ↦ (this j i h).symm
    intro a b hab
    let g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
      if b = 4 then ratAffine2 (1 / 2) 0 (-1)
      else if a = 0 ∧ b = 1 then ratAffine2 (-1) 1 1
      else if a = 2 ∧ b = 3 then ratAffine2 0 1 (-1)
      else ratAffine2 (-1 / 2) 1 0
    refine disjoint_cubeInterior_of_sep (fig3Encoding.region a) (fig3Encoding.region b)
      g ![2, 0] ?_ ?_ ?_
    · (fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)) <;>
        simp [-one_div, g] <;> norm_num
    · (fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)) <;>
        (intro x hx; simp [-one_div, g, fig3Encoding] at hx ⊢; linarith)
    · (fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)) <;>
        (intro x hx; simp [-one_div, g, fig3Encoding] at hx ⊢; linarith)

/-- `fig3Encoding` fails `HasLatticeProperty` for the region pair `(2, 4)` (`Ω₃` and `Ω₅`). -/
theorem fig3Encoding_not_hasLatticeProperty : ¬ fig3Encoding.HasLatticeProperty := by
  intro hLat; rcases hLat 2 4 (by decide) with ⟨k, hk2, hk4⟩
  have hm2 : ![3 / 5, 4 / 5] ∈ fig3Encoding.region 2 := by simp [fig3Encoding]; norm_num
  have hmW : fig3WitnessPoint ∈ fig3Encoding.region 2 := by
    simp [fig3Encoding, fig3WitnessPoint]; norm_num
  have hm40 : (0 : Fin 2 → ℝ) ∈ fig3Encoding.region 4 := by simp [fig3Encoding]
  have hm41 : ![1, 0] ∈ fig3Encoding.region 4 := by simp [fig3Encoding]
  fin_cases k
  · have := hk2 ![3 / 5, 4 / 5] hm2; simp [fig3Encoding] at this; linarith
  · have := hk4 ![1, 0] hm41; simp [fig3Encoding] at this; linarith
  · have := hk4 0 hm40; simp [fig3Encoding] at this; linarith
  · have := hk4 0 hm40; simp [fig3Encoding] at this; linarith
  · have := hk2 fig3WitnessPoint hmW; simp [fig3Encoding, fig3WitnessPoint] at this; linarith

/-- At the interior point `fig3WitnessPoint = (11 / 20, 9 / 10)` of `fig3Encoding.region 2`
(`Ω₃`), `fig3Fun` evaluates to `11 / 20` whereas the unsplit min-max lattice formula evaluates to
`7 / 10`. -/
theorem fig3Encoding_lattice_failure_at_witness :
    fig3WitnessPoint ∈ cubeInterior (fig3Encoding.region 2 : Set (Fin 2 → ℝ)) ∧
      fig3Fun fig3WitnessPoint = 11 / 20 ∧
      Finset.univ.sup' fig3Encoding_isPreClosedRegionalFor.univ_nonempty
          (fun j ↦ fig3Encoding.regionMinFun j fig3WitnessPoint) = 7 / 10 ∧
      fig3Fun fig3WitnessPoint <
        Finset.univ.sup' fig3Encoding_isPreClosedRegionalFor.univ_nonempty
          (fun j ↦ fig3Encoding.regionMinFun j fig3WitnessPoint) := by
  have hinter : fig3WitnessPoint ∈ interior (fig3Encoding.region 2 : Set (Fin 2 → ℝ)) := by
    let U : Set (Fin 2 → ℝ) := {x | 1 / 2 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter <|
      (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)
    refine mem_interior.mpr ⟨U, fun x hx ↦ ?_, hUopen, by simp [U, fig3WitnessPoint]; norm_num⟩
    change x ∈ fig3Encoding.region 2
    simp only [fig3Encoding, Fin.isValue, Fin.reduceEq, ↓reduceIte, mem_polyOfList_iff]
    refine ⟨fun i ↦ ?_, fun g hg ↦ ?_⟩
    · fin_cases i <;> dsimp <;> exact ⟨by linarith [hx.1, hx.2.1], by linarith [hx.2.1, hx.2.2]⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · simp; linarith [hx.1]
      · rw [List.mem_singleton.mp hg]; simp; linarith [hx.2.1]
  have hcubeInt : fig3WitnessPoint ∈ cubeInterior (fig3Encoding.region 2 : Set (Fin 2 → ℝ)) :=
    interior_subset_cubeInterior (fig3Encoding.region 2).subset_unitCube hinter
  have hfval : fig3Fun fig3WitnessPoint = 11 / 20 := by
    simp [fig3Fun, fig3Encoding, fig3WitnessPoint]; norm_num
  have hmin4 : fig3Encoding.regionMinFun 4 fig3WitnessPoint = 7 / 10 := by
    have no {k : Fin 5} {w : Fin 2 → ℝ} (hw : w ∈ fig3Encoding.region 4)
        (hlt : fig3Encoding.piece k w < fig3Encoding.piece 4 w) :
        ¬ IsAboveOn (fig3Encoding.piece k) (fig3Encoding.piece 4) (fig3Encoding.region 4) :=
      fun h ↦ not_le_of_gt hlt (h w hw)
    have hm40 : (0 : Fin 2 → ℝ) ∈ fig3Encoding.region 4 := by simp [fig3Encoding]
    have hm41 : ![1, 0] ∈ fig3Encoding.region 4 := by simp [fig3Encoding]
    have hab4 : fig3Encoding.aboveIndices 4 = {4} := by
      ext k; rw [RegionalEncoding.mem_aboveIndices_iff]; fin_cases k
      · exact iff_of_false (no hm40 (by simp [fig3Encoding])) (by decide)
      · exact iff_of_false (no hm41 (by simp [fig3Encoding])) (by decide)
      · exact iff_of_false (no hm40 (by simp [fig3Encoding])) (by decide)
      · exact iff_of_false (no hm40 (by simp [fig3Encoding])) (by decide)
      · exact iff_of_true (IsAboveOn.refl _ _) (by decide)
    rw [RegionalEncoding.regionMinFun,
      Finset.inf'_congr (fig3Encoding.aboveIndices_nonempty 4) hab4 (fun _ _ ↦ rfl)]
    simp [fig3Encoding, fig3WitnessPoint]; norm_num
  have hsup : Finset.univ.sup' fig3Encoding_isPreClosedRegionalFor.univ_nonempty
      (fun j ↦ fig3Encoding.regionMinFun j fig3WitnessPoint) = 7 / 10 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (hmin4 ▸ Finset.le_sup' (fun j ↦ fig3Encoding.regionMinFun j fig3WitnessPoint)
        (Finset.mem_univ 4))
    fin_cases j
    · refine (Finset.inf'_le (fun k ↦ fig3Encoding.piece k fig3WitnessPoint)
        ((fig3Encoding.mem_aboveIndices_iff 0 1).mpr fun x hx ↦ ?_)).trans ?_
      · simp [fig3Encoding] at hx ⊢; linarith
      · simp [fig3Encoding, fig3WitnessPoint]; norm_num
    · refine (Finset.inf'_le _ (fig3Encoding.mem_aboveIndices_self 1)).trans ?_
      simp [fig3Encoding, fig3WitnessPoint]; norm_num
    · refine (Finset.inf'_le _ (fig3Encoding.mem_aboveIndices_self 2)).trans ?_
      simp [fig3Encoding, fig3WitnessPoint]; norm_num
    · refine (Finset.inf'_le (fun k ↦ fig3Encoding.piece k fig3WitnessPoint)
        ((fig3Encoding.mem_aboveIndices_iff 3 2).mpr fun x hx ↦ ?_)).trans ?_
      · simp [fig3Encoding] at hx ⊢; linarith
      · simp [fig3Encoding, fig3WitnessPoint]; norm_num
    · exact hmin4.le
  exact ⟨hcubeInt, hfval, hsup, by linarith⟩

end Papers.arxiv_2506_05834
