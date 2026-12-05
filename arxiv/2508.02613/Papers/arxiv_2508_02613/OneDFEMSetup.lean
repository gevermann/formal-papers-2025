module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Periodic `P_1` FEM Setup, Jacobi Scaling, and Quantitative `K_J` Taylor Bounds

This module formalizes the one-dimensional periodic piecewise-linear (`P_1`) finite element setup
on `[0, 1]` with uniform mesh size `h = 1 / N`, the midpoint-quadrature stiffness matrix `K`, the
reference Laplacian `K_0`, the Dirichlet principal submatrix reduction, the Jacobi-scaled matrix
`K_J = J^{1/2} K J^{1/2}`, and the quantitative `O(h^2)` and `O(h^3)` Taylor expansions of the
off-diagonal entries of `K_J` for `C^2` coefficients bounded below by `c₀ > 0`, proved under
standard Lean axioms.

## Main declarations

- **Mesh & stiffness matrices**: `meshStep`, `nodalPoint`, `quadPoint`, `hatDeriv`,
  `oneDMidpointStiffness`, `oneDK0`, `tailVec`, `extendZeroHead`,
  `oneDMidpointStiffness_eq_periodicSymTridiag`, `dotProduct_mulVec_oneDMidpointStiffness`,
  `ker_oneDMidpointStiffness_eq_const`, `dotProduct_mulVec_oneDK0_of_zero_at_zero`.
- **Jacobi scaling**: `oneDJacobiDiag`, `oneDJacobiMat`, `oneDJacobiSqrt`, `oneDKJ`,
  `oneDKJOffDiag`, `oneDKJ_eq_periodicSymTridiag`, `oneDKJ_sub_oneDK0_eq_periodicSymTridiag`.
- **Taylor expansions & bounds**: `repairedT`, `abs_repairedT_le`, `taylorCoeffBound`,
  `offDiagQuadraticConst`, `offDiagCubicConst`,
  `exists_repaired_taylor_expansion_oneDKJOffDiag`, `abs_oneDKJOffDiag_add_one_le`,
  `exists_repaired_taylor_expansion_oneDKJOffDiag_of_periodic`,
  `abs_oneDKJOffDiag_add_one_le_of_periodic`.
-/

public section

namespace Papers.arxiv_2508_02613

open scoped BigOperators Matrix

/-! ### 1. Uniform 1D Periodic `P_1` Mesh, Stiffness Matrix, and Dirichlet Reduction -/

section MeshAndStiffness

/-- Uniform mesh step `h = 1 / N` on `[0, 1]`. -/
noncomputable def meshStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def : meshStep = fun N : ℕ ↦ 1 / (N : ℝ) := by
  unfold meshStep; rfl

/-- Evaluation formula for `meshStep`. -/
@[simp] theorem meshStep_apply (N : ℕ) : meshStep N = 1 / (N : ℝ) := by
  unfold meshStep; rfl

/-- `meshStep N` is positive whenever `1 ≤ N`. -/
theorem meshStep_pos {N : ℕ} (hN : 1 ≤ N) : 0 < meshStep N := by
  rw [meshStep_apply]
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

/-- `meshStep N ≤ 1` for every `N : ℕ`. -/
theorem meshStep_le_one (N : ℕ) : meshStep N ≤ 1 := by
  rw [meshStep_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · exact div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)

/-- `i`-th uniform nodal point `x_i^n = i / N`. -/
noncomputable def nodalPoint (N i : ℕ) : ℝ := (i : ℝ) / (N : ℝ)

/-- Definitional unfolding of `nodalPoint`. -/
theorem nodalPoint_def : nodalPoint = fun N i : ℕ ↦ (i : ℝ) / (N : ℝ) := by
  unfold nodalPoint; rfl

/-- Evaluation formula for `nodalPoint`. -/
@[simp] theorem nodalPoint_apply (N i : ℕ) : nodalPoint N i = (i : ℝ) / (N : ℝ) := by
  unfold nodalPoint; rfl

/-- Successive nodal points differ by `meshStep N`. -/
theorem nodalPoint_succ (N i : ℕ) : nodalPoint N (i + 1) = nodalPoint N i + meshStep N := by
  simp only [nodalPoint_apply, meshStep_apply, Nat.cast_add, Nat.cast_one, add_div]

/-- Every nodal point `nodalPoint N i` with `i ≤ N` lies in `[0, 1]`. -/
theorem nodalPoint_mem_Icc {N i : ℕ} (hi : i ≤ N) : nodalPoint N i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [nodalPoint_apply, Set.mem_Icc]
  exact ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg N)⟩

/-- Element midpoint quadrature node `x_i^q = (i + 1 / 2) / N` on `(x_i^n, x_{i+1}^n)`. -/
noncomputable def quadPoint (N i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / (N : ℝ)

/-- Definitional unfolding of `quadPoint`. -/
theorem quadPoint_def : quadPoint = fun N i : ℕ ↦ ((i : ℝ) + 1 / 2) / (N : ℝ) := by
  unfold quadPoint; rfl

/-- Evaluation formula for `quadPoint`. -/
@[simp] theorem quadPoint_apply (N i : ℕ) :
    quadPoint N i = ((i : ℝ) + 1 / 2) / (N : ℝ) := by
  unfold quadPoint; rfl

/-- Every quadrature midpoint `quadPoint N i` with `i < N` and `1 ≤ N` lies in `(0, 1)`. -/
theorem quadPoint_mem_Ioo {N i : ℕ} (hN : 1 ≤ N) (hi : i < N) :
    quadPoint N i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [quadPoint_apply, Set.mem_Ioo]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hi_le : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hN_pos]; linarith

/-- Successive quadrature midpoints satisfy `quadPoint N (i + 1) = quadPoint N i + meshStep N`. -/
theorem quadPoint_succ_eq_add_meshStep (N i : ℕ) :
    quadPoint N (i + 1) = quadPoint N i + meshStep N := by
  simp only [quadPoint_apply, meshStep_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Predecessor quadrature midpoint satisfies `quadPoint N (i - 1) = quadPoint N i - meshStep N`
for `1 ≤ i`. -/
theorem quadPoint_sub_meshStep {N i : ℕ} (hi : 1 ≤ i) :
    quadPoint N (i - 1) = quadPoint N i - meshStep N := by
  have h := quadPoint_succ_eq_add_meshStep N (i - 1)
  rw [Nat.sub_add_cancel hi] at h; linarith

/-- `quadPoint N i < quadPoint N (i + 1)` when `1 ≤ N`. -/
theorem quadPoint_lt_succ {N i : ℕ} (hN : 1 ≤ N) : quadPoint N i < quadPoint N (i + 1) := by
  rw [quadPoint_succ_eq_add_meshStep]; linarith [meshStep_pos hN]

/-- `quadPoint N (i - 1) < quadPoint N i` when `1 ≤ N` and `1 ≤ i`. -/
theorem quadPoint_pred_lt {N i : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i) :
    quadPoint N (i - 1) < quadPoint N i := by
  rw [quadPoint_sub_meshStep hi]; linarith [meshStep_pos hN]

/-- `quadPoint N i` is the midpoint of `nodalPoint N i` and `nodalPoint N (i + 1)`. -/
theorem quadPoint_eq_midpoint (N i : ℕ) :
    quadPoint N i = (nodalPoint N i + nodalPoint N (i + 1)) / 2 := by
  simp only [quadPoint_apply, nodalPoint_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Derivative of the `i`-th periodic `P_1` hat basis function on element `q`: `-N` on element `i`,
`+N` on element `(i - 1) mod N`, and `0` elsewhere (for `N ≥ 2`). -/
noncomputable def hatDeriv (N : ℕ) (i q : Fin N) : ℝ :=
  if i = q then -(N : ℝ) else if i.1 = (q.1 + 1) % N then (N : ℝ) else 0

/-- Definitional unfolding of `hatDeriv`. -/
theorem hatDeriv_def : hatDeriv = fun (N : ℕ) (i q : Fin N) ↦
    if i = q then -(N : ℝ) else if i.1 = (q.1 + 1) % N then (N : ℝ) else 0 := by
  unfold hatDeriv; rfl

/-- Evaluation formula for `hatDeriv`. -/
@[simp] theorem hatDeriv_apply (N : ℕ) (i q : Fin N) :
    hatDeriv N i q = if i = q then -(N : ℝ) else if i.1 = (q.1 + 1) % N then (N : ℝ) else 0 := by
  unfold hatDeriv; rfl

private lemma mod_succ_ne_self_of_two_le {N : ℕ} (hN : 2 ≤ N) {i : ℕ} (hi : i < N) :
    (i + 1) % N ≠ i := by
  by_cases h1 : i + 1 < N
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [show i + 1 = N by omega, Nat.mod_self]; omega

private lemma prev_succ_mod_of_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ((i.1 + N - 1) % N + 1) % N = i.1 := by
  rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.2]

private lemma prev_ne_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ≠ i := by
  intro h
  have hv : (i.1 + N - 1) % N = i.1 := congrArg Fin.val h
  have h1 := prev_succ_mod_of_pos (by omega) i
  rw [hv] at h1
  exact mod_succ_ne_self_of_two_le hN i.2 h1

private lemma eq_prev_iff_succ_mod {N : ℕ} (hN : 1 ≤ N) (q i : Fin N) :
    q = ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ ↔ (q.1 + 1) % N = i.1 := by
  constructor
  · intro h; subst h; exact prev_succ_mod_of_pos hN i
  · intro h
    ext; dsimp
    have hmod : ((q.1 + 1) % N + (N - 1)) % N = (i.1 + (N - 1)) % N :=
      congrArg (fun x ↦ (x + (N - 1)) % N) h
    rw [Nat.mod_add_mod, show q.1 + 1 + (N - 1) = q.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt q.2, show i.1 + (N - 1) = i.1 + N - 1 by omega] at hmod
    exact hmod

private lemma hatDeriv_eq_sub_indicator {N : ℕ} (hN : 2 ≤ N) (i q : Fin N) :
    hatDeriv N i q = (N : ℝ) *
      ((if q = ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0) -
        (if q = i then (1 : ℝ) else 0)) := by
  let prv : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_ne : prv ≠ i := prev_ne_self_of_two_le hN i
  rw [hatDeriv_apply]
  by_cases h1 : i = q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans h1.symm) hprv_ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1.symm h)]
    ring
  · by_cases h2 : i.1 = (q.1 + 1) % N
    · have hqp : q = prv := (eq_prev_iff_succ_mod (by omega) q i).mpr h2.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hqp h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h1)]
      ring
    · have hqp : q ≠ prv := fun h ↦ h2 ((eq_prev_iff_succ_mod (by omega) q i).mp h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h1)]
      ring

/-- Action of `hatDeriv N · q` against any nodal vector `v` gives the forward difference
`N * (v_{q + 1 mod N} - v_q)` for `N ≥ 2`. -/
theorem sum_mul_hatDeriv {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (q : Fin N) :
    (∑ i : Fin N, v i * hatDeriv N i q) =
      (N : ℝ) * (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) := by
  let nxt : Fin N := ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hne : nxt ≠ q := fun h ↦ mod_succ_ne_self_of_two_le hN q.2 (congrArg Fin.val h)
  have hpt : ∀ i : Fin N, v i * hatDeriv N i q =
      (if i = q then -(N : ℝ) * v q else 0) + (if i = nxt then (N : ℝ) * v nxt else 0) := by
    intro i
    rw [hatDeriv_apply]
    by_cases hiq : i = q
    · subst hiq; simp only [↓reduceIte, hne.symm, add_zero]; ring
    · by_cases hin : i = nxt
      · subst hin; simp only [hiq, ↓reduceIte, nxt, zero_add]; ring
      · have hnot : i.1 ≠ (q.1 + 1) % N := fun h ↦ hin (Fin.ext h)
        simp only [hiq, ↓reduceIte, hnot, mul_zero, hin, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Partition-of-unity derivative identity: `∑ i, hatDeriv N i q = 0` for `N ≥ 2`. -/
theorem sum_hatDeriv_eq_zero {N : ℕ} (hN : 2 ≤ N) (q : Fin N) :
    (∑ i : Fin N, hatDeriv N i q) = 0 := by
  simpa using sum_mul_hatDeriv hN (fun _ ↦ (1 : ℝ)) q

/-- `h`-scaled 1D periodic `P_1` stiffness matrix assembled via element-midpoint quadrature:
`K_{i j} = h^2 * ∑ q, c(x_q^q) * φ_i'(x_q^q) * φ_j'(x_q^q)`. -/
noncomputable def oneDMidpointStiffness (c : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (meshStep N) ^ 2 * ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q

/-- Definitional unfolding of `oneDMidpointStiffness`. -/
theorem oneDMidpointStiffness_def (c : ℝ → ℝ) (N : ℕ) :
    oneDMidpointStiffness c N = Matrix.of fun i j ↦
      (meshStep N) ^ 2 * ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q := by
  unfold oneDMidpointStiffness; rfl

/-- Entry formula for `oneDMidpointStiffness`. -/
@[simp, grind =] theorem oneDMidpointStiffness_apply (c : ℝ → ℝ) (N : ℕ) (i j : Fin N) :
    oneDMidpointStiffness c N i j =
      (meshStep N) ^ 2 * ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q := by
  unfold oneDMidpointStiffness; rfl

/-- Exact closed-form periodic symmetric tridiagonal characterization of `oneDMidpointStiffness`
for `N ≥ 2`: diagonal `c(x_{i-1}^q) + c(x_i^q)` and cyclic off-diagonal `-c(x_i^q)`. -/
theorem oneDMidpointStiffness_eq_periodicSymTridiag (c : ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    oneDMidpointStiffness c N =
      Matrix.periodicSymTridiag N
        (fun i ↦ c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1))
        (fun i ↦ -c (quadPoint N i.1)) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hhN : (meshStep N) ^ 2 * (N : ℝ) ^ 2 = 1 := by rw [meshStep_apply]; field_simp
  let prv (k : Fin N) : Fin N := ⟨(k.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_inj : Function.Injective prv := fun k₁ k₂ h ↦ by
    have hv := congrArg (fun x : Fin N ↦ (x.1 + 1) % N) h
    dsimp [prv] at hv
    rw [prev_succ_mod_of_pos (by omega) k₁, prev_succ_mod_of_pos (by omega) k₂] at hv
    exact Fin.ext hv
  have hprv_eq_iff : ∀ k m : Fin N, prv k = m ↔ (m.1 + 1) % N = k.1 := fun k m ↦
    ⟨fun h ↦ ((eq_prev_iff_succ_mod (by omega) m k).mp h.symm),
      fun h ↦ ((eq_prev_iff_succ_mod (by omega) m k).mpr h).symm⟩
  ext i j
  rw [oneDMidpointStiffness_apply, Matrix.periodicSymTridiag_def, Matrix.of_apply]
  have hsum : (∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q) =
      (N : ℝ) ^ 2 * (
        (if prv i = prv j then c (quadPoint N (prv i).1) else 0) -
        (if prv i = j then c (quadPoint N (prv i).1) else 0) -
        (if i = prv j then c (quadPoint N i.1) else 0) +
        (if i = j then c (quadPoint N i.1) else 0)) := by
    have hprv_def : ∀ k : Fin N,
        (⟨(k.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = prv k := fun _ ↦ rfl
    have hpt : ∀ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q =
        (N : ℝ) ^ 2 * (
          (if q = prv i ∧ q = prv j then c (quadPoint N q.1) else 0) -
          (if q = prv i ∧ q = j then c (quadPoint N q.1) else 0) -
          (if q = i ∧ q = prv j then c (quadPoint N q.1) else 0) +
          (if q = i ∧ q = j then c (quadPoint N q.1) else 0)) := by
      intro q
      rw [hatDeriv_eq_sub_indicator hN i q, hatDeriv_eq_sub_indicator hN j q,
        hprv_def i, hprv_def j]
      have hi_mul : ∀ P Q : Prop, [Decidable P] → [Decidable Q] →
          (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
            if P ∧ Q then 1 else 0 := fun P Q _ _ ↦ by
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      have hc_mul : ∀ R : Prop, [Decidable R] →
          c (quadPoint N q.1) * (if R then (1 : ℝ) else 0) =
            if R then c (quadPoint N q.1) else 0 := fun R _ ↦ by
        by_cases hR : R <;> simp [hR]
      calc c (quadPoint N q.1) *
            ((N : ℝ) * ((if q = prv i then 1 else 0) - if q = i then 1 else 0)) *
            ((N : ℝ) * ((if q = prv j then 1 else 0) - if q = j then 1 else 0))
          = (N : ℝ) ^ 2 * (
              c (quadPoint N q.1) *
                ((if q = prv i then 1 else 0) * (if q = prv j then 1 else 0)) -
              c (quadPoint N q.1) *
                ((if q = prv i then 1 else 0) * (if q = j then 1 else 0)) -
              c (quadPoint N q.1) *
                ((if q = i then 1 else 0) * (if q = prv j then 1 else 0)) +
              c (quadPoint N q.1) *
                ((if q = i then 1 else 0) * (if q = j then 1 else 0))) := by ring
        _ = (N : ℝ) ^ 2 * (
              (if q = prv i ∧ q = prv j then c (quadPoint N q.1) else 0) -
              (if q = prv i ∧ q = j then c (quadPoint N q.1) else 0) -
              (if q = i ∧ q = prv j then c (quadPoint N q.1) else 0) +
              (if q = i ∧ q = j then c (quadPoint N q.1) else 0)) := by
              rw [hi_mul, hi_mul, hi_mul, hi_mul, hc_mul, hc_mul, hc_mul, hc_mul]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdelta : ∀ a b : Fin N, (∑ q : Fin N, if q = a ∧ q = b then c (quadPoint N q.1) else 0) =
        if a = b then c (quadPoint N a.1) else 0 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a (fun q _ hq ↦ by simp [hq])
          (fun h ↦ (h (Finset.mem_univ a)).elim)]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
        exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
          absurd (h1.symm.trans h2) hab
    rw [hdelta (prv i) (prv j), hdelta (prv i) j, hdelta i (prv j), hdelta i j]
  rw [hsum, ← mul_assoc, hhN, one_mul]
  by_cases hij : i = j
  · subst hij
    have hne1 : prv i ≠ i := prev_ne_self_of_two_le hN i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1.symm)]
    dsimp [prv]; ring
  · have hpi_pj : prv i ≠ prv j := fun h ↦ hij (hprv_inj h)
    have hpi_eq : (prv i = j) ↔ (j.1 + 1) % N = i.1 := hprv_eq_iff i j
    have hpj_eq : (i = prv j) ↔ (i.1 + 1) % N = j.1 :=
      ⟨fun h ↦ (hprv_eq_iff j i).mp h.symm, fun h ↦ ((hprv_eq_iff j i).mpr h).symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpi_pj)]
    have ht1 : (if prv i = j then c (quadPoint N (prv i).1) else 0) =
        if (j.1 + 1) % N = i.1 then c (quadPoint N j.1) else 0 := by
      by_cases h1 : prv i = j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hpi_eq.mp h1) h), h1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hpi_eq.mpr h) h1)]
    have ht2 : (if i = prv j then c (quadPoint N i.1) else 0) =
        if (i.1 + 1) % N = j.1 then c (quadPoint N i.1) else 0 := by
      by_cases h1 : i = prv j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hpj_eq.mp h1) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hpj_eq.mpr h) h1)]
    rw [ht1, ht2]
    split_ifs <;> ring

/-- Symmetry of `oneDMidpointStiffness`. -/
theorem isSymm_oneDMidpointStiffness (c : ℝ → ℝ) (N : ℕ) :
    (oneDMidpointStiffness c N).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, oneDMidpointStiffness_apply, oneDMidpointStiffness_apply]
  congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Hermiticity of `oneDMidpointStiffness`. -/
theorem isHermitian_oneDMidpointStiffness (c : ℝ → ℝ) (N : ℕ) :
    (oneDMidpointStiffness c N).IsHermitian :=
  isSymm_oneDMidpointStiffness c N

/-- Quadratic energy identity for `oneDMidpointStiffness` (`N ≥ 2`):
`v ⬝ᵥ (K *ᵥ v) = ∑ q, c(x_q^q) * (v_{(q+1) mod N} - v_q)^2`. -/
theorem dotProduct_mulVec_oneDMidpointStiffness (c : ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (v : Fin N → ℝ) :
    dotProduct v (oneDMidpointStiffness c N *ᵥ v) =
      ∑ q : Fin N, c (quadPoint N q.1) *
        (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hhN : (meshStep N) ^ 2 * (N : ℝ) ^ 2 = 1 := by rw [meshStep_apply]; field_simp
  simp only [dotProduct, Matrix.mulVec, oneDMidpointStiffness_apply]
  have hterm : ∀ i : Fin N, v i * ∑ j : Fin N,
      ((meshStep N) ^ 2 * ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q) *
        v j =
      ∑ q : Fin N, (meshStep N) ^ 2 * c (quadPoint N q.1) *
        (v i * hatDeriv N i q) * (∑ j : Fin N, v j * hatDeriv N j q) := fun i ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hq : ∀ q : Fin N, (∑ i : Fin N, (meshStep N) ^ 2 * c (quadPoint N q.1) *
        (v i * hatDeriv N i q) * (∑ j : Fin N, v j * hatDeriv N j q)) =
      c (quadPoint N q.1) *
        (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2 := fun q ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_mul_hatDeriv hN v q]
    calc (meshStep N) ^ 2 * c (quadPoint N q.1) *
          ((N : ℝ) * (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q)) *
          ((N : ℝ) * (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q))
        = ((meshStep N) ^ 2 * (N : ℝ) ^ 2) * c (quadPoint N q.1) *
            (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2 := by ring
      _ = c (quadPoint N q.1) *
            (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2 := by rw [hhN, one_mul]
  exact Finset.sum_congr rfl fun q _ ↦ hq q

/-- Positive semidefiniteness of `oneDMidpointStiffness c N` when `N ≥ 2` and `c ≥ 0` on
quadrature nodes. -/
theorem posSemidef_oneDMidpointStiffness {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 ≤ c (quadPoint N q.1)) :
    (oneDMidpointStiffness c N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_oneDMidpointStiffness c N) fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_oneDMidpointStiffness c hN v]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hc q) (sq_nonneg _)

/-- Every constant vector lies in the kernel of `oneDMidpointStiffness c N` for `N ≥ 2`. -/
theorem oneDMidpointStiffness_mulVec_const {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    oneDMidpointStiffness c N *ᵥ (fun _ ↦ α) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, oneDMidpointStiffness_apply, Pi.zero_apply]
  have hswap : (∑ j : Fin N, ((meshStep N) ^ 2 *
        ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q) * α) =
      (meshStep N) ^ 2 * α * ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q *
        (∑ j : Fin N, hatDeriv N j q) := by
    have hL : ∀ j : Fin N, ((meshStep N) ^ 2 *
          ∑ q : Fin N, c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q) * α =
        ∑ q : Fin N, (meshStep N) ^ 2 *
          (c (quadPoint N q.1) * hatDeriv N i q * hatDeriv N j q) * α := fun j ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  simp_rw [sum_hatDeriv_eq_zero hN, mul_zero, Finset.sum_const_zero, mul_zero]

/-- For `N ≥ 2` and `c > 0` at every quadrature node, the kernel of `oneDMidpointStiffness c N`
consists precisely of the constant vectors. -/
theorem ker_oneDMidpointStiffness_eq_const {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) (v : Fin N → ℝ) :
    oneDMidpointStiffness c N *ᵥ v = 0 ↔ ∃ α : ℝ, v = fun _ ↦ α := by
  constructor
  · intro hv
    have hquad : (∑ q : Fin N, c (quadPoint N q.1) *
        (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2) = 0 := by
      rw [← dotProduct_mulVec_oneDMidpointStiffness c hN v, hv, dotProduct_zero]
    have hterm : ∀ q : Fin N, v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ = v q := fun q ↦ by
      have hnn : ∀ r ∈ Finset.univ, 0 ≤ c (quadPoint N r.1) *
          (v ⟨(r.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v r) ^ 2 :=
        fun r _ ↦ mul_nonneg (hc r).le (sq_nonneg _)
      have hq0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hquad q (Finset.mem_univ q)
      rcases mul_eq_zero.mp hq0 with hc0 | hsq0
      · exact absurd hc0 (hc q).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hall : ∀ k : ℕ, (hk : k < N) → v ⟨k, hk⟩ = v ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ih =>
        intro hk
        have hstep := hterm ⟨k, by omega⟩
        simp only [Nat.mod_eq_of_lt hk] at hstep
        exact hstep.trans (ih (by omega))
    exact ⟨v ⟨0, by omega⟩, funext fun ⟨k, hk⟩ ↦ hall k hk⟩
  · rintro ⟨α, rfl⟩
    exact oneDMidpointStiffness_mulVec_const hN α

/-- Constant-coefficient periodic `P_1` stiffness matrix `K_0 = oneDMidpointStiffness 1 N`. -/
noncomputable def oneDK0 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  oneDMidpointStiffness (fun _ ↦ 1) N

/-- Definitional unfolding of `oneDK0`. -/
theorem oneDK0_def : oneDK0 = fun N : ℕ ↦ oneDMidpointStiffness (fun _ ↦ 1) N := by
  unfold oneDK0; rfl

/-- Entry formula for `oneDK0`. -/
@[simp, grind =] theorem oneDK0_apply (N : ℕ) (i j : Fin N) :
    oneDK0 N i j = (meshStep N) ^ 2 * ∑ q : Fin N, hatDeriv N i q * hatDeriv N j q := by
  unfold oneDK0; simp [oneDMidpointStiffness_apply]

/-- `oneDK0 N` equals `Matrix.periodicSymTridiag N (fun _ ↦ 2) (fun _ ↦ -1)` for `N ≥ 2`. -/
theorem oneDK0_eq_periodicSymTridiag {N : ℕ} (hN : 2 ≤ N) :
    oneDK0 N = Matrix.periodicSymTridiag N (fun _ ↦ 2) (fun _ ↦ -1) := by
  rw [oneDK0_def]; dsimp
  rw [oneDMidpointStiffness_eq_periodicSymTridiag _ hN]
  norm_num

/-- Quadratic energy identity for `oneDK0 N` (`N ≥ 2`):
`v ⬝ᵥ (K_0 *ᵥ v) = ∑ q, (v_{(q+1) mod N} - v_q)^2`. -/
theorem dotProduct_mulVec_oneDK0 {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    dotProduct v (oneDK0 N *ᵥ v) =
      ∑ q : Fin N, (v ⟨(q.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ - v q) ^ 2 := by
  rw [oneDK0_def]; dsimp
  simpa using dotProduct_mulVec_oneDMidpointStiffness (fun _ ↦ 1) hN v

/-- Symmetry of `oneDK0 N`. -/
theorem isSymm_oneDK0 (N : ℕ) : (oneDK0 N).IsSymm := by
  rw [oneDK0_def]; exact isSymm_oneDMidpointStiffness _ N

/-- Hermiticity of `oneDK0 N`. -/
theorem isHermitian_oneDK0 (N : ℕ) : (oneDK0 N).IsHermitian :=
  isSymm_oneDK0 N

/-- Positive semidefiniteness of `oneDK0 N` for `N ≥ 2`. -/
theorem posSemidef_oneDK0 {N : ℕ} (hN : 2 ≤ N) : (oneDK0 N).PosSemidef := by
  rw [oneDK0_def]; exact posSemidef_oneDMidpointStiffness hN fun _ ↦ zero_le_one

/-- Every constant vector lies in the kernel of `oneDK0 N` for `N ≥ 2`. -/
theorem oneDK0_mulVec_const {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    oneDK0 N *ᵥ (fun _ ↦ α) = 0 := by
  rw [oneDK0_def]; exact oneDMidpointStiffness_mulVec_const hN α

/-- For `N ≥ 2`, the kernel of `oneDK0 N` consists precisely of constant vectors. -/
theorem ker_oneDK0_eq_const {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    oneDK0 N *ᵥ v = 0 ↔ ∃ α : ℝ, v = fun _ ↦ α := by
  rw [oneDK0_def]; exact ker_oneDMidpointStiffness_eq_const hN (fun _ ↦ zero_lt_one) v

/-- Tail projection dropping coordinate `0` from `Fin N → ℝ` to `Fin (N - 1) → ℝ`. -/
def tailVec {N : ℕ} (v : Fin N → ℝ) : Fin (N - 1) → ℝ :=
  fun k ↦ v ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `tailVec`. -/
theorem tailVec_def {N : ℕ} :
    (tailVec : (Fin N → ℝ) → Fin (N - 1) → ℝ) = fun v k ↦ v ⟨k.1 + 1, by omega⟩ := by
  unfold tailVec; rfl

/-- Evaluation formula for `tailVec`. -/
@[simp] theorem tailVec_apply {N : ℕ} (v : Fin N → ℝ) (k : Fin (N - 1)) :
    tailVec v k = v ⟨k.1 + 1, by omega⟩ := by
  unfold tailVec; rfl

/-- Zero-head extension from `Fin (N - 1) → ℝ` to `{v : Fin N → ℝ | v 0 = 0}`. -/
def extendZeroHead {N : ℕ} (w : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i.1 = 0 then 0 else w ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `extendZeroHead`. -/
theorem extendZeroHead_def {N : ℕ} :
    (extendZeroHead : (Fin (N - 1) → ℝ) → Fin N → ℝ) =
      fun w i ↦ if hi : i.1 = 0 then 0 else w ⟨i.1 - 1, by omega⟩ := by
  unfold extendZeroHead; rfl

/-- Evaluation formula for `extendZeroHead`. -/
@[simp] theorem extendZeroHead_apply {N : ℕ} (w : Fin (N - 1) → ℝ) (i : Fin N) :
    extendZeroHead w i = if hi : i.1 = 0 then 0 else w ⟨i.1 - 1, by omega⟩ := by
  unfold extendZeroHead; rfl

/-- `extendZeroHead w` vanishes at index `0` whenever `1 ≤ N`. -/
theorem extendZeroHead_zero {N : ℕ} (hN : 1 ≤ N) (w : Fin (N - 1) → ℝ) :
    extendZeroHead w ⟨0, by omega⟩ = 0 := by simp

/-- `tailVec (extendZeroHead w) = w`. -/
@[simp] theorem tailVec_extendZeroHead {N : ℕ} (w : Fin (N - 1) → ℝ) :
    tailVec (extendZeroHead w) = w := by
  ext k; simp [tailVec_apply, extendZeroHead_apply]

/-- `extendZeroHead (tailVec v) = v` whenever `v 0 = 0` and `1 ≤ N`. -/
theorem extendZeroHead_tailVec {N : ℕ} (hN : 1 ≤ N) {v : Fin N → ℝ}
    (hv0 : v ⟨0, by omega⟩ = 0) : extendZeroHead (tailVec v) = v := by
  ext i
  by_cases hi0 : i.1 = 0
  · rw [extendZeroHead_apply, dite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
    have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi, hv0]
  · simp [extendZeroHead_apply, tailVec_apply, hi0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]

/-- Inner product preservation under `extendZeroHead`. -/
theorem dotProduct_extendZeroHead {N : ℕ} (hN : 1 ≤ N) (u w : Fin (N - 1) → ℝ) :
    dotProduct (extendZeroHead u) (extendZeroHead w) = dotProduct u w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [dotProduct, Fin.sum_univ_succ, extendZeroHead_apply, Fin.val_zero, ↓reduceDIte,
    mul_zero, zero_add, Fin.val_succ, add_eq_zero, one_ne_zero, and_false, add_tsub_cancel_right]
  rfl

/-- Dirichlet principal submatrix reduction for `Matrix.periodicSymTridiag`: when `N ≥ 2` and
`v 0 = 0`, `v ⬝ᵥ (periodicSymTridiag N a b *ᵥ v)` equals the non-periodic tridiagonal quadratic
form of `tailVec v` on `Fin (N - 1)`. -/
theorem dotProduct_mulVec_periodicSymTridiag_of_zero_at_zero {N : ℕ} (hN : 2 ≤ N)
    (a b : Fin N → ℝ) {v : Fin N → ℝ} (hv0 : v ⟨0, by omega⟩ = 0) :
    dotProduct v (Matrix.periodicSymTridiag N a b *ᵥ v) =
      dotProduct (tailVec v)
        (Matrix.symTridiag (N - 1) (fun k ↦ a ⟨k.1 + 1, by omega⟩)
          (fun k ↦ b ⟨k.1 + 1, by omega⟩) *ᵥ tailVec v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hmatch : ∀ k l : Fin m,
      Matrix.periodicSymTridiag (m + 1) a b k.succ l.succ =
        Matrix.symTridiag m (fun r ↦ a r.succ)
          (fun r : Fin (m - 1) ↦ b ⟨r.1 + 1, by omega⟩) k l := by
    intro k l
    rw [Matrix.periodicSymTridiag_def, Matrix.symTridiag_def, Matrix.of_apply, Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hkl_s : k.succ ≠ l.succ := fun h ↦ hkl (Fin.succ_injective _ h)
      have h1_iff : (k.succ.1 + 1) % (m + 1) = l.succ.1 ↔ k.1 + 1 = l.1 := by
        simp only [Fin.val_succ]
        by_cases hk : k.1 + 2 < m + 1
        · rw [Nat.mod_eq_of_lt hk]; omega
        · rw [show k.1 + 1 + 1 = m + 1 by omega, Nat.mod_self]; omega
      have h2_iff : (l.succ.1 + 1) % (m + 1) = k.succ.1 ↔ l.1 + 1 = k.1 := by
        simp only [Fin.val_succ]
        by_cases hl : l.1 + 2 < m + 1
        · rw [Nat.mod_eq_of_lt hl]; omega
        · rw [show l.1 + 1 + 1 = m + 1 by omega, Nat.mod_self]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl_s),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]
      by_cases h1 : k.1 + 1 = l.1
      · have h2 : l.1 + 1 ≠ k.1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h1_iff.mpr h1) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h2_iff.mp h) h2)]
        split_ifs; rw [add_zero]; rfl
      · by_cases h2 : l.1 + 1 = k.1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1_iff.mp h) h1),
            ite_eq_left_iff.mpr (fun h ↦ absurd (h2_iff.mpr h2) h)]
          split_ifs; rw [zero_add]; rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1_iff.mp h) h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd (h2_iff.mp h) h2)]
          split_ifs; rw [add_zero]
  simp only [dotProduct, Matrix.mulVec]
  rw [Fin.sum_univ_succ]
  have hv0' : v 0 = 0 := hv0
  rw [hv0', zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_succ, hv0', mul_zero, zero_add, tailVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hmatch k l, tailVec_apply]; rfl

/-- Dirichlet principal submatrix reduction for `oneDK0 N`: when `N ≥ 2` and `v 0 = 0`,
`v ⬝ᵥ (oneDK0 N *ᵥ v) = tailVec v ⬝ᵥ (Matrix.poissonTridiag (N - 1) *ᵥ tailVec v)`. -/
theorem dotProduct_mulVec_oneDK0_of_zero_at_zero {N : ℕ} (hN : 2 ≤ N)
    {v : Fin N → ℝ} (hv0 : v ⟨0, by omega⟩ = 0) :
    dotProduct v (oneDK0 N *ᵥ v) =
      dotProduct (tailVec v) (Matrix.poissonTridiag (N - 1) *ᵥ tailVec v) := by
  rw [oneDK0_eq_periodicSymTridiag hN,
    dotProduct_mulVec_periodicSymTridiag_of_zero_at_zero hN (fun _ ↦ 2) (fun _ ↦ -1) hv0]
  have hpoiss : Matrix.symTridiag (N - 1) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) =
      Matrix.poissonTridiag (N - 1) := by
    ext i j
    rw [Matrix.symTridiag_def, Matrix.of_apply, Matrix.poissonTridiag_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp only [hij, ↓reduceIte, hij']
      by_cases h1 : i.1 + 1 = j.1
      · simp [h1]
      · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  rw [hpoiss]

end MeshAndStiffness

/-! ### 2. Jacobi Scaling and Exact Entries of `K_J` -/

section JacobiScaling

/-- Diagonal entries of the Jacobi preconditioner `J_{ii} = 2 / (c(x_{i-1}^q) + c(x_i^q))`. -/
noncomputable def oneDJacobiDiag (c : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  2 / (c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1))

/-- Definitional unfolding of `oneDJacobiDiag`. -/
theorem oneDJacobiDiag_def :
    oneDJacobiDiag = fun (c : ℝ → ℝ) (N : ℕ) (i : Fin N) ↦
      2 / (c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) := by
  unfold oneDJacobiDiag; rfl

/-- Evaluation formula for `oneDJacobiDiag`. -/
@[simp] theorem oneDJacobiDiag_apply (c : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    oneDJacobiDiag c N i = 2 / (c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) := by
  unfold oneDJacobiDiag; rfl

/-- Positivity of `oneDJacobiDiag c N i` when `c > 0` on quadrature nodes. -/
theorem oneDJacobiDiag_pos {c : ℝ → ℝ} {N : ℕ} (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1))
    (i : Fin N) : 0 < oneDJacobiDiag c N i := by
  have h1 := hc ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  have h2 := hc i
  dsimp at h1; rw [oneDJacobiDiag_apply]; positivity

/-- Jacobi preconditioner matrix `J = diag(oneDJacobiDiag c N)`. -/
noncomputable def oneDJacobiMat (c : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (oneDJacobiDiag c N)

/-- Definitional unfolding of `oneDJacobiMat`. -/
theorem oneDJacobiMat_def (c : ℝ → ℝ) (N : ℕ) :
    oneDJacobiMat c N = Matrix.diagonal (oneDJacobiDiag c N) := by
  unfold oneDJacobiMat; rfl

/-- Entry formula for `oneDJacobiMat`. -/
@[simp, grind =] theorem oneDJacobiMat_apply (c : ℝ → ℝ) (N : ℕ) (i j : Fin N) :
    oneDJacobiMat c N i j = if i = j then oneDJacobiDiag c N i else 0 := by
  rw [oneDJacobiMat_def, Matrix.diagonal_apply]

/-- Symmetry of `oneDJacobiMat`. -/
theorem isSymm_oneDJacobiMat (c : ℝ → ℝ) (N : ℕ) : (oneDJacobiMat c N).IsSymm := by
  rw [oneDJacobiMat_def]; exact Matrix.diagonal_transpose _

/-- Square root of the Jacobi preconditioner: `J^{1/2} = diag(√(J_{ii}))`. -/
noncomputable def oneDJacobiSqrt (c : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (oneDJacobiDiag c N i))

/-- Definitional unfolding of `oneDJacobiSqrt`. -/
theorem oneDJacobiSqrt_def (c : ℝ → ℝ) (N : ℕ) :
    oneDJacobiSqrt c N = Matrix.diagonal (fun i ↦ Real.sqrt (oneDJacobiDiag c N i)) := by
  unfold oneDJacobiSqrt; rfl

/-- Entry formula for `oneDJacobiSqrt`. -/
@[simp, grind =] theorem oneDJacobiSqrt_apply (c : ℝ → ℝ) (N : ℕ) (i j : Fin N) :
    oneDJacobiSqrt c N i j = if i = j then Real.sqrt (oneDJacobiDiag c N i) else 0 := by
  rw [oneDJacobiSqrt_def, Matrix.diagonal_apply]

/-- Symmetry of `oneDJacobiSqrt`. -/
theorem isSymm_oneDJacobiSqrt (c : ℝ → ℝ) (N : ℕ) : (oneDJacobiSqrt c N).IsSymm := by
  rw [oneDJacobiSqrt_def]; exact Matrix.diagonal_transpose _

/-- `oneDJacobiSqrt c N * oneDJacobiSqrt c N = oneDJacobiMat c N` when `c ≥ 0` at quadrature
nodes. -/
theorem oneDJacobiSqrt_mul_oneDJacobiSqrt {c : ℝ → ℝ} {N : ℕ}
    (hc : ∀ q : Fin N, 0 ≤ c (quadPoint N q.1)) :
    oneDJacobiSqrt c N * oneDJacobiSqrt c N = oneDJacobiMat c N := by
  rw [oneDJacobiSqrt_def, oneDJacobiMat_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have hnn : 0 ≤ oneDJacobiDiag c N i := by
    have h1 := hc ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
    have h2 := hc i
    dsimp at h1; rw [oneDJacobiDiag_apply]; positivity
  exact Real.mul_self_sqrt hnn

/-- Jacobi-preconditioned stiffness matrix `K_J = J^{1/2} K J^{1/2}`. -/
noncomputable def oneDKJ (c : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  oneDJacobiSqrt c N * oneDMidpointStiffness c N * oneDJacobiSqrt c N

/-- Definitional unfolding of `oneDKJ`. -/
theorem oneDKJ_def (c : ℝ → ℝ) (N : ℕ) :
    oneDKJ c N = oneDJacobiSqrt c N * oneDMidpointStiffness c N * oneDJacobiSqrt c N := by
  unfold oneDKJ; rfl

/-- Entry formula for `oneDKJ`. -/
@[simp, grind =] theorem oneDKJ_apply (c : ℝ → ℝ) (N : ℕ) (i j : Fin N) :
    oneDKJ c N i j =
      Real.sqrt (oneDJacobiDiag c N i) * oneDMidpointStiffness c N i j *
        Real.sqrt (oneDJacobiDiag c N j) := by
  rw [oneDKJ_def, oneDJacobiSqrt_def, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Symmetry of `oneDKJ`. -/
theorem isSymm_oneDKJ (c : ℝ → ℝ) (N : ℕ) : (oneDKJ c N).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, oneDKJ_apply, oneDKJ_apply,
    (isSymm_oneDMidpointStiffness c N).apply i j]
  ring

/-- Hermiticity of `oneDKJ`. -/
theorem isHermitian_oneDKJ (c : ℝ → ℝ) (N : ℕ) : (oneDKJ c N).IsHermitian :=
  isSymm_oneDKJ c N

/-- Positive semidefiniteness of `oneDKJ c N` for `N ≥ 2` and `c ≥ 0` on quadrature nodes. -/
theorem posSemidef_oneDKJ {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 ≤ c (quadPoint N q.1)) : (oneDKJ c N).PosSemidef := by
  have hsym : (oneDJacobiSqrt c N)ᴴ = oneDJacobiSqrt c N := isSymm_oneDJacobiSqrt c N
  have heq : oneDKJ c N =
      (oneDJacobiSqrt c N)ᴴ * oneDMidpointStiffness c N * oneDJacobiSqrt c N := by
    rw [oneDKJ_def, hsym]
  rw [heq]
  exact (posSemidef_oneDMidpointStiffness hN hc).conjTranspose_mul_mul_same (oneDJacobiSqrt c N)

/-- Exact off-diagonal entry of `K_J` at `(i, (i + 1) mod N)`:
`-2 c(x_i^q) / √((c(x_{i-1}^q) + c(x_i^q)) * (c(x_i^q) + c(x_{i+1}^q)))`. -/
noncomputable def oneDKJOffDiag (c : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -(2 * c (quadPoint N i.1)) /
    Real.sqrt ((c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) *
      (c (quadPoint N i.1) + c (quadPoint N ((i.1 + 1) % N))))

/-- Definitional unfolding of `oneDKJOffDiag`. -/
theorem oneDKJOffDiag_def :
    oneDKJOffDiag = fun (c : ℝ → ℝ) (N : ℕ) (i : Fin N) ↦
      -(2 * c (quadPoint N i.1)) /
        Real.sqrt ((c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) *
          (c (quadPoint N i.1) + c (quadPoint N ((i.1 + 1) % N)))) := by
  unfold oneDKJOffDiag; rfl

/-- Evaluation formula for `oneDKJOffDiag`. -/
@[simp] theorem oneDKJOffDiag_apply (c : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    oneDKJOffDiag c N i = -(2 * c (quadPoint N i.1)) /
      Real.sqrt ((c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) *
        (c (quadPoint N i.1) + c (quadPoint N ((i.1 + 1) % N)))) := by
  unfold oneDKJOffDiag; rfl

private lemma oneDKJOffDiag_eq_mul {c : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) (i : Fin N) :
    Real.sqrt (oneDJacobiDiag c N i) * (-c (quadPoint N i.1)) *
        Real.sqrt (oneDJacobiDiag c N ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) =
      oneDKJOffDiag c N i := by
  let j : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprev_j : (j.1 + N - 1) % N = i.1 := by
    dsimp [j]
    rw [show (i.1 + 1) % N + N - 1 = (i.1 + 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.1 + 1 + (N - 1) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hA : 0 < c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1) := by
    have h1 := hc ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
    have h2 := hc i; dsimp at h1; linarith
  have hB : 0 < c (quadPoint N i.1) + c (quadPoint N ((i.1 + 1) % N)) := by
    have h1 := hc i; have h2 := hc ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
    dsimp at h2; linarith
  rw [oneDJacobiDiag_apply, oneDJacobiDiag_apply, hprev_j, oneDKJOffDiag_apply]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul hA.le]
  have hA_ne : Real.sqrt (c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hA).ne'
  have hB_ne : Real.sqrt (c (quadPoint N i.1) + c (quadPoint N ((i.1 + 1) % N))) ≠ 0 :=
    (Real.sqrt_pos.mpr hB).ne'
  field_simp
  rw [hsq2]; ring

/-- Exact periodic symmetric tridiagonal form of `K_J` (`N ≥ 2`, `c > 0` on quadrature nodes):
diagonal entries are identically `2`, and cyclic off-diagonal entries are `oneDKJOffDiag c N`. -/
theorem oneDKJ_eq_periodicSymTridiag {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) :
    oneDKJ c N = Matrix.periodicSymTridiag N (fun _ ↦ 2) (oneDKJOffDiag c N) := by
  ext i j
  rw [oneDKJ_apply, oneDMidpointStiffness_eq_periodicSymTridiag c hN,
    Matrix.periodicSymTridiag_def, Matrix.periodicSymTridiag_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum_pos : 0 < c (quadPoint N ((i.1 + N - 1) % N)) + c (quadPoint N i.1) := by
      have h1 := hc ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
      have h2 := hc i; dsimp at h1; linarith
    have hdiag_nn : 0 ≤ oneDJacobiDiag c N i := (oneDJacobiDiag_pos hc i).le
    rw [mul_assoc, mul_comm (c _ + c _), ← mul_assoc, Real.mul_self_sqrt hdiag_nn,
      oneDJacobiDiag_apply]
    field_simp
  · simp only [hij, ↓reduceIte]
    rw [mul_add, add_mul]
    congr 1
    · by_cases h1 : (i.1 + 1) % N = j.1
      · have hj : (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = j := Fin.ext h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ← hj]
        exact oneDKJOffDiag_eq_mul (by omega) hc i
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1), mul_zero, zero_mul]
    · by_cases h2 : (j.1 + 1) % N = i.1
      · have hi : (⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i := Fin.ext h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ← hi,
          ← oneDKJOffDiag_eq_mul (by omega) hc j]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero, zero_mul]

/-- Every diagonal entry of `K_J` equals `2` (`N ≥ 2`, `c > 0` on quadrature nodes). -/
theorem oneDKJ_apply_self {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) (i : Fin N) :
    oneDKJ c N i i = 2 := by
  rw [oneDKJ_eq_periodicSymTridiag hN hc, Matrix.periodicSymTridiag_apply_self]

/-- Exact periodic symmetric tridiagonal form of `K_J - K_0`: zero diagonal and off-diagonal
weights `oneDKJOffDiag c N i + 1`. -/
theorem oneDKJ_sub_oneDK0_eq_periodicSymTridiag {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) :
    oneDKJ c N - oneDK0 N =
      Matrix.periodicSymTridiag N (fun _ ↦ 0) (fun i ↦ oneDKJOffDiag c N i + 1) := by
  rw [oneDKJ_eq_periodicSymTridiag hN hc, oneDK0_eq_periodicSymTridiag hN,
    Matrix.periodicSymTridiag_sub]
  congr 1
  · ext i; dsimp; ring
  · ext i; dsimp; ring

end JacobiScaling

/-! ### 3. Quantitative `C^2` Taylor Expansion and Uniform Off-Diagonal Bounds -/

section TaylorBounds

/-- Repaired `h^2`-order leading coefficient in the expansion of `(K_J)_{i-1, i}`:
`((- (c'/c)^2 + c''(ξ)/c + c''(ζ)/c) / 8)` evaluated at `x_i^q`. -/
noncomputable def repairedT (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) : ℝ :=
  (-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
    iteratedDeriv 2 c ξ / c (quadPoint N i) +
    iteratedDeriv 2 c ζ / c (quadPoint N i)) / 8

/-- Definitional unfolding of `repairedT`. -/
theorem repairedT_def :
    repairedT = fun (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) ↦
      (-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
        iteratedDeriv 2 c ξ / c (quadPoint N i) +
        iteratedDeriv 2 c ζ / c (quadPoint N i)) / 8 := by
  unfold repairedT; rfl

/-- Evaluation formula for `repairedT`. -/
@[simp] theorem repairedT_apply (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) :
    repairedT c N i ξ ζ =
      (-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
        iteratedDeriv 2 c ξ / c (quadPoint N i) +
        iteratedDeriv 2 c ζ / c (quadPoint N i)) / 8 := by
  unfold repairedT; rfl

/-- Explicit `|T_{i-1, i}|` bound `c₁^2 / (8 c₀^2) + c₂ / (4 c₀)`. -/
noncomputable def taylorCoeffBound (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₁ ^ 2 / (8 * c₀ ^ 2) + c₂ / (4 * c₀)

/-- Definitional unfolding of `taylorCoeffBound`. -/
theorem taylorCoeffBound_def :
    taylorCoeffBound = fun c₀ c₁ c₂ : ℝ ↦ c₁ ^ 2 / (8 * c₀ ^ 2) + c₂ / (4 * c₀) := by
  unfold taylorCoeffBound; rfl

/-- Evaluation formula for `taylorCoeffBound`. -/
@[simp] theorem taylorCoeffBound_apply (c₀ c₁ c₂ : ℝ) :
    taylorCoeffBound c₀ c₁ c₂ = c₁ ^ 2 / (8 * c₀ ^ 2) + c₂ / (4 * c₀) := by
  unfold taylorCoeffBound; rfl

/-- Nonnegativity of `taylorCoeffBound` for `0 < c₀` and `0 ≤ c₂`. -/
theorem taylorCoeffBound_nonneg {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 ≤ c₂) :
    0 ≤ taylorCoeffBound c₀ c₁ c₂ := by
  rw [taylorCoeffBound_apply]; positivity

/-- Explicit uniform `O(h^2)` constant `C_T` for `|(K_J)_{i, i+1} + 1| ≤ C_T h^2`. -/
noncomputable def offDiagQuadraticConst (c₀ c₁ c₂ : ℝ) : ℝ :=
  2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) + c₂ ^ 2 / (16 * c₀ ^ 2))

/-- Definitional unfolding of `offDiagQuadraticConst`. -/
theorem offDiagQuadraticConst_def :
    offDiagQuadraticConst = fun c₀ c₁ c₂ : ℝ ↦
      2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) +
        c₂ ^ 2 / (16 * c₀ ^ 2)) := by
  unfold offDiagQuadraticConst; rfl

/-- Evaluation formula for `offDiagQuadraticConst`. -/
@[simp] theorem offDiagQuadraticConst_apply (c₀ c₁ c₂ : ℝ) :
    offDiagQuadraticConst c₀ c₁ c₂ =
      2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) +
        c₂ ^ 2 / (16 * c₀ ^ 2)) := by
  unfold offDiagQuadraticConst; rfl

/-- Nonnegativity of `offDiagQuadraticConst` for `0 < c₀`, `0 ≤ c₁`, `0 ≤ c₂`. -/
theorem offDiagQuadraticConst_nonneg {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) : 0 ≤ offDiagQuadraticConst c₀ c₁ c₂ := by
  rw [offDiagQuadraticConst_apply]; positivity

/-- Explicit uniform `O(h^3)` constant `C_3` for
`|(K_J)_{i, i+1} - (-1 + h^2 T)| ≤ C_3 h^3`. -/
noncomputable def offDiagCubicConst (c₀ c₁ c₂ : ℝ) : ℝ :=
  2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) +
      c₂ ^ 2 / (16 * c₀ ^ 2)) ^ 2 +
    c₁ * c₂ / (8 * c₀ ^ 2) + c₂ ^ 2 / (32 * c₀ ^ 2)

/-- Definitional unfolding of `offDiagCubicConst`. -/
theorem offDiagCubicConst_def :
    offDiagCubicConst = fun c₀ c₁ c₂ : ℝ ↦
      2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) +
          c₂ ^ 2 / (16 * c₀ ^ 2)) ^ 2 +
        c₁ * c₂ / (8 * c₀ ^ 2) + c₂ ^ 2 / (32 * c₀ ^ 2) := by
  unfold offDiagCubicConst; rfl

/-- Evaluation formula for `offDiagCubicConst`. -/
@[simp] theorem offDiagCubicConst_apply (c₀ c₁ c₂ : ℝ) :
    offDiagCubicConst c₀ c₁ c₂ =
      2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) + c₁ * c₂ / (4 * c₀ ^ 2) +
          c₂ ^ 2 / (16 * c₀ ^ 2)) ^ 2 +
        c₁ * c₂ / (8 * c₀ ^ 2) + c₂ ^ 2 / (32 * c₀ ^ 2) := by
  unfold offDiagCubicConst; rfl

/-- Nonnegativity of `offDiagCubicConst` for `0 < c₀`, `0 ≤ c₁`, `0 ≤ c₂`. -/
theorem offDiagCubicConst_nonneg {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) : 0 ≤ offDiagCubicConst c₀ c₁ c₂ := by
  rw [offDiagCubicConst_apply]; positivity

/-- Pointwise bound on `|repairedT c N i ξ ζ|` (`eq:Tcc`). -/
theorem abs_repairedT_le {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    {N i : ℕ} {ξ ζ : ℝ}
    (hci : c₀ ≤ c (quadPoint N i)) (hd1 : |deriv c (quadPoint N i)| ≤ c₁)
    (hd2L : |iteratedDeriv 2 c ξ| ≤ c₂) (hd2R : |iteratedDeriv 2 c ζ| ≤ c₂) :
    |repairedT c N i ξ ζ| ≤ taylorCoeffBound c₀ c₁ c₂ := by
  have hci_pos : 0 < c (quadPoint N i) := lt_of_lt_of_le hc₀ hci
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans hd2L
  have hq1 : (deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 ≤ c₁ ^ 2 / c₀ ^ 2 := by
    rw [div_pow, ← sq_abs (deriv c (quadPoint N i))]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hd1 2)
      (pow_pos hc₀ 2) (pow_le_pow_left₀ hc₀.le hci 2)
  have hq2 : |iteratedDeriv 2 c ξ / c (quadPoint N i)| ≤ c₂ / c₀ := by
    rw [abs_div, abs_of_pos hci_pos]; exact div_le_div₀ hc₂_nn hd2L hc₀ hci
  have hq3 : |iteratedDeriv 2 c ζ / c (quadPoint N i)| ≤ c₂ / c₀ := by
    rw [abs_div, abs_of_pos hci_pos]; exact div_le_div₀ hc₂_nn hd2R hc₀ hci
  rw [repairedT_apply, taylorCoeffBound_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have htri : |-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
      iteratedDeriv 2 c ξ / c (quadPoint N i) + iteratedDeriv 2 c ζ / c (quadPoint N i)| ≤
      c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀ := by
    calc |-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
          iteratedDeriv 2 c ξ / c (quadPoint N i) + iteratedDeriv 2 c ζ / c (quadPoint N i)|
        ≤ |-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
            iteratedDeriv 2 c ξ / c (quadPoint N i)| +
          |iteratedDeriv 2 c ζ / c (quadPoint N i)| := abs_add_le _ _
      _ ≤ (|-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2| +
            |iteratedDeriv 2 c ξ / c (quadPoint N i)|) +
          |iteratedDeriv 2 c ζ / c (quadPoint N i)| := by gcongr; exact abs_add_le _ _
      _ = (deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
            |iteratedDeriv 2 c ξ / c (quadPoint N i)| +
            |iteratedDeriv 2 c ζ / c (quadPoint N i)| := by
            rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      _ ≤ c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀ := add_le_add (add_le_add hq1 hq2) hq3
  calc |-(deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 +
        iteratedDeriv 2 c ξ / c (quadPoint N i) + iteratedDeriv 2 c ζ / c (quadPoint N i)| / 8
      ≤ (c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀) / 8 := by gcongr
    _ = c₁ ^ 2 / (8 * c₀ ^ 2) + c₂ / (4 * c₀) := by ring

private lemma taylor_order_two_point {c : ℝ → ℝ} {a b x₀ x : ℝ} (ha : a < x₀) (hb : x₀ < b)
    (hx_mem : x ∈ Set.Icc a b) (hne : x₀ ≠ x) (hc : ContDiffOn ℝ 2 c (Set.Icc a b)) :
    ∃ ξ ∈ Set.uIoo x₀ x,
      c x = c x₀ + (x - x₀) * deriv c x₀ + (x - x₀) ^ 2 / 2 * iteratedDeriv 2 c ξ := by
  have hx₀_mem : x₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hu_sub : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀_mem hx_mem
  obtain ⟨ξ, hξ_mem, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := c) (n := 1) hne (hc.mono hu_sub)
  have hc_at : ContDiffAt ℝ 2 c x₀ := hc.contDiffAt (Icc_mem_nhds ha hb)
  have hdiff_at : DifferentiableAt ℝ c x₀ := hc_at.differentiableAt (by norm_num)
  have hu_diff : UniqueDiffWithinAt ℝ (Set.uIcc x₀ x) x₀ :=
    uniqueDiffOn_uIcc hne x₀ Set.left_mem_uIcc
  have hd_eq : derivWithin c (Set.uIcc x₀ x) x₀ = deriv c x₀ :=
    hdiff_at.hasDerivAt.hasDerivWithinAt.derivWithin hu_diff
  have hpoly : taylorWithinEval c 1 (Set.uIcc x₀ x) x₀ x = c x₀ + (x - x₀) * deriv c x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, iteratedDerivWithin_one,
      smul_eq_mul, hd_eq]
    ring
  rw [hpoly] at hrem
  refine ⟨ξ, hξ_mem, ?_⟩
  have hfact2 : ((Nat.factorial (1 + 1)) : ℝ) = 2 := by norm_num
  rw [hfact2] at hrem
  linarith

/-- Second-order Lagrange Taylor expansions around `quadPoint N i` at `quadPoint N (i - 1)` and
`quadPoint N (i + 1)` for interior indices `1 ≤ i` with `i + 1 < N`. -/
theorem exists_taylor_quadPoint_pred_and_succ {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1)) {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 < N) :
    let h := meshStep N
    (∃ ξ ∈ Set.Ioo (quadPoint N (i - 1)) (quadPoint N i),
      c (quadPoint N (i - 1)) =
        c (quadPoint N i) - h * deriv c (quadPoint N i) + (h ^ 2 / 2) * iteratedDeriv 2 c ξ) ∧
    (∃ ζ ∈ Set.Ioo (quadPoint N i) (quadPoint N (i + 1)),
      c (quadPoint N (i + 1)) =
        c (quadPoint N i) + h * deriv c (quadPoint N i) + (h ^ 2 / 2) * iteratedDeriv 2 c ζ) := by
  have hN1 : 1 ≤ N := by omega
  have hxi_mem := quadPoint_mem_Ioo hN1 (by omega : i < N)
  have hxm_mem : quadPoint N (i - 1) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo hN1 (by omega : i - 1 < N))
  have hxp_mem : quadPoint N (i + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo hN1 hiN)
  have hltL : quadPoint N (i - 1) < quadPoint N i := quadPoint_pred_lt hN1 hi1
  have hltR : quadPoint N i < quadPoint N (i + 1) := quadPoint_lt_succ hN1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order_two_point hxi_mem.1 hxi_mem.2 hxm_mem hltL.ne' hc
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := taylor_order_two_point hxi_mem.1 hxi_mem.2 hxp_mem hltR.ne hc
  rw [Set.uIoo_of_ge hltL.le] at hξ_mem
  rw [Set.uIoo_of_le hltR.le] at hζ_mem
  have hstepL : quadPoint N (i - 1) - quadPoint N i = -meshStep N := by
    rw [quadPoint_sub_meshStep hi1]; ring
  have hstepR : quadPoint N (i + 1) - quadPoint N i = meshStep N := by
    rw [quadPoint_succ_eq_add_meshStep]; ring
  rw [hstepL, neg_sq] at hξ_eq
  rw [hstepR] at hζ_eq
  refine ⟨⟨ξ, hξ_mem, ?_⟩, ⟨ζ, hζ_mem, ?_⟩⟩ <;> linarith

private lemma oneDKJOffDiag_taylor_core {c₀ c₁ c₂ h cm ci cp d₁ d₂L d₂R : ℝ}
    (hc₀ : 0 < c₀) (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (hcm_ge : c₀ ≤ cm) (hci_ge : c₀ ≤ ci) (hcp_ge : c₀ ≤ cp)
    (hd1 : |d₁| ≤ c₁) (hd2L : |d₂L| ≤ c₂) (hd2R : |d₂R| ≤ c₂)
    (hcm_eq : cm = ci - h * d₁ + (h ^ 2 / 2) * d₂L)
    (hcp_eq : cp = ci + h * d₁ + (h ^ 2 / 2) * d₂R) :
    let val := -(2 * ci) / Real.sqrt ((cm + ci) * (ci + cp))
    let T := (-(d₁ / ci) ^ 2 + d₂L / ci + d₂R / ci) / 8
    |val - (-1 + h ^ 2 * T)| ≤ offDiagCubicConst c₀ c₁ c₂ * h ^ 3 ∧
      |val + 1| ≤ offDiagQuadraticConst c₀ c₁ c₂ * h ^ 2 := by
  intro val T
  have hcm_pos : 0 < cm := lt_of_lt_of_le hc₀ hcm_ge
  have hci_pos : 0 < ci := lt_of_lt_of_le hc₀ hci_ge
  have hcp_pos : 0 < cp := lt_of_lt_of_le hc₀ hcp_ge
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans hd1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans hd2L
  let p : ℝ := (cm + ci) * (ci + cp) / (4 * ci ^ 2)
  have hp_gt : 1 / 4 < p := by
    dsimp [p]; rw [lt_div_iff₀ (by positivity)]
    have hmul : ci * ci < (cm + ci) * (ci + cp) :=
      mul_lt_mul' (by linarith) (by linarith) hci_pos.le (by linarith)
    nlinarith
  have hp_pos : 0 < p := by linarith
  let s : ℝ := Real.sqrt p
  have hs_gt : 1 / 2 < s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [hp_gt])
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = p := Real.sq_sqrt hp_pos.le
  have hval_eq : val = -1 / s := by
    dsimp [val, s, p]
    have h4c : Real.sqrt ((4 * ci ^ 2) * ((cm + ci) * (ci + cp) / (4 * ci ^ 2))) =
        (2 * ci) * Real.sqrt ((cm + ci) * (ci + cp) / (4 * ci ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), show 4 * ci ^ 2 = (2 * ci) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hcancel : (4 * ci ^ 2) * ((cm + ci) * (ci + cp) / (4 * ci ^ 2)) =
        (cm + ci) * (ci + cp) := by field_simp
    rw [← hcancel, h4c]
    have h2ci_ne : 2 * ci ≠ 0 := by linarith
    have hs_ne : Real.sqrt ((cm + ci) * (ci + cp) / (4 * ci ^ 2)) ≠ 0 := by
      rw [hcancel] at h4c; intro h0; rw [h0, mul_zero] at h4c
      have : 0 < Real.sqrt ((cm + ci) * (ci + cp)) := Real.sqrt_pos.mpr (by positivity)
      linarith
    field_simp
  let r3 : ℝ := h ^ 3 * d₁ * (d₂L - d₂R) / (8 * ci ^ 2) + h ^ 4 * d₂L * d₂R / (16 * ci ^ 2)
  have hp_sub : p - 1 = 2 * h ^ 2 * T + r3 := by
    dsimp [p, T, r3]; rw [hcm_eq, hcp_eq]
    have hci_ne : ci ≠ 0 := hci_pos.ne'
    field_simp; ring
  have hr3_bound : |r3| ≤ (c₁ * c₂ / (4 * c₀ ^ 2) + c₂ ^ 2 / (16 * c₀ ^ 2)) * h ^ 3 := by
    have hh4_le : h ^ 4 ≤ h ^ 3 := by
      calc h ^ 4 = h ^ 3 * h := by ring
        _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ = h ^ 3 := mul_one _
    have hd2_diff : |d₂L - d₂R| ≤ 2 * c₂ := (abs_sub _ _).trans (by linarith)
    have ht1 : |h ^ 3 * d₁ * (d₂L - d₂R) / (8 * ci ^ 2)| ≤ c₁ * c₂ / (4 * c₀ ^ 2) * h ^ 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 8 * ci ^ 2), abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < h ^ 3)]
      calc h ^ 3 * |d₁| * |d₂L - d₂R| / (8 * ci ^ 2)
          ≤ h ^ 3 * c₁ * (2 * c₂) / (8 * c₀ ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by positivity)) hd2_diff
                (abs_nonneg _) (by positivity)) (by positivity) (by gcongr)
        _ = c₁ * c₂ / (4 * c₀ ^ 2) * h ^ 3 := by ring
    have ht2 : |h ^ 4 * d₂L * d₂R / (16 * ci ^ 2)| ≤ c₂ ^ 2 / (16 * c₀ ^ 2) * h ^ 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 16 * ci ^ 2), abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < h ^ 4)]
      calc h ^ 4 * |d₂L| * |d₂R| / (16 * ci ^ 2)
          ≤ h ^ 3 * c₂ * c₂ / (16 * c₀ ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul hh4_le hd2L (abs_nonneg _) (by positivity)) hd2R
                (abs_nonneg _) (by positivity)) (by positivity) (by gcongr)
        _ = c₂ ^ 2 / (16 * c₀ ^ 2) * h ^ 3 := by ring
    dsimp [r3]; exact (abs_add_le _ _).trans (by linarith)
  let B_u : ℝ := c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) +
    c₁ * c₂ / (4 * c₀ ^ 2) + c₂ ^ 2 / (16 * c₀ ^ 2)
  have h2T_bound : |2 * T| ≤ c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) := by
    have hq1 : (d₁ / ci) ^ 2 ≤ c₁ ^ 2 / c₀ ^ 2 := by
      rw [div_pow, ← sq_abs d₁]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hd1 2)
        (pow_pos hc₀ 2) (pow_le_pow_left₀ hc₀.le hci_ge 2)
    have hq2 : |d₂L / ci| ≤ c₂ / c₀ := by
      rw [abs_div, abs_of_pos hci_pos]; exact div_le_div₀ hc₂_nn hd2L hc₀ hci_ge
    have hq3 : |d₂R / ci| ≤ c₂ / c₀ := by
      rw [abs_div, abs_of_pos hci_pos]; exact div_le_div₀ hc₂_nn hd2R hc₀ hci_ge
    have hT_eq : 2 * T = (-(d₁ / ci) ^ 2 + d₂L / ci + d₂R / ci) / 4 := by dsimp [T]; ring
    rw [hT_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htri : |-(d₁ / ci) ^ 2 + d₂L / ci + d₂R / ci| ≤ c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀ := by
      calc |-(d₁ / ci) ^ 2 + d₂L / ci + d₂R / ci|
          ≤ |-(d₁ / ci) ^ 2 + d₂L / ci| + |d₂R / ci| := abs_add_le _ _
        _ ≤ (|-(d₁ / ci) ^ 2| + |d₂L / ci|) + |d₂R / ci| := by gcongr; exact abs_add_le _ _
        _ = (d₁ / ci) ^ 2 + |d₂L / ci| + |d₂R / ci| := by
            rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
        _ ≤ c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀ := add_le_add (add_le_add hq1 hq2) hq3
    calc |-(d₁ / ci) ^ 2 + d₂L / ci + d₂R / ci| / 4
        ≤ (c₁ ^ 2 / c₀ ^ 2 + c₂ / c₀ + c₂ / c₀) / 4 := by gcongr
      _ = c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀) := by ring
  have hp_bound : |p - 1| ≤ B_u * h ^ 2 := by
    have hh3_le : h ^ 3 ≤ h ^ 2 := by
      calc h ^ 3 = h ^ 2 * h := by ring
        _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ = h ^ 2 := mul_one _
    rw [hp_sub]
    calc |2 * h ^ 2 * T + r3| ≤ |2 * h ^ 2 * T| + |r3| := abs_add_le _ _
      _ = h ^ 2 * |2 * T| + |r3| := by
          rw [show 2 * h ^ 2 * T = h ^ 2 * (2 * T) by ring, abs_mul,
            abs_of_pos (pow_pos hh_pos 2)]
      _ ≤ h ^ 2 * (c₁ ^ 2 / (4 * c₀ ^ 2) + c₂ / (2 * c₀)) +
          (c₁ * c₂ / (4 * c₀ ^ 2) + c₂ ^ 2 / (16 * c₀ ^ 2)) * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h2T_bound (by positivity))
            (hr3_bound.trans (mul_le_mul_of_nonneg_left hh3_le (by positivity)))
      _ = B_u * h ^ 2 := by dsimp [B_u]; ring
  have hquad_err : |val + 1| ≤ 2 * |p - 1| := by
    rw [hval_eq]
    have hid : -1 / s + 1 = (p - 1) / (s * (s + 1)) := by rw [← hs_sq]; field_simp; ring
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < s * (s + 1))]
    have hden : 1 / 2 ≤ s * (s + 1) := by nlinarith
    calc |p - 1| / (s * (s + 1)) ≤ |p - 1| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ = 2 * |p - 1| := by ring
  have hcubic_err : |-1 / s - (-1 + (p - 1) / 2)| ≤ 2 * (p - 1) ^ 2 := by
    have hid : -1 / s - (-1 + (p - 1) / 2) =
        -((p - 1) ^ 2 * (s + 2)) / (2 * s * (s + 1) ^ 2) := by
      have hs1 : s - 1 = (p - 1) / (s + 1) := by rw [← hs_sq]; field_simp; ring
      have hmain : -1 / s - (-1 + (p - 1) / 2) = -(s - 1) ^ 2 * (s + 2) / (2 * s) := by
        rw [← hs_sq]; field_simp; ring
      rw [hmain, hs1]; field_simp
    rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * s * (s + 1) ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ (p - 1) ^ 2 * (s + 2))]
    have hfrac : (s + 2) / (2 * s * (s + 1) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (p - 1) ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2)
        = (p - 1) ^ 2 * ((s + 2) / (2 * s * (s + 1) ^ 2)) := by ring
      _ ≤ (p - 1) ^ 2 * 2 := mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = 2 * (p - 1) ^ 2 := by ring
  refine ⟨?_, hquad_err.trans (by
      calc 2 * |p - 1| ≤ 2 * (B_u * h ^ 2) := mul_le_mul_of_nonneg_left hp_bound (by norm_num)
        _ = offDiagQuadraticConst c₀ c₁ c₂ * h ^ 2 := by
            rw [offDiagQuadraticConst_apply]; dsimp [B_u]; ring)⟩
  have hp_sq : (p - 1) ^ 2 ≤ B_u ^ 2 * h ^ 3 := by
    have hh4_le : h ^ 4 ≤ h ^ 3 := by
      calc h ^ 4 = h ^ 3 * h := by ring
        _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ = h ^ 3 := mul_one _
    calc (p - 1) ^ 2 = |p - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (B_u * h ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_bound 2
      _ = B_u ^ 2 * h ^ 4 := by ring
      _ ≤ B_u ^ 2 * h ^ 3 := mul_le_mul_of_nonneg_left hh4_le (sq_nonneg _)
  have hhalf : |(p - 1) / 2 - h ^ 2 * T| = |r3| / 2 := by
    rw [hp_sub]
    have : (2 * h ^ 2 * T + r3) / 2 - h ^ 2 * T = r3 / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hval_eq]
  calc |-1 / s - (-1 + h ^ 2 * T)|
      = |(-1 / s - (-1 + (p - 1) / 2)) + ((p - 1) / 2 - h ^ 2 * T)| := by ring_nf
    _ ≤ |-1 / s - (-1 + (p - 1) / 2)| + |(p - 1) / 2 - h ^ 2 * T| := abs_add_le _ _
    _ ≤ 2 * (p - 1) ^ 2 + |r3| / 2 := by linarith
    _ ≤ 2 * (B_u ^ 2 * h ^ 3) +
        ((c₁ * c₂ / (4 * c₀ ^ 2) + c₂ ^ 2 / (16 * c₀ ^ 2)) * h ^ 3) / 2 := by linarith [hr3_bound]
    _ = offDiagCubicConst c₀ c₁ c₂ * h ^ 3 := by
        rw [offDiagCubicConst_apply]; dsimp [B_u]; ring

private lemma interior_offDiag_bounds {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 < N) :
    ∃ ξ ∈ Set.Ioo (quadPoint N (i - 1)) (quadPoint N i),
    ∃ ζ ∈ Set.Ioo (quadPoint N i) (quadPoint N (i + 1)),
      |repairedT c N i ξ ζ| ≤ taylorCoeffBound c₀ c₁ c₂ ∧
      |oneDKJOffDiag c N ⟨i, by omega⟩ - (-1 + (meshStep N) ^ 2 * repairedT c N i ξ ζ)| ≤
        offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3 ∧
      |oneDKJOffDiag c N ⟨i, by omega⟩ + 1| ≤
        offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨⟨ξ, hξ_mem, hξ_eq⟩, ⟨ζ, hζ_mem, hζ_eq⟩⟩ :=
    exists_taylor_quadPoint_pred_and_succ hc hi1 hiN
  have hxm_Icc : quadPoint N (i - 1) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo hN1 (by omega))
  have hxi_Icc : quadPoint N i ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo hN1 (by omega))
  have hxp_Icc : quadPoint N (i + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo hN1 hiN)
  have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hxm_Icc.1 hξ_mem.1.le, le_trans hξ_mem.2.le hxi_Icc.2⟩
  have hζ_Icc : ζ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hxi_Icc.1 hζ_mem.1.le, le_trans hζ_mem.2.le hxp_Icc.2⟩
  have hT := abs_repairedT_le hc₀ (hb _ hxi_Icc).1 (hb _ hxi_Icc).2.1
    (hb _ hξ_Icc).2.2 (hb _ hζ_Icc).2.2
  have hcore := oneDKJOffDiag_taylor_core hc₀ (meshStep_pos hN1) (meshStep_le_one N)
    (hb _ hxm_Icc).1 (hb _ hxi_Icc).1 (hb _ hxp_Icc).1 (hb _ hxi_Icc).2.1
    (hb _ hξ_Icc).2.2 (hb _ hζ_Icc).2.2 hξ_eq hζ_eq
  have hprev_mod : (i + N - 1) % N = i - 1 := by
    rw [show i + N - 1 = (i - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - 1 < N)]
  have hsucc_mod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt hiN
  refine ⟨ξ, hξ_mem, ζ, hζ_mem, hT, ?_, ?_⟩
  · simpa only [oneDKJOffDiag_apply, hprev_mod, hsucc_mod, repairedT_apply] using hcore.1
  · simpa only [oneDKJOffDiag_apply, hprev_mod, hsucc_mod] using hcore.2

/-- **Repaired `h^2 T + O(h^3)` Taylor expansion of `(K_J)_{i, i+1}`** for any `C^2([0, 1])`
coefficient `c ≥ c₀ > 0` at every interior index `1 ≤ i`, `i + 1 < N` (`N ≥ 3`):
`(K_J)_{i, i+1} = -1 + h^2 * repairedT c N i ξ ζ + O(h^3)` with
`|repairedT c N i ξ ζ| ≤ c₁^2 / (8 c₀^2) + c₂ / (4 c₀)`. -/
theorem exists_repaired_taylor_expansion_oneDKJOffDiag {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 < N) :
    ∃ ξ ∈ Set.Ioo (quadPoint N (i - 1)) (quadPoint N i),
    ∃ ζ ∈ Set.Ioo (quadPoint N i) (quadPoint N (i + 1)),
      |repairedT c N i ξ ζ| ≤ taylorCoeffBound c₀ c₁ c₂ ∧
      |oneDKJOffDiag c N ⟨i, by omega⟩ - (-1 + (meshStep N) ^ 2 * repairedT c N i ξ ζ)| ≤
        offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3 := by
  obtain ⟨ξ, hξ, ζ, hζ, hT, h3, _⟩ := interior_offDiag_bounds hc₀ hc hb hi1 hiN
  exact ⟨ξ, hξ, ζ, hζ, hT, h3⟩

/-- **Uniform `O(h^2)` bound on `|(K_J)_{i, i+1} + 1|`** for every `N ≥ 3` and every interior index
`1 ≤ i` with `i + 1 < N`, without assuming periodicity of `c`. -/
theorem abs_oneDKJOffDiag_add_one_le {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i + 1 < N) :
    |oneDKJOffDiag c N ⟨i, by omega⟩ + 1| ≤
      offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, h2⟩ := interior_offDiag_bounds hc₀ hc hb hi1 hiN
  exact h2

private lemma periodic_quadPoint_pred_eq {c : ℝ → ℝ} (hper : Function.Periodic c 1)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    c (quadPoint N ((i.1 + N - 1) % N)) = c (quadPoint N i.1 - meshStep N) := by
  by_cases hi0 : i.1 = 0
  · have hmod : (i.1 + N - 1) % N = N - 1 := by
      rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hshift : quadPoint N (N - 1) = (quadPoint N i.1 - meshStep N) + 1 := by
      rw [quadPoint_apply, quadPoint_apply, meshStep_apply, hi0]
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [Nat.cast_sub hN, Nat.cast_one]
      field_simp; ring
    rw [hshift, hper]
  · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    have hmod : (i.1 + N - 1) % N = i.1 - 1 := by
      rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, quadPoint_sub_meshStep hi1]

private lemma periodic_quadPoint_succ_eq {c : ℝ → ℝ} (hper : Function.Periodic c 1)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    c (quadPoint N ((i.1 + 1) % N)) = c (quadPoint N i.1 + meshStep N) := by
  by_cases hi_last : i.1 + 1 = N
  · rw [show (i.1 + 1) % N = 0 by rw [hi_last, Nat.mod_self]]
    have hshift : quadPoint N i.1 + meshStep N = quadPoint N 0 + 1 := by
      rw [← quadPoint_succ_eq_add_meshStep, hi_last, quadPoint_apply, quadPoint_apply]
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp; ring
    rw [hshift, hper]
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < N), quadPoint_succ_eq_add_meshStep]

private lemma periodic_offDiag_bounds {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∃ ξ ∈ Set.Ioo (quadPoint N i.1 - meshStep N) (quadPoint N i.1),
    ∃ ζ ∈ Set.Ioo (quadPoint N i.1) (quadPoint N i.1 + meshStep N),
      |repairedT c N i.1 ξ ζ| ≤ taylorCoeffBound c₀ c₁ c₂ ∧
      |oneDKJOffDiag c N i - (-1 + (meshStep N) ^ 2 * repairedT c N i.1 ξ ζ)| ≤
        offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3 ∧
      |oneDKJOffDiag c N i + 1| ≤ offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 := by
  have hh_pos : 0 < meshStep N := meshStep_pos hN
  let x₀ := quadPoint N i.1
  let xm := x₀ - meshStep N
  let xp := x₀ + meshStep N
  have hltL : xm < x₀ := by dsimp [xm]; linarith
  have hltR : x₀ < xp := by dsimp [xp]; linarith
  have hmemL : xm ∈ Set.Icc (xm - 1) (xp + 1) := ⟨by linarith, by linarith⟩
  have hmemR : xp ∈ Set.Icc (xm - 1) (xp + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_order_two_point (a := xm - 1) (b := xp + 1)
      (by linarith) (by linarith) hmemL hltL.ne' hc.contDiffOn
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ :=
    taylor_order_two_point (a := xm - 1) (b := xp + 1)
      (by linarith) (by linarith) hmemR hltR.ne hc.contDiffOn
  rw [Set.uIoo_of_ge hltL.le] at hξ_mem
  rw [Set.uIoo_of_le hltR.le] at hζ_mem
  have hstepL : xm - x₀ = -meshStep N := by dsimp [xm]; ring
  have hstepR : xp - x₀ = meshStep N := by dsimp [xp]; ring
  rw [hstepL, neg_sq] at hξ_eq
  rw [hstepR] at hζ_eq
  have hξ_eq' : c xm = c x₀ - meshStep N * deriv c x₀ +
      ((meshStep N) ^ 2 / 2) * iteratedDeriv 2 c ξ := by linarith
  have hζ_eq' : c xp = c x₀ + meshStep N * deriv c x₀ +
      ((meshStep N) ^ 2 / 2) * iteratedDeriv 2 c ζ := by linarith
  have hT := abs_repairedT_le hc₀ (hb x₀).1 (hb x₀).2.1 (hb ξ).2.2 (hb ζ).2.2
  have hcore := oneDKJOffDiag_taylor_core hc₀ hh_pos (meshStep_le_one N)
    (hb xm).1 (hb x₀).1 (hb xp).1 (hb x₀).2.1 (hb ξ).2.2 (hb ζ).2.2 hξ_eq' hζ_eq'
  refine ⟨ξ, hξ_mem, ζ, hζ_mem, hT, ?_, ?_⟩
  · rw [oneDKJOffDiag_apply, periodic_quadPoint_pred_eq hper hN i,
      periodic_quadPoint_succ_eq hper hN i]
    exact hcore.1
  · rw [oneDKJOffDiag_apply, periodic_quadPoint_pred_eq hper hN i,
      periodic_quadPoint_succ_eq hper hN i]
    exact hcore.2

/-- **Periodic `C^2(ℝ)` extension of the repaired `h^2 T + O(h^3)` expansion**:
for `1`-periodic `c ∈ C^2(ℝ)` with global bounds `(c₀, c₁, c₂)`, the expansion holds at
**every** index `i : Fin N` (`1 ≤ N`), including the periodic boundary indices `i = 0` and
`i = N - 1`. -/
theorem exists_repaired_taylor_expansion_oneDKJOffDiag_of_periodic {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∃ ξ ∈ Set.Ioo (quadPoint N i.1 - meshStep N) (quadPoint N i.1),
    ∃ ζ ∈ Set.Ioo (quadPoint N i.1) (quadPoint N i.1 + meshStep N),
      |repairedT c N i.1 ξ ζ| ≤ taylorCoeffBound c₀ c₁ c₂ ∧
      |oneDKJOffDiag c N i - (-1 + (meshStep N) ^ 2 * repairedT c N i.1 ξ ζ)| ≤
        offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3 := by
  obtain ⟨ξ, hξ, ζ, hζ, hT, h3, _⟩ := periodic_offDiag_bounds hc₀ hc hper hb hN i
  exact ⟨ξ, hξ, ζ, hζ, hT, h3⟩

/-- **Periodic `C^2(ℝ)` uniform `O(h^2)` bound on `|(K_J)_{i, (i+1) mod N} + 1|`** for **all**
`i : Fin N` (`1 ≤ N`). -/
theorem abs_oneDKJOffDiag_add_one_le_of_periodic {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    |oneDKJOffDiag c N i + 1| ≤ offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, h2⟩ := periodic_offDiag_bounds hc₀ hc hper hb hN i
  exact h2

end TaylorBounds

end Papers.arxiv_2508_02613
