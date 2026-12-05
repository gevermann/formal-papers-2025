module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE
public import Papers.arxiv_2505_22589.SphereDeformation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2505_22589.SphereFlowEngine

/-!
# Generalized Ricci Flow on Deformed Even and Odd Spheres

This module formalizes the all-$N$ target-space generalized Ricci flow solutions from Section 2.4
(`S(2N)-full-metric`, `S(2N+1)-YB-full-metric`) and Section 3.3 (`S(2N+1)-DUAL-YB-full-solution`)
of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*
(`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Yang-Baxter deformed even spheres $\mathbb{S}^{2N}$**: `ybEvenMetric`, `ybEvenBField`,
   `ybEvenV`, `ybEvenOmega`, non-empty open regular chart `ybEvenRegularSet`, and the all-$N$
   generalized Ricci flow theorem `ybEven_solvesGeneralizedRicciFlowOn`.
2. **Yang-Baxter deformed odd spheres $\mathbb{S}^{2N+1}$**: `ybOddMetric`, `ybOddBField`,
   `ybOddV`, `ybOddOmega`, non-empty open regular chart `ybOddRegularSet`, and the all-$N$
   generalized Ricci flow theorem `ybOdd_solvesGeneralizedRicciFlowOn`.
3. **Dual deformed odd spheres $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ ($N = m + 1$)**:
   `dualTheta`, `dualOddMetric`, `dualOddBField`, `dualOddV`, `dualOddOmega`, non-empty open
   regular chart `dualOddRegularSet`, unscaled flow `dualOdd_solvesGeneralizedRicciFlowOn`, and
   $4\times$-scaled flow `dualOddScaled_solvesGeneralizedRicciFlowOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### 1. Sphere Chart Instantiations -/

private def evenCoord {N : ℕ} (i : Fin (2 * N)) : SphereCoord N :=
  if i.1 % 2 = 0 then .theta ⟨i.1 / 2, by omega⟩ else .phi ⟨i.1 / 2, by omega⟩

private abbrev evenChart (N : ℕ) (hN : 1 ≤ N) : SphereChart where
  N := N
  hN := hN
  n := 2 * N
  kind := evenCoord
  thetaIdx k := ⟨2 * k.1, by omega⟩
  phiOpt k := some ⟨2 * k.1 + 1, by omega⟩
  chiOpt := none
  kind_iff_theta i k := by
    simp only [evenCoord]
    by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceIte] <;> constructor <;> intro h0
    · have h0' := congrArg Fin.val (SphereCoord.theta.inj h0)
      exact Fin.ext (by dsimp at h0' ⊢; omega)
    · have h0' := congrArg Fin.val h0
      exact congrArg SphereCoord.theta (Fin.ext (by dsimp at h0' ⊢; omega))
    · nomatch h0
    · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
  kind_iff_phi i k := by
    simp only [evenCoord, Option.some.injEq]
    by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceIte] <;> constructor <;> intro h0
    · nomatch h0
    · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
    · have h0' := congrArg Fin.val (SphereCoord.phi.inj h0)
      exact Fin.ext (by dsimp at h0' ⊢; omega)
    · have h0' := congrArg Fin.val h0
      exact congrArg SphereCoord.phi (Fin.ext (by dsimp at h0' ⊢; omega))
  kind_iff_chi i := by
    simp only [evenCoord]
    split_ifs <;> simp
  phiOpt_pos k _ := rfl

private def oddCoord {N : ℕ} (i : Fin (2 * N + 1)) : SphereCoord N :=
  if _ : i.1 < 2 * N then
    if i.1 % 2 = 0 then .theta ⟨i.1 / 2, by omega⟩ else .phi ⟨i.1 / 2, by omega⟩
  else .chi

private abbrev oddChart (N : ℕ) (hN : 1 ≤ N) : SphereChart where
  N := N
  hN := hN
  n := 2 * N + 1
  kind := oddCoord
  thetaIdx k := ⟨2 * k.1, by omega⟩
  phiOpt k := some ⟨2 * k.1 + 1, by omega⟩
  chiOpt := some ⟨2 * N, by omega⟩
  kind_iff_theta i k := by
    simp only [oddCoord]
    by_cases h1 : i.1 < 2 * N <;> simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.1 % 2 = 0 <;> simp only [h2, ↓reduceIte] <;> constructor <;> intro h0
      · have h0' := congrArg Fin.val (SphereCoord.theta.inj h0)
        exact Fin.ext (by dsimp at h0' ⊢; omega)
      · have h0' := congrArg Fin.val h0
        exact congrArg SphereCoord.theta (Fin.ext (by dsimp at h0' ⊢; omega))
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
    · constructor <;> intro h0
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
  kind_iff_phi i k := by
    simp only [oddCoord, Option.some.injEq]
    by_cases h1 : i.1 < 2 * N <;> simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.1 % 2 = 0 <;> simp only [h2, ↓reduceIte] <;> constructor <;> intro h0
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
      · have h0' := congrArg Fin.val (SphereCoord.phi.inj h0)
        exact Fin.ext (by dsimp at h0' ⊢; omega)
      · have h0' := congrArg Fin.val h0
        exact congrArg SphereCoord.phi (Fin.ext (by dsimp at h0' ⊢; omega))
    · constructor <;> intro h0
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
  kind_iff_chi i := by
    simp only [oddCoord, Option.some.injEq]
    by_cases h1 : i.1 < 2 * N <;> simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.1 % 2 = 0 <;> simp only [h2, ↓reduceIte] <;> constructor <;> intro h0
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
      · nomatch h0
      · have h0' := congrArg Fin.val h0; dsimp at h0'; omega
    · constructor <;> intro _
      · exact Fin.ext (by dsimp; omega)
      · trivial
  phiOpt_pos k _ := rfl

private def dualCoord {m : ℕ} (i : Fin (2 * m + 1)) : SphereCoord (m + 1) :=
  if i.1 = 0 then .theta ⟨0, Nat.succ_pos m⟩
  else if i.1 % 2 = 1 then .theta ⟨(i.1 + 1) / 2, by omega⟩
  else .phi ⟨i.1 / 2, by omega⟩

private abbrev dualChart (m : ℕ) : SphereChart where
  N := m + 1
  hN := Nat.le_add_left 1 m
  n := 2 * m + 1
  kind := dualCoord
  thetaIdx k := if k.1 = 0 then ⟨0, by omega⟩ else ⟨2 * k.1 - 1, by omega⟩
  phiOpt k := if k.1 = 0 then none else some ⟨2 * k.1, by omega⟩
  chiOpt := none
  kind_iff_theta i k := by
    simp only [dualCoord]
    by_cases hi0 : i.1 = 0 <;> by_cases hk0 : k.1 = 0 <;> simp only [hi0, hk0, ↓reduceIte]
    · constructor <;> intro heq
      · exact Fin.ext (by dsimp; omega)
      · exact congrArg SphereCoord.theta (Fin.ext (by dsimp; omega))
    · constructor <;> intro heq
      · have h' := congrArg Fin.val (SphereCoord.theta.inj heq); dsimp at h'; exfalso; omega
      · have h' := congrArg Fin.val heq; dsimp at h'; omega
    · by_cases hi1 : i.1 % 2 = 1 <;> simp only [hi1, ↓reduceIte] <;> constructor <;> intro heq
      · have h' := congrArg Fin.val (SphereCoord.theta.inj heq); dsimp at h'; omega
      · have h' := congrArg Fin.val heq; dsimp at h'; omega
      · nomatch heq
      · have h' := congrArg Fin.val heq; dsimp at h'; omega
    · by_cases hi1 : i.1 % 2 = 1 <;> simp only [hi1, ↓reduceIte] <;> constructor <;> intro heq
      · have h' := congrArg Fin.val (SphereCoord.theta.inj heq)
        exact Fin.ext (by dsimp at h' ⊢; omega)
      · have h' := congrArg Fin.val heq
        exact congrArg SphereCoord.theta (Fin.ext (by dsimp at h' ⊢; omega))
      · nomatch heq
      · have h' := congrArg Fin.val heq; dsimp at h'; omega
  kind_iff_phi i k := by
    simp only [dualCoord]
    by_cases hi0 : i.1 = 0 <;> by_cases hk0 : k.1 = 0 <;> simp only [hi0, hk0, ↓reduceIte]
    · constructor <;> intro heq <;> nomatch heq
    · constructor <;> intro heq
      · nomatch heq
      · simp only [Option.some.injEq] at heq
        have h' := congrArg Fin.val heq; dsimp at h'; omega
    · by_cases hi1 : i.1 % 2 = 1 <;> simp only [hi1, ↓reduceIte] <;> constructor <;> intro heq
      · nomatch heq
      · nomatch heq
      · have h' := congrArg Fin.val (SphereCoord.phi.inj heq); dsimp at h'; omega
      · nomatch heq
    · by_cases hi1 : i.1 % 2 = 1 <;> simp only [hi1, ↓reduceIte] <;> constructor <;> intro heq
      · nomatch heq
      · simp only [Option.some.injEq] at heq
        have h' := congrArg Fin.val heq; dsimp at h'; omega
      · have h' := congrArg Fin.val (SphereCoord.phi.inj heq)
        exact congrArg some (Fin.ext (by dsimp at h' ⊢; omega))
      · simp only [Option.some.injEq] at heq
        have h' := congrArg Fin.val heq
        exact congrArg SphereCoord.phi (Fin.ext (by dsimp at h' ⊢; omega))
  kind_iff_chi i := by simp only [dualCoord]; split_ifs <;> simp
  phiOpt_pos k hk := by simp only [Nat.ne_of_gt hk, ↓reduceIte, Option.isSome_some]

private theorem kappaRG_ne_zero_neg {C t : ℝ} (hC : 0 < C) (ht : t < 0) : kappaRG C 1 t ≠ 0 := by
  rw [kappaRG_apply, Real.tanh_eq_sinh_div_cosh]
  exact neg_ne_zero.mpr (div_ne_zero (Real.sinh_ne_zero.mpr (by nlinarith)) (Real.cosh_pos _).ne')

private theorem pi_div_four_reg :
    Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact ⟨div_ne_zero hsq (by norm_num), div_ne_zero hsq (by norm_num)⟩

private theorem evenChart_angles_eq {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 * N) → ℝ) :
    (evenChart N hN).angles x = fun k : Fin N ↦ x ⟨2 * k.1, by omega⟩ := by
  ext k; rw [SphereChart.angles_apply]

private theorem oddChart_angles_eq {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 * N + 1) → ℝ) :
    (oddChart N hN).angles x = fun k : Fin N ↦ x ⟨2 * k.1, by omega⟩ := by
  ext k; rw [SphereChart.angles_apply]

private theorem dualChart_angles_eq {m : ℕ} (x : Fin (2 * m + 1) → ℝ) :
    (dualChart m).angles x = fun k : Fin (m + 1) ↦
      if k.1 = 0 then x ⟨0, by omega⟩ else x ⟨2 * k.1 - 1, by omega⟩ := by
  ext k; simp only [SphereChart.angles_apply]; split_ifs <;> rfl

/-! ### 2. Yang-Baxter Even and Odd Spheres ($\mathbb{S}^{2N}$ and $\mathbb{S}^{2N+1}$) -/

/-- Target-space metric of the Yang-Baxter deformed even sphere $\mathbb{S}^{2N}$ in
$(\theta_1, \phi_1, \dots, \theta_N, \phi_N)$. -/
def ybEvenMetric (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  let κ := kappaRG (2 * N - 1) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  Matrix.diagonal fun i ↦ if i.1 % 2 = 0 then
    (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
  else
    ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)

theorem ybEvenMetric_def (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) : ybEvenMetric N t x =
    let κ := kappaRG (2 * N - 1) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    Matrix.diagonal fun i ↦ if i.1 % 2 = 0 then
      (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
    else
      ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ) := by
  rfl

@[simp] theorem ybEvenMetric_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i j : Fin (2 * N)) :
    ybEvenMetric N t x i j =
      let κ := kappaRG (2 * N - 1) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if i = j then
        if i.1 % 2 = 0 then (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
        else ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
      else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ybEvenMetric_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [ybEvenMetric_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

/-- Kalb-Ramond 2-form $B_{\mathrm{YB}-\mathbb{S}^{2N}}$ of the Yang-Baxter deformed even sphere
$\mathbb{S}^{2N}$. -/
def ybEvenBField (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  let κ := kappaRG (2 * N - 1) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  Matrix.of fun i j ↦
    if i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
      sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
      -sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else 0

theorem ybEvenBField_def (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) : ybEvenBField N t x =
    let κ := kappaRG (2 * N - 1) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    Matrix.of fun i j ↦
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
        sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
        -sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else 0 := by rfl

@[simp] theorem ybEvenBField_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i j : Fin (2 * N)) :
    ybEvenBField N t x i j =
      let κ := kappaRG (2 * N - 1) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
        sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
        -sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else 0 := by rfl

/-- Dilaton 1-form $V_{\mathbb{S}^{2N}}$ solving the one-loop flow on $\mathbb{S}^{2N}$:
$V_k = 2 \cot\theta_k \bigl(\sum_{j > k} F_j - (N - k) F_k\bigr) d\theta_k$. -/
def ybEvenV (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) : ℂ :=
  let κ := kappaRG (2 * N - 1) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  if i.1 % 2 = 0 then
    (2 * Real.cot (θ ⟨i.1 / 2, by omega⟩) *
      ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
        (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩) : ℂ)
  else 0

theorem ybEvenV_def (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) : ybEvenV N t x = fun i ↦
    let κ := kappaRG (2 * N - 1) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if i.1 % 2 = 0 then
      (2 * Real.cot (θ ⟨i.1 / 2, by omega⟩) *
        ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
          (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩) : ℂ)
    else 0 := by rfl

@[simp] theorem ybEvenV_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) :
    ybEvenV N t x i =
      let κ := kappaRG (2 * N - 1) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if i.1 % 2 = 0 then
        (2 * Real.cot (θ ⟨i.1 / 2, by omega⟩) *
          ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
            (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩) : ℂ)
      else 0 := by rfl

/-- Gauge 1-form $\omega_{\mathbb{S}^{2N}}$ with corrected $+i\kappa$ sign:
$\omega_{\phi_k} = i\kappa\bigl(2(N-k)-1\bigr) P_k \cos^2\theta_k F_k$ (indexing 0-based `k`). -/
def ybEvenOmega (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) : ℂ :=
  let κ := kappaRG (2 * N - 1) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  if i.1 % 2 = 1 then
    Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
      sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
  else 0

theorem ybEvenOmega_def (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) : ybEvenOmega N t x = fun i ↦
    let κ := kappaRG (2 * N - 1) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if i.1 % 2 = 1 then
      Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
        sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else 0 := by rfl

@[simp] theorem ybEvenOmega_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) :
    ybEvenOmega N t x i =
      let κ := kappaRG (2 * N - 1) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if i.1 % 2 = 1 then
        Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
          sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
      else 0 := by rfl

/-- Regular open coordinate chart $U_{\mathrm{even}}(N)$ where $\sin\theta_k \neq 0$ and
$\cos\theta_k \neq 0$ for all $k$. -/
def ybEvenRegularSet (N : ℕ) : Set (Fin (2 * N) → ℝ) :=
  {x | ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
    Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0}

theorem ybEvenRegularSet_def (N : ℕ) : ybEvenRegularSet N =
    {x | ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
      Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0} := by rfl

@[simp] theorem mem_ybEvenRegularSet_iff (N : ℕ) (x : Fin (2 * N) → ℝ) :
    x ∈ ybEvenRegularSet N ↔ ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
      Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0 := Iff.rfl

/-- Explicit non-emptiness witness for the even-sphere regular chart $U_{\mathrm{even}}(N)$. -/
theorem ybEven_regularSet_nonempty (N : ℕ) : (ybEvenRegularSet N).Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, fun _ ↦ pi_div_four_reg⟩

/-- **Even YB spheres $\mathbb{S}^{2N}$**: for every $N \ge 1$, the Yang-Baxter $\mathbb{S}^{2N}$
background with $\kappa(t) = -\tanh((2N - 1)t)$ solves generalized Ricci flow on
`{t | t < 0} × ybEvenRegularSet N`. -/
theorem ybEven_solvesGeneralizedRicciFlowOn {N : ℕ} (hN : 1 ≤ N) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (ybEvenRegularSet N)
      (ybEvenMetric N) (ybEvenBField N) (ybEvenV N) (ybEvenOmega N) := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht x hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : 0 < (2 * (N : ℝ) - 1) := by linarith
  have hκ0 := kappaRG_ne_zero_neg hC ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * N - 1) 1 t).1
  have hdκ : HasDerivAt (kappaRG (2 * N - 1) 1)
      ((2 * (N : ℝ) - 1) * (kappaRG (2 * N - 1) 1 t ^ 2 - 1)) t := by
    simpa [mul_one] using hasDerivAt_kappaRG (2 * N - 1) 1 t
  have hrate : (1 : ℝ) * (2 * N - 1) =
      kNat (evenChart N hN).N (evenChart N hN).m0 (evenChart N hN).mChi 0 := by
    simp [kNat_apply, dNat_apply, mNat_apply, SphereChart.m0_apply,
      SphereChart.mChi_apply]; ring
  have hx' : x ∈ (evenChart N hN).regSet := ((evenChart N hN).mem_regSet_iff x).mpr fun k ↦ by
    rw [evenChart_angles_eq]; exact hx k
  have hflow := (evenChart N hN).solvesGeneralizedRicciFlowAt one_ne_zero hdκ hκ0 hκ1 hrate hx'
  have hG : (fun (s : ℝ) (y : Fin (2 * N) → ℝ) ↦ Matrix.diagonal fun i : Fin (2 * N) ↦
      ((evenChart N hN).realD 1 (kappaRG (2 * N - 1) 1) s y i : ℂ)) = ybEvenMetric N := by
    ext s y i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ybEvenMetric_apply, ↓reduceIte, SphereChart.realD_apply,
        evenChart_angles_eq, dKind_apply]
      dsimp only [evenCoord]
      by_cases hi : i.1 % 2 = 0 <;> simp only [hi, ↓reduceIte, one_mul]
    · simp only [Matrix.diagonal_apply_ne _ hij, ybEvenMetric_apply, hij, ↓reduceIte]
  have hB : (fun (s : ℝ) (y : Fin (2 * N) → ℝ) (i j : Fin (2 * N)) ↦
      Complex.I * ((evenChart N hN).realB 1 (kappaRG (2 * N - 1) 1) s y i j : ℂ)) =
      ybEvenBField N := by
    ext s y i j
    rw [SphereChart.realB_apply, evenChart_angles_eq, ybEvenBField_apply]
    dsimp only [evenCoord]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [hi, hj, Nat.zero_ne_one, false_and, and_false, ↓reduceIte,
        Complex.ofReal_zero, mul_zero]
    · have hj1 : j.1 % 2 = 1 := by omega
      simp only [hi, hj, ↓reduceIte]
      by_cases hdiv : (⟨i.1 / 2, by omega⟩ : Fin N) = ⟨j.1 / 2, by omega⟩
      · have hd : i.1 / 2 = j.1 / 2 := Fin.mk.inj hdiv
        simp only [hj1, hd, true_and, ↓reduceIte, one_mul, ← sphereB_eq_I_mul_sphereBIm]
      · have hd : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hdiv (Fin.ext h)
        simp only [hdiv, hd, and_false, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · have hi1 : i.1 % 2 = 1 := by omega
      simp only [hi, hj, ↓reduceIte]
      by_cases hdiv : (⟨i.1 / 2, by omega⟩ : Fin N) = ⟨j.1 / 2, by omega⟩
      · have hd : i.1 / 2 = j.1 / 2 := Fin.mk.inj hdiv
        simp only [hi1, hd, false_and, true_and, ↓reduceIte, Complex.ofReal_neg, mul_neg,
          one_mul, ← sphereB_eq_I_mul_sphereBIm]
      · have hd : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hdiv (Fin.ext h)
        simp only [hdiv, hd, and_false, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · simp only [hi, hj, false_and, and_false, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  have hV : (fun (s : ℝ) (y : Fin (2 * N) → ℝ) (i : Fin (2 * N)) ↦
      ((evenChart N hN).realV (kappaRG (2 * N - 1) 1) s y i : ℂ)) = ybEvenV N := by
    ext s y i
    rw [SphereChart.realV_apply, SphereChart.mChi_apply, evenChart_angles_eq, ybEvenV_apply]
    dsimp only [evenCoord]
    by_cases hi : i.1 % 2 = 0
    · simp only [hi, ↓reduceIte, vTheta_apply, Option.isSome_none, Bool.false_eq_true, zero_mul,
        zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    · simp only [hi, ↓reduceIte, Complex.ofReal_zero]
  have hW : (fun (s : ℝ) (y : Fin (2 * N) → ℝ) (i : Fin (2 * N)) ↦
      Complex.I * ((evenChart N hN).realW (kappaRG (2 * N - 1) 1) s y i : ℂ)) =
      ybEvenOmega N := by
    ext s y i
    rw [SphereChart.realW_apply, SphereChart.mChi_apply, evenChart_angles_eq, ybEvenOmega_apply]
    dsimp only [evenCoord]
    by_cases hi : i.1 % 2 = 0
    · simp only [hi, ↓reduceIte, Nat.zero_ne_one, Complex.ofReal_zero, mul_zero]
    · have hi1 : i.1 % 2 = 1 := by omega
      simp only [hi1, ↓reduceIte, wPhi_apply, dNat_apply, Option.isSome_none,
        Bool.false_eq_true, add_zero]
      congr 1
  rwa [← hG, ← hB, ← hV, ← hW]

/-- Target-space metric of the Yang-Baxter deformed odd sphere $\mathbb{S}^{2N+1}$ in
$(\theta_1, \phi_1, \dots, \theta_N, \phi_N, \chi)$. -/
def ybOddMetric (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  let κ := kappaRG (2 * N) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  Matrix.diagonal fun i ↦ if _ : i.1 < 2 * N then
    if i.1 % 2 = 0 then (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
    else ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
  else (sphereS0 N κ θ : ℂ)

theorem ybOddMetric_def (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) : ybOddMetric N t x =
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    Matrix.diagonal fun i ↦ if _ : i.1 < 2 * N then
      if i.1 % 2 = 0 then (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
      else ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else (sphereS0 N κ θ : ℂ) := by rfl

@[simp] theorem ybOddMetric_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ)
    (i j : Fin (2 * N + 1)) : ybOddMetric N t x i j =
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if i = j then
      if _ : i.1 < 2 * N then
        if i.1 % 2 = 0 then (sphereS N κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
        else ((sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
      else (sphereS0 N κ θ : ℂ)
    else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ybOddMetric_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [ybOddMetric_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

/-- Kalb-Ramond 2-form $B_{\mathrm{YB}-\mathbb{S}^{2N+1}}$ of the Yang-Baxter deformed odd sphere
$\mathbb{S}^{2N+1}$. -/
def ybOddBField (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  let κ := kappaRG (2 * N) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  Matrix.of fun i j ↦
    if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
      sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
      -sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else 0

theorem ybOddBField_def (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) : ybOddBField N t x =
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    Matrix.of fun i j ↦
      if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
        sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
        -sphereB N κ θ ⟨i.1 / 2, by omega⟩
      else 0 := by rfl

@[simp] theorem ybOddBField_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ)
    (i j : Fin (2 * N + 1)) : ybOddBField N t x i j =
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2 then
      sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else if _ : i.1 < 2 * N ∧ j.1 < 2 * N ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2 then
      -sphereB N κ θ ⟨i.1 / 2, by omega⟩
    else 0 := by rfl

/-- Sharp odd-sphere dilaton 1-form $V_{\mathbb{S}^{2N+1}}$:
$V_k = \cot\theta_k \bigl(1 - F_k + 2\sum_{j > k}(F_j - F_k)\bigr) d\theta_k$. -/
def ybOddV (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) : ℂ :=
  let κ := kappaRG (2 * N) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
    (Real.cot (θ ⟨i.1 / 2, by omega⟩) * ((1 - sphereF N κ θ ⟨i.1 / 2, by omega⟩) +
      2 * ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
        (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩)) : ℂ)
  else 0

theorem ybOddV_def (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) : ybOddV N t x = fun i ↦
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
      (Real.cot (θ ⟨i.1 / 2, by omega⟩) * ((1 - sphereF N κ θ ⟨i.1 / 2, by omega⟩) +
        2 * ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
          (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩)) : ℂ)
    else 0 := by rfl

@[simp] theorem ybOddV_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) :
    ybOddV N t x i =
      let κ := kappaRG (2 * N) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
        (Real.cot (θ ⟨i.1 / 2, by omega⟩) * ((1 - sphereF N κ θ ⟨i.1 / 2, by omega⟩) +
          2 * ∑ j ∈ Finset.univ.filter (⟨i.1 / 2, by omega⟩ < ·),
            (sphereF N κ θ j - sphereF N κ θ ⟨i.1 / 2, by omega⟩)) : ℂ)
      else 0 := by rfl

/-- Sharp odd-sphere gauge 1-form $\omega_{\mathbb{S}^{2N+1}}$:
$\omega_{\phi_k} = i\kappa\bigl(2(N-k)+2\bigr) P_k \cos^2\theta_k F_k$ (indexing 0-based `k`). -/
def ybOddOmega (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) : ℂ :=
  let κ := kappaRG (2 * N) 1 t
  let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  if _ : i.1 < 2 * N ∧ i.1 % 2 = 1 then
    Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 2) *
      sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
  else 0

theorem ybOddOmega_def (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) : ybOddOmega N t x = fun i ↦
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
    if _ : i.1 < 2 * N ∧ i.1 % 2 = 1 then
      Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 2) *
        sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else 0 := by rfl

@[simp] theorem ybOddOmega_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) :
    ybOddOmega N t x i =
      let κ := kappaRG (2 * N) 1 t
      let θ : Fin N → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
      if _ : i.1 < 2 * N ∧ i.1 % 2 = 1 then
        Complex.I * (((2 * ((N : ℝ) - 1 - (i.1 / 2 : ℕ)) + 2) *
          sphereS N κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
      else 0 := by rfl

/-- Regular open coordinate chart $U_{\mathrm{odd}}(N)$ where $\sin\theta_k \neq 0$ and
$\cos\theta_k \neq 0$ for all $k$. -/
def ybOddRegularSet (N : ℕ) : Set (Fin (2 * N + 1) → ℝ) :=
  {x | ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
    Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0}

theorem ybOddRegularSet_def (N : ℕ) : ybOddRegularSet N =
    {x | ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
      Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0} := by rfl

@[simp] theorem mem_ybOddRegularSet_iff (N : ℕ) (x : Fin (2 * N + 1) → ℝ) :
    x ∈ ybOddRegularSet N ↔ ∀ k : Fin N, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
      Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0 := Iff.rfl

/-- Explicit non-emptiness witness for the odd-sphere regular chart $U_{\mathrm{odd}}(N)$. -/
theorem ybOdd_regularSet_nonempty (N : ℕ) : (ybOddRegularSet N).Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, fun _ ↦ pi_div_four_reg⟩

/-- **Odd YB spheres $\mathbb{S}^{2N+1}$**: for every $N \ge 1$, the Yang-Baxter
$\mathbb{S}^{2N+1}$ background with $\kappa(t) = -\tanh(2Nt)$ solves generalized Ricci flow on
`{t | t < 0} × ybOddRegularSet N`. -/
theorem ybOdd_solvesGeneralizedRicciFlowOn {N : ℕ} (hN : 1 ≤ N) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (ybOddRegularSet N)
      (ybOddMetric N) (ybOddBField N) (ybOddV N) (ybOddOmega N) := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht x hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : 0 < (2 * (N : ℝ)) := by linarith
  have hκ0 := kappaRG_ne_zero_neg hC ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * N) 1 t).1
  have hdκ : HasDerivAt (kappaRG (2 * N) 1)
      ((2 * (N : ℝ)) * (kappaRG (2 * N) 1 t ^ 2 - 1)) t := by
    simpa [mul_one] using hasDerivAt_kappaRG (2 * N) 1 t
  have hrate : (1 : ℝ) * (2 * N) =
      kNat (oddChart N hN).N (oddChart N hN).m0 (oddChart N hN).mChi 0 := by
    simp only [kNat_apply, dNat_apply, mNat_apply, ↓reduceIte, SphereChart.m0_apply,
      SphereChart.mChi_apply, Option.isSome_some]
    ring
  have hx' : x ∈ (oddChart N hN).regSet := ((oddChart N hN).mem_regSet_iff x).mpr fun k ↦ by
    rw [oddChart_angles_eq]; exact hx k
  have hflow := (oddChart N hN).solvesGeneralizedRicciFlowAt one_ne_zero hdκ hκ0 hκ1 hrate hx'
  have hG : (fun (s : ℝ) (y : Fin (2 * N + 1) → ℝ) ↦
      Matrix.diagonal fun i : Fin (2 * N + 1) ↦
        ((oddChart N hN).realD 1 (kappaRG (2 * N) 1) s y i : ℂ)) = ybOddMetric N := by
    ext s y i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ybOddMetric_apply, ↓reduceIte, SphereChart.realD_apply]
      rw [oddChart_angles_eq, dKind_apply]
      dsimp only [oddCoord]
      by_cases hi : i.1 < 2 * N
      · simp only [hi, ↓reduceDIte]
        by_cases hi2 : i.1 % 2 = 0 <;> simp only [hi2, ↓reduceIte, one_mul]
      · simp only [hi, ↓reduceDIte, one_mul]
    · simp only [Matrix.diagonal_apply_ne _ hij, ybOddMetric_apply, hij, ↓reduceIte]
  have hB : (fun (s : ℝ) (y : Fin (2 * N + 1) → ℝ) (i j : Fin (2 * N + 1)) ↦
      Complex.I * ((oddChart N hN).realB 1 (kappaRG (2 * N) 1) s y i j : ℂ)) =
      ybOddBField N := by
    ext s y i j
    rw [SphereChart.realB_apply, oddChart_angles_eq, ybOddBField_apply]
    dsimp only [oddCoord]
    by_cases hi : i.1 < 2 * N <;> by_cases hj : j.1 < 2 * N
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hi2 : i.1 % 2 = 0 <;> by_cases hj2 : j.1 % 2 = 0
      · simp only [hi2, hj2, Nat.zero_ne_one, false_and, and_false, ↓reduceIte, ↓reduceDIte,
          Complex.ofReal_zero, mul_zero]
      · have hj1 : j.1 % 2 = 1 := by omega
        simp only [hi2, hj2, ↓reduceIte]
        by_cases hdiv : (⟨i.1 / 2, by omega⟩ : Fin N) = ⟨j.1 / 2, by omega⟩
        · have hd : i.1 / 2 = j.1 / 2 := Fin.mk.inj hdiv
          simp only [hj1, hd, true_and, ↓reduceIte, ↓reduceDIte, one_mul,
            ← sphereB_eq_I_mul_sphereBIm]
        · have hd : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hdiv (Fin.ext h)
          simp only [hdiv, hd, and_false, ↓reduceIte, ↓reduceDIte, Complex.ofReal_zero, mul_zero]
      · have hi1 : i.1 % 2 = 1 := by omega
        simp only [hi2, hj2, ↓reduceIte]
        by_cases hdiv : (⟨i.1 / 2, by omega⟩ : Fin N) = ⟨j.1 / 2, by omega⟩
        · have hd : i.1 / 2 = j.1 / 2 := Fin.mk.inj hdiv
          simp only [hi1, hd, false_and, true_and, ↓reduceIte, ↓reduceDIte, Complex.ofReal_neg,
            mul_neg, one_mul, ← sphereB_eq_I_mul_sphereBIm]
        · have hd : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hdiv (Fin.ext h)
          simp only [hdiv, hd, and_false, ↓reduceIte, ↓reduceDIte, Complex.ofReal_zero, mul_zero]
      · have hi1 : i.1 % 2 = 1 := by omega
        have hj1 : j.1 % 2 = 1 := by omega
        simp only [hi1, hj1, Nat.one_ne_zero, false_and, and_false, ↓reduceIte, ↓reduceDIte,
          Complex.ofReal_zero, mul_zero]
    · by_cases hi2 : i.1 % 2 = 0 <;>
        simp only [hi, hj, hi2, true_and, false_and, ↓reduceIte, ↓reduceDIte,
          Complex.ofReal_zero, mul_zero]
    · simp only [hi, hj, false_and, ↓reduceDIte, Complex.ofReal_zero, mul_zero]
    · simp only [hi, hj, false_and, and_false, ↓reduceDIte, Complex.ofReal_zero, mul_zero]
  have hV : (fun (s : ℝ) (y : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) ↦
      ((oddChart N hN).realV (kappaRG (2 * N) 1) s y i : ℂ)) = ybOddV N := by
    ext s y i
    rw [SphereChart.realV_apply, SphereChart.mChi_apply, oddChart_angles_eq, ybOddV_apply]
    dsimp only [oddCoord]
    by_cases hi : i.1 < 2 * N
    · simp only [hi, ↓reduceDIte]
      by_cases hi2 : i.1 % 2 = 0
      · simp only [hi2, true_and, ↓reduceIte, ↓reduceDIte, vTheta_apply, Option.isSome_some,
          one_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      · simp only [hi2, and_false, ↓reduceIte, ↓reduceDIte, Complex.ofReal_zero]
    · simp only [hi, false_and, ↓reduceDIte, Complex.ofReal_zero]
  have hW : (fun (s : ℝ) (y : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) ↦
      Complex.I * ((oddChart N hN).realW (kappaRG (2 * N) 1) s y i : ℂ)) =
      ybOddOmega N := by
    ext s y i
    rw [SphereChart.realW_apply, SphereChart.mChi_apply, oddChart_angles_eq, ybOddOmega_apply]
    dsimp only [oddCoord]
    by_cases hi : i.1 < 2 * N
    · simp only [hi, ↓reduceDIte]
      by_cases hi2 : i.1 % 2 = 0
      · simp only [hi2, Nat.zero_ne_one, and_false, ↓reduceIte, ↓reduceDIte,
          Complex.ofReal_zero, mul_zero]
      · have hi1 : i.1 % 2 = 1 := by omega
        simp only [hi1, Nat.one_ne_zero, true_and, ↓reduceIte, ↓reduceDIte, wPhi_apply,
          dNat_apply, Option.isSome_some]
        congr 1; refine congrArg Complex.ofReal ?_
        have hcast : (((⟨i.1 / 2, by omega⟩ : Fin N) : ℕ) : ℝ) = ((i.1 / 2 : ℕ) : ℝ) := rfl
        rw [hcast]; ring
    · simp only [hi, false_and, ↓reduceDIte, Complex.ofReal_zero, mul_zero]
  rwa [← hG, ← hB, ← hV, ← hW]

/-! ### 3. All-$N$ Dual Odd Spheres ($\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$) -/

/-- Polar angle extraction for the dual odd sphere $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$
from coordinates $(\theta_1, \theta_2, \phi_2, \dots, \theta_{m+1}, \phi_{m+1})$. -/
def dualTheta {m : ℕ} (x : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun k ↦ if k.1 = 0 then x ⟨0, by omega⟩ else x ⟨2 * k.1 - 1, by omega⟩

theorem dualTheta_def {m : ℕ} (x : Fin (2 * m + 1) → ℝ) : dualTheta x =
    fun k ↦ if k.1 = 0 then x ⟨0, by omega⟩ else x ⟨2 * k.1 - 1, by omega⟩ := by rfl

@[simp] theorem dualTheta_apply {m : ℕ} (x : Fin (2 * m + 1) → ℝ) (k : Fin (m + 1)) :
    dualTheta x k = if k.1 = 0 then x ⟨0, by omega⟩ else x ⟨2 * k.1 - 1, by omega⟩ := by rfl

/-- Target-space metric of the unscaled dual odd sphere
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1} = \mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ ($N = m + 1$)
in coordinates $(\theta_1, \theta_2, \phi_2, \dots, \theta_{m+1}, \phi_{m+1})$ with running
coupling $\kappa(t) = -\tanh(2 m t)$. -/
def dualOddMetric (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
  let κ := kappaRG (2 * m) 1 t
  let θ := dualTheta x
  Matrix.diagonal fun i ↦ if i.1 = 0 then
    (sphereS (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ : ℂ)
  else if i.1 % 2 = 1 then
    (sphereS (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩ : ℂ)
  else
    ((sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ *
      Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)

theorem dualOddMetric_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) : dualOddMetric m t x =
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    Matrix.diagonal fun i ↦ if i.1 = 0 then
      (sphereS (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ : ℂ)
    else if i.1 % 2 = 1 then
      (sphereS (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩ : ℂ)
    else
      ((sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ *
        Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ) := by rfl

@[simp] theorem dualOddMetric_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) : dualOddMetric m t x i j =
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    if i = j then
      if i.1 = 0 then (sphereS (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ : ℂ)
      else if i.1 % 2 = 1 then (sphereS (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩ : ℂ)
      else ((sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ *
        Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [dualOddMetric_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [dualOddMetric_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

/-- Kalb-Ramond 2-form $B_{\mathrm{dual}\text{-}\mathbb{S}^{2m+1}}$ of the dual odd sphere
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$. -/
def dualOddBField (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
  let κ := kappaRG (2 * m) 1 t
  let θ := dualTheta x
  Matrix.of fun i j ↦
    if i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2 then
      sphereB (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩
    else if j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2 then
      -sphereB (m + 1) κ θ ⟨i.1 / 2, by omega⟩
    else 0

theorem dualOddBField_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) : dualOddBField m t x =
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    Matrix.of fun i j ↦
      if i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2 then
        sphereB (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩
      else if j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2 then
        -sphereB (m + 1) κ θ ⟨i.1 / 2, by omega⟩
      else 0 := by rfl

@[simp] theorem dualOddBField_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) : dualOddBField m t x i j =
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    if i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2 then
      sphereB (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩
    else if j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2 then
      -sphereB (m + 1) κ θ ⟨i.1 / 2, by omega⟩
    else 0 := by rfl

/-- Dilaton 1-form $V_{\mathrm{dual}\text{-}\mathbb{S}^{2m+1}}$ (matching components of
$V_{\mathbb{S}^{2N}}$ for $N = m + 1$). -/
def dualOddV (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℂ :=
  let κ := kappaRG (2 * m) 1 t
  let θ := dualTheta x
  if i.1 = 0 then
    (2 * Real.cot (θ ⟨0, Nat.succ_pos m⟩) *
      ∑ j ∈ Finset.univ.filter (⟨0, Nat.succ_pos m⟩ < ·),
        (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩) : ℂ)
  else if i.1 % 2 = 1 then
    (2 * Real.cot (θ ⟨(i.1 + 1) / 2, by omega⟩) *
      ∑ j ∈ Finset.univ.filter (⟨(i.1 + 1) / 2, by omega⟩ < ·),
        (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩) : ℂ)
  else 0

theorem dualOddV_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) : dualOddV m t x = fun i ↦
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    if i.1 = 0 then
      (2 * Real.cot (θ ⟨0, Nat.succ_pos m⟩) *
        ∑ j ∈ Finset.univ.filter (⟨0, Nat.succ_pos m⟩ < ·),
          (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩) : ℂ)
    else if i.1 % 2 = 1 then
      (2 * Real.cot (θ ⟨(i.1 + 1) / 2, by omega⟩) *
        ∑ j ∈ Finset.univ.filter (⟨(i.1 + 1) / 2, by omega⟩ < ·),
          (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩) : ℂ)
    else 0 := by rfl

@[simp] theorem dualOddV_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) :
    dualOddV m t x i =
      let κ := kappaRG (2 * m) 1 t
      let θ := dualTheta x
      if i.1 = 0 then
        (2 * Real.cot (θ ⟨0, Nat.succ_pos m⟩) *
          ∑ j ∈ Finset.univ.filter (⟨0, Nat.succ_pos m⟩ < ·),
            (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩) : ℂ)
      else if i.1 % 2 = 1 then
        (2 * Real.cot (θ ⟨(i.1 + 1) / 2, by omega⟩) *
          ∑ j ∈ Finset.univ.filter (⟨(i.1 + 1) / 2, by omega⟩ < ·),
            (sphereF (m + 1) κ θ j - sphereF (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩) : ℂ)
      else 0 := by rfl

/-- Gauge 1-form $\omega_{\mathrm{dual}\text{-}\mathbb{S}^{2m+1}}$ (restricting
$\omega_{\mathbb{S}^{2N}}$ to $\phi_2, \dots, \phi_{m+1}$ with corrected $+i\kappa$ sign). -/
def dualOddOmega (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℂ :=
  let κ := kappaRG (2 * m) 1 t
  let θ := dualTheta x
  if i.1 ≠ 0 ∧ i.1 % 2 = 0 then
    Complex.I * (((2 * ((m + 1 : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
      sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
  else 0

theorem dualOddOmega_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) : dualOddOmega m t x = fun i ↦
    let κ := kappaRG (2 * m) 1 t
    let θ := dualTheta x
    if i.1 ≠ 0 ∧ i.1 % 2 = 0 then
      Complex.I * (((2 * ((m + 1 : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
        sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else 0 := by rfl

@[simp] theorem dualOddOmega_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i : Fin (2 * m + 1)) : dualOddOmega m t x i =
      let κ := kappaRG (2 * m) 1 t
      let θ := dualTheta x
      if i.1 ≠ 0 ∧ i.1 % 2 = 0 then
        Complex.I * (((2 * ((m + 1 : ℝ) - 1 - (i.1 / 2 : ℕ)) + 1) *
          sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
      else 0 := by rfl

/-- Regular open coordinate chart $U_{\mathrm{dual}}(m)$ for
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$. -/
def dualOddRegularSet (m : ℕ) : Set (Fin (2 * m + 1) → ℝ) :=
  {x | ∀ k : Fin (m + 1), Real.sin (dualTheta x k) ≠ 0 ∧ Real.cos (dualTheta x k) ≠ 0}

theorem dualOddRegularSet_def (m : ℕ) : dualOddRegularSet m =
    {x | ∀ k : Fin (m + 1), Real.sin (dualTheta x k) ≠ 0 ∧ Real.cos (dualTheta x k) ≠ 0} := by
  rfl

@[simp] theorem mem_dualOddRegularSet_iff (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    x ∈ dualOddRegularSet m ↔
      ∀ k : Fin (m + 1), Real.sin (dualTheta x k) ≠ 0 ∧ Real.cos (dualTheta x k) ≠ 0 := Iff.rfl

/-- Explicit non-emptiness witness for the dual odd-sphere regular chart
$U_{\mathrm{dual}}(m)$. -/
theorem dualOdd_regularSet_nonempty (m : ℕ) : (dualOddRegularSet m).Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, fun _ ↦ by
    dsimp only [dualTheta]; split_ifs <;> exact pi_div_four_reg⟩

private theorem dualOdd_flow_scaled {m : ℕ} (hm : 1 ≤ m) {scale rate : ℝ} (hscale : scale ≠ 0)
    (hs_pos : 0 < scale) (hrate : scale * rate = 2 * m) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (dualOddRegularSet m)
      (fun t x ↦ (scale : ℂ) • dualOddMetric m (t / scale) x)
      (fun t x ↦ (scale : ℂ) • dualOddBField m (t / scale) x)
      (fun t x ↦ dualOddV m (t / scale) x)
      (fun t x ↦ dualOddOmega m (t / scale) x) := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht x hx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : 0 < (2 * (m : ℝ)) := by linarith
  let κ : ℝ → ℝ := fun s ↦ kappaRG (2 * m) 1 (s / scale)
  have ht' : t / scale < 0 := div_neg_of_neg_of_pos ht hs_pos
  have hκ0 : κ t ≠ 0 := kappaRG_ne_zero_neg hC ht'
  have hκ1 : |κ t| < 1 := (sqrt_one_sub_kappaRG_sq (2 * m) 1 (t / scale)).1
  have hdκ : HasDerivAt κ (rate * (κ t ^ 2 - 1)) t := by
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / scale) (1 / scale) t := by
      simpa using (hasDerivAt_id t).div_const scale
    refine ((hasDerivAt_kappaRG (2 * m) 1 (t / scale)).comp t hdiv).congr_deriv ?_
    change 2 * (m : ℝ) * 1 * (κ t ^ 2 - 1) * (1 / scale) = rate * (κ t ^ 2 - 1)
    rw [← hrate]; field_simp [hscale]
  have hrate' : scale * rate =
      kNat (dualChart m).N (dualChart m).m0 (dualChart m).mChi 0 := by
    simp only [kNat_apply, dNat_apply, mNat_apply, ↓reduceIte, SphereChart.m0_apply,
      SphereChart.mChi_apply, Option.isSome_none, Bool.false_eq_true]
    rw [hrate]; push_cast; ring
  have hx' : x ∈ (dualChart m).regSet := ((dualChart m).mem_regSet_iff x).mpr fun k ↦ by
    rw [dualChart_angles_eq]; exact hx k
  have hflow := (dualChart m).solvesGeneralizedRicciFlowAt hscale hdκ hκ0 hκ1 hrate' hx'
  have hG : (fun (s : ℝ) (y : Fin (2 * m + 1) → ℝ) ↦
      Matrix.diagonal fun i : Fin (2 * m + 1) ↦ ((dualChart m).realD scale κ s y i : ℂ)) =
      fun s y ↦ (scale : ℂ) • dualOddMetric m (s / scale) y := by
    ext s y i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, SphereChart.realD_apply, Matrix.smul_apply, smul_eq_mul,
        dualOddMetric_apply, ↓reduceIte]
      rw [dualChart_angles_eq, dKind_apply]
      have hθ : (fun k : Fin (m + 1) ↦ if k.1 = 0 then y ⟨0, by omega⟩ else
          y ⟨2 * k.1 - 1, by omega⟩) = dualTheta y := by ext k; rw [dualTheta_apply]
      rw [hθ]
      dsimp only [dualCoord]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, κ, Complex.ofReal_mul]
      · by_cases hi1 : i.1 % 2 = 1
        · simp only [hi0, hi1, ↓reduceIte, κ, Complex.ofReal_mul]
        · have hidiv : i.1 / 2 ≠ 0 := by omega
          simp only [hi0, hi1, ↓reduceIte, κ, Complex.ofReal_mul, dualTheta_apply, hidiv]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul,
        dualOddMetric_apply, hij, ↓reduceIte, mul_zero]
  have hB : (fun (s : ℝ) (y : Fin (2 * m + 1) → ℝ) (i j : Fin (2 * m + 1)) ↦
      Complex.I * ((dualChart m).realB scale κ s y i j : ℂ)) =
      fun s y ↦ (scale : ℂ) • dualOddBField m (s / scale) y := by
    ext s y i j
    rw [SphereChart.realB_apply, dualChart_angles_eq, Matrix.smul_apply, smul_eq_mul,
      dualOddBField_apply]
    have hθ : (fun k : Fin (m + 1) ↦ if k.1 = 0 then y ⟨0, by omega⟩ else
        y ⟨2 * k.1 - 1, by omega⟩) = dualTheta y := by ext k; rw [dualTheta_apply]
    rw [hθ]
    dsimp only [dualCoord]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · simp only [hi0, hj0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        Complex.ofReal_zero, mul_zero]
    · simp only [hi0, hj0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
      by_cases hj1 : j.1 % 2 = 1
      · simp only [hj1, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · have h0ne : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≠ ⟨j.1 / 2, by omega⟩ :=
          fun h ↦ by have := Fin.mk.inj h; omega
        simp only [hj1, h0ne, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · simp only [hi0, hj0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
      by_cases hi1 : i.1 % 2 = 1
      · simp only [hi1, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · have hne0 : (⟨i.1 / 2, by omega⟩ : Fin (m + 1)) ≠ ⟨0, Nat.succ_pos m⟩ :=
          fun h ↦ by have := Fin.mk.inj h; omega
        simp only [hi1, hne0, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · simp only [hi0, hj0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
      · simp only [hi1, hj1, Nat.one_ne_zero, false_and, and_false, ↓reduceIte,
          Complex.ofReal_zero, mul_zero]
      · have hj0_mod : j.1 % 2 = 0 := by omega
        simp only [hi1, hj1, ↓reduceIte]
        by_cases hdiv : (⟨(i.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨j.1 / 2, by omega⟩
        · have hd : (i.1 + 1) / 2 = j.1 / 2 := Fin.mk.inj hdiv
          simp only [hj0_mod, hd, true_and, ↓reduceIte, Complex.ofReal_mul]
          exact (mul_left_comm _ _ _).trans (congrArg _ (sphereB_eq_I_mul_sphereBIm _ _ _ _).symm)
        · have hd : (i.1 + 1) / 2 ≠ j.1 / 2 := fun h ↦ hdiv (Fin.ext h)
          simp only [hdiv, hd, Nat.one_ne_zero, false_and, and_false, ↓reduceIte,
            Complex.ofReal_zero, mul_zero]
      · have hi0_mod : i.1 % 2 = 0 := by omega
        simp only [hi1, hj1, ↓reduceIte]
        by_cases hdiv : (⟨i.1 / 2, by omega⟩ : Fin (m + 1)) = ⟨(j.1 + 1) / 2, by omega⟩
        · have hd : (j.1 + 1) / 2 = i.1 / 2 := (Fin.mk.inj hdiv).symm
          simp only [hdiv, hi0_mod, hd, Nat.one_ne_zero, false_and, true_and, ↓reduceIte,
            Complex.ofReal_neg, Complex.ofReal_mul, mul_neg]
          exact neg_inj.mpr ((mul_left_comm _ _ _).trans
            (congrArg _ (sphereB_eq_I_mul_sphereBIm _ _ _ _).symm))
        · have hd : (j.1 + 1) / 2 ≠ i.1 / 2 := fun h ↦ hdiv (Fin.ext h.symm)
          simp only [hdiv, hd, Nat.one_ne_zero, false_and, and_false, ↓reduceIte,
            Complex.ofReal_zero, mul_zero]
      · simp only [hi1, hj1, false_and, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  have hV : (fun (s : ℝ) (y : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) ↦
      ((dualChart m).realV κ s y i : ℂ)) = fun s y ↦ dualOddV m (s / scale) y := by
    ext s y i
    rw [SphereChart.realV_apply, SphereChart.mChi_apply, dualChart_angles_eq, dualOddV_apply]
    have hθ : (fun k : Fin (m + 1) ↦ if k.1 = 0 then y ⟨0, by omega⟩ else
        y ⟨2 * k.1 - 1, by omega⟩) = dualTheta y := by ext k; rw [dualTheta_apply]
    rw [hθ]
    dsimp only [dualCoord]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, κ, vTheta_apply, Option.isSome_none, Bool.false_eq_true,
        zero_mul, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    · by_cases hi1 : i.1 % 2 = 1
      · simp only [hi0, hi1, ↓reduceIte, κ, vTheta_apply, Option.isSome_none, Bool.false_eq_true,
          zero_mul, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      · simp only [hi0, hi1, ↓reduceIte, Complex.ofReal_zero]
  have hW : (fun (s : ℝ) (y : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) ↦
      Complex.I * ((dualChart m).realW κ s y i : ℂ)) =
      fun s y ↦ dualOddOmega m (s / scale) y := by
    ext s y i
    rw [SphereChart.realW_apply, SphereChart.mChi_apply, dualChart_angles_eq, dualOddOmega_apply]
    have hθ : (fun k : Fin (m + 1) ↦ if k.1 = 0 then y ⟨0, by omega⟩ else
        y ⟨2 * k.1 - 1, by omega⟩) = dualTheta y := by ext k; rw [dualTheta_apply]
    rw [hθ]
    dsimp only [dualCoord]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Complex.ofReal_zero,
        mul_zero]
    · by_cases hi1 : i.1 % 2 = 1
      · simp only [hi0, hi1, Nat.one_ne_zero, and_false, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · have hi2 : i.1 % 2 = 0 := by omega
        have hidiv : i.1 / 2 ≠ 0 := by omega
        simp only [hi0, ne_eq, not_false_eq_true, hi2, Nat.zero_ne_one, true_and, ↓reduceIte, κ,
          wPhi_apply, dNat_apply, Option.isSome_none, Bool.false_eq_true, add_zero,
          dualTheta_apply, hidiv, Nat.cast_add, Nat.cast_one]
  rwa [← hG, ← hB, ← hV, ← hW]

/-- **Unscaled dual odd spheres $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$**: for every $m \ge 1$
($N = m + 1$), the unscaled dual data `(dualOddMetric m, dualOddBField m, dualOddV m,
dualOddOmega m)` with $\kappa(t) = -\tanh(2 m t)$ solves generalized Ricci flow on
`{t | t < 0} × dualOddRegularSet m`. -/
theorem dualOdd_solvesGeneralizedRicciFlowOn {m : ℕ} (hm : 1 ≤ m) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (dualOddRegularSet m)
      (dualOddMetric m) (dualOddBField m) (dualOddV m) (dualOddOmega m) := by
  simpa [div_one, one_smul] using dualOdd_flow_scaled hm (scale := 1) (rate := 2 * m) one_ne_zero
    one_pos (by ring)

/-- **$4\times$-scaled dual odd spheres**: for every $m \ge 1$ ($N = m + 1$), the $4\times$-scaled
dual data `(4 • dualOddMetric m, 4 • dualOddBField m, dualOddV m, dualOddOmega m)` with
$\kappa(t) = -\tanh(m t / 2)$ (matching the $4\times$-scaled conventions of Secs. 3.1–3.2, whereas
unscaled eq. (3.44) uses $\kappa(t) = -\tanh(2N-2)t$) solves generalized Ricci flow on
`{t | t < 0} × dualOddRegularSet m`. -/
theorem dualOddScaled_solvesGeneralizedRicciFlowOn {m : ℕ} (hm : 1 ≤ m) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (dualOddRegularSet m)
      (fun t x ↦ (4 : ℂ) • dualOddMetric m (t / 4) x)
      (fun t x ↦ (4 : ℂ) • dualOddBField m (t / 4) x)
      (fun t x ↦ dualOddV m (t / 4) x)
      (fun t x ↦ dualOddOmega m (t / 4) x) :=
  dualOdd_flow_scaled hm (scale := 4) (rate := (m : ℝ) / 2) (by norm_num) (by norm_num) (by ring)

end Papers.arxiv_2505_22589

