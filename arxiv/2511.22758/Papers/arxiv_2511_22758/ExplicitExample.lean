module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.LQBellmanRand

/-!
# Explicit Minimax Adaptive LQ Solution on Cones (Section 6)

This module formalizes Section 6 (*Example with Explicit Solution*, `lines 311–339`) of Anders
Rantzer, *Minimax Optimal Adaptive Control for Systems on Cones* (`arXiv:2511.22758`,
`25cdcArxiv.tex`):

1. **Gain parameter $\gamma_\alpha = \alpha + \sqrt{1 + \alpha^2}$**: `gammaAlpha` and algebraic
   identities `one_lt_gammaAlpha`, `gammaAlpha_sq_sub_one`, `one_sub_inv_gammaAlpha_sq`, and the
   completing-the-square supremum identity `quad_sup_zeta_eq`.
2. **Uncertainty set $\mathcal{M}_\alpha$ (`lines 313–316`)**: `IsMAlphaModel`,
   `IsExplicitSection6Model`, symmetric two-point exploration `symTwoPointPMF`,
   `IsSection6Exploration`, and `IsSection6ConeModel`.
3. **Explicit generator pairs $(S_{\pm i}, Q_{\pm i}), (S_{0i}, Q_{0i})$ (`lines 322–331`)**:
   `explicitSPlus`, `explicitSMinus`, `explicitSZero`, `explicitQPlus`, `explicitQMinus`,
   `explicitQZero`, quadratic form evaluations, and `explicitConeQ`.
4. **Bellman inequality & explicit adaptive gain-bound theorem (`lines 318–338`)**:
   `explicitConeQ_distVal_symTwoPoint_le`, `explicitConeQ_bellmanStep_le`,
   `explicitConeQ_bellmanRHS_le`, and `exists_explicitSection6_control_law`, plus the concrete
   non-degenerate two-model witness `witnessSection6_exists` (where deterministic `r = 0` fails
   while symmetric two-point exploration `r(ζ) = (3 / 4) • ζ` succeeds).

## Main declarations

- `gammaAlpha`, `one_le_gammaAlpha`, `one_lt_gammaAlpha`, `gammaAlpha_sq_sub_one`,
  `one_sub_inv_gammaAlpha_sq`, `quad_sup_zeta_eq`.
- `negInputModel`, `IsMAlphaModel`, `IsExplicitSection6Model`, `symTwoPointPMF`,
  `IsSection6Exploration`, `IsSection6ConeModel`.
- `explicitSPlus`, `explicitSMinus`, `explicitSZero`, `explicitQPlus`, `explicitQMinus`,
  `explicitQZero`, `explicitGenerators`, `explicitConeQ`.
- `explicitConeQ_distVal_symTwoPoint_le`, `explicitConeQ_bellmanStep_le`,
  `explicitConeQ_bellmanRHS_le`, `exists_explicitSection6_control_law`, `witnessSection6_exists`.

## Source correspondence

- `\gamma_\alpha` & `\mathcal{M}_\alpha` (`lines 313–316`): `gammaAlpha`, `IsMAlphaModel`.
- Explicit matrices `S_{\pm i}, S_{0i}, Q_i, Q_0` and `\mathcal{Q}` (`lines 322–331`):
  `explicitSPlus`, `explicitSMinus`, `explicitSZero`, `explicitQPlus`, `explicitQMinus`,
  `explicitQZero`, `explicitGenerators`, `explicitConeQ`.
- Section 6 gain-bound theorem & Bellman verification (`lines 318–320`, `332–338`):
  `explicitConeQ_bellmanStep_le`, `explicitConeQ_bellmanRHS_le`,
  `exists_explicitSection6_control_law`.
-/

public section

namespace Papers.arxiv_2511_22758

open Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

/-! ### Gain parameter `gammaAlpha` and completing-the-square identity -/

section GammaAlpha

/-- Gain parameter $\gamma_\alpha := \alpha + \sqrt{1 + \alpha^2}$ (`line 313`). -/
@[expose] noncomputable def gammaAlpha (α : ℝ) : ℝ := α + Real.sqrt (1 + α ^ 2)

/-- Definitional formula for `gammaAlpha`. -/
lemma gammaAlpha_def (α : ℝ) : gammaAlpha α = α + Real.sqrt (1 + α ^ 2) := rfl

/-- For `α ≥ 0`, `1 ≤ gammaAlpha α`. -/
theorem one_le_gammaAlpha {α : ℝ} (hα : 0 ≤ α) : 1 ≤ gammaAlpha α := by
  have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + α ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
  rw [Real.sqrt_one] at h1
  rw [gammaAlpha_def]; linarith

/-- For `α > 0`, `1 < gammaAlpha α`. -/
theorem one_lt_gammaAlpha {α : ℝ} (hα : 0 < α) : 1 < gammaAlpha α := by
  have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + α ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
  rw [Real.sqrt_one] at h1
  rw [gammaAlpha_def]; linarith

/-- Algebraic identity `(gammaAlpha α)^2 - 1 = 2 * α * gammaAlpha α`. -/
theorem gammaAlpha_sq_sub_one (α : ℝ) :
    (gammaAlpha α) ^ 2 - 1 = 2 * α * gammaAlpha α := by
  have hsq : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  rw [gammaAlpha_def]
  calc (α + Real.sqrt (1 + α ^ 2)) ^ 2 - 1
    _ = α ^ 2 + 2 * α * Real.sqrt (1 + α ^ 2) + Real.sqrt (1 + α ^ 2) ^ 2 - 1 := by ring
    _ = α ^ 2 + 2 * α * Real.sqrt (1 + α ^ 2) + (1 + α ^ 2) - 1 := by rw [hsq]
    _ = 2 * α * (α + Real.sqrt (1 + α ^ 2)) := by ring

/-- Algebraic identity `1 - 1 / (gammaAlpha α)^2 = (2 * α) / gammaAlpha α` for `α > 0`. -/
theorem one_sub_inv_gammaAlpha_sq {α : ℝ} (hα : 0 < α) :
    1 - 1 / (gammaAlpha α) ^ 2 = (2 * α) / gammaAlpha α := by
  have hγ : 0 < gammaAlpha α := by linarith [one_lt_gammaAlpha hα]
  have hsq := gammaAlpha_sq_sub_one α
  field_simp [hγ.ne']
  linarith

/-- Positivity of `1 - 1 / (gammaAlpha α)^2` for `α > 0`. -/
theorem one_sub_inv_gammaAlpha_sq_pos {α : ℝ} (hα : 0 < α) :
    0 < 1 - 1 / (gammaAlpha α) ^ 2 := by
  rw [one_sub_inv_gammaAlpha_sq hα]
  exact div_pos (by positivity) (by linarith [one_lt_gammaAlpha hα])

/-- Completing-the-square identity for the inner disturbance maximization over `ζ`:
for `γ > 1` and `y, ζ : EuclideanSpace ℝ n`,
`-γ^2 ‖y - ζ‖^2 + ‖ζ‖^2 = -(γ^2 - 1) ‖ζ - (γ^2 / (γ^2 - 1)) • y‖^2 + (1 / (1 - 1 / γ^2)) ‖y‖^2`. -/
theorem quad_sup_zeta_eq {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y ζ : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - ζ‖ ^ 2 + ‖ζ‖ ^ 2 =
      -(γ ^ 2 - 1) * ‖ζ - (γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 +
        (1 / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  have hγ0 : 0 < γ := by linarith
  have hden : γ ^ 2 - 1 ≠ 0 := by nlinarith
  set c : ℝ := γ ^ 2 / (γ ^ 2 - 1)
  have hsub1 : ‖y - ζ‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y ζ + ‖ζ‖ ^ 2 := norm_sub_sq_real y ζ
  have hsub2 : ‖ζ - c • y‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * inner ℝ ζ (c • y) + ‖c • y‖ ^ 2 :=
    norm_sub_sq_real ζ (c • y)
  have hinner : inner ℝ ζ (c • y) = c * inner ℝ y ζ := by
    rw [inner_smul_right, real_inner_comm]
  have hnormc : ‖c • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsub1, hsub2, hinner, hnormc]
  have hc_alg : -(γ ^ 2 - 1) * c = -γ ^ 2 := by
    simp only [c]; field_simp [hden]
  have hc_sq : -(γ ^ 2 - 1) * c ^ 2 + (1 / (1 - 1 / γ ^ 2)) = -γ ^ 2 := by
    simp only [c]; field_simp [hden, hγ0.ne']; ring
  calc -γ ^ 2 * (‖y‖ ^ 2 - 2 * inner ℝ y ζ + ‖ζ‖ ^ 2) + ‖ζ‖ ^ 2
    _ = -(γ ^ 2 - 1) * ‖ζ‖ ^ 2 - 2 * (-γ ^ 2) * inner ℝ y ζ + (-γ ^ 2) * ‖y‖ ^ 2 := by ring
    _ = -(γ ^ 2 - 1) * ‖ζ‖ ^ 2 - 2 * (-(γ ^ 2 - 1) * c) * inner ℝ y ζ +
          (-(γ ^ 2 - 1) * c ^ 2 + (1 / (1 - 1 / γ ^ 2))) * ‖y‖ ^ 2 := by
        rw [hc_alg, hc_sq]
    _ = -(γ ^ 2 - 1) * (‖ζ‖ ^ 2 - 2 * (c * inner ℝ y ζ) + c ^ 2 * ‖y‖ ^ 2) +
          1 / (1 - 1 / γ ^ 2) * ‖y‖ ^ 2 := by ring

/-- Pointwise upper bound `-γ^2 ‖y - ζ‖^2 + ‖ζ‖^2 ≤ (1 / (1 - 1 / γ^2)) ‖y‖^2` for `γ > 1`. -/
theorem quad_sup_zeta_le {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y ζ : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - ζ‖ ^ 2 + ‖ζ‖ ^ 2 ≤ (1 / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  rw [quad_sup_zeta_eq hγ y ζ]
  have h1 : 0 ≤ (γ ^ 2 - 1) * ‖ζ - (γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith

/-- Attainment of `(1 / (1 - 1 / γ^2)) ‖y‖^2` at `ζ = (γ^2 / (γ^2 - 1)) • y` for `γ > 1`. -/
theorem quad_sup_zeta_attained {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - ((γ ^ 2 / (γ ^ 2 - 1)) • y)‖ ^ 2 + ‖(γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 =
      (1 / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  rw [quad_sup_zeta_eq hγ y ((γ ^ 2 / (γ ^ 2 - 1)) • y)]
  simp

end GammaAlpha

/-! ### Uncertainty set `M_α` and explicit Section 6 model class -/

section MAlphaModel

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Negates the input matrix `B ↦ -B` of an `LQModel`. -/
@[expose] def negInputModel (mod : LQModel n m) : LQModel n m where
  A := mod.A
  B := -mod.B
  M := mod.M

/-- Definitional formula for `negInputModel`. -/
lemma negInputModel_def (mod : LQModel n m) :
    negInputModel mod = { A := mod.A, B := -mod.B, M := mod.M } := rfl

/-- Membership predicate for the Section 6 model class $\mathcal{M}_\alpha$ (`lines 313–316`):
`Aᵀ A ⪯ α^2 I`, `Bᵀ B = I`, and for every `x` there exists `u` satisfying
`|(x, u)|_M^2 - γ_α^2 ‖Ax + Bu - ζ‖^2 + ‖ζ‖^2 ≤ ‖x‖^2` for all `ζ`. -/
@[expose] def IsMAlphaModel (α : ℝ) (mod : LQModel n m) : Prop :=
  (∀ x : EuclideanSpace ℝ n, ‖eucMulVec mod.A x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) ∧
    (∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2) ∧
    (∀ x : EuclideanSpace ℝ n, ∃ u : EuclideanSpace ℝ m, ∀ ζ : EuclideanSpace ℝ n,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
        (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x + eucMulVec mod.B u - ζ‖ ^ 2 +
        ‖ζ‖ ^ 2 ≤ ‖x‖ ^ 2)

/-- Definitional formula for `IsMAlphaModel`. -/
lemma isMAlphaModel_def (α : ℝ) (mod : LQModel n m) :
    IsMAlphaModel α mod =
      ((∀ x : EuclideanSpace ℝ n, ‖eucMulVec mod.A x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) ∧
        (∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ n, ∃ u : EuclideanSpace ℝ m, ∀ ζ : EuclideanSpace ℝ n,
          inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
            (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x + eucMulVec mod.B u - ζ‖ ^ 2 +
            ‖ζ‖ ^ 2 ≤ ‖x‖ ^ 2)) := rfl

/-- Characterization of `IsMAlphaModel`. -/
@[simp, grind =] lemma isMAlphaModel_iff {α : ℝ} {mod : LQModel n m} :
    IsMAlphaModel α mod ↔
      (∀ x : EuclideanSpace ℝ n, ‖eucMulVec mod.A x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) ∧
        (∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ n, ∃ u : EuclideanSpace ℝ m, ∀ ζ : EuclideanSpace ℝ n,
          inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
            (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x + eucMulVec mod.B u - ζ‖ ^ 2 +
            ‖ζ‖ ^ 2 ≤ ‖x‖ ^ 2) := .rfl

/-- Refined Section 6 model predicate ensuring positive semidefiniteness `M ∈ psdCone (n ⊕ m)`,
sign-flip invariance `IsMAlphaModel α (negInputModel mod)`, and non-dominance of the input block
`∃ e, ⟪M, (0, e)(0, e)ᵀ⟫ < γ_α^2 ‖e‖^2`. -/
@[expose] def IsExplicitSection6Model (α : ℝ) (mod : LQModel n m) : Prop :=
  IsMAlphaModel α mod ∧
    IsMAlphaModel α (negInputModel mod) ∧
    mod.M ∈ ProperCone.psdCone (n ⊕ m) ∧
    ∃ e : EuclideanSpace ℝ m,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 e)) <
        (gammaAlpha α) ^ 2 * ‖e‖ ^ 2

/-- Symmetric two-point exploration distribution `(1 / 2) • δ_{r} + (1 / 2) • δ_{-r}` on any
additive group `E`. -/
noncomputable def symTwoPointPMF {E : Type*} [AddGroup E] (r : E) :
    { p : PMF E // p.support.Finite } :=
  pmfFinMix (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (pmfFinPure r) (pmfFinPure (-r))

/-- Expectation of `f` under `symTwoPointPMF r` equals `(1 / 2) • f r + (1 / 2) • f (-r)`. -/
@[simp] theorem pmfFinExpect_symTwoPointPMF {E F : Type*} [AddGroup E]
    [AddCommMonoid F] [Module ℝ F] (r : E) (f : E → F) :
    pmfFinExpect (symTwoPointPMF r) f = (1 / 2 : ℝ) • f r + (1 / 2 : ℝ) • f (-r) := by
  rw [symTwoPointPMF, pmfFinExpect_pmfFinMix, pmfFinExpect_pmfFinPure, pmfFinExpect_pmfFinPure]

/-- Symmetric two-point exploration compatibility for a Section 6 model `mod` with exploration
map `r : EuclideanSpace ℝ n → EuclideanSpace ℝ m`: `IsExplicitSection6Model α mod`, block-diagonal
stage cost `M`, and simultaneous `j = ±1` and `j = 0` Bellman contraction under
`symTwoPointPMF (r ζ)`. -/
@[expose] def IsSection6Exploration (α : ℝ) (mod : LQModel n m)
    (r : EuclideanSpace ℝ n → EuclideanSpace ℝ m) : Prop :=
  IsExplicitSection6Model α mod ∧
    (∀ (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m),
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) +
          inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 u))) ∧
    ∀ ζ : EuclideanSpace ℝ n,
      let mQuad : ℝ :=
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
          (1 / 2 : ℝ) * inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 (r ζ))) +
          (1 / 2 : ℝ) * inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 (-r ζ)))
      mQuad + (1 / (1 - 1 / (gammaAlpha α) ^ 2)) *
          (‖eucMulVec mod.A ζ‖ ^ 2 + ‖r ζ‖ ^ 2) ≤ ‖ζ‖ ^ 2 ∧
        mQuad + (((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2)) *
          ‖eucMulVec mod.A ζ‖ ^ 2 - (gammaAlpha α) ^ 2 * ‖r ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2

/-- Existential Section 6 conic Bellman-closedness predicate: `mod` admits a symmetric two-point
exploration rule `r` satisfying `IsSection6Exploration α mod r`. -/
@[expose] def IsSection6ConeModel (α : ℝ) (mod : LQModel n m) : Prop :=
  ∃ r : EuclideanSpace ℝ n → EuclideanSpace ℝ m, IsSection6Exploration α mod r

/-- Whenever `mod.M` has invariant quadratic form under `u ↦ -u`, `IsMAlphaModel α mod` implies
`IsMAlphaModel α (negInputModel mod)`. -/
theorem isMAlphaModel_negInputModel_of_even {α : ℝ} {mod : LQModel n m}
    (hmod : IsMAlphaModel α mod)
    (heven : ∀ x u, inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x (-u))) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) :
    IsMAlphaModel α (negInputModel mod) := by
  refine ⟨hmod.1, fun u ↦ ?_, fun x ↦ ?_⟩
  · have hB : eucMulVec (-mod.B) u = -(eucMulVec mod.B u) := by
      ext i; simp [eucMulVec_apply, Matrix.neg_mulVec]
    rw [negInputModel_def, hB, norm_neg, hmod.2.1 u]
  · obtain ⟨u, hu⟩ := hmod.2.2 x
    refine ⟨-u, fun ζ ↦ ?_⟩
    have hB : eucMulVec (-mod.B) (-u) = eucMulVec mod.B u := by
      ext i; simp [eucMulVec_apply, Matrix.neg_mulVec]
    rw [negInputModel_def, heven, hB]
    exact hu ζ

end MAlphaModel

/-! ### Explicit Section 6 generator matrices `(S_{±i}, Q_{±i})` and `(S_{0i}, Q_{0i})` -/

section ExplicitMatrices

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Block input-state matrix `[A  B]` of size `n × (n ⊕ m)`. -/
@[expose] def lqInputBlock (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n (n ⊕ m) ℝ :=
  Matrix.of fun i c ↦ match c with
    | .inl j => A i j
    | .inr k => B i k

/-- Matrix-vector evaluation `(lqInputBlock A B) *ᵥ (sumPairLp x u).ofLp = Ax + Bu`. -/
theorem toLp_lqInputBlock_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    WithLp.toLp 2 (lqInputBlock A B *ᵥ (sumPairLp x u).ofLp) =
      eucMulVec A x + eucMulVec B u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lqInputBlock, Matrix.of_apply,
    sumPairLp_apply_inl, sumPairLp_apply_inr, WithLp.ofLp_add, Pi.add_apply, eucMulVec_apply]

/-- Explicit matrix $S_{+i} = \mathrm{diag}\{M_i, 0\} - \gamma_\alpha^2 [A_i\ B_i\ -I]^\top
[A_i\ B_i\ -I]$ (`line 324`). -/
@[expose] noncomputable def explicitSPlus (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  lqCostMatrix mod (gammaAlpha α)

/-- Explicit matrix $S_{-i} = \mathrm{diag}\{M_i, 0\} - \gamma_\alpha^2 [A_i\ -B_i\ -I]^\top
[A_i\ -B_i\ -I]$ (`line 324`). -/
@[expose] noncomputable def explicitSMinus (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  lqCostMatrix (negInputModel mod) (gammaAlpha α)

/-- Definitional relation `explicitSMinus mod α = explicitSPlus (negInputModel mod) α`. -/
lemma explicitSMinus_eq_explicitSPlus_negInputModel (mod : LQModel n m) (α : ℝ) :
    explicitSMinus mod α = explicitSPlus (negInputModel mod) α := rfl

/-- Explicit averaged matrix $S_{0i} := (S_{+i} + S_{-i}) / 2$ (`line 325`). -/
@[expose] noncomputable def explicitSZero (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  (1 / 2 : ℝ) • (explicitSPlus mod α + explicitSMinus mod α)

/-- Quadratic form evaluation for `explicitSPlus`. -/
theorem inner_explicitSPlus_outerSelf (mod : LQModel n m) (α : ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
        (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x + eucMulVec mod.B u - ζ‖ ^ 2 :=
  inner_lqCostMatrix_outerSelf mod (gammaAlpha α) x u ζ

/-- Quadratic form evaluation for `explicitSMinus`. -/
theorem inner_explicitSMinus_outerSelf (mod : LQModel n m) (α : ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
        (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x - eucMulVec mod.B u - ζ‖ ^ 2 := by
  rw [explicitSMinus, inner_lqCostMatrix_outerSelf]
  have hB : eucMulVec (-mod.B) u = -(eucMulVec mod.B u) := by
    ext i; simp [eucMulVec_apply, Matrix.neg_mulVec]
  rw [negInputModel_def, hB, ← sub_eq_add_neg]

/-- Quadratic form evaluation for `explicitSZero` when `Bᵀ B = I`:
`⟪S_{0i}, (x, u, ζ)(x, u, ζ)ᵀ⟫ = |(x, u)|_M^2 - γ_α^2 ‖Ax - ζ‖^2 - γ_α^2 ‖u‖^2`. -/
theorem inner_explicitSZero_outerSelf (mod : LQModel n m) (α : ℝ)
    (hB : ∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
        (gammaAlpha α) ^ 2 * ‖eucMulVec mod.A x - ζ‖ ^ 2 - (gammaAlpha α) ^ 2 * ‖u‖ ^ 2 := by
  rw [explicitSZero, inner_smul_left, RCLike.conj_to_real, inner_add_left,
    inner_explicitSPlus_outerSelf, inner_explicitSMinus_outerSelf]
  have hpar := parallelogram_law_with_norm ℝ (eucMulVec mod.A x - ζ) (eucMulVec mod.B u)
  have h1 : eucMulVec mod.A x - ζ + eucMulVec mod.B u =
      eucMulVec mod.A x + eucMulVec mod.B u - ζ := by abel
  have h2 : eucMulVec mod.A x - ζ - eucMulVec mod.B u =
      eucMulVec mod.A x - eucMulVec mod.B u - ζ := by abel
  rw [h1, h2, hB u] at hpar
  have hpar' := congrArg (fun r ↦ (gammaAlpha α) ^ 2 * r) hpar
  linarith

/-- Explicit matrix $Q_{+i} := M_i + [A_i\ B_i]^\top [A_i\ B_i] / (1 - \gamma_\alpha^{-2})$
(`line 326`). -/
@[expose] noncomputable def explicitQPlus (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius (n ⊕ m) :=
  let K := lqInputBlock mod.A mod.B
  mod.M + (1 / (1 - 1 / (gammaAlpha α) ^ 2)) •
    Matrix.SymmFrobenius.ofIsSymm (Kᵀ * K) (isSymm_transpose_mul_self K)

/-- Explicit matrix $Q_{-i} := M_i + [A_i\ -B_i]^\top [A_i\ -B_i] / (1 - \gamma_\alpha^{-2})$. -/
@[expose] noncomputable def explicitQMinus (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius (n ⊕ m) :=
  explicitQPlus (negInputModel mod) α

omit [Fintype m] in
private lemma isSymm_block_inl_quad (A : Matrix n n ℝ) :
    (Matrix.of (fun a b : n ⊕ m ↦ match a, b with
      | .inl i, .inl j => (Aᵀ * A) i j
      | _, _ => 0)).IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.mul_apply, mul_comm]

omit [Fintype m] in
private lemma isSymm_block_inr_quad (B : Matrix n m ℝ) :
    (Matrix.of (fun a b : n ⊕ m ↦ match a, b with
      | .inr i, .inr j => (Bᵀ * B) i j
      | _, _ => 0)).IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.mul_apply, mul_comm]

/-- Explicit matrix $Q_{0i} := M_i + \frac{\gamma_\alpha^2 + 1}{1 - \gamma_\alpha^{-2}}
\mathrm{diag}(A_i^\top A_i, 0) - \gamma_\alpha^2 \mathrm{diag}(0, B_i^\top B_i)$ (`line 328`). -/
noncomputable def explicitQZero (mod : LQModel n m) (α : ℝ) :
    Matrix.SymmFrobenius (n ⊕ m) :=
  mod.M +
    (((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2)) •
      Matrix.SymmFrobenius.ofIsSymm _ (isSymm_block_inl_quad mod.A) -
    (gammaAlpha α) ^ 2 •
      Matrix.SymmFrobenius.ofIsSymm _ (isSymm_block_inr_quad mod.B)

/-- Quadratic form evaluation for `explicitQPlus`. -/
theorem inner_explicitQPlus_outerSelf (mod : LQModel n m) (α : ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
        (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A x + eucMulVec mod.B u‖ ^ 2 := by
  have hK : (sumPairLp x u).ofLp ⬝ᵥ
      ((lqInputBlock mod.A mod.B)ᵀ * lqInputBlock mod.A mod.B) *ᵥ (sumPairLp x u).ofLp =
      ‖eucMulVec mod.A x + eucMulVec mod.B u‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← toLp_lqInputBlock_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  simp only [explicitQPlus, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_outerSelf_right, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hK]

/-- Quadratic form evaluation for `explicitQMinus`. -/
theorem inner_explicitQMinus_outerSelf (mod : LQModel n m) (α : ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
        (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A x - eucMulVec mod.B u‖ ^ 2 := by
  rw [explicitQMinus, inner_explicitQPlus_outerSelf]
  have hB : eucMulVec (-mod.B) u = -(eucMulVec mod.B u) := by
    ext i; simp [eucMulVec_apply, Matrix.neg_mulVec]
  rw [negInputModel_def, hB, ← sub_eq_add_neg]

/-- Quadratic form evaluation for `explicitQZero` when `Bᵀ B = I`. -/
theorem inner_explicitQZero_outerSelf (mod : LQModel n m) (α : ℝ)
    (hB : ∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
        (((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A x‖ ^ 2 -
        (gammaAlpha α) ^ 2 * ‖u‖ ^ 2 := by
  have hA_quad : (sumPairLp x u).ofLp ⬝ᵥ
      (Matrix.of fun a b : n ⊕ m ↦ match a, b with
        | .inl i, .inl j => (mod.Aᵀ * mod.A) i j
        | _, _ => 0) *ᵥ (sumPairLp x u).ofLp = ‖eucMulVec mod.A x‖ ^ 2 := by
    have heq : (sumPairLp x u).ofLp ⬝ᵥ
        (Matrix.of fun a b : n ⊕ m ↦ match a, b with
          | .inl i, .inl j => (mod.Aᵀ * mod.A) i j
          | _, _ => 0) *ᵥ (sumPairLp x u).ofLp = x.ofLp ⬝ᵥ ((mod.Aᵀ * mod.A) *ᵥ x.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, sumPairLp_apply_inl,
        sumPairLp_apply_inr, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_mul]
    rw [heq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq, eucMulVec_apply]
  have hB_quad : (sumPairLp x u).ofLp ⬝ᵥ
      (Matrix.of fun a b : n ⊕ m ↦ match a, b with
        | .inr i, .inr j => (mod.Bᵀ * mod.B) i j
        | _, _ => 0) *ᵥ (sumPairLp x u).ofLp = ‖u‖ ^ 2 := by
    have heq : (sumPairLp x u).ofLp ⬝ᵥ
        (Matrix.of fun a b : n ⊕ m ↦ match a, b with
          | .inr i, .inr j => (mod.Bᵀ * mod.B) i j
          | _, _ => 0) *ᵥ (sumPairLp x u).ofLp = u.ofLp ⬝ᵥ ((mod.Bᵀ * mod.B) *ᵥ u.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, sumPairLp_apply_inl,
        sumPairLp_apply_inr, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, zero_mul]
    rw [heq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← hB u, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq, eucMulVec_apply]
  simp only [explicitQZero, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_outerSelf_right, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    hA_quad, hB_quad]

/-- Sign-flip invariance of `explicitQZero`: `explicitQZero (negInputModel mod) α =
explicitQZero mod α`. -/
theorem explicitQZero_negInputModel (mod : LQModel n m) (α : ℝ) :
    explicitQZero (negInputModel mod) α = explicitQZero mod α := by
  have hB : (-mod.B)ᵀ * (-mod.B) = mod.Bᵀ * mod.B := by
    simp [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  simp only [explicitQZero, negInputModel_def, hB]

/-- `explicitQPlus mod α` lies in `ProperCone.psdCone (n ⊕ m)` whenever `α > 0` and
`mod.M ∈ ProperCone.psdCone (n ⊕ m)`. -/
theorem explicitQPlus_mem_psdCone {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hM : mod.M ∈ ProperCone.psdCone (n ⊕ m)) :
    explicitQPlus mod α ∈ ProperCone.psdCone (n ⊕ m) := by
  rw [explicitQPlus]
  refine (ProperCone.psdCone (n ⊕ m)).add_mem hM
    ((ProperCone.psdCone (n ⊕ m)).smul_mem ?_
      (div_nonneg zero_le_one (one_sub_inv_gammaAlpha_sq_pos hα).le))
  rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  intro z
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Finite generator set of `(S, Q)` pairs in `LQBellmanPair n m` for a finite family `F` of
Section 6 models (`line 330`), including `(lqCostMatrix mod γ_α, 0)` and `(S_{±}, Q_{±}),
(S_0, Q_0)`. -/
noncomputable def explicitGenerators (F : Finset (LQModel n m)) (α : ℝ) :
    Finset (LQBellmanPair n m) := by
  classical
  exact F.biUnion fun mod ↦
    {lqModelBellmanPair mod (gammaAlpha α),
      WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α),
      WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α),
      WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)}

/-- Membership characterization for `explicitGenerators F α`. -/
theorem mem_explicitGenerators_iff {F : Finset (LQModel n m)} {α : ℝ}
    {p : LQBellmanPair n m} :
    p ∈ explicitGenerators F α ↔ ∃ mod ∈ F,
      p = lqModelBellmanPair mod (gammaAlpha α) ∨
        p = WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∨
        p = WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) ∨
        p = WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α) := by
  classical
  simp [explicitGenerators]

/-- Compact convex Bellman cone generator set
$\mathcal{Q} := \mathrm{conv}(\mathrm{explicitGenerators}\ F\ \alpha)$ (`line 330`). -/
@[expose] noncomputable def explicitConeQ (F : Finset (LQModel n m)) (α : ℝ) :
    Set (LQBellmanPair n m) :=
  convexHull ℝ (explicitGenerators F α : Set (LQBellmanPair n m))

/-- `explicitConeQ F α` is nonempty whenever `F.Nonempty`. -/
theorem explicitConeQ_nonempty {F : Finset (LQModel n m)} (hF : F.Nonempty) (α : ℝ) :
    (explicitConeQ F α).Nonempty := by
  obtain ⟨mod, hmod⟩ := hF
  refine ⟨lqModelBellmanPair mod (gammaAlpha α), subset_convexHull ℝ _ ?_⟩
  classical
  simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨mod, hmod, Or.inl rfl⟩

/-- `explicitConeQ F α` is compact (`IsCompact`). -/
theorem isCompact_explicitConeQ (F : Finset (LQModel n m)) (α : ℝ) :
    IsCompact (explicitConeQ F α) :=
  (explicitGenerators F α).finite_toSet.isCompact_convexHull ℝ

/-- `explicitConeQ F α` is convex (`Convex ℝ`). -/
theorem convex_explicitConeQ (F : Finset (LQModel n m)) (α : ℝ) :
    Convex ℝ (explicitConeQ F α) :=
  convex_convexHull ℝ _

/-- Every `mod ∈ F` has `lqModelBellmanPair mod (gammaAlpha α) ∈ explicitConeQ F α`. -/
theorem lqModelBellmanPair_mem_explicitConeQ {F : Finset (LQModel n m)}
    {mod : LQModel n m} (hmod : mod ∈ F) (α : ℝ) :
    lqModelBellmanPair mod (gammaAlpha α) ∈ explicitConeQ F α := by
  refine subset_convexHull ℝ _ ?_
  classical
  simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨mod, hmod, Or.inl rfl⟩

end ExplicitMatrices

/-! ### Bellman inequality verification and Section 6 adaptive gain-bound theorem -/

section ExplicitBellmanAndTheorem

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma lqBellmanSingleBackup_explicitPlus_le {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsMAlphaModel α mod)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanSingleBackup (WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α)) Z x u ≤
      ((inner ℝ (explicitSPlus mod α) Z +
        inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : ℝ) :
        EReal) := by
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  rw [lqBellmanSingleBackup_apply]
  refine iSup_le fun ζ ↦ ?_
  obtain ⟨v₀, hv₀⟩ := hmod.2.2 ζ
  refine iInf_le_of_le (pmfFinPure v₀) (EReal.coe_le_coe_iff.mpr ?_)
  change inner ℝ (explicitSPlus mod α) Z +
      inner ℝ (explicitSPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
      pmfFinExpect (pmfFinPure v₀) (fun v ↦ inner ℝ (explicitQPlus mod α)
        (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤ _
  simp only [pmfFinExpect_pmfFinPure]
  rw [inner_explicitSPlus_outerSelf, inner_explicitQPlus_outerSelf, inner_explicitQPlus_outerSelf]
  have hv₀_val : inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v₀)) +
      (1 / (1 - 1 / (gammaAlpha α) ^ 2)) *
        ‖eucMulVec mod.A ζ + eucMulVec mod.B v₀‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
    have hspec := hv₀ ((gammaAlpha α ^ 2 / (gammaAlpha α ^ 2 - 1)) •
      (eucMulVec mod.A ζ + eucMulVec mod.B v₀))
    have hquad := quad_sup_zeta_attained hγ (eucMulVec mod.A ζ + eucMulVec mod.B v₀)
    linarith
  have hζ_bd := quad_sup_zeta_le hγ (eucMulVec mod.A x + eucMulVec mod.B u) ζ
  linarith

private lemma lqBellmanSingleBackup_explicitMinus_le {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod_neg : IsMAlphaModel α (negInputModel mod))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanSingleBackup (WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α)) Z x u ≤
      ((inner ℝ (explicitSMinus mod α) Z +
        inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : ℝ) :
        EReal) := by
  rw [explicitSMinus_eq_explicitSPlus_negInputModel, explicitQMinus]
  exact lqBellmanSingleBackup_explicitPlus_le hα hmod_neg Z x u

private lemma lqBellmanSingleBackup_explicitZero_le {mod : LQModel n m} {α : ℝ}
    (hB : ∀ u : EuclideanSpace ℝ m, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2)
    (he : ∃ e : EuclideanSpace ℝ m,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 e)) <
        (gammaAlpha α) ^ 2 * ‖e‖ ^ 2)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanSingleBackup (WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)) Z x u ≤
      ((inner ℝ (explicitSZero mod α) Z +
        inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : ℝ) :
        EReal) := by
  obtain ⟨e, he_lt⟩ := he
  rw [lqBellmanSingleBackup_apply]
  refine iSup_le fun ζ ↦ ?_
  have hinf_bot : (⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((inner ℝ (explicitSZero mod α) Z +
        inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        pmfFinExpect ν (fun v ↦ inner ℝ (explicitQZero mod α)
          (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal)) = ⊥ := by
    rw [iInf_eq_bot]
    intro b hb
    obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, (B : EReal) < b := by
      cases b with
      | bot => exact absurd hb (by simp)
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
      | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    let c₀ : ℝ := inner ℝ (explicitSZero mod α) Z +
      inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
      (((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A ζ‖ ^ 2
    let c₁ : ℝ := 2 * ((sumPairLp ζ 0).ofLp ⬝ᵥ (mod.M.toMatrix *ᵥ (sumPairLp 0 e).ofLp))
    let c₂ : ℝ := (gammaAlpha α) ^ 2 * ‖e‖ ^ 2 -
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 e))
    have hc₂ : 0 < c₂ := sub_pos.mpr he_lt
    let t : ℝ := max 1 ((2 * |c₀| + 2 * |c₁| + 2 * |B| + 2) / c₂)
    refine ⟨pmfFinPure (t • e), lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hB_eq⟩
    rw [pmfFinExpect_pmfFinPure, inner_explicitQZero_outerSelf mod α hB]
    have hsplit : sumPairLp ζ (t • e) = sumPairLp ζ 0 + t • sumPairLp 0 e := by
      ext i; rcases i with j | k <;> simp
    have hsymm_cross : (sumPairLp 0 e).ofLp ⬝ᵥ (mod.M.toMatrix *ᵥ (sumPairLp ζ 0).ofLp) =
        (sumPairLp ζ 0).ofLp ⬝ᵥ (mod.M.toMatrix *ᵥ (sumPairLp 0 e).ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← mod.M.transpose_toMatrix, Matrix.vecMul_transpose,
        mod.M.transpose_toMatrix, dotProduct_comm]
    have hM_quad : inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (t • e))) =
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
          t * c₁ + t ^ 2 * inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 e)) := by
      rw [hsplit, Matrix.SymmFrobenius.inner_outerSelf_right,
        Matrix.SymmFrobenius.inner_outerSelf_right, Matrix.SymmFrobenius.inner_outerSelf_right]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hsymm_cross]
      dsimp only [c₁]; ring
    have hnorm_te : ‖t • e‖ ^ 2 = t ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hM_quad, hnorm_te]
    have hpoly : inner ℝ (explicitSZero mod α) Z +
        inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        (inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) + t * c₁ +
          t ^ 2 * inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 e)) +
          ((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2) * ‖eucMulVec mod.A ζ‖ ^ 2 -
          (gammaAlpha α) ^ 2 * (t ^ 2 * ‖e‖ ^ 2)) =
        c₀ + t * c₁ - t ^ 2 * c₂ := by
      dsimp only [c₀, c₂]; ring
    rw [hpoly]
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : (2 * |c₀| + 2 * |c₁| + 2 * |B| + 2) / c₂ ≤ t := le_max_right _ _
    have ht_mul : 2 * |c₀| + 2 * |c₁| + 2 * |B| + 2 ≤ t * c₂ := (div_le_iff₀ hc₂).mp ht2
    have ht_sq1 : 2 * |c₀| + 2 * |B| + 2 ≤ t ^ 2 * c₂ - t * (2 * |c₁|) := by
      have hmul := mul_le_mul_of_nonneg_left ht_mul (by linarith : 0 ≤ t)
      have h1 : 1 * (2 * |c₀| + 2 * |B| + 2) ≤ t * (2 * |c₀| + 2 * |B| + 2) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      nlinarith
    have hc0_le : c₀ ≤ |c₀| := le_abs_self c₀
    have hc1_le : t * c₁ ≤ t * |c₁| := mul_le_mul_of_nonneg_left (le_abs_self c₁) (by linarith)
    have hB_le : -|B| ≤ B := neg_abs_le B
    linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg B,
      mul_nonneg (by linarith : 0 ≤ t) (abs_nonneg c₁)]
  exact hinf_bot.trans_le bot_le

/-- **Section 6 generator Bellman inequality (`lines 332–337`)**: for any nonempty finite family
`F` of models satisfying `IsExplicitSection6Model α mod` (`α > 0`), every generator
`q ∈ explicitGenerators F α` (namely `(lqCostMatrix mod γ_α, 0)`, `(S_{+i}, Q_{+i})`,
`(S_{-i}, Q_{-i})`, and `(S_{0i}, Q_{0i})`) satisfies
`lqBellmanSingleBackup q Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`. -/
theorem explicitGenerators_bellmanSingleBackup_le {F : Finset (LQModel n m)} (hF_ne : F.Nonempty)
    {α : ℝ} (hα : 0 < α) (hF : ∀ mod ∈ F, IsExplicitSection6Model α mod)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    ∀ q ∈ (explicitGenerators F α : Set (LQBellmanPair n m)),
      lqBellmanSingleBackup q Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal) := by
  classical
  have hQ_ne := explicitConeQ_nonempty hF_ne α
  have hQ_comp := isCompact_explicitConeQ F α
  intro q hq
  have hq' := Finset.mem_coe.mp hq
  simp only [explicitGenerators, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton] at hq'
  obtain ⟨mod, hmodF, rfl | rfl | rfl | rfl⟩ := hq'
  · have hmod := hF mod hmodF
    have hplus_mem : WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∈
        explicitConeQ F α := by
      refine subset_convexHull ℝ _ ?_
      simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨mod, hmodF, Or.inr (Or.inl rfl)⟩
    have hle_plus : lqBellmanSingleBackup (lqModelBellmanPair mod (gammaAlpha α)) Z x u ≤
        lqBellmanSingleBackup (WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α))
          Z x u := by
      rw [lqBellmanSingleBackup_apply, lqBellmanSingleBackup_apply]
      refine iSup_le fun ζ ↦ le_iSup_of_le ζ (iInf_mono fun ν ↦ EReal.coe_le_coe_iff.mpr ?_)
      simp only [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left,
        pmfFinExpect_const, add_zero]
      have hQpos := explicitQPlus_mem_psdCone hα hmod.2.2.1
      have hnonneg : 0 ≤ pmfFinExpect ν (fun v ↦ inner ℝ (explicitQPlus mod α)
          (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) := by
        rw [← inner_pmfFinExpect_right]
        exact ProperCone.inner_nonneg_of_mem_psdCone hQpos
          (pmfFinExpect_mem_cone (ProperCone.psdCone (n ⊕ m)) ν fun _ _ ↦
            ProperCone.outerSelf_mem_psdCone _)
      change inner ℝ (lqCostMatrix mod (gammaAlpha α)) Z +
          inner ℝ (lqCostMatrix mod (gammaAlpha α))
            (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ≤
        inner ℝ (lqCostMatrix mod (gammaAlpha α)) Z +
          inner ℝ (lqCostMatrix mod (gammaAlpha α))
            (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          pmfFinExpect ν (fun v ↦ inner ℝ (explicitQPlus mod α)
            (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))
      linarith
    exact hle_plus.trans ((lqBellmanSingleBackup_explicitPlus_le hα hmod.1 Z x u).trans
      (EReal.coe_le_coe_iff.mpr (inner_le_lqBellmanVal hQ_comp hplus_mem Z x u)))
  · have hplus_mem : WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∈
        explicitConeQ F α := subset_convexHull ℝ _ (by
      simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨mod, hmodF, Or.inr (Or.inl rfl)⟩)
    exact (lqBellmanSingleBackup_explicitPlus_le hα (hF mod hmodF).1 Z x u).trans
      (EReal.coe_le_coe_iff.mpr (inner_le_lqBellmanVal hQ_comp hplus_mem Z x u))
  · have hminus_mem : WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) ∈
        explicitConeQ F α := subset_convexHull ℝ _ (by
      simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨mod, hmodF, Or.inr (Or.inr (Or.inl rfl))⟩)
    exact (lqBellmanSingleBackup_explicitMinus_le hα (hF mod hmodF).2.1 Z x u).trans
      (EReal.coe_le_coe_iff.mpr (inner_le_lqBellmanVal hQ_comp hminus_mem Z x u))
  · have hzero_mem : WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α) ∈
        explicitConeQ F α := subset_convexHull ℝ _ (by
      simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨mod, hmodF, Or.inr (Or.inr (Or.inr rfl))⟩)
    exact (lqBellmanSingleBackup_explicitZero_le (hF mod hmodF).1.2.1
        (hF mod hmodF).2.2.2 Z x u).trans
      (EReal.coe_le_coe_iff.mpr (inner_le_lqBellmanVal hQ_comp hzero_mem Z x u))

private lemma lqBellmanSingleBackup_explicitPlus_symTwoPoint {mod : LQModel n m} {α : ℝ}
    (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hmod : IsSection6Exploration α mod r)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
      pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦
        inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
      inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  rw [pmfFinExpect_symTwoPointPMF, smul_eq_mul, smul_eq_mul, inner_explicitSPlus_outerSelf,
    inner_explicitQPlus_outerSelf, inner_explicitQPlus_outerSelf, inner_explicitQPlus_outerSelf,
    hmod.2.1 ζ (r ζ), hmod.2.1 ζ (-r ζ)]
  have hBneg : eucMulVec mod.B (-r ζ) = -(eucMulVec mod.B (r ζ)) := by
    ext i; simp [eucMulVec_apply]
  rw [hBneg, ← sub_eq_add_neg]
  have hpar := parallelogram_law_with_norm ℝ (eucMulVec mod.A ζ) (eucMulVec mod.B (r ζ))
  rw [hmod.1.1.2.1 (r ζ)] at hpar
  have havg : (1 / 2 : ℝ) * ((1 / (1 - 1 / (gammaAlpha α) ^ 2)) *
        ‖eucMulVec mod.A ζ + eucMulVec mod.B (r ζ)‖ ^ 2) +
      (1 / 2 : ℝ) * ((1 / (1 - 1 / (gammaAlpha α) ^ 2)) *
        ‖eucMulVec mod.A ζ - eucMulVec mod.B (r ζ)‖ ^ 2) =
      (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * (‖eucMulVec mod.A ζ‖ ^ 2 + ‖r ζ‖ ^ 2) := by
    linear_combination (1 / 2 : ℝ) * (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * hpar
  have hζ_dom := (hmod.2.2 ζ).1
  have hζ_quad := quad_sup_zeta_le hγ (eucMulVec mod.A x + eucMulVec mod.B u) ζ
  linarith

private lemma lqBellmanSingleBackup_explicitMinus_symTwoPoint {mod : LQModel n m} {α : ℝ}
    (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hmod : IsSection6Exploration α mod r)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
      pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦
        inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
      inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
  have hmod_neg : IsSection6Exploration α (negInputModel mod) r := by
    refine ⟨⟨hmod.1.2.1, ?_, hmod.1.2.2.1, hmod.1.2.2.2⟩, hmod.2.1, hmod.2.2⟩
    have heq : negInputModel (negInputModel mod) = mod := by
      cases mod; simp [negInputModel]
    rw [heq]; exact hmod.1.1
  rw [explicitSMinus_eq_explicitSPlus_negInputModel, explicitQMinus]
  exact lqBellmanSingleBackup_explicitPlus_symTwoPoint hα hmod_neg x u ζ

private lemma lqBellmanSingleBackup_explicitZero_symTwoPoint {mod : LQModel n m} {α : ℝ}
    (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hmod : IsSection6Exploration α mod r)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
      pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦
        inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
      inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  rw [pmfFinExpect_symTwoPointPMF, smul_eq_mul, smul_eq_mul,
    inner_explicitSZero_outerSelf mod α hmod.1.1.2.1,
    inner_explicitQZero_outerSelf mod α hmod.1.1.2.1,
    inner_explicitQZero_outerSelf mod α hmod.1.1.2.1,
    inner_explicitQZero_outerSelf mod α hmod.1.1.2.1,
    hmod.2.1 ζ (r ζ), hmod.2.1 ζ (-r ζ), norm_neg]
  have hζ_dom := (hmod.2.2 ζ).2
  have hζ_quad := quad_sup_zeta_le hγ (eucMulVec mod.A x) ζ
  have hcoeff_le : (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A x‖ ^ 2 ≤
      (((gammaAlpha α) ^ 2 + 1) / (1 - 1 / (gammaAlpha α) ^ 2)) * ‖eucMulVec mod.A x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _))
        (one_sub_inv_gammaAlpha_sq_pos hα).le)
      (sq_nonneg _)
  linarith

/-- **One-step symmetric two-point exploration contraction on `explicitConeQ F α`**: for any
nonempty finite family `F` satisfying `IsSection6Exploration α mod r`, the randomized two-point
action distribution `symTwoPointPMF (r ζ)` achieves
`lqBellmanDistVal (explicitConeQ F α) (Z + outerSelf (sumTripleLp x u ζ)) ζ (symTwoPointPMF (r ζ)) ≤
lqBellmanVal (explicitConeQ F α) Z x u` for all `Z`, `x`, `u`, and `ζ`. -/
theorem explicitConeQ_distVal_symTwoPoint_le {F : Finset (LQModel n m)} (hF_ne : F.Nonempty)
    {α : ℝ} (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hF : ∀ mod ∈ F, IsSection6Exploration α mod r)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    lqBellmanDistVal (explicitConeQ F α)
      (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ (symTwoPointPMF (r ζ)) ≤
      lqBellmanVal (explicitConeQ F α) Z x u := by
  classical
  have hQ_ne := explicitConeQ_nonempty hF_ne α
  have hQ_comp := isCompact_explicitConeQ F α
  rw [lqBellmanDistVal_apply]
  refine csSup_le (hQ_ne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hsub : p ∈ {q : LQBellmanPair n m |
      inner ℝ q.fst (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        pmfFinExpect (symTwoPointPMF (r ζ))
          (fun v ↦ inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
        lqBellmanVal (explicitConeQ F α) Z x u} := by
    refine convexHull_min ?_ ?_ hp
    · intro g hg
      have hg' := Finset.mem_coe.mp hg
      simp only [explicitGenerators, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton] at hg'
      obtain ⟨mod, hmodF, rfl | rfl | rfl | rfl⟩ := hg'
      · simp only [Set.mem_ofPred_eq, fst_lqModelBellmanPair, snd_lqModelBellmanPair,
          inner_zero_left, pmfFinExpect_const, add_zero, inner_add_right]
        have hplus_mem : WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∈
            explicitConeQ F α := subset_convexHull ℝ _ (by
          simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨mod, hmodF, Or.inr (Or.inl rfl)⟩)
        have hQpos := explicitQPlus_mem_psdCone hα (hF mod hmodF).1.2.2.1
        have hnonneg : 0 ≤ pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦
            inner ℝ (explicitQPlus mod α)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) := by
          rw [← inner_pmfFinExpect_right]
          exact ProperCone.inner_nonneg_of_mem_psdCone hQpos
            (pmfFinExpect_mem_cone (ProperCone.psdCone (n ⊕ m)) _ fun _ _ ↦
              ProperCone.outerSelf_mem_psdCone _)
        have hstep := lqBellmanSingleBackup_explicitPlus_symTwoPoint hα (hF mod hmodF) x u ζ
        have hval := inner_le_lqBellmanVal hQ_comp hplus_mem Z x u
        change inner ℝ (explicitSPlus mod α) Z +
            inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal (explicitConeQ F α) Z x u at hval
        change inner ℝ (explicitSPlus mod α) Z +
            inner ℝ (explicitSPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ≤
          lqBellmanVal (explicitConeQ F α) Z x u
        linarith
      · simp only [Set.mem_ofPred_eq, inner_add_right]
        have hplus_mem : WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∈
            explicitConeQ F α := subset_convexHull ℝ _ (by
          simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨mod, hmodF, Or.inr (Or.inl rfl)⟩)
        have hstep := lqBellmanSingleBackup_explicitPlus_symTwoPoint hα (hF mod hmodF) x u ζ
        have hval := inner_le_lqBellmanVal hQ_comp hplus_mem Z x u
        change inner ℝ (explicitSPlus mod α) Z +
            inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal (explicitConeQ F α) Z x u at hval
        change inner ℝ (explicitSPlus mod α) Z +
            inner ℝ (explicitSPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦ inner ℝ (explicitQPlus mod α)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
          lqBellmanVal (explicitConeQ F α) Z x u
        linarith
      · simp only [Set.mem_ofPred_eq, inner_add_right]
        have hminus_mem : WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) ∈
            explicitConeQ F α := subset_convexHull ℝ _ (by
          simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨mod, hmodF, Or.inr (Or.inr (Or.inl rfl))⟩)
        have hstep := lqBellmanSingleBackup_explicitMinus_symTwoPoint hα (hF mod hmodF) x u ζ
        have hval := inner_le_lqBellmanVal hQ_comp hminus_mem Z x u
        change inner ℝ (explicitSMinus mod α) Z +
            inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal (explicitConeQ F α) Z x u at hval
        change inner ℝ (explicitSMinus mod α) Z +
            inner ℝ (explicitSMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦ inner ℝ (explicitQMinus mod α)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
          lqBellmanVal (explicitConeQ F α) Z x u
        linarith
      · simp only [Set.mem_ofPred_eq, inner_add_right]
        have hzero_mem : WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α) ∈
            explicitConeQ F α := subset_convexHull ℝ _ (by
          simp only [explicitGenerators, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨mod, hmodF, Or.inr (Or.inr (Or.inr rfl))⟩)
        have hstep := lqBellmanSingleBackup_explicitZero_symTwoPoint hα (hF mod hmodF) x u ζ
        have hval := inner_le_lqBellmanVal hQ_comp hzero_mem Z x u
        change inner ℝ (explicitSZero mod α) Z +
            inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal (explicitConeQ F α) Z x u at hval
        change inner ℝ (explicitSZero mod α) Z +
            inner ℝ (explicitSZero mod α) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect (symTwoPointPMF (r ζ)) (fun v ↦ inner ℝ (explicitQZero mod α)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) ≤
          lqBellmanVal (explicitConeQ F α) Z x u
        linarith
    · intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
        WithLp.smul_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        pmfFinExpect_symTwoPointPMF, smul_eq_mul] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha hs
      have h2 := mul_le_mul_of_nonneg_left hb ht
      have hcomb : s * inner ℝ (WithLp.fst a)
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          t * inner ℝ (WithLp.fst b)
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          (1 / 2 * (s * inner ℝ (WithLp.snd a)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (r ζ))) +
            t * inner ℝ (WithLp.snd b)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (r ζ)))) +
           1 / 2 * (s * inner ℝ (WithLp.snd a)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (-r ζ))) +
            t * inner ℝ (WithLp.snd b)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (-r ζ))))) =
          s * (inner ℝ (WithLp.fst a)
              (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            (1 / 2 * inner ℝ (WithLp.snd a)
                (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (r ζ))) +
             1 / 2 * inner ℝ (WithLp.snd a)
                (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (-r ζ))))) +
          t * (inner ℝ (WithLp.fst b)
              (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            (1 / 2 * inner ℝ (WithLp.snd b)
                (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (r ζ))) +
             1 / 2 * inner ℝ (WithLp.snd b)
                (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ (-r ζ))))) := by ring
      rw [hcomb]
      calc _ ≤ s * lqBellmanVal (explicitConeQ F α) Z x u +
              t * lqBellmanVal (explicitConeQ F α) Z x u := add_le_add h1 h2
        _ = (s + t) * lqBellmanVal (explicitConeQ F α) Z x u := by ring
        _ = lqBellmanVal (explicitConeQ F α) Z x u := by rw [hst, one_mul]
  exact hsub

/-- **Section 6 Bellman step inequality (`line 338`)**: for any `α > 0` and any nonempty finite
family `F` satisfying `IsSection6Exploration α mod r`, `explicitConeQ F α` satisfies
`lqBellmanStep (explicitConeQ F α) Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`. -/
theorem explicitConeQ_bellmanStep_le {F : Finset (LQModel n m)} (hF_ne : F.Nonempty)
    {α : ℝ} (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hF : ∀ mod ∈ F, IsSection6Exploration α mod r)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanStep (explicitConeQ F α) Z x u ≤
      (lqBellmanVal (explicitConeQ F α) Z x u : EReal) := by
  rw [lqBellmanStep_apply]
  refine iSup_le fun ζ ↦ ?_
  exact iInf_le_of_le (symTwoPointPMF (r ζ))
    (EReal.coe_le_coe_iff.mpr (explicitConeQ_distVal_symTwoPoint_le hF_ne hα hF Z x u ζ))

/-- **Section 6 dual Bellman inequality (`\eqref{eqn:BellmanQ}`, `line 338`)**: for any `α > 0`
and any nonempty finite family `F` satisfying `IsSection6Exploration α mod r`, `explicitConeQ F α`
satisfies
`lqBellmanRHS (explicitConeQ F α) Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`. -/
theorem explicitConeQ_bellmanRHS_le {F : Finset (LQModel n m)} (hF_ne : F.Nonempty)
    {α : ℝ} (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hF : ∀ mod ∈ F, IsSection6Exploration α mod r)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanRHS (explicitConeQ F α) Z x u ≤
      (lqBellmanVal (explicitConeQ F α) Z x u : EReal) := by
  rw [← lqBellmanStep_eq_lqBellmanRHS (explicitConeQ_nonempty hF_ne α)
    (isCompact_explicitConeQ F α) (convex_explicitConeQ F α)]
  exact explicitConeQ_bellmanStep_le hF_ne hα hF Z x u

/-- **Main Theorem of Section 6 (`lines 318–320`)**: for any `α > 0` and any nonempty finite
uncertainty set `F` of models satisfying `IsSection6Exploration α mod r`, the randomized symmetric
two-point exploration policy `μ t xs := if t = 0 then pmfFinPure 0 else
symTwoPointPMF (r (xs (Fin.last t)))` satisfies the one-step Bellman contraction
`explicitConeQ_distVal_symTwoPoint_le` at every stage and achieves the exact `γ_α^2` gain bound
`lqGainBound mod μ w (gammaAlpha α) T` (`lqAccumCost mod μ w T ≤ (gammaAlpha α)^2 *
∑ t ∈ Finset.range T, ‖w t‖^2`) for all `mod ∈ F`, all disturbances `w`, and all horizons `T`. -/
theorem exists_explicitSection6_control_law {F : Finset (LQModel n m)} (hF_ne : F.Nonempty)
    {α : ℝ} (hα : 0 < α) {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (hF : ∀ mod ∈ F, IsSection6Exploration α mod r) :
    ∃ μ : LQFinitelySupportedLaw n m,
      (∀ (t : ℕ) (xs : Fin (t + 2) → EuclideanSpace ℝ n) (Z x u),
        lqBellmanDistVal (explicitConeQ F α)
          (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (xs (Fin.last (t + 1)))))
          (xs (Fin.last (t + 1))) (μ (t + 1) xs) ≤
          lqBellmanVal (explicitConeQ F α) Z x u) ∧
      ∀ mod ∈ F, ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
        lqGainBound mod μ w (gammaAlpha α) T := by
  let μ : LQFinitelySupportedLaw n m := fun t xs ↦
    if t = 0 then pmfFinPure 0 else symTwoPointPMF (r (xs (Fin.last t)))
  refine ⟨μ, fun t xs Z x u ↦ ?_, fun mod hmod w T ↦ ?_⟩
  · have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [μ, hne, ↓reduceIte]
    exact explicitConeQ_distVal_symTwoPoint_le hF_ne hα hF Z x u (xs (Fin.last (t + 1)))
  · let Φ : ℕ → ℝ := fun t ↦
      inner ℝ (explicitSPlus mod α) (lqHistoryZ mod μ w t) +
        pmfFinExpect (lqTrajPMF mod μ w t) (fun τ ↦
          inner ℝ (explicitQPlus mod α)
            (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)))
    have hΦ0 : Φ 0 = 0 := by
      dsimp only [Φ]
      rw [lqHistoryZ_zero, inner_zero_right, zero_add, lqTrajPMF_zero, pmfFinExpect_map]
      have hμ0 : μ 0 (fun _ ↦ 0) = pmfFinPure 0 := by simp [μ]
      rw [hμ0, pmfFinExpect_pmfFinPure]
      simp [sumPairLp_zero, Matrix.SymmFrobenius.outerSelf_zero]
    have hΦ_step : ∀ t : ℕ, Φ (t + 1) ≤ Φ t := by
      intro t
      dsimp only [Φ]
      rw [lqHistoryZ_succ, inner_add_right, lqStepMoment_eq_pmfFinExpect_prev,
        inner_pmfFinExpect_right, lqTrajPMF_succ, pmfFinExpect_bind]
      have hinner_map : ∀ τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m,
          let xNext := eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t
          let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) xNext
          pmfFinExpect (pmfFinMap (fun uNext ↦
              Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ (xNext, uNext))
              (μ (t + 1) xHist))
            (fun τ' ↦ inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf
              (sumPairLp (τ' (Fin.last (t + 1))).1 (τ' (Fin.last (t + 1))).2))) =
            pmfFinExpect (symTwoPointPMF (r xNext)) (fun v ↦
              inner ℝ (explicitQPlus mod α)
                (Matrix.SymmFrobenius.outerSelf (sumPairLp xNext v))) := by
        intro τ
        dsimp only
        rw [pmfFinExpect_map]
        have hμ_succ : μ (t + 1)
            (Fin.snoc (fun i ↦ (τ i).1)
              (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t)) =
            symTwoPointPMF (r (eucMulVec mod.A (τ (Fin.last t)).1 +
              eucMulVec mod.B (τ (Fin.last t)).2 + w t)) := by
          simp [μ, Fin.snoc_last]
        rw [hμ_succ]
        simp only [Fin.snoc_last]
      simp_rw [hinner_map]
      rw [add_assoc, ← pmfFinExpect_add]
      refine add_le_add (le_rfl) ?_
      rw [pmfFinExpect_def, pmfFinExpect_def]
      refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact lqBellmanSingleBackup_explicitPlus_symTwoPoint hα (hF mod hmod)
        (τ (Fin.last t)).1 (τ (Fin.last t)).2 _
    have hΦ_le : Φ T ≤ 0 := by
      induction T with
      | zero => exact hΦ0.le
      | succ t ih => exact (hΦ_step t).trans ih
    have hQpos := explicitQPlus_mem_psdCone hα (hF mod hmod).1.2.2.1
    have htail_nonneg : 0 ≤ pmfFinExpect (lqTrajPMF mod μ w T) (fun τ ↦
        inner ℝ (explicitQPlus mod α)
          (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last T)).1 (τ (Fin.last T)).2))) := by
      rw [← inner_pmfFinExpect_right]
      exact ProperCone.inner_nonneg_of_mem_psdCone hQpos
        (pmfFinExpect_mem_cone (ProperCone.psdCone (n ⊕ m)) _ fun _ _ ↦
          ProperCone.outerSelf_mem_psdCone _)
    rw [lqGainBound_iff_inner_lqCostMatrix_nonpos]
    change inner ℝ (explicitSPlus mod α) (lqHistoryZ mod μ w T) ≤ 0
    dsimp only [Φ] at hΦ_le
    linarith

/-! ### Concrete non-degenerate intended-domain witness for Section 6 -/

/-- Non-degenerate `Fin 1` Section 6 model with `A = a • I`, `B = I`, `M = (1 / 4) • I`. -/
noncomputable def witnessSection6Model (a : ℝ) : LQModel (Fin 1) (Fin 1) where
  A := a • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  B := 1
  M := (1 / 4 : ℝ) •
    (Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
      Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0))

/-- Non-degenerate `Fin 1` Section 6 model at `α = 3` with `A = a • I`, `B = I`, `M = (1 / 20) • I`,
used to demonstrate that deterministic `r = 0` fails for `a = ±1 / 2` while symmetric two-point
exploration `r(ζ) = (3 / 4) • ζ` succeeds. -/
noncomputable def witnessSection6ModelThree (a : ℝ) : LQModel (Fin 1) (Fin 1) where
  A := a • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  B := 1
  M := (1 / 20 : ℝ) •
    (Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
      Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0))

private lemma witnessSection6Model_ok {a : ℝ} (ha : |a| ≤ 1) :
    IsExplicitSection6Model 1 (witnessSection6Model a) := by
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [abs_nonneg a, abs_le.mp ha]
  have hM_eval : ∀ (x u : EuclideanSpace ℝ (Fin 1)),
      inner ℝ (witnessSection6Model a).M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (1 / 4 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
    intro x u
    simp only [witnessSection6Model, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
      EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  have hA_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      eucMulVec (witnessSection6Model a).A x = a • x := by
    intro x; ext i; fin_cases i
    simp [witnessSection6Model, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hB_eval : ∀ u : EuclideanSpace ℝ (Fin 1),
      eucMulVec (witnessSection6Model a).B u = u := by
    intro u; ext i; fin_cases i
    simp [witnessSection6Model, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hMα : IsMAlphaModel 1 (witnessSection6Model a) := by
    refine ⟨fun x ↦ ?_, fun u ↦ by rw [hB_eval], fun x ↦ ?_⟩
    · rw [hA_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_pow, one_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) ha_sq
    · refine ⟨(-(a / 2 : ℝ)) • x, fun ζ ↦ ?_⟩
      have hζ := quad_sup_zeta_le (one_lt_gammaAlpha zero_lt_one)
        (eucMulVec (witnessSection6Model a).A x +
          eucMulVec (witnessSection6Model a).B ((-(a / 2 : ℝ)) • x)) ζ
      have hlin : eucMulVec (witnessSection6Model a).A x +
          eucMulVec (witnessSection6Model a).B ((-(a / 2 : ℝ)) • x) = (a / 2 : ℝ) • x := by
        rw [hA_eval, hB_eval]; module
      have hγ1 : gammaAlpha 1 = 1 + Real.sqrt 2 := by rw [gammaAlpha_def]; norm_num
      have hsqrt2 : Real.sqrt 2 < 2 := by
        have h4 : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at h4
      have hinv : 1 / (1 - 1 / (gammaAlpha 1) ^ 2) = (1 + Real.sqrt 2) / 2 := by
        rw [one_sub_inv_gammaAlpha_sq zero_lt_one, hγ1]; field_simp
      rw [hM_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hnorm_lin : ‖eucMulVec (witnessSection6Model a).A x +
          eucMulVec (witnessSection6Model a).B ((-(a / 2 : ℝ)) • x)‖ ^ 2 =
          (a / 2) ^ 2 * ‖x‖ ^ 2 := by
        rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hnorm_lin, hinv] at hζ
      have hcoeff : (1 / 4 : ℝ) * (1 + (a / 2) ^ 2) +
          ((1 + Real.sqrt 2) / 2) * (a / 2) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg a]
      nlinarith [sq_nonneg ‖x‖]
  have hMpos : (witnessSection6Model a).M ∈ ProperCone.psdCone (Fin 1 ⊕ Fin 1) := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
    intro w
    let wx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ w.ofLp (.inl i)
    let wu : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ w.ofLp (.inr i)
    have hw : sumPairLp wx wu = w := by ext c; rcases c with i | j <;> simp [wx, wu]
    rw [← hw, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← Matrix.SymmFrobenius.inner_outerSelf_right, hM_eval]
    positivity
  have he_lt : inner ℝ (witnessSection6Model a).M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) !₂[1])) <
      (gammaAlpha 1) ^ 2 * ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
    rw [hM_eval]
    have h1 : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hγ : 1 < gammaAlpha 1 := one_lt_gammaAlpha zero_lt_one
    rw [h1]; norm_num; nlinarith
  exact ⟨hMα,
    isMAlphaModel_negInputModel_of_even hMα fun x u ↦ by rw [hM_eval, hM_eval, norm_neg],
    hMpos, !₂[1], he_lt⟩

private lemma witnessSection6ModelThree_ok {a : ℝ} (ha : |a| ≤ 1 / 2) :
    IsSection6Exploration 3 (witnessSection6ModelThree a)
      (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ (3 / 4 : ℝ) • ζ) := by
  have ha_sq : a ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg a, abs_le.mp ha]
  have ha3_sq : a ^ 2 ≤ 3 ^ 2 := by linarith
  have hM_eval : ∀ (x u : EuclideanSpace ℝ (Fin 1)),
      inner ℝ (witnessSection6ModelThree a).M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (1 / 20 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2) := by
    intro x u
    simp only [witnessSection6ModelThree, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
      EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  have hA_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      eucMulVec (witnessSection6ModelThree a).A x = a • x := by
    intro x; ext i; fin_cases i
    simp [witnessSection6ModelThree, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hB_eval : ∀ u : EuclideanSpace ℝ (Fin 1),
      eucMulVec (witnessSection6ModelThree a).B u = u := by
    intro u; ext i; fin_cases i
    simp [witnessSection6ModelThree, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hγ3 : gammaAlpha 3 = 3 + Real.sqrt 10 := by rw [gammaAlpha_def]; norm_num
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt10_gt : 3 < Real.sqrt 10 := by
    have h9 : Real.sqrt (3 ^ 2) < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h9
  have hsqrt10_lt : Real.sqrt 10 < 16 / 5 := by
    have h16 : Real.sqrt 10 < Real.sqrt ((16 / 5 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h16
  have hinv : 1 / (1 - 1 / (gammaAlpha 3) ^ 2) = (3 + Real.sqrt 10) / 6 := by
    rw [one_sub_inv_gammaAlpha_sq (by norm_num), hγ3]; field_simp; ring
  have hMα : IsMAlphaModel 3 (witnessSection6ModelThree a) := by
    refine ⟨fun x ↦ ?_, fun u ↦ by rw [hB_eval], fun x ↦ ?_⟩
    · rw [hA_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right ha3_sq (sq_nonneg _)
    · refine ⟨(-(a / 2 : ℝ)) • x, fun ζ ↦ ?_⟩
      have hζ := quad_sup_zeta_le (one_lt_gammaAlpha (by norm_num : (0 : ℝ) < 3))
        (eucMulVec (witnessSection6ModelThree a).A x +
          eucMulVec (witnessSection6ModelThree a).B ((-(a / 2 : ℝ)) • x)) ζ
      have hlin : eucMulVec (witnessSection6ModelThree a).A x +
          eucMulVec (witnessSection6ModelThree a).B ((-(a / 2 : ℝ)) • x) = (a / 2 : ℝ) • x := by
        rw [hA_eval, hB_eval]; module
      rw [hM_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hnorm_lin : ‖eucMulVec (witnessSection6ModelThree a).A x +
          eucMulVec (witnessSection6ModelThree a).B ((-(a / 2 : ℝ)) • x)‖ ^ 2 =
          (a / 2) ^ 2 * ‖x‖ ^ 2 := by
        rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hnorm_lin, hinv] at hζ
      have hcoeff : (1 / 20 : ℝ) * (1 + (a / 2) ^ 2) +
          ((3 + Real.sqrt 10) / 6) * (a / 2) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg a]
      nlinarith [sq_nonneg ‖x‖]
  have hMpos : (witnessSection6ModelThree a).M ∈ ProperCone.psdCone (Fin 1 ⊕ Fin 1) := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
    intro w
    let wx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ w.ofLp (.inl i)
    let wu : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ w.ofLp (.inr i)
    have hw : sumPairLp wx wu = w := by ext c; rcases c with i | j <;> simp [wx, wu]
    rw [← hw, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← Matrix.SymmFrobenius.inner_outerSelf_right, hM_eval]
    positivity
  have he_lt : inner ℝ (witnessSection6ModelThree a).M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) !₂[1])) <
      (gammaAlpha 3) ^ 2 * ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
    rw [hM_eval]
    have h1 : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hγ : 1 < gammaAlpha 3 := one_lt_gammaAlpha (by norm_num)
    rw [h1]; norm_num; nlinarith
  have hM_diag : ∀ (x u : EuclideanSpace ℝ (Fin 1)),
      inner ℝ (witnessSection6ModelThree a).M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        inner ℝ (witnessSection6ModelThree a).M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) +
          inner ℝ (witnessSection6ModelThree a).M
            (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 u)) := by
    intro x u
    rw [hM_eval, hM_eval, hM_eval]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add]
    ring
  refine ⟨⟨hMα,
    isMAlphaModel_negInputModel_of_even hMα fun x u ↦ by rw [hM_eval, hM_eval, norm_neg],
    hMpos, !₂[1], he_lt⟩, hM_diag, fun ζ ↦ ?_⟩
  dsimp only
  rw [hM_eval, hM_eval, hM_eval, hA_eval, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    zero_add]
  have hγ3_sq : (gammaAlpha 3) ^ 2 = 19 + 6 * Real.sqrt 10 := by
    rw [hγ3]; calc (3 + Real.sqrt 10) ^ 2 = 9 + 6 * Real.sqrt 10 + Real.sqrt 10 ^ 2 := by ring
      _ = 19 + 6 * Real.sqrt 10 := by rw [hsq10]; ring
  have hratio : ((gammaAlpha 3) ^ 2 + 1) / (1 - 1 / (gammaAlpha 3) ^ 2) =
      20 + (19 / 3 : ℝ) * Real.sqrt 10 := by
    rw [div_eq_mul_one_div, hinv, hγ3_sq]
    calc (19 + 6 * Real.sqrt 10 + 1) * ((3 + Real.sqrt 10) / 6)
      _ = (60 + 38 * Real.sqrt 10 + 6 * Real.sqrt 10 ^ 2) / 6 := by ring
      _ = (120 + 38 * Real.sqrt 10) / 6 := by rw [hsq10]; ring
      _ = 20 + (19 / 3 : ℝ) * Real.sqrt 10 := by ring
  rw [hinv, hratio, hγ3_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : (1 / 20 : ℝ) * (1 + (3 / 4) ^ 2) +
        ((3 + Real.sqrt 10) / 6) * (a ^ 2 + (3 / 4) ^ 2) ≤ 1 := by
      nlinarith
    nlinarith [sq_nonneg ‖ζ‖]
  · have hc2 : (1 / 20 : ℝ) * (1 + (3 / 4) ^ 2) +
        (20 + (19 / 3 : ℝ) * Real.sqrt 10) * a ^ 2 -
        (19 + 6 * Real.sqrt 10) * (3 / 4) ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [sq_nonneg ‖ζ‖]

private lemma witnessSection6ModelThree_zero_fails :
    ¬ IsSection6Exploration 3 (witnessSection6ModelThree (1 / 2 : ℝ)) (fun _ ↦ 0) := by
  rintro ⟨_, _, hζ⟩
  have h1 := (hζ (!₂[1] : EuclideanSpace ℝ (Fin 1))).2
  dsimp only at h1
  have hM_eval : inner ℝ (witnessSection6ModelThree (1 / 2 : ℝ)).M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0)) =
      1 / 20 := by
    simp only [witnessSection6ModelThree, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
      WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero]
    ring
  have hM_zero : inner ℝ (witnessSection6ModelThree (1 / 2 : ℝ)).M
      (Matrix.SymmFrobenius.outerSelf
        (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)))) = 0 := by
    simp [sumPairLp_zero, Matrix.SymmFrobenius.outerSelf_zero]
  have hA_eval : eucMulVec (witnessSection6ModelThree (1 / 2 : ℝ)).A
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) =
      (1 / 2 : ℝ) • (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
    ext i; fin_cases i
    simp [witnessSection6ModelThree, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hnorm1 : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hγ3 : gammaAlpha 3 = 3 + Real.sqrt 10 := by rw [gammaAlpha_def]; norm_num
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt10_gt : 3 < Real.sqrt 10 := by
    have h9 : Real.sqrt (3 ^ 2) < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h9
  have hinv : 1 / (1 - 1 / (gammaAlpha 3) ^ 2) = (3 + Real.sqrt 10) / 6 := by
    rw [one_sub_inv_gammaAlpha_sq (by norm_num), hγ3]; field_simp; ring
  have hγ3_sq : (gammaAlpha 3) ^ 2 = 19 + 6 * Real.sqrt 10 := by
    rw [hγ3]; calc (3 + Real.sqrt 10) ^ 2 = 9 + 6 * Real.sqrt 10 + Real.sqrt 10 ^ 2 := by ring
      _ = 19 + 6 * Real.sqrt 10 := by rw [hsq10]; ring
  have hratio : ((gammaAlpha 3) ^ 2 + 1) / (1 - 1 / (gammaAlpha 3) ^ 2) =
      20 + (19 / 3 : ℝ) * Real.sqrt 10 := by
    rw [div_eq_mul_one_div, hinv, hγ3_sq]
    calc (19 + 6 * Real.sqrt 10 + 1) * ((3 + Real.sqrt 10) / 6)
      _ = (60 + 38 * Real.sqrt 10 + 6 * Real.sqrt 10 ^ 2) / 6 := by ring
      _ = (120 + 38 * Real.sqrt 10) / 6 := by rw [hsq10]; ring
      _ = 20 + (19 / 3 : ℝ) * Real.sqrt 10 := by ring
  rw [hM_eval, hA_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1, hratio] at h1
  simp only [neg_zero, hM_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, sub_zero] at h1
  nlinarith

/-- **Concrete intended-domain witness for Section 6**: exhibits a two-model family `{m₁, m₂}`
on `Fin 1` at `α = 3` (`γ_3 = 3 + √10`, `A = ±(1 / 2) I`, `B = I`, `M = (1 / 20) I`) with
`m₁ ≠ m₂`, proving that deterministic `r = 0` fails on `m₁` while symmetric two-point exploration
`r(ζ) = (3 / 4) • ζ` satisfies `IsSection6Exploration 3 mod r` for both models, verifying
`explicitConeQ_bellmanRHS_le`, and exhibiting a randomized causal control law
`μ : LQFinitelySupportedLaw (Fin 1) (Fin 1)` achieving the exact `(gammaAlpha 3)^2` gain bound
simultaneously for all models in `F`, all disturbances `w`, and all horizons `T`. -/
theorem witnessSection6_exists :
    ∃ (F : Finset (LQModel (Fin 1) (Fin 1)))
      (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      F.Nonempty ∧
      (∃ m₁ ∈ F, ∃ m₂ ∈ F, m₁ ≠ m₂ ∧ ¬ IsSection6Exploration 3 m₁ (fun _ ↦ 0)) ∧
      (∀ mod ∈ F, IsSection6Exploration 3 mod r) ∧
      (∀ Z x u, lqBellmanRHS (explicitConeQ F 3) Z x u ≤
        (lqBellmanVal (explicitConeQ F 3) Z x u : EReal)) ∧
      ∃ μ : LQFinitelySupportedLaw (Fin 1) (Fin 1),
        ∀ mod ∈ F, ∀ (w : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
          lqGainBound mod μ w (gammaAlpha 3) T := by
  classical
  let m₁ := witnessSection6ModelThree (1 / 2 : ℝ)
  let m₂ := witnessSection6ModelThree (-(1 / 2 : ℝ))
  let F : Finset (LQModel (Fin 1) (Fin 1)) := insert m₁ {m₂}
  let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ζ ↦ (3 / 4 : ℝ) • ζ
  have hne12 : m₁ ≠ m₂ := fun h ↦ by
    have ha := congrArg (fun mod : LQModel (Fin 1) (Fin 1) ↦ mod.A 0 0) h
    norm_num [m₁, m₂, witnessSection6ModelThree] at ha
  have hF_all : ∀ mod ∈ F, IsSection6Exploration 3 mod r := by
    intro mod hmod
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmod
    rcases hmod with rfl | rfl
    · exact witnessSection6ModelThree_ok (by norm_num)
    · exact witnessSection6ModelThree_ok (by norm_num)
  obtain ⟨μ, _, hgain⟩ := exists_explicitSection6_control_law ⟨m₁, by simp [F]⟩ (by norm_num) hF_all
  exact ⟨F, r, ⟨m₁, by simp [F]⟩,
    ⟨m₁, by simp [F], m₂, by simp [F], hne12, witnessSection6ModelThree_zero_fails⟩,
    hF_all, explicitConeQ_bellmanRHS_le ⟨m₁, by simp [F]⟩ (by norm_num) hF_all, ⟨μ, hgain⟩⟩

/-- **Counterexample to omitting `(S_{-i}, Q_{-i})` (`25cdcArxiv.tex`, `lines 330–334`)**: for the
genuine Section 6 model `mod = witnessSection6Model 1` (`α = 1`, `IsExplicitSection6Model 1 mod`),
if `Q_omit = convexHull ℝ {(lqCostMatrix mod γ_1, 0), (S_{+1}, Q_{+1}), (S_{01}, Q_{01})}` omits
`(S_{-1}, Q_{-1})`, then at `(Z, x, u) = (0, !₂[1], !₂[-1])` the left-hand side
`lqBellmanVal Q_omit 0 !₂[1] !₂[-1]` equals `3 / 2 + √2`, which is strictly smaller than the
`j = -1` term `|(x, u)|^2_{Q_{-1}} = 5 / 2 + 2 * √2` appearing in `line 334`. -/
theorem counterexample_section6_omitted_minus_generator :
    let mod := witnessSection6Model 1
    let Qomit : Set (LQBellmanPair (Fin 1) (Fin 1)) :=
      convexHull ℝ {lqModelBellmanPair mod (gammaAlpha 1),
        WithLp.toLp 2 (explicitSPlus mod 1, explicitQPlus mod 1),
        WithLp.toLp 2 (explicitSZero mod 1, explicitQZero mod 1)}
    let x : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let u : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    IsExplicitSection6Model 1 mod ∧
      lqBellmanVal Qomit 0 x u = 3 / 2 + Real.sqrt 2 ∧
      lqBellmanVal Qomit 0 x u <
        inner ℝ (explicitQMinus mod 1) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
  classical
  intro mod Qomit x u
  have hmod_ok : IsExplicitSection6Model 1 mod := witnessSection6Model_ok (by norm_num)
  have hx_norm : ‖x‖ ^ 2 = 1 := by simp [x, EuclideanSpace.real_norm_sq_eq]
  have hu_norm : ‖u‖ ^ 2 = 1 := by simp [u, EuclideanSpace.real_norm_sq_eq]
  have hAx : eucMulVec mod.A x = x := by
    ext i; fin_cases i
    simp [mod, x, witnessSection6Model, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hBu : eucMulVec mod.B u = u := by
    ext i; fin_cases i
    simp [mod, u, witnessSection6Model, eucMulVec_apply, Matrix.mulVec, dotProduct]
  have hM_xu : inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = 1 / 2 := by
    simp only [mod, x, u, witnessSection6Model, inner_smul_left, inner_add_left,
      RCLike.conj_to_real, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
      Matrix.cons_val_zero]
    ring
  have hγ1 : gammaAlpha 1 = 1 + Real.sqrt 2 := by rw [gammaAlpha_def]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : 1 / (1 - 1 / (gammaAlpha 1) ^ 2) = (1 + Real.sqrt 2) / 2 := by
    rw [one_sub_inv_gammaAlpha_sq zero_lt_one, hγ1]; field_simp
  have hplus_val : inner ℝ (explicitQPlus mod 1)
      (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = 1 / 2 := by
    rw [inner_explicitQPlus_outerSelf, hM_xu, hAx, hBu]
    have hxu0 : x + u = 0 := by ext i; fin_cases i; simp [x, u]
    rw [hxu0]; simp
  have hzero_val : inner ℝ (explicitQZero mod 1)
      (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = 3 / 2 + Real.sqrt 2 := by
    rw [inner_explicitQZero_outerSelf mod 1 hmod_ok.1.2.1, hM_xu, hAx, hx_norm, hu_norm]
    have hdiv : ((gammaAlpha 1) ^ 2 + 1) / (1 - 1 / (gammaAlpha 1) ^ 2) =
        ((gammaAlpha 1) ^ 2 + 1) * (1 / (1 - 1 / (gammaAlpha 1) ^ 2)) := div_eq_mul_one_div _ _
    rw [hdiv, hinv, hγ1]
    calc 1 / 2 + ((1 + Real.sqrt 2) ^ 2 + 1) * ((1 + Real.sqrt 2) / 2) * 1 -
          (1 + Real.sqrt 2) ^ 2 * 1
      _ = 1 / 2 + ((2 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) * (1 + Real.sqrt 2)) / 2 -
            (1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) := by ring
      _ = 1 / 2 + ((4 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2)) / 2 - (3 + 2 * Real.sqrt 2) := by
          rw [hsq2]; ring
      _ = 1 / 2 + (4 + 6 * Real.sqrt 2 + 2 * Real.sqrt 2 ^ 2) / 2 - (3 + 2 * Real.sqrt 2) := by
          ring
      _ = 3 / 2 + Real.sqrt 2 := by rw [hsq2]; ring
  have hrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hQomit_eq : lqBellmanVal Qomit 0 x u = 3 / 2 + Real.sqrt 2 := by
    apply le_antisymm
    · rw [lqBellmanVal_apply]
      refine csSup_le (Set.Nonempty.image _
        ⟨lqModelBellmanPair mod (gammaAlpha 1), subset_convexHull ℝ _ (by simp)⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hsub : p ∈ {q : LQBellmanPair (Fin 1) (Fin 1) |
          inner ℝ q.fst 0 + inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
            3 / 2 + Real.sqrt 2} := by
        refine convexHull_min ?_ ?_ hp
        · rintro q (rfl | rfl | rfl)
          · simp; linarith
          · simp only [Set.mem_ofPred_eq, inner_zero_right, zero_add]
            change inner ℝ (explicitQPlus mod 1)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ _
            rw [hplus_val]; linarith
          · simp only [Set.mem_ofPred_eq, inner_zero_right, zero_add]
            change inner ℝ (explicitQZero mod 1)
              (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ _
            rw [hzero_val]
        · intro a ha b hb s t hs ht hst
          simp only [Set.mem_ofPred_eq, WithLp.add_snd, WithLp.smul_snd, inner_zero_right,
            zero_add, inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
          nlinarith
      exact hsub
    · have hcomp : IsCompact Qomit := (Set.toFinite _).isCompact_convexHull ℝ
      have hmem : WithLp.toLp 2 (explicitSZero mod 1, explicitQZero mod 1) ∈ Qomit :=
        subset_convexHull ℝ _ (by simp)
      have hle := inner_le_lqBellmanVal hcomp hmem 0 x u
      simpa [hzero_val] using hle
  have hminus_val : inner ℝ (explicitQMinus mod 1)
      (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = 5 / 2 + 2 * Real.sqrt 2 := by
    rw [inner_explicitQMinus_outerSelf, hM_xu, hAx, hBu, hinv]
    have hxsu : ‖x - u‖ ^ 2 = 4 := by
      have hsub : x - u = !₂[2] := by ext i; fin_cases i; simp [x, u]; norm_num
      rw [hsub]; simp [EuclideanSpace.real_norm_sq_eq]; norm_num
    rw [hxsu]; ring
  refine ⟨hmod_ok, hQomit_eq, ?_⟩
  rw [hQomit_eq, hminus_val]
  linarith

end ExplicitBellmanAndTheorem

end Papers.arxiv_2511_22758
