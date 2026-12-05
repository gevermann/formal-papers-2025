module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs
public import Papers.arxiv_2506_19112.Reduction

/-!
# Section IV: Scalar Forward-Speed ODE, Nondimensionalization, and Composite-Body Merge

This module formalizes Eqs. (23)–(27) of Levy, Dantus, Yu, and Or,
*Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
approximations* (`arXiv:2506.19112v3`), together with the exact Steiner composite-body theorem:

1. **Scalar forward-speed ODE (Eq. (23))**: extracts `forwardAccDim p v φ dφ ddφ` from the first
   row of `M_r(φ) v̇_r + B_r(φ, v_r) + D_r(φ, v_r) = F_r`, and proves `0 < M_{r,00}(φ)`.
2. **Nondimensionalization (Eqs. (25)–(27))**: defines `forwardAccNondim np v φ φ' φ''` and proves
   exact equivalence `forwardAccDim_eq_nondim` under `t_c = m₁ / c` and length scale `l₁`.
3. **Composite-body Steiner merge (Eq. (24) composite-body theorem)**: proves
   `kineticEnergy_composite_exact`, `forwardAccDim_composite_exact`, and
   `forwardAccDim_eq_nondim_composite` for `b₁ = (m₁* b₁* + m₀ b₀) / (m₁* + m₀)` and
   `J₁ = J₁* + (m₁* m₀ / (m₁* + m₀)) (b₀ - b₁*)²`, and gives an explicit valid counterexample
   refuting the printed merge rule `b₁ = b₁*, J₁ = J₁* + m₀ (b₀ - b₁)²`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

public section

noncomputable section

/-- Dimensional scalar forward-speed acceleration `v̇ = f(v, φ, φ̇, φ̈)` extracted from the first
row of Eq. (22) (Section IV, Eq. (23)). -/
def forwardAccDim (p : TwistcarParams) (v φ dφ ddφ : ℝ) : ℝ :=
  let vr : ReducedVel := ![v, dφ]
  (-reducedMassMatrix p φ 0 1 * ddφ -
    reducedCoriolisVector p φ vr 0 -
    reducedDissipationVector p φ vr 0) /
    reducedMassMatrix p φ 0 0

theorem forwardAccDim_def (p : TwistcarParams) (v φ dφ ddφ : ℝ) :
    forwardAccDim p v φ dφ ddφ =
      let vr : ReducedVel := ![v, dφ]
      (-reducedMassMatrix p φ 0 1 * ddφ -
        reducedCoriolisVector p φ vr 0 -
        reducedDissipationVector p φ vr 0) /
        reducedMassMatrix p φ 0 0 := by
  unfold forwardAccDim
  rfl

/-- Any solution of the reduced equations of motion (Eq. (22)) with `M_{r,00}(φ) ≠ 0` satisfies the
decoupled scalar ODE `v̇ = forwardAccDim p v φ φ̇ φ̈` (Eq. (23)). -/
theorem forwardAccDim_of_reduced_eq (p : TwistcarParams) (φ v dφ dv ddφ τ : ℝ)
    (hM00 : reducedMassMatrix p φ 0 0 ≠ 0)
    (heq : (reducedMassMatrix p φ).mulVec ![dv, ddφ] +
      reducedCoriolisVector p φ ![v, dφ] +
      reducedDissipationVector p φ ![v, dφ] = reducedForce τ) :
    dv = forwardAccDim p v φ dφ ddφ := by
  have h0 := congrFun heq 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, reducedForce_def,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rw [forwardAccDim_def]
  field_simp [hM00]
  linear_combination h0

/-- The `(0, 0)` entry `M_{r,00}(φ)` of the reduced mass matrix is strictly positive for every
`φ ∈ ℝ` whenever `p.Valid`, `J₁ > 0`, and `J₂ > 0`. -/
theorem reducedMassMatrix_zero_zero_pos (p : TwistcarParams) (φ : ℝ)
    (hv : p.Valid) (hJ₁ : 0 < p.J₁) (hJ₂ : 0 < p.J₂) :
    0 < reducedMassMatrix p φ 0 0 := by
  rcases hv with ⟨_, _, hm₁, hm₂, hm₀, _, _, _, _⟩
  set s₁ := redS1 p φ
  have hdecomp :
      reducedMassMatrix p φ 0 0 =
        p.m₀ * (1 + p.b₀ ^ 2 * s₁ ^ 2) +
        p.m₁ * (1 + p.b₁ ^ 2 * s₁ ^ 2) +
        p.J₁ * s₁ ^ 2 +
        p.m₂ * ((1 - p.b₂ * sin φ * s₁) ^ 2 + ((p.l₁ + p.b₂ * cos φ) * s₁) ^ 2) +
        p.J₂ * s₁ ^ 2 := by
    rw [reducedMassMatrix_def]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
    linear_combination
      -p.m₂ * p.b₂ ^ 2 * s₁ ^ 2 * sin_sq_add_cos_sq φ
  rw [hdecomp]
  have h0 : 0 ≤ p.m₀ * (1 + p.b₀ ^ 2 * s₁ ^ 2) := by positivity
  have h1 : 0 < p.m₁ * (1 + p.b₁ ^ 2 * s₁ ^ 2) := by positivity
  have hJ1 : 0 ≤ p.J₁ * s₁ ^ 2 := mul_nonneg hJ₁.le (sq_nonneg s₁)
  have h2 : 0 ≤ p.m₂ * ((1 - p.b₂ * sin φ * s₁) ^ 2 + ((p.l₁ + p.b₂ * cos φ) * s₁) ^ 2) := by
    positivity
  have hJ2 : 0 ≤ p.J₂ * s₁ ^ 2 := mul_nonneg hJ₂.le (sq_nonneg s₁)
  linarith

/-- Nondimensional scalar forward-speed acceleration `v' = f̃(v, φ, φ', φ'')` (Section IV,
Eqs. (25)–(27)). -/
def forwardAccNondim (np : NondimParams) (v φ φ' φ'' : ℝ) : ℝ :=
  let denom := np.α + cos φ
  let s₁ := sin φ / denom
  let s₂ := -np.α / denom
  let ωθ := s₁ * v + s₂ * φ'
  let ds₁ := (np.α * cos φ + 1) / denom ^ 2
  let ds₂ := -np.α * sin φ / denom ^ 2
  let α3 := (ds₁ * v + ds₂ * φ') * φ'
  let h1 := np.β₁ + np.κ
  let h2 := np.α * np.κ * np.β₂
  let c12 := np.α * np.κ * np.β₂ * sin φ
  let i11 := np.β₁ ^ 2 + np.η₁ +
             np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂ * cos φ) +
             np.η₂ * np.κ * np.α ^ 2
  let i12 := np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂ * cos φ) +
             np.η₂ * np.κ * np.α ^ 2
  let m00 := 1 + np.κ - 2 * h2 * sin φ * s₁ + i11 * s₁ ^ 2
  let m01 := -h2 * sin φ * (s₂ + 1) + i11 * s₁ * s₂ + i12 * s₁
  let b0 := s₁ * (h1 + h2 * cos φ) * ωθ * v + (i11 * s₁ - h2 * sin φ) * α3 -
            h1 * ωθ ^ 2 - h2 * cos φ * (ωθ + φ') ^ 2 - s₁ * c12 * (2 * ωθ + φ') * φ'
  let f3 := cos φ + sin φ * s₁
  let g3 := sin φ * s₂
  let d0 := (2 + 2 * np.σ ^ 2 * s₁ ^ 2 + f3 ^ 2) * v +
            (2 * np.σ ^ 2 * s₁ * s₂ + f3 * g3) * φ'
  (-m01 * φ'' - b0 - d0) / m00

theorem forwardAccNondim_def (np : NondimParams) (v φ φ' φ'' : ℝ) :
    forwardAccNondim np v φ φ' φ'' =
      let denom := np.α + cos φ
      let s₁ := sin φ / denom
      let s₂ := -np.α / denom
      let ωθ := s₁ * v + s₂ * φ'
      let ds₁ := (np.α * cos φ + 1) / denom ^ 2
      let ds₂ := -np.α * sin φ / denom ^ 2
      let α3 := (ds₁ * v + ds₂ * φ') * φ'
      let h1 := np.β₁ + np.κ
      let h2 := np.α * np.κ * np.β₂
      let c12 := np.α * np.κ * np.β₂ * sin φ
      let i11 := np.β₁ ^ 2 + np.η₁ +
                 np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂ * cos φ) +
                 np.η₂ * np.κ * np.α ^ 2
      let i12 := np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂ * cos φ) +
                 np.η₂ * np.κ * np.α ^ 2
      let m00 := 1 + np.κ - 2 * h2 * sin φ * s₁ + i11 * s₁ ^ 2
      let m01 := -h2 * sin φ * (s₂ + 1) + i11 * s₁ * s₂ + i12 * s₁
      let b0 := s₁ * (h1 + h2 * cos φ) * ωθ * v + (i11 * s₁ - h2 * sin φ) * α3 -
                h1 * ωθ ^ 2 - h2 * cos φ * (ωθ + φ') ^ 2 - s₁ * c12 * (2 * ωθ + φ') * φ'
      let f3 := cos φ + sin φ * s₁
      let g3 := sin φ * s₂
      let d0 := (2 + 2 * np.σ ^ 2 * s₁ ^ 2 + f3 ^ 2) * v +
                (2 * np.σ ^ 2 * s₁ * s₂ + f3 * g3) * φ'
      (-m01 * φ'' - b0 - d0) / m00 := by
  unfold forwardAccNondim
  rfl

private lemma denom_scaling (l₁ l₂ φ : ℝ) (hl1 : l₁ ≠ 0) :
    l₂ + l₁ * cos φ = l₁ * (l₂ / l₁ + cos φ) := by
  field_simp [hl1]

private lemma s₁_scaling (l₁ l₂ φ : ℝ) (hl1 : l₁ ≠ 0) :
    sin φ / (l₂ + l₁ * cos φ) = (sin φ / (l₂ / l₁ + cos φ)) / l₁ := by
  rw [denom_scaling l₁ l₂ φ hl1]
  field_simp [hl1]

private lemma s₂_scaling (l₁ l₂ φ : ℝ) (hl1 : l₁ ≠ 0) :
    -l₂ / (l₂ + l₁ * cos φ) = -(l₂ / l₁) / (l₂ / l₁ + cos φ) := by
  rw [denom_scaling l₁ l₂ φ hl1]
  field_simp [hl1]

private lemma ds₁_scaling (l₁ l₂ φ : ℝ) (hl1 : l₁ ≠ 0) :
    (l₂ * cos φ + l₁) / (l₂ + l₁ * cos φ) ^ 2 =
      ((l₂ / l₁ * cos φ + 1) / (l₂ / l₁ + cos φ) ^ 2) / l₁ := by
  rw [denom_scaling l₁ l₂ φ hl1]
  field_simp [hl1]

private lemma ds₂_scaling (l₁ l₂ φ : ℝ) (hl1 : l₁ ≠ 0) :
    -l₁ * l₂ * sin φ / (l₂ + l₁ * cos φ) ^ 2 =
      -(l₂ / l₁) * sin φ / (l₂ / l₁ + cos φ) ^ 2 := by
  rw [denom_scaling l₁ l₂ φ hl1]
  field_simp [hl1]

/-- Nondimensionalization equivalence (Section IV, Eqs. (25)–(27)): under the characteristic
time `t_c = m₁ / c` and length scale `l₁` (with `m₀` already absorbed into link 1),
`v̇ · t_c² / l₁ = f̃(ṽ, φ, φ', φ'')`. -/
theorem forwardAccDim_eq_nondim (p : TwistcarParams) (np : NondimParams)
    (v vNd φ dφ ddφ φ' φ'' : ℝ)
    (hvalid : p.Valid) (hm0 : p.m₀ = 0)
    (hv : v = vNd * p.l₁ / p.charTime)
    (hdφ : dφ = φ' / p.charTime)
    (hddφ : ddφ = φ'' / p.charTime ^ 2)
    (hnp : np = p.toNondimExact) :
    forwardAccDim p v φ dφ ddφ * p.charTime ^ 2 / p.l₁ =
      forwardAccNondim np vNd φ φ' φ'' := by
  obtain ⟨hl1, hl2, hm1, hm2, _, _, _, _, hc⟩ := hvalid
  have hl1_ne : p.l₁ ≠ 0 := ne_of_gt hl1
  have hl2_ne : p.l₂ ≠ 0 := ne_of_gt hl2
  have hm1_ne : p.m₁ ≠ 0 := ne_of_gt hm1
  have hm2_ne : p.m₂ ≠ 0 := ne_of_gt hm2
  have hc_ne : p.c ≠ 0 := ne_of_gt hc
  have htc : p.charTime = p.m₁ / p.c := by
    rw [TwistcarParams.charTime_def, TwistcarParams.mergedM1_def, hm0, add_zero]
  have hα : np.α = p.l₂ / p.l₁ := by rw [hnp, TwistcarParams.toNondimExact_def]
  have hσ : np.σ = p.d / p.l₁ := by rw [hnp, TwistcarParams.toNondimExact_def]
  have hκ : np.κ = p.m₂ / p.m₁ := by
    rw [hnp, TwistcarParams.toNondimExact_def, TwistcarParams.mergedM1_def, hm0, add_zero]
  have hβ₁ : np.β₁ = p.b₁ / p.l₁ := by
    rw [hnp, TwistcarParams.toNondimExact_def, TwistcarParams.mergedB1Exact_def, hm0]
    field_simp [hm1_ne]
    ring
  have hβ₂ : np.β₂ = p.b₂ / p.l₂ := by rw [hnp, TwistcarParams.toNondimExact_def]
  have hη₁ : np.η₁ = p.J₁ / (p.m₁ * p.l₁ ^ 2) := by
    rw [hnp, TwistcarParams.toNondimExact_def, TwistcarParams.mergedJ1Exact_def,
      TwistcarParams.mergedM1_def, hm0]
    ring
  have hη₂ : np.η₂ = p.J₂ / (p.m₂ * p.l₂ ^ 2) := by rw [hnp, TwistcarParams.toNondimExact_def]
  rw [forwardAccDim_def, forwardAccNondim_def]
  dsimp only
  rw [reducedMassMatrix_def, reducedCoriolisVector_def, reducedDissipationVector_def]
  dsimp only
  simp only [redS1_def, redS2_def, redDS1_def, redDS2_def, redYawRate_def, redAlpha3_def,
    Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [s₁_scaling p.l₁ p.l₂ φ hl1_ne, s₂_scaling p.l₁ p.l₂ φ hl1_ne,
    ds₁_scaling p.l₁ p.l₂ φ hl1_ne, ds₂_scaling p.l₁ p.l₂ φ hl1_ne,
    hm0, hv, hdφ, hddφ, htc, hα, hσ, hκ, hβ₁, hβ₂, hη₁, hη₂]
  set u := p.l₂ / p.l₁ + cos φ
  set s1 := sin φ / u
  set s2 := -(p.l₂ / p.l₁) / u
  set ds1 := (p.l₂ / p.l₁ * cos φ + 1) / u ^ 2
  set ds2 := -(p.l₂ / p.l₁) * sin φ / u ^ 2
  set m00Nd := 1 + p.m₂ / p.m₁ - 2 * (p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂)) * sin φ * s1 +
    ((p.b₁ / p.l₁) ^ 2 + p.J₁ / (p.m₁ * p.l₁ ^ 2) +
      p.m₂ / p.m₁ * (1 + (p.l₂ / p.l₁) ^ 2 * (p.b₂ / p.l₂) ^ 2 +
        2 * (p.l₂ / p.l₁) * (p.b₂ / p.l₂) * cos φ) +
      p.J₂ / (p.m₂ * p.l₂ ^ 2) * (p.m₂ / p.m₁) * (p.l₂ / p.l₁) ^ 2) * s1 ^ 2
  set m00Dim := 0 + p.m₁ + p.m₂ - 2 * (p.m₂ * p.b₂) * sin φ * (s1 / p.l₁) +
    (0 * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
      p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂) * (s1 / p.l₁) ^ 2
  set m01Nd := -(p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂)) * sin φ * (s2 + 1) +
    ((p.b₁ / p.l₁) ^ 2 + p.J₁ / (p.m₁ * p.l₁ ^ 2) +
      p.m₂ / p.m₁ * (1 + (p.l₂ / p.l₁) ^ 2 * (p.b₂ / p.l₂) ^ 2 +
        2 * (p.l₂ / p.l₁) * (p.b₂ / p.l₂) * cos φ) +
      p.J₂ / (p.m₂ * p.l₂ ^ 2) * (p.m₂ / p.m₁) * (p.l₂ / p.l₁) ^ 2) * s1 * s2 +
    (p.m₂ / p.m₁ * ((p.l₂ / p.l₁) ^ 2 * (p.b₂ / p.l₂) ^ 2 +
      p.l₂ / p.l₁ * (p.b₂ / p.l₂) * cos φ) +
      p.J₂ / (p.m₂ * p.l₂ ^ 2) * (p.m₂ / p.m₁) * (p.l₂ / p.l₁) ^ 2) * s1
  set m01Dim := -(p.m₂ * p.b₂) * sin φ * (s2 + 1) +
    (0 * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
      p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂) * (s1 / p.l₁) * s2 +
    (p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos φ) + p.J₂) * (s1 / p.l₁)
  set b0Nd :=
    s1 * (p.b₁ / p.l₁ + p.m₂ / p.m₁ + p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂) * cos φ) *
      (s1 * vNd + s2 * φ') * vNd +
    (((p.b₁ / p.l₁) ^ 2 + p.J₁ / (p.m₁ * p.l₁ ^ 2) +
        p.m₂ / p.m₁ * (1 + (p.l₂ / p.l₁) ^ 2 * (p.b₂ / p.l₂) ^ 2 +
          2 * (p.l₂ / p.l₁) * (p.b₂ / p.l₂) * cos φ) +
        p.J₂ / (p.m₂ * p.l₂ ^ 2) * (p.m₂ / p.m₁) * (p.l₂ / p.l₁) ^ 2) * s1 -
      p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂) * sin φ) *
      ((ds1 * vNd + ds2 * φ') * φ') -
    (p.b₁ / p.l₁ + p.m₂ / p.m₁) * (s1 * vNd + s2 * φ') ^ 2 -
    p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂) * cos φ * (s1 * vNd + s2 * φ' + φ') ^ 2 -
    s1 * (p.l₂ / p.l₁ * (p.m₂ / p.m₁) * (p.b₂ / p.l₂) * sin φ) *
      (2 * (s1 * vNd + s2 * φ') + φ') * φ'
  set b0Dim :=
    (s1 / p.l₁) * (0 * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁ + p.m₂ * p.b₂ * cos φ) *
      (s1 / p.l₁ * (vNd * p.l₁ / (p.m₁ / p.c)) + s2 * (φ' / (p.m₁ / p.c))) *
      (vNd * p.l₁ / (p.m₁ / p.c)) +
    ((0 * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
        p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos φ) + p.J₂) * (s1 / p.l₁) -
      p.m₂ * p.b₂ * sin φ) *
      ((ds1 / p.l₁ * (vNd * p.l₁ / (p.m₁ / p.c)) + ds2 * (φ' / (p.m₁ / p.c))) *
        (φ' / (p.m₁ / p.c))) -
    (0 * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁) *
      (s1 / p.l₁ * (vNd * p.l₁ / (p.m₁ / p.c)) + s2 * (φ' / (p.m₁ / p.c))) ^ 2 -
    p.m₂ * p.b₂ * cos φ *
      (s1 / p.l₁ * (vNd * p.l₁ / (p.m₁ / p.c)) + s2 * (φ' / (p.m₁ / p.c)) +
        φ' / (p.m₁ / p.c)) ^ 2 -
    (s1 / p.l₁) * (p.m₂ * p.l₁ * p.b₂ * sin φ) *
      (2 * (s1 / p.l₁ * (vNd * p.l₁ / (p.m₁ / p.c)) + s2 * (φ' / (p.m₁ / p.c))) +
        φ' / (p.m₁ / p.c)) * (φ' / (p.m₁ / p.c))
  set d0Nd :=
    (2 + 2 * (p.d / p.l₁) ^ 2 * s1 ^ 2 + (cos φ + sin φ * s1) ^ 2) * vNd +
    (2 * (p.d / p.l₁) ^ 2 * s1 * s2 + (cos φ + sin φ * s1) * (sin φ * s2)) * φ'
  set d0Dim :=
    p.c * ((2 + 2 * p.d ^ 2 * (s1 / p.l₁) ^ 2 + (cos φ + p.l₁ * sin φ * (s1 / p.l₁)) ^ 2) *
        (vNd * p.l₁ / (p.m₁ / p.c)) +
      (2 * p.d ^ 2 * (s1 / p.l₁) * s2 +
        (cos φ + p.l₁ * sin φ * (s1 / p.l₁)) * (p.l₁ * sin φ * s2)) * (φ' / (p.m₁ / p.c)))
  have hb0 : b0Dim = p.m₁ * p.l₁ / (p.m₁ / p.c) ^ 2 * b0Nd := by
    dsimp only [b0Dim, b0Nd]
    field_simp [hl1_ne, hl2_ne, hm1_ne, hm2_ne, hc_ne]
    ring
  have hd0 : d0Dim = p.m₁ * p.l₁ / (p.m₁ / p.c) ^ 2 * d0Nd := by
    dsimp only [d0Dim, d0Nd]
    field_simp [hl1_ne, hm1_ne, hc_ne]
  have hm00 : m00Dim = p.m₁ * m00Nd := by
    dsimp only [m00Dim, m00Nd]
    field_simp [hl1_ne, hl2_ne, hm1_ne, hm2_ne]
    ring
  have hm01 : m01Dim = p.m₁ * p.l₁ * m01Nd := by
    dsimp only [m01Dim, m01Nd]
    field_simp [hl1_ne, hl2_ne, hm1_ne, hm2_ne]
    ring
  have hnum :
      (-m01Dim * (φ'' / (p.m₁ / p.c) ^ 2) - b0Dim - d0Dim) =
        p.m₁ * p.l₁ / (p.m₁ / p.c) ^ 2 * (-m01Nd * φ'' - b0Nd - d0Nd) := by
    rw [hm01, hb0, hd0]
    ring
  change (-m01Dim * (φ'' / (p.m₁ / p.c) ^ 2) - b0Dim - d0Dim) / m00Dim *
      (p.m₁ / p.c) ^ 2 / p.l₁ =
    (-m01Nd * φ'' - b0Nd - d0Nd) / m00Nd
  rw [hm00, hnum]
  by_cases hden0 : m00Nd = 0
  · simp [hden0]
  · field_simp [hl1_ne, hm1_ne, hc_ne, hden0]

private lemma merged_mass_eq (p : TwistcarParams) :
    p.m₀ + p.m₁ = 0 + p.mergedM1 := by
  rw [TwistcarParams.mergedM1_def]; ring

private lemma merged_firstMoment_eq (p : TwistcarParams) (hm : p.m₁ + p.m₀ ≠ 0) :
    p.m₀ * p.b₀ + p.m₁ * p.b₁ = 0 * p.b₀ + p.mergedM1 * p.mergedB1Exact := by
  rw [TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def]
  field_simp [hm]; ring

private lemma merged_secondMoment_eq (p : TwistcarParams) (hm : p.m₁ + p.m₀ ≠ 0) :
    p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ =
      0 * p.b₀ ^ 2 + p.mergedM1 * p.mergedB1Exact ^ 2 + p.mergedJ1Exact := by
  rw [TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def]
  field_simp [hm]; ring

private lemma reducedMassMatrix_composite_exact (p : TwistcarParams) (φ : ℝ)
    (hm : 0 < p.m₁ + p.m₀) :
    let pEff : TwistcarParams :=
      { p with m₁ := p.mergedM1, b₁ := p.mergedB1Exact, J₁ := p.mergedJ1Exact, m₀ := 0 }
    reducedMassMatrix p φ = reducedMassMatrix pEff φ := by
  intro pEff
  have hm_ne : p.m₁ + p.m₀ ≠ 0 := ne_of_gt hm
  have hs1 : redS1 pEff φ = redS1 p φ := rfl
  have hs2 : redS2 pEff φ = redS2 p φ := rfl
  rw [reducedMassMatrix_def, reducedMassMatrix_def]
  dsimp only [pEff]
  rw [hs1, hs2, merged_mass_eq p, merged_secondMoment_eq p hm_ne]

private lemma reducedCoriolisVector_composite_exact (p : TwistcarParams) (φ : ℝ)
    (vr : ReducedVel) (hm : 0 < p.m₁ + p.m₀) :
    let pEff : TwistcarParams :=
      { p with m₁ := p.mergedM1, b₁ := p.mergedB1Exact, J₁ := p.mergedJ1Exact, m₀ := 0 }
    reducedCoriolisVector p φ vr = reducedCoriolisVector pEff φ vr := by
  intro pEff
  have hm_ne : p.m₁ + p.m₀ ≠ 0 := ne_of_gt hm
  have hs1 : redS1 pEff φ = redS1 p φ := rfl
  have hs2 : redS2 pEff φ = redS2 p φ := rfl
  have hdθ : redYawRate pEff φ vr = redYawRate p φ vr := rfl
  have hα3 : redAlpha3 pEff φ vr = redAlpha3 p φ vr := rfl
  rw [reducedCoriolisVector_def, reducedCoriolisVector_def]
  dsimp only [pEff]
  rw [hs1, hs2, hdθ, hα3, merged_firstMoment_eq p hm_ne, merged_secondMoment_eq p hm_ne]

/-- Exact invariance of `forwardAccDim` under the Steiner composite-body merge (`m₀ + m₁* > 0`). -/
theorem forwardAccDim_composite_exact (p : TwistcarParams) (v φ dφ ddφ : ℝ)
    (hm : 0 < p.m₁ + p.m₀) :
    let pEff : TwistcarParams :=
      { p with m₁ := p.mergedM1, b₁ := p.mergedB1Exact, J₁ := p.mergedJ1Exact, m₀ := 0 }
    forwardAccDim p v φ dφ ddφ = forwardAccDim pEff v φ dφ ddφ := by
  intro pEff
  have hM := reducedMassMatrix_composite_exact p φ hm
  have hB := reducedCoriolisVector_composite_exact p φ ![v, dφ] hm
  have hM00 : reducedMassMatrix p φ 0 0 = reducedMassMatrix pEff φ 0 0 :=
    congrFun (congrFun hM 0) 0
  have hM01 : reducedMassMatrix p φ 0 1 = reducedMassMatrix pEff φ 0 1 :=
    congrFun (congrFun hM 0) 1
  have hB0 : reducedCoriolisVector p φ ![v, dφ] 0 =
      reducedCoriolisVector pEff φ ![v, dφ] 0 :=
    congrFun hB 0
  rw [forwardAccDim_def, forwardAccDim_def]
  dsimp only
  rw [hM00, hM01, hB0]
  rfl

/-- Composite-body nondimensionalization equivalence (Section IV, Eqs. (24)–(27)) for general
`p.Valid` without assuming `p.m₀ = 0`: merging `m₀` into link 1 via `mergedB1Exact` and
`mergedJ1Exact` gives `v̇ · t_c² / l₁ = f̃(ṽ, φ, φ', φ'')`. -/
theorem forwardAccDim_eq_nondim_composite (p : TwistcarParams) (np : NondimParams)
    (v vNd φ dφ ddφ φ' φ'' : ℝ) (hvalid : p.Valid)
    (hv : v = vNd * p.l₁ / p.charTime) (hdφ : dφ = φ' / p.charTime)
    (hddφ : ddφ = φ'' / p.charTime ^ 2) (hnp : np = p.toNondimExact) :
    forwardAccDim p v φ dφ ddφ * p.charTime ^ 2 / p.l₁ =
      forwardAccNondim np vNd φ φ' φ'' := by
  obtain ⟨hl1, hl2, hm1, hm2, hm0, hJ1, hJ2, hd, hc⟩ := hvalid
  let pEff : TwistcarParams :=
    { p with m₁ := p.mergedM1, b₁ := p.mergedB1Exact, J₁ := p.mergedJ1Exact, m₀ := 0 }
  have hm : 0 < p.m₁ + p.m₀ := by linarith
  have hm_ne : p.m₁ + p.m₀ ≠ 0 := ne_of_gt hm
  have hpEff_valid : pEff.Valid := by
    rw [TwistcarParams.valid_def]
    refine ⟨hl1, hl2, by dsimp [pEff]; rw [TwistcarParams.mergedM1_def]; linarith,
      hm2, le_rfl, ?_, hJ2, hd, hc⟩
    dsimp [pEff]; rw [TwistcarParams.mergedJ1Exact_def]; positivity
  have htc : pEff.charTime = p.charTime := by
    simp only [pEff, TwistcarParams.charTime_def, TwistcarParams.mergedM1_def, add_zero]
  have hnpEff : np = pEff.toNondimExact := by
    rw [hnp, TwistcarParams.toNondimExact_def, TwistcarParams.toNondimExact_def]
    simp only [pEff, TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, add_zero, mul_zero, zero_div]
    congr 1 <;> (field_simp [hm_ne]; ring)
  rw [forwardAccDim_composite_exact p v φ dφ ddφ hm, ← htc]
  exact forwardAccDim_eq_nondim pEff np v vNd φ dφ ddφ φ' φ'' hpEff_valid rfl
    (by rw [htc]; exact hv) (by rw [htc]; exact hdφ) (by rw [htc]; exact hddφ) hnpEff

/-- Exact Steiner composite-body theorem (Eq. (24) composite-body theorem): merging point-mass `m₀`
at `b₀` into link 1 via the exact center-of-mass `b₁ = (m₁* b₁* + m₀ b₀) / (m₁* + m₀)` and
parallel-axis inertia `J₁ = J₁* + (m₁* m₀ / (m₁* + m₀)) (b₀ - b₁*)²` preserves total kinetic
energy `T(q, q̇)` identically for all `(q, q̇)` whenever `m₁* + m₀ > 0`. -/
theorem kineticEnergy_composite_exact (p : TwistcarParams) (q : GenCoord) (dq : GenVel)
    (hm : 0 < p.m₁ + p.m₀) :
    let pEff : TwistcarParams :=
      { p with m₁ := p.mergedM1, b₁ := p.mergedB1Exact, J₁ := p.mergedJ1Exact, m₀ := 0 }
    kineticEnergy p q dq = kineticEnergy pEff q dq := by
  have hm_ne : p.m₁ + p.m₀ ≠ 0 := ne_of_gt hm
  simp only [kineticEnergy_def, velCom0_def, velCom1_def, velCom2_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def, TwistcarParams.mergedJ1Exact_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]
  linear_combination
    p.m₁ * p.m₀ * (p.b₀ - p.b₁) ^ 2 * dq 2 ^ 2 * sin_sq_add_cos_sq (q 2)

/-- Eq. (24) counterexample: on the physically admissible Section III / Fig. 3 configuration
`p := simParamsWithMass 2` (`m₁* = 1, m₀ = 2, b₁* = 3/20, b₀ = 1/20, l₁ = 3/10, l₂ = 1/5,
b₂ = 1/10, m₂ = 3/10, J₁* = 3/400, J₂ = 1/1000, d = 1/20, c = 1/2`), which satisfies `p.Valid`,
`0 < p.J₁`, and `0 < p.J₂`, the printed Eq. (24) merge rule (`b₁ = b₁*`,
`J₁ = J₁* + m₀ (b₀ - b₁*)²`) overestimates the kinetic energy at `q = 0, q̇ = [0, 0, 1, 0]ᵀ`
as `9 / 125` instead of the exact value `21 / 500`. -/
theorem kineticEnergy_composite_printed_counterexample :
    let p := simParamsWithMass 2
    let pPrinted : TwistcarParams :=
      { p with m₁ := p.mergedM1, J₁ := p.mergedJ1Printed, m₀ := 0 }
    let dq : GenVel := ![0, 0, 1, 0]
    p.Valid ∧ 0 < p.J₁ ∧ 0 < p.J₂ ∧
      kineticEnergy p 0 dq = 21 / 500 ∧ kineticEnergy pPrinted 0 dq = 9 / 125 ∧
      kineticEnergy p 0 dq ≠ kineticEnergy pPrinted 0 dq := by
  dsimp only
  have hv : (simParamsWithMass 2).Valid := by
    rw [TwistcarParams.valid_def, simParamsWithMass_def]; norm_num
  have hJ1 : 0 < (simParamsWithMass 2).J₁ := by rw [simParamsWithMass_def]; norm_num
  have hJ2 : 0 < (simParamsWithMass 2).J₂ := by rw [simParamsWithMass_def]; norm_num
  have hT1 : kineticEnergy (simParamsWithMass 2) 0 ![0, 0, 1, 0] = 21 / 500 := by
    simp only [kineticEnergy_def, velCom0_def, velCom1_def, velCom2_def, simParamsWithMass_def,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, sin_zero, cos_zero]
    norm_num
  have hT2 : kineticEnergy
      { simParamsWithMass 2 with
        m₁ := (simParamsWithMass 2).mergedM1,
        J₁ := (simParamsWithMass 2).mergedJ1Printed, m₀ := 0 } 0 ![0, 0, 1, 0] = 9 / 125 := by
    simp only [kineticEnergy_def, velCom0_def, velCom1_def, velCom2_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedJ1Printed_def, simParamsWithMass_def,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, sin_zero, cos_zero]
    norm_num
  refine ⟨hv, hJ1, hJ2, hT1, hT2, ?_⟩
  rw [hT1, hT2]; norm_num

end

end

end Papers.arxiv_2506_19112
