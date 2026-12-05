module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.GaussCodazziEquations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shell Membrane Equilibrium and the O Surface Connection

Formalization of Section 3 of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Shell membrane equilibrium equations**:
   in-plane and out-of-plane equilibrium under constant normal load `q_n`, Combescure stress
   variables `\overline{A}_1 = T_2 A_1`, `\overline{A}_2 = T_1 A_2`, and equivalence with
   `(\overline{A}_1)_y = p \overline{A}_2`, `(\overline{A}_2)_x = q \overline{A}_1`.
2. **Combescure triplet matrix, O-surface metric `Λ`, orthogonality, and first integrals**:
   the `3 × 3` matrix `\mathbf{R} = (\mathbf{N}, \mathbf{r}, \overline{\mathbf{r}})`
   satisfying `\mathbf{R}_x = \mathbf{X}\mathbf{H}`, `\mathbf{R}_y = \mathbf{Y}\mathbf{K}`,
   its compatibility `\eqref{eq:compatibility_R}`, symmetric metric `Λ`, equivalence between
   out-of-plane equilibrium and `\mathbf{H} Λ \mathbf{K}^T = 0`, and first integrals `f(x), g(y)`.
3. **Theorem 3.1 (`\cite{RogersSchief}`, Theorem 4.2)** with explicit stress formulas and
   uniqueness from `(f, g)`, and **Guichard surface duality (Remark 3.2)**.

## Main declarations

- `Papers.arxiv_2510_19284.InPlaneEquilibrium`,
  `Papers.arxiv_2510_19284.OutOfPlaneEquilibrium`,
  `Papers.arxiv_2510_19284.MembraneEquilibrium`,
  `Papers.arxiv_2510_19284.inPlaneEquilibrium_iff_combescure`.
- `Papers.arxiv_2510_19284.oSurfaceMetric`, `Papers.arxiv_2510_19284.oSurfaceVecH`,
  `Papers.arxiv_2510_19284.oSurfaceVecK`, `Papers.arxiv_2510_19284.oSurfaceTripletMatrix`,
  `Papers.arxiv_2510_19284.triplet_matrix_derivs`,
  `Papers.arxiv_2510_19284.triplet_matrix_compatibility`,
  `Papers.arxiv_2510_19284.outOfPlaneEquilibrium_iff_oSurfaceOrthogonal`,
  `Papers.arxiv_2510_19284.firstIntegrals_dependsOnlyOn`,
  `Papers.arxiv_2510_19284.firstIntegrals_constraint_iff`.
- `Papers.arxiv_2510_19284.MembraneOSurface`,
  `Papers.arxiv_2510_19284.rogers_schief_stress_formulas`,
  `Papers.arxiv_2510_19284.rogers_schief_membrane_equilibrium_iff`,
  `Papers.arxiv_2510_19284.rogers_schief_membrane_equilibrium_determined`,
  `Papers.arxiv_2510_19284.guichard_surface_duality`.

## Formalization Notes

In `\eqref{eq:membrane_equilibrium}` (`main.tex:209-210`), the compiled source swaps `A_1` and
`A_2` in the logarithmic derivatives; `InPlaneEquilibrium` uses the standard Lamé equations
`(T_1)_x + (\log A_2)_x (T_1 - T_2) = 0` and `(T_2)_y + (\log A_1)_y (T_2 - T_1) = 0`.
In `main.tex:265`, `(\mathbf{K}\Lambda\mathbf{K}^T)_y` is a slip for
`(\mathbf{K}\Lambda\mathbf{K}^T)_x = 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Membrane equilibrium equations and Combescure stress formulation -/

/-- **In-plane shell membrane equilibrium equations** in orthogonal curvature line coordinates
(`(T₁)_x + (\log A₂)_x (T₁ - T₂) = 0`, `(T₂)_y + (\log A₁)_y (T₂ - T₁) = 0`, cf.
`\eqref{eq:membrane_equilibrium}`$_{1,2}$ and `README.md#formalization-notes`). -/
def InPlaneEquilibrium (U : Set Plane2) (A₁ A₂ T₁ T₂ : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U,
    partialX T₁ pt + (partialX A₂ pt / A₂ pt) * (T₁ pt - T₂ pt) = 0 ∧
    partialY T₂ pt + (partialY A₁ pt / A₁ pt) * (T₂ pt - T₁ pt) = 0

@[simp] theorem InPlaneEquilibrium_def (U : Set Plane2) (A₁ A₂ T₁ T₂ : Plane2 → ℝ) :
    InPlaneEquilibrium U A₁ A₂ T₁ T₂ ↔
      ∀ pt ∈ U,
        partialX T₁ pt + (partialX A₂ pt / A₂ pt) * (T₁ pt - T₂ pt) = 0 ∧
        partialY T₂ pt + (partialY A₁ pt / A₁ pt) * (T₂ pt - T₁ pt) = 0 :=
  Iff.rfl

/-- **Out-of-plane shell membrane equilibrium equation** under constant normal load `q_n`
(`\kappa_1 T_1 + \kappa_2 T_2 + q_n = 0`, `\eqref{eq:membrane_equilibrium}`$_3$). -/
def OutOfPlaneEquilibrium (U : Set Plane2) (κ₁ κ₂ T₁ T₂ : Plane2 → ℝ) (q_n : ℝ) : Prop :=
  ∀ pt ∈ U, κ₁ pt * T₁ pt + κ₂ pt * T₂ pt + q_n = 0

@[simp] theorem OutOfPlaneEquilibrium_def (U : Set Plane2) (κ₁ κ₂ T₁ T₂ : Plane2 → ℝ) (q_n : ℝ) :
    OutOfPlaneEquilibrium U κ₁ κ₂ T₁ T₂ q_n ↔
      ∀ pt ∈ U, κ₁ pt * T₁ pt + κ₂ pt * T₂ pt + q_n = 0 :=
  Iff.rfl

/-- Combined shell membrane equilibrium equations (`\eqref{eq:membrane_equilibrium}`). -/
def MembraneEquilibrium (U : Set Plane2) (A₁ A₂ κ₁ κ₂ T₁ T₂ : Plane2 → ℝ) (q_n : ℝ) : Prop :=
  InPlaneEquilibrium U A₁ A₂ T₁ T₂ ∧ OutOfPlaneEquilibrium U κ₁ κ₂ T₁ T₂ q_n

theorem MembraneEquilibrium_def (U : Set Plane2) (A₁ A₂ κ₁ κ₂ T₁ T₂ : Plane2 → ℝ)
    (q_n : ℝ) :
    MembraneEquilibrium U A₁ A₂ κ₁ κ₂ T₁ T₂ q_n ↔
      InPlaneEquilibrium U A₁ A₂ T₁ T₂ ∧ OutOfPlaneEquilibrium U κ₁ κ₂ T₁ T₂ q_n :=
  Iff.rfl

/-- Combescure stress variable `\overline{A}_1 = T_2 A_1` (`main.tex:218-219`). -/
def combescureStressA₁ (T₂ A₁ : Plane2 → ℝ) (pt : Plane2) : ℝ := T₂ pt * A₁ pt

@[simp] theorem combescureStressA₁_def (T₂ A₁ : Plane2 → ℝ) (pt : Plane2) :
    combescureStressA₁ T₂ A₁ pt = T₂ pt * A₁ pt := by rfl

/-- Combescure stress variable `\overline{A}_2 = T_1 A_2` (`main.tex:218-219`). -/
def combescureStressA₂ (T₁ A₂ : Plane2 → ℝ) (pt : Plane2) : ℝ := T₁ pt * A₂ pt

@[simp] theorem combescureStressA₂_def (T₁ A₂ : Plane2 → ℝ) (pt : Plane2) :
    combescureStressA₂ T₁ A₂ pt = T₁ pt * A₂ pt := by rfl

/-- **Equivalence between in-plane membrane equilibrium and the Combescure condition**
`(\overline{A}_1)_y = p \overline{A}_2`, `(\overline{A}_2)_x = q \overline{A}_1`
(`main.tex:221-226`). -/
theorem inPlaneEquilibrium_iff_combescure {U : Set Plane2} {A₁ A₂ p q T₁ T₂ : Plane2 → ℝ}
    (hA₁_ne : ∀ pt ∈ U, A₁ pt ≠ 0) (hA₂_ne : ∀ pt ∈ U, A₂ pt ≠ 0)
    (hA₁_diff : ∀ pt ∈ U, DifferentiableAt ℝ A₁ pt)
    (hA₂_diff : ∀ pt ∈ U, DifferentiableAt ℝ A₂ pt)
    (hT₁_diff : ∀ pt ∈ U, DifferentiableAt ℝ T₁ pt)
    (hT₂_diff : ∀ pt ∈ U, DifferentiableAt ℝ T₂ pt)
    (hLame : IsCombescurePair U A₁ A₂ p q) :
    InPlaneEquilibrium U A₁ A₂ T₁ T₂ ↔
      IsCombescurePair U (combescureStressA₁ T₂ A₁) (combescureStressA₂ T₁ A₂) p q := by
  have hA₁b : combescureStressA₁ T₂ A₁ = fun z ↦ T₂ z * A₁ z :=
    funext (combescureStressA₁_def T₂ A₁)
  have hA₂b : combescureStressA₂ T₁ A₂ = fun z ↦ T₁ z * A₂ z :=
    funext (combescureStressA₂_def T₁ A₂)
  rw [InPlaneEquilibrium_def, IsCombescurePair_def, hA₁b, hA₂b]
  rw [IsCombescurePair_def] at hLame
  constructor
  · intro heq pt hpt
    obtain ⟨hL1, hL2⟩ := hLame pt hpt
    obtain ⟨hE1, hE2⟩ := heq pt hpt
    refine ⟨?_, ?_⟩
    · rw [partialY_mul (hT₂_diff pt hpt) (hA₁_diff pt hpt), hL1]
      have hTy : partialY T₂ pt = -(partialY A₁ pt / A₁ pt) * (T₂ pt - T₁ pt) := by linarith
      rw [hTy, hL1]; field_simp [hA₁_ne pt hpt]; ring
    · rw [partialX_mul (hT₁_diff pt hpt) (hA₂_diff pt hpt), hL2]
      have hTx : partialX T₁ pt = -(partialX A₂ pt / A₂ pt) * (T₁ pt - T₂ pt) := by linarith
      rw [hTx, hL2]; field_simp [hA₂_ne pt hpt]; ring
  · intro hcomb pt hpt
    obtain ⟨hL1, hL2⟩ := hLame pt hpt
    obtain ⟨hC1, hC2⟩ := hcomb pt hpt
    rw [partialY_mul (hT₂_diff pt hpt) (hA₁_diff pt hpt)] at hC1
    rw [partialX_mul (hT₁_diff pt hpt) (hA₂_diff pt hpt)] at hC2
    dsimp only at hC1 hC2
    refine ⟨?_, ?_⟩
    · field_simp [hA₂_ne pt hpt]
      linear_combination hC2 - T₂ pt * hL2
    · field_simp [hA₁_ne pt hpt]
      linear_combination hC1 - T₁ pt * hL1

/-! ### Combescure triplet matrix, O-surface metric, and first integrals -/

/-- Constant `3 × 3` symmetric metric matrix `Λ` defining the O-surface orthogonality
(`\eqref{eq:orthogonality}`, `main.tex:252-257`). -/
def oSurfaceMetric (q_n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, -q_n, 0; 1, 0, 0]

theorem oSurfaceMetric_def (q_n : ℝ) :
    oSurfaceMetric q_n = !![0, 0, 1; 0, -q_n, 0; 1, 0, 0] := by rfl

/-- Tangent row vector `\mathbf{H} = (H_0, A_1, \overline{A}_1)` of the Combescure triplet
`(N, r, \overline{r})` (`main.tex:229`). -/
def oSurfaceVecH (H₀ A₁ A₁b : ℝ) : Fin 3 → ℝ := ![H₀, A₁, A₁b]

theorem oSurfaceVecH_def (H₀ A₁ A₁b : ℝ) :
    oSurfaceVecH H₀ A₁ A₁b = ![H₀, A₁, A₁b] := by rfl

/-- Tangent row vector `\mathbf{K} = (K_0, A_2, \overline{A}_2)` of the Combescure triplet
`(N, r, \overline{r})` (`main.tex:230`). -/
def oSurfaceVecK (K₀ A₂ A₂b : ℝ) : Fin 3 → ℝ := ![K₀, A₂, A₂b]

theorem oSurfaceVecK_def (K₀ A₂ A₂b : ℝ) :
    oSurfaceVecK K₀ A₂ A₂b = ![K₀, A₂, A₂b] := by rfl

/-- The `3 × 3` matrix `\mathbf{R} = (\mathbf{N}, \mathbf{r}, \overline{\mathbf{r}})` of the
Combescure-related triplet `(\Sigma_\circ, \Sigma, \overline{\Sigma})` (`main.tex:232`). -/
def oSurfaceTripletMatrix (N r rbar : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ ![N, r, rbar] j i

theorem oSurfaceTripletMatrix_def (N r rbar : Space3) :
    oSurfaceTripletMatrix N r rbar = fun i j ↦ ![N, r, rbar] j i := by rfl

private lemma differentiableAt_coord_space3 {f : Plane2 → Space3} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (i : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ f z i) pt :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp pt hf

private lemma partialX_coord_space3 {f : Plane2 → Space3} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (i : Fin 3) :
    partialX (fun z ↦ f z i) pt = partialX f pt i := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp pt hf.hasFDerivAt
  have hfn : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) = fun z ↦ f z i := rfl
  rw [partialX_def, ← hfn, hc.fderiv, ContinuousLinearMap.comp_apply, ← partialX_def]; rfl

private lemma partialY_coord_space3 {f : Plane2 → Space3} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (i : Fin 3) :
    partialY (fun z ↦ f z i) pt = partialY f pt i := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp pt hf.hasFDerivAt
  have hfn : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) = fun z ↦ f z i := rfl
  rw [partialY_def, ← hfn, hc.fderiv, ContinuousLinearMap.comp_apply, ← partialY_def]; rfl

private lemma oSurfaceTripletMatrix_cols {N r rbar : Plane2 → Space3} (i : Fin 3) :
    (fun z ↦ oSurfaceTripletMatrix (N z) (r z) (rbar z) i 0) = (fun z ↦ N z i) ∧
    (fun z ↦ oSurfaceTripletMatrix (N z) (r z) (rbar z) i 1) = (fun z ↦ r z i) ∧
    (fun z ↦ oSurfaceTripletMatrix (N z) (r z) (rbar z) i 2) = (fun z ↦ rbar z i) := by
  simp only [oSurfaceTripletMatrix_def]; exact ⟨rfl, rfl, rfl⟩

private lemma oSurfaceVecH_coords (H₀ A₁ A₁b : Plane2 → ℝ) :
    (fun z ↦ oSurfaceVecH (H₀ z) (A₁ z) (A₁b z) 0) = H₀ ∧
    (fun z ↦ oSurfaceVecH (H₀ z) (A₁ z) (A₁b z) 1) = A₁ ∧
    (fun z ↦ oSurfaceVecH (H₀ z) (A₁ z) (A₁b z) 2) = A₁b := by
  simp only [oSurfaceVecH_def]; exact ⟨rfl, rfl, rfl⟩

private lemma oSurfaceVecK_coords (K₀ A₂ A₂b : Plane2 → ℝ) :
    (fun z ↦ oSurfaceVecK (K₀ z) (A₂ z) (A₂b z) 0) = K₀ ∧
    (fun z ↦ oSurfaceVecK (K₀ z) (A₂ z) (A₂b z) 1) = A₂ ∧
    (fun z ↦ oSurfaceVecK (K₀ z) (A₂ z) (A₂b z) 2) = A₂b := by
  simp only [oSurfaceVecK_def]; exact ⟨rfl, rfl, rfl⟩

/-- **Combescure triplet matrix derivatives** `\mathbf{R}_x = \mathbf{X}\mathbf{H}` and
`\mathbf{R}_y = \mathbf{Y}\mathbf{K}` (`main.tex:233-237`). -/
theorem triplet_matrix_derivs {U : Set Plane2} (S : CurvatureLineSurface U)
    {rbar : Plane2 → Space3} {A₁b A₂b : Plane2 → ℝ}
    (hrbarx : ∀ z ∈ U, partialX rbar z = A₁b z • S.X z)
    (hrbary : ∀ z ∈ U, partialY rbar z = A₂b z • S.Y z)
    {pt : Plane2} (hpt : pt ∈ U) (hrbar : DifferentiableAt ℝ rbar pt) :
    (∀ i j : Fin 3,
      partialX (fun z ↦ oSurfaceTripletMatrix (S.N z) (S.r z) (rbar z) i j) pt =
        S.X pt i * oSurfaceVecH (S.H₀ pt) (S.A₁ pt) (A₁b pt) j) ∧
    (∀ i j : Fin 3,
      partialY (fun z ↦ oSurfaceTripletMatrix (S.N z) (S.r z) (rbar z) i j) pt =
        S.Y pt i * oSurfaceVecK (S.K₀ pt) (S.A₂ pt) (A₂b pt) j) := by
  have hN_fun : S.N = ParametricSurface.unitNormal S.r := funext S.N_def
  have hNx : partialX S.N pt = S.H₀ pt • S.X pt := by
    rw [hN_fun, S.Nx_eq pt hpt, S.H₀_def]
  have hNy : partialY S.N pt = S.K₀ pt • S.Y pt := by
    rw [hN_fun, S.Ny_eq pt hpt, S.K₀_def]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨hc0, hc1, hc2⟩ := oSurfaceTripletMatrix_cols (N := S.N) (r := S.r) (rbar := rbar) i
    rw [oSurfaceVecH_def]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hc0, partialX_coord_space3 (S.differentiableAt_N hpt) i, hNx]; simp [mul_comm]
    · rw [hc1, partialX_coord_space3 (S.differentiableAt_r hpt) i, S.rx_eq pt hpt]; simp [mul_comm]
    · rw [hc2, partialX_coord_space3 hrbar i, hrbarx pt hpt]; simp [mul_comm]
  · obtain ⟨hc0, hc1, hc2⟩ := oSurfaceTripletMatrix_cols (N := S.N) (r := S.r) (rbar := rbar) i
    rw [oSurfaceVecK_def]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hc0, partialY_coord_space3 (S.differentiableAt_N hpt) i, hNy]; simp [mul_comm]
    · rw [hc1, partialY_coord_space3 (S.differentiableAt_r hpt) i, S.ry_eq pt hpt]; simp [mul_comm]
    · rw [hc2, partialY_coord_space3 hrbar i, hrbary pt hpt]; simp [mul_comm]

/-- **Compatibility of the triplet system (`\eqref{eq:compatibility_R}`, `main.tex:238-245`)**:
`\mathbf{H}_y = p \mathbf{K}`, `\mathbf{K}_x = q \mathbf{H}`, and the mixed-partial identity
`(\mathbf{X}\mathbf{H})_y = (\mathbf{Y}\mathbf{K})_x`. -/
theorem triplet_matrix_compatibility {U : Set Plane2} (S : CurvatureLineSurface U)
    {A₁b A₂b : Plane2 → ℝ} {pt : Plane2} (hpt : pt ∈ U)
    (hA₁b : DifferentiableAt ℝ A₁b pt) (hA₂b : DifferentiableAt ℝ A₂b pt)
    (hComb : IsCombescurePair U A₁b A₂b S.p S.q) :
    (∀ j : Fin 3,
      partialY (fun z ↦ oSurfaceVecH (S.H₀ z) (S.A₁ z) (A₁b z) j) pt =
        S.p pt * oSurfaceVecK (S.K₀ pt) (S.A₂ pt) (A₂b pt) j) ∧
    (∀ j : Fin 3,
      partialX (fun z ↦ oSurfaceVecK (S.K₀ z) (S.A₂ z) (A₂b z) j) pt =
        S.q pt * oSurfaceVecH (S.H₀ pt) (S.A₁ pt) (A₁b pt) j) ∧
    (∀ i j : Fin 3,
      partialY (fun z ↦ S.X z i * oSurfaceVecH (S.H₀ z) (S.A₁ z) (A₁b z) j) pt =
        partialX (fun z ↦ S.Y z i * oSurfaceVecK (S.K₀ z) (S.A₂ z) (A₂b z) j) pt) := by
  rw [IsCombescurePair_def] at hComb
  obtain ⟨hH0, hH1, hH2⟩ := oSurfaceVecH_coords S.H₀ S.A₁ A₁b
  obtain ⟨hK0, hK1, hK2⟩ := oSurfaceVecK_coords S.K₀ S.A₂ A₂b
  have hHfun : S.H₀ = fun z ↦ -S.κ₁ z * S.A₁ z := funext S.H₀_def
  have hKfun : S.K₀ = fun z ↦ -S.κ₂ z * S.A₂ z := funext S.K₀_def
  have hHy : ∀ j : Fin 3,
      partialY (fun z ↦ oSurfaceVecH (S.H₀ z) (S.A₁ z) (A₁b z) j) pt =
        S.p pt * oSurfaceVecK (S.K₀ pt) (S.A₂ pt) (A₂b pt) j := fun j ↦ by
    rw [oSurfaceVecK_def]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hH0, hHfun, S.H₀y_eq pt hpt, S.K₀_def]; rfl
    · rw [hH1, S.A₁y_eq pt hpt]; rfl
    · rw [hH2, (hComb pt hpt).1]; rfl
  have hKx : ∀ j : Fin 3,
      partialX (fun z ↦ oSurfaceVecK (S.K₀ z) (S.A₂ z) (A₂b z) j) pt =
        S.q pt * oSurfaceVecH (S.H₀ pt) (S.A₁ pt) (A₁b pt) j := fun j ↦ by
    rw [oSurfaceVecH_def]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hK0, hKfun, S.K₀x_eq pt hpt, S.H₀_def]; rfl
    · rw [hK1, S.A₂x_eq pt hpt]; rfl
    · rw [hK2, (hComb pt hpt).2]; rfl
  refine ⟨hHy, hKx, fun i j ↦ ?_⟩
  have hHd : DifferentiableAt ℝ (fun z ↦ oSurfaceVecH (S.H₀ z) (S.A₁ z) (A₁b z) j) pt := by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hH0]; exact S.differentiableAt_H₀ hpt
    · rw [hH1]; exact S.differentiableAt_A₁ hpt
    · rw [hH2]; exact hA₁b
  have hKd : DifferentiableAt ℝ (fun z ↦ oSurfaceVecK (S.K₀ z) (S.A₂ z) (A₂b z) j) pt := by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hK0]; exact S.differentiableAt_K₀ hpt
    · rw [hK1]; exact S.differentiableAt_A₂ hpt
    · rw [hK2]; exact hA₂b
  have hXd := differentiableAt_coord_space3 (S.differentiableAt_X hpt) i
  have hYd := differentiableAt_coord_space3 (S.differentiableAt_Y hpt) i
  have hXy : partialY (fun z ↦ S.X z i) pt = S.q pt * S.Y pt i := by
    rw [partialY_coord_space3 (S.differentiableAt_X hpt) i, S.Xy_eq pt hpt]; rfl
  have hYx : partialX (fun z ↦ S.Y z i) pt = S.p pt * S.X pt i := by
    rw [partialX_coord_space3 (S.differentiableAt_Y hpt) i, S.Yx_eq pt hpt]; rfl
  rw [partialY_mul hXd hHd, partialX_mul hYd hKd, hXy, hYx, hHy j, hKx j]; ring

/-- Explicit expansion of the bilinear pairing `\mathbf{H} \Lambda \mathbf{K}^T`
(`\eqref{eq:orthogonality}`). -/
theorem oSurfacePairing_eq (q_n H₀ A₁ A₁b K₀ A₂ A₂b : ℝ) :
    oSurfaceVecH H₀ A₁ A₁b ⬝ᵥ (oSurfaceMetric q_n *ᵥ oSurfaceVecK K₀ A₂ A₂b) =
      H₀ * A₂b - q_n * A₁ * A₂ + A₁b * K₀ := by
  rw [oSurfaceVecH_def, oSurfaceVecK_def, oSurfaceMetric_def]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **Out-of-plane equilibrium equals `Λ`-orthogonality `H Λ K^T = 0`**
(`main.tex:248-258`). -/
theorem outOfPlaneEquilibrium_iff_oSurfaceOrthogonal
    {A₁ A₂ κ₁ κ₂ T₁ T₂ q_n : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    κ₁ * T₁ + κ₂ * T₂ + q_n = 0 ↔
      oSurfaceVecH (-κ₁ * A₁) A₁ (T₂ * A₁) ⬝ᵥ
        (oSurfaceMetric q_n *ᵥ oSurfaceVecK (-κ₂ * A₂) A₂ (T₁ * A₂)) = 0 := by
  rw [oSurfacePairing_eq]
  have hid : (-κ₁ * A₁) * (T₁ * A₂) - q_n * A₁ * A₂ + (T₂ * A₁) * (-κ₂ * A₂) =
      -(A₁ * A₂) * (κ₁ * T₁ + κ₂ * T₂ + q_n) := by ring
  rw [hid, neg_mul, neg_eq_zero, mul_eq_zero]
  constructor
  · intro h; exact Or.inr h
  · rintro (hprod | h)
    · exfalso; exact mul_ne_zero hA₁ hA₂ hprod
    · exact h

/-- **First integrals of the O-surface system (`\eqref{eq:HK_norm}`, `\eqref{eq:first_integral}`)**:
if `H_y = p K`, `K_x = q H`, and `H Λ K^T = 0`, then
`f = -(2 \overline{A}_1 H_0 - q_n A_1^2)` satisfies `f_y = 0` and
`g = -(2 \overline{A}_2 K_0 - q_n A_2^2)` satisfies `g_x = 0`. -/
theorem firstIntegrals_dependsOnlyOn {U : Set Plane2}
    {H₀ K₀ A₁ A₂ A₁b A₂b p q : Plane2 → ℝ} {q_n : ℝ}
    (hH₀ : ∀ pt ∈ U, DifferentiableAt ℝ H₀ pt)
    (hK₀ : ∀ pt ∈ U, DifferentiableAt ℝ K₀ pt)
    (hA₁ : ∀ pt ∈ U, DifferentiableAt ℝ A₁ pt)
    (hA₂ : ∀ pt ∈ U, DifferentiableAt ℝ A₂ pt)
    (hA₁b : ∀ pt ∈ U, DifferentiableAt ℝ A₁b pt)
    (hA₂b : ∀ pt ∈ U, DifferentiableAt ℝ A₂b pt)
    (hMC : IsCombescurePair U H₀ K₀ p q)
    (hLame : IsCombescurePair U A₁ A₂ p q)
    (hComb : IsCombescurePair U A₁b A₂b p q)
    (horth : ∀ pt ∈ U, H₀ pt * A₂b pt - q_n * A₁ pt * A₂ pt + A₁b pt * K₀ pt = 0) :
    DependsOnlyOnX U (fun z ↦ -(2 * A₁b z * H₀ z - q_n * A₁ z ^ 2)) ∧
    DependsOnlyOnY U (fun z ↦ -(2 * A₂b z * K₀ z - q_n * A₂ z ^ 2)) := by
  rw [DependsOnlyOnX_def, DependsOnlyOnY_def]
  rw [IsCombescurePair_def] at hMC hLame hComb
  refine ⟨fun pt hpt ↦ ?_, fun pt hpt ↦ ?_⟩
  · have hd2A := (hA₁b pt hpt).const_mul (2 : ℝ)
    have hdAsq := (hA₁ pt hpt).fun_pow 2
    rw [partialY_neg, partialY_sub (hd2A.fun_mul (hH₀ pt hpt)) (hdAsq.const_mul q_n),
      partialY_mul hd2A (hH₀ pt hpt), partialY_const_mul (2 : ℝ) (hA₁b pt hpt),
      partialY_const_mul q_n hdAsq, partialY_sq (hA₁ pt hpt),
      (hComb pt hpt).1, (hMC pt hpt).1, (hLame pt hpt).1]
    linear_combination -2 * p pt * horth pt hpt
  · have hd2A := (hA₂b pt hpt).const_mul (2 : ℝ)
    have hdAsq := (hA₂ pt hpt).fun_pow 2
    rw [partialX_neg, partialX_sub (hd2A.fun_mul (hK₀ pt hpt)) (hdAsq.const_mul q_n),
      partialX_mul hd2A (hK₀ pt hpt), partialX_const_mul (2 : ℝ) (hA₂b pt hpt),
      partialX_const_mul q_n hdAsq, partialX_sq (hA₂ pt hpt),
      (hComb pt hpt).2, (hMC pt hpt).2, (hLame pt hpt).2]
    linear_combination -2 * q pt * horth pt hpt

/-- **Rogers–Schief algebraic constraint (`\eqref{eq:constraint}`, `main.tex:280-283`)**:
under the first integrals `2 \overline{A}_1 H_0 - q_n A_1^2 = -f` and
`2 \overline{A}_2 K_0 - q_n A_2^2 = -g` with `H_0 K_0 ≠ 0`, out-of-plane equilibrium
`H_0 \overline{A}_2 + K_0 \overline{A}_1 - q_n A_1 A_2 = 0` holds if and only if
`f K_0^2 + g H_0^2 = q_n (H_0 A_2 - K_0 A_1)^2`. -/
theorem firstIntegrals_constraint_iff
    {H₀ K₀ A₁ A₂ A₁b A₂b f g q_n : ℝ}
    (hH₀ : H₀ ≠ 0) (hK₀ : K₀ ≠ 0)
    (hf : 2 * A₁b * H₀ - q_n * A₁ ^ 2 = -f)
    (hg : 2 * A₂b * K₀ - q_n * A₂ ^ 2 = -g) :
    H₀ * A₂b - q_n * A₁ * A₂ + A₁b * K₀ = 0 ↔
      f * K₀ ^ 2 + g * H₀ ^ 2 = q_n * (H₀ * A₂ - K₀ * A₁) ^ 2 := by
  have hid :
      (f * K₀ ^ 2 + g * H₀ ^ 2) - q_n * (H₀ * A₂ - K₀ * A₁) ^ 2 =
        -2 * H₀ * K₀ * (H₀ * A₂b - q_n * A₁ * A₂ + A₁b * K₀) := by
    linear_combination K₀ ^ 2 * hf + H₀ ^ 2 * hg
  constructor
  · intro horth; rw [horth, mul_zero] at hid; exact sub_eq_zero.mp hid
  · intro hcon
    rw [hcon, sub_self] at hid
    rcases mul_eq_zero.mp hid.symm with hc | horth
    · exact False.elim (mul_ne_zero (mul_ne_zero (by norm_num) hH₀) hK₀ hc)
    · exact horth

/-! ### Membrane O surfaces, Theorem 3.1, and Guichard duality -/

/-- A **membrane O surface** (`main.tex:259-260`): a curvature-line surface `S` equipped with
in-plane normal stress resultants `T₁, T₂` in equilibrium under constant purely normal load `q_n`.
-/
structure MembraneOSurface (U : Set Plane2) (q_n : ℝ) extends CurvatureLineSurface U where
  /-- First in-plane normal stress resultant `T₁`. -/
  T₁ : Plane2 → ℝ
  /-- Second in-plane normal stress resultant `T₂`. -/
  T₂ : Plane2 → ℝ
  /-- `T₁` is differentiable on `U`. -/
  differentiable_T₁ : ∀ pt ∈ U, DifferentiableAt ℝ T₁ pt
  /-- `T₂` is differentiable on `U`. -/
  differentiable_T₂ : ∀ pt ∈ U, DifferentiableAt ℝ T₂ pt
  /-- Shell membrane equilibrium equations (`\eqref{eq:membrane_equilibrium}`). -/
  equilibrium : MembraneEquilibrium U A₁ A₂ κ₁ κ₂ T₁ T₂ q_n

/-- **Explicit stress resultant formulas from the first integrals (`\eqref{eq:first_integral}`)**:
whenever `(T₁, T₂)` satisfies `2 (T₂ A₁) H₀ - q_n A₁² = -f` and `2 (T₁ A₂) K₀ - q_n A₂² = -g`
with `H₀ ≠ 0`, `K₀ ≠ 0`, `A₁ ≠ 0`, `A₂ ≠ 0`, then
`T₁ = (q_n A₂² - g) / (2 A₂ K₀)` and `T₂ = (q_n A₁² - f) / (2 A₁ H₀)`. -/
theorem rogers_schief_stress_formulas
    {H₀ K₀ A₁ A₂ T₁ T₂ f g q_n : ℝ}
    (hH₀ : H₀ ≠ 0) (hK₀ : K₀ ≠ 0) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (hf : 2 * (T₂ * A₁) * H₀ - q_n * A₁ ^ 2 = -f)
    (hg : 2 * (T₁ * A₂) * K₀ - q_n * A₂ ^ 2 = -g) :
    T₁ = (q_n * A₂ ^ 2 - g) / (2 * A₂ * K₀) ∧
      T₂ = (q_n * A₁ ^ 2 - f) / (2 * A₁ * H₀) :=
  ⟨by field_simp [hA₂, hK₀]; linarith, by field_simp [hA₁, hH₀]; linarith⟩

/-- **Theorem 3.1 with explicit stress determination and uniqueness (`main.tex:287-291`)**:
combines `rogers_schief_membrane_equilibrium_iff` with the explicit formula and uniqueness of the
stress resultants `(T₁, T₂)` determined from `(f, g)` via `\eqref{eq:first_integral}`. -/
theorem rogers_schief_membrane_equilibrium_determined
    {U : Set Plane2} (S : CurvatureLineSurface U) (q_n : ℝ)
    (hH₀ : ∀ pt ∈ U, S.H₀ pt ≠ 0) (hK₀ : ∀ pt ∈ U, S.K₀ pt ≠ 0) :
    ((∃ T₁ T₂ : Plane2 → ℝ,
        (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) ∧
        (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) ∧
        MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n) ↔
      (∃ f g : Plane2 → ℝ,
        (∀ pt ∈ U, DifferentiableAt ℝ f pt) ∧
        (∀ pt ∈ U, DifferentiableAt ℝ g pt) ∧
        DependsOnlyOnX U f ∧
        DependsOnlyOnY U g ∧
        ∀ pt ∈ U,
          f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
            q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2)) ∧
    (∀ T₁ T₂ : Plane2 → ℝ,
      (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) →
      (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) →
      MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n →
      ∃ f g : Plane2 → ℝ,
        (∀ pt ∈ U, DifferentiableAt ℝ f pt) ∧
        (∀ pt ∈ U, DifferentiableAt ℝ g pt) ∧
        DependsOnlyOnX U f ∧
        DependsOnlyOnY U g ∧
        (∀ pt ∈ U,
          f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
            q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2) ∧
        (∀ pt ∈ U,
          2 * combescureStressA₁ T₂ S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
          2 * combescureStressA₂ T₁ S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt ∧
          T₁ pt = (q_n * S.A₂ pt ^ 2 - g pt) / (2 * S.A₂ pt * S.K₀ pt) ∧
          T₂ pt = (q_n * S.A₁ pt ^ 2 - f pt) / (2 * S.A₁ pt * S.H₀ pt))) ∧
    (∀ f g : Plane2 → ℝ,
      (∀ pt ∈ U, DifferentiableAt ℝ f pt) →
      (∀ pt ∈ U, DifferentiableAt ℝ g pt) →
      DependsOnlyOnX U f →
      DependsOnlyOnY U g →
      (∀ pt ∈ U,
        f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
          q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2) →
      let T₁ : Plane2 → ℝ := fun z ↦ (q_n * S.A₂ z ^ 2 - g z) / (2 * S.A₂ z * S.K₀ z)
      let T₂ : Plane2 → ℝ := fun z ↦ (q_n * S.A₁ z ^ 2 - f z) / (2 * S.A₁ z * S.H₀ z)
      (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) ∧
      (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) ∧
      MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n ∧
      (∀ pt ∈ U,
        2 * combescureStressA₁ T₂ S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
        2 * combescureStressA₂ T₁ S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt) ∧
      (∀ T₁' T₂' : Plane2 → ℝ,
        (∀ pt ∈ U,
          2 * combescureStressA₁ T₂' S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
          2 * combescureStressA₂ T₁' S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt) →
        ∀ pt ∈ U, T₁' pt = T₁ pt ∧ T₂' pt = T₂ pt)) := by
  have hMC : IsCombescurePair U S.H₀ S.K₀ S.p S.q := (IsCombescurePair_def _ _ _ _ _).mpr
    fun pt hpt ↦ by
      have hHfun : (fun z ↦ -S.κ₁ z * S.A₁ z) = S.H₀ := funext fun z ↦ (S.H₀_def z).symm
      have hKfun : (fun z ↦ -S.κ₂ z * S.A₂ z) = S.K₀ := funext fun z ↦ (S.K₀_def z).symm
      have h1 := S.H₀y_eq pt hpt; have h2 := S.K₀x_eq pt hpt
      rw [hHfun, ← S.K₀_def pt] at h1; rw [hKfun, ← S.H₀_def pt] at h2
      exact ⟨h1, h2⟩
  have hLame : IsCombescurePair U S.A₁ S.A₂ S.p S.q := (IsCombescurePair_def _ _ _ _ _).mpr
    fun pt hpt ↦ ⟨S.A₁y_eq pt hpt, S.A₂x_eq pt hpt⟩
  have hfwd :
      ∀ T₁ T₂ : Plane2 → ℝ,
        (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) → (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) →
        MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n →
        ∃ f g : Plane2 → ℝ,
          (∀ pt ∈ U, DifferentiableAt ℝ f pt) ∧ (∀ pt ∈ U, DifferentiableAt ℝ g pt) ∧
          DependsOnlyOnX U f ∧ DependsOnlyOnY U g ∧
          (∀ pt ∈ U,
            f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
              q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2) ∧
          (∀ pt ∈ U,
            2 * combescureStressA₁ T₂ S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
            2 * combescureStressA₂ T₁ S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt ∧
            T₁ pt = (q_n * S.A₂ pt ^ 2 - g pt) / (2 * S.A₂ pt * S.K₀ pt) ∧
            T₂ pt = (q_n * S.A₁ pt ^ 2 - f pt) / (2 * S.A₁ pt * S.H₀ pt)) := by
    intro T₁ T₂ hT₁ hT₂ heq
    obtain ⟨hin, hout⟩ := (MembraneEquilibrium_def _ _ _ _ _ _ _ _).mp heq
    let A₁b := combescureStressA₁ T₂ S.A₁
    let A₂b := combescureStressA₂ T₁ S.A₂
    have hA₁b : ∀ pt ∈ U, DifferentiableAt ℝ A₁b pt := fun pt hpt ↦ by
      rw [show A₁b = fun z ↦ T₂ z * S.A₁ z from funext (combescureStressA₁_def T₂ S.A₁)]
      exact (hT₂ pt hpt).fun_mul (S.differentiableAt_A₁ hpt)
    have hA₂b : ∀ pt ∈ U, DifferentiableAt ℝ A₂b pt := fun pt hpt ↦ by
      rw [show A₂b = fun z ↦ T₁ z * S.A₂ z from funext (combescureStressA₂_def T₁ S.A₂)]
      exact (hT₁ pt hpt).fun_mul (S.differentiableAt_A₂ hpt)
    have hComb := (inPlaneEquilibrium_iff_combescure
      (fun pt hpt ↦ S.A₁_ne_zero hpt) (fun pt hpt ↦ S.A₂_ne_zero hpt)
      (fun pt hpt ↦ S.differentiableAt_A₁ hpt) (fun pt hpt ↦ S.differentiableAt_A₂ hpt)
      hT₁ hT₂ hLame).mp hin
    have horth : ∀ pt ∈ U,
        S.H₀ pt * A₂b pt - q_n * S.A₁ pt * S.A₂ pt + A₁b pt * S.K₀ pt = 0 := fun pt hpt ↦ by
      have h1 := (outOfPlaneEquilibrium_iff_oSurfaceOrthogonal
        (S.A₁_ne_zero hpt) (S.A₂_ne_zero hpt)).mp (hout pt hpt)
      rw [oSurfacePairing_eq] at h1
      simpa [S.H₀_def, S.K₀_def, A₁b, A₂b, combescureStressA₁_def, combescureStressA₂_def] using
        h1
    let f : Plane2 → ℝ := fun z ↦ -(2 * A₁b z * S.H₀ z - q_n * S.A₁ z ^ 2)
    let g : Plane2 → ℝ := fun z ↦ -(2 * A₂b z * S.K₀ z - q_n * S.A₂ z ^ 2)
    have hf_diff : ∀ pt ∈ U, DifferentiableAt ℝ f pt := fun pt hpt ↦
      (((hA₁b pt hpt).const_mul 2).fun_mul (S.differentiableAt_H₀ hpt) |>.fun_sub
        (((S.differentiableAt_A₁ hpt).fun_pow 2).const_mul q_n)).fun_neg
    have hg_diff : ∀ pt ∈ U, DifferentiableAt ℝ g pt := fun pt hpt ↦
      (((hA₂b pt hpt).const_mul 2).fun_mul (S.differentiableAt_K₀ hpt) |>.fun_sub
        (((S.differentiableAt_A₂ hpt).fun_pow 2).const_mul q_n)).fun_neg
    have hdep := firstIntegrals_dependsOnlyOn
      (fun pt hpt ↦ S.differentiableAt_H₀ hpt) (fun pt hpt ↦ S.differentiableAt_K₀ hpt)
      (fun pt hpt ↦ S.differentiableAt_A₁ hpt) (fun pt hpt ↦ S.differentiableAt_A₂ hpt)
      hA₁b hA₂b hMC hLame hComb horth
    refine ⟨f, g, hf_diff, hg_diff, hdep.1, hdep.2, fun pt hpt ↦ ?_, fun pt hpt ↦ ?_⟩
    · exact (firstIntegrals_constraint_iff (hH₀ pt hpt) (hK₀ pt hpt)
        (by simp [f]) (by simp [g])).mp (horth pt hpt)
    · have hf_eq : 2 * combescureStressA₁ T₂ S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt := by
        simp [f, A₁b]
      have hg_eq : 2 * combescureStressA₂ T₁ S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt := by
        simp [g, A₂b]
      have hsf := rogers_schief_stress_formulas (hH₀ pt hpt) (hK₀ pt hpt)
        (S.A₁_ne_zero hpt) (S.A₂_ne_zero hpt)
        (by simpa [combescureStressA₁_def] using hf_eq)
        (by simpa [combescureStressA₂_def] using hg_eq)
      exact ⟨hf_eq, hg_eq, hsf.1, hsf.2⟩
  have hbwd :
      ∀ f g : Plane2 → ℝ,
        (∀ pt ∈ U, DifferentiableAt ℝ f pt) → (∀ pt ∈ U, DifferentiableAt ℝ g pt) →
        DependsOnlyOnX U f → DependsOnlyOnY U g →
        (∀ pt ∈ U,
          f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
            q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2) →
        let T₁ : Plane2 → ℝ := fun z ↦ (q_n * S.A₂ z ^ 2 - g z) / (2 * S.A₂ z * S.K₀ z)
        let T₂ : Plane2 → ℝ := fun z ↦ (q_n * S.A₁ z ^ 2 - f z) / (2 * S.A₁ z * S.H₀ z)
        (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) ∧ (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) ∧
        MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n ∧
        (∀ pt ∈ U,
          2 * combescureStressA₁ T₂ S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
          2 * combescureStressA₂ T₁ S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt) ∧
        (∀ T₁' T₂' : Plane2 → ℝ,
          (∀ pt ∈ U,
            2 * combescureStressA₁ T₂' S.A₁ pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt ∧
            2 * combescureStressA₂ T₁' S.A₂ pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt) →
          ∀ pt ∈ U, T₁' pt = T₁ pt ∧ T₂' pt = T₂ pt) := by
    intro f g hf_diff hg_diff hfx hgy hcon
    rw [DependsOnlyOnX_def] at hfx; rw [DependsOnlyOnY_def] at hgy
    let T₁ : Plane2 → ℝ := fun z ↦ (q_n * S.A₂ z ^ 2 - g z) / (2 * S.A₂ z * S.K₀ z)
    let T₂ : Plane2 → ℝ := fun z ↦ (q_n * S.A₁ z ^ 2 - f z) / (2 * S.A₁ z * S.H₀ z)
    let A₁b := combescureStressA₁ T₂ S.A₁
    let A₂b := combescureStressA₂ T₁ S.A₂
    have hT₁_diff : ∀ pt ∈ U, DifferentiableAt ℝ T₁ pt := fun pt hpt ↦
      differentiableAt_fun_div
        ((((S.differentiableAt_A₂ hpt).fun_pow 2).const_mul q_n).fun_sub (hg_diff pt hpt))
        (((S.differentiableAt_A₂ hpt).const_mul 2).fun_mul (S.differentiableAt_K₀ hpt))
        (mul_ne_zero (mul_ne_zero two_ne_zero (S.A₂_ne_zero hpt)) (hK₀ pt hpt))
    have hT₂_diff : ∀ pt ∈ U, DifferentiableAt ℝ T₂ pt := fun pt hpt ↦
      differentiableAt_fun_div
        ((((S.differentiableAt_A₁ hpt).fun_pow 2).const_mul q_n).fun_sub (hf_diff pt hpt))
        (((S.differentiableAt_A₁ hpt).const_mul 2).fun_mul (S.differentiableAt_H₀ hpt))
        (mul_ne_zero (mul_ne_zero two_ne_zero (S.A₁_ne_zero hpt)) (hH₀ pt hpt))
    have hA₁b_diff : ∀ pt ∈ U, DifferentiableAt ℝ A₁b pt := fun pt hpt ↦ by
      rw [show A₁b = fun z ↦ T₂ z * S.A₁ z from funext (combescureStressA₁_def T₂ S.A₁)]
      exact (hT₂_diff pt hpt).fun_mul (S.differentiableAt_A₁ hpt)
    have hA₂b_diff : ∀ pt ∈ U, DifferentiableAt ℝ A₂b pt := fun pt hpt ↦ by
      rw [show A₂b = fun z ↦ T₁ z * S.A₂ z from funext (combescureStressA₂_def T₁ S.A₂)]
      exact (hT₁_diff pt hpt).fun_mul (S.differentiableAt_A₂ hpt)
    have hfiX : ∀ pt ∈ U, 2 * A₁b pt * S.H₀ pt - q_n * S.A₁ pt ^ 2 = -f pt := fun pt hpt ↦ by
      simp only [A₁b, combescureStressA₁_def, T₂]
      field_simp [S.A₁_ne_zero hpt, hH₀ pt hpt]; ring
    have hfiY : ∀ pt ∈ U, 2 * A₂b pt * S.K₀ pt - q_n * S.A₂ pt ^ 2 = -g pt := fun pt hpt ↦ by
      simp only [A₂b, combescureStressA₂_def, T₁]
      field_simp [S.A₂_ne_zero hpt, hK₀ pt hpt]; ring
    have horth : ∀ pt ∈ U,
        S.H₀ pt * A₂b pt - q_n * S.A₁ pt * S.A₂ pt + A₁b pt * S.K₀ pt = 0 := fun pt hpt ↦
      (firstIntegrals_constraint_iff (hH₀ pt hpt) (hK₀ pt hpt)
        (hfiX pt hpt) (hfiY pt hpt)).mpr (hcon pt hpt)
    have hComb : IsCombescurePair U A₁b A₂b S.p S.q := by
      rw [IsCombescurePair_def]; intro pt hpt; refine ⟨?_, ?_⟩
      · have hd2A := (hA₁b_diff pt hpt).const_mul (2 : ℝ)
        have hdAsq := (S.differentiableAt_A₁ hpt).fun_pow 2
        have hev : (fun z ↦ 2 * A₁b z * S.H₀ z - q_n * S.A₁ z ^ 2) =ᶠ[nhds pt]
            fun z ↦ -f z := by
          filter_upwards [S.isOpen_U.mem_nhds hpt] with z hz using hfiX z hz
        have hderiv : partialY (fun z ↦ 2 * A₁b z * S.H₀ z - q_n * S.A₁ z ^ 2) pt = 0 := by
          rw [partialY_def, hev.fderiv_eq, ← partialY_def, partialY_neg, hfx pt hpt, neg_zero]
        have hHy : partialY S.H₀ pt = S.p pt * S.K₀ pt :=
          (IsCombescurePair_def _ _ _ _ _).mp hMC pt hpt |>.1
        rw [partialY_sub (hd2A.fun_mul (S.differentiableAt_H₀ hpt)) (hdAsq.const_mul q_n),
          partialY_mul hd2A (S.differentiableAt_H₀ hpt),
          partialY_const_mul (2 : ℝ) (hA₁b_diff pt hpt), partialY_const_mul q_n hdAsq,
          partialY_sq (S.differentiableAt_A₁ hpt), hHy, S.A₁y_eq pt hpt] at hderiv
        have hmul : 2 * S.H₀ pt * (partialY A₁b pt - S.p pt * A₂b pt) = 0 := by
          linear_combination hderiv - 2 * S.p pt * horth pt hpt
        rcases mul_eq_zero.mp hmul with h2H | hres
        · exact False.elim (mul_ne_zero two_ne_zero (hH₀ pt hpt) h2H)
        · exact sub_eq_zero.mp hres
      · have hd2A := (hA₂b_diff pt hpt).const_mul (2 : ℝ)
        have hdAsq := (S.differentiableAt_A₂ hpt).fun_pow 2
        have hev : (fun z ↦ 2 * A₂b z * S.K₀ z - q_n * S.A₂ z ^ 2) =ᶠ[nhds pt]
            fun z ↦ -g z := by
          filter_upwards [S.isOpen_U.mem_nhds hpt] with z hz using hfiY z hz
        have hderiv : partialX (fun z ↦ 2 * A₂b z * S.K₀ z - q_n * S.A₂ z ^ 2) pt = 0 := by
          rw [partialX_def, hev.fderiv_eq, ← partialX_def, partialX_neg, hgy pt hpt, neg_zero]
        have hKx : partialX S.K₀ pt = S.q pt * S.H₀ pt :=
          (IsCombescurePair_def _ _ _ _ _).mp hMC pt hpt |>.2
        rw [partialX_sub (hd2A.fun_mul (S.differentiableAt_K₀ hpt)) (hdAsq.const_mul q_n),
          partialX_mul hd2A (S.differentiableAt_K₀ hpt),
          partialX_const_mul (2 : ℝ) (hA₂b_diff pt hpt), partialX_const_mul q_n hdAsq,
          partialX_sq (S.differentiableAt_A₂ hpt), hKx, S.A₂x_eq pt hpt] at hderiv
        have hmul : 2 * S.K₀ pt * (partialX A₂b pt - S.q pt * A₁b pt) = 0 := by
          linear_combination hderiv - 2 * S.q pt * horth pt hpt
        rcases mul_eq_zero.mp hmul with h2K | hres
        · exact False.elim (mul_ne_zero two_ne_zero (hK₀ pt hpt) h2K)
        · exact sub_eq_zero.mp hres
    refine ⟨hT₁_diff, hT₂_diff, (MembraneEquilibrium_def _ _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (inPlaneEquilibrium_iff_combescure
        (fun pt hpt ↦ S.A₁_ne_zero hpt) (fun pt hpt ↦ S.A₂_ne_zero hpt)
        (fun pt hpt ↦ S.differentiableAt_A₁ hpt) (fun pt hpt ↦ S.differentiableAt_A₂ hpt)
        hT₁_diff hT₂_diff hLame).mpr hComb
    · intro pt hpt
      rw [outOfPlaneEquilibrium_iff_oSurfaceOrthogonal (S.A₁_ne_zero hpt) (S.A₂_ne_zero hpt),
        oSurfacePairing_eq, ← S.H₀_def pt, ← S.K₀_def pt]
      simpa [A₁b, A₂b, combescureStressA₁_def, combescureStressA₂_def] using horth pt hpt
    · exact fun pt hpt ↦ ⟨hfiX pt hpt, hfiY pt hpt⟩
    · intro T₁' T₂' hfi' pt hpt
      obtain ⟨hf', hg'⟩ := hfi' pt hpt
      rw [combescureStressA₁_def] at hf'; rw [combescureStressA₂_def] at hg'
      exact rogers_schief_stress_formulas (hH₀ pt hpt) (hK₀ pt hpt)
        (S.A₁_ne_zero hpt) (S.A₂_ne_zero hpt) hf' hg'
  refine ⟨⟨?_, ?_⟩, hfwd, hbwd⟩
  · rintro ⟨T₁, T₂, hT₁, hT₂, heq⟩
    obtain ⟨f, g, hf, hg, hfx, hgy, hcon, _⟩ := hfwd T₁ T₂ hT₁ hT₂ heq
    exact ⟨f, g, hf, hg, hfx, hgy, hcon⟩
  · rintro ⟨f, g, hf, hg, hfx, hgy, hcon⟩
    obtain ⟨hT₁, hT₂, heq, _, _⟩ := hbwd f g hf hg hfx hgy hcon
    exact ⟨_, _, hT₁, hT₂, heq⟩

/-- **Theorem 3.1 (`\cite{RogersSchief}`, Theorem 4.2, `main.tex:287-291`)**:
under the Gauss–Mainardi–Codazzi equations on `S : CurvatureLineSurface U` with nonvanishing
`H₀, K₀`, there exist stress resultants `(T₁, T₂)` placing the membrane in equilibrium under
constant normal load `q_n` if and only if there exist differentiable functions `f(x)` (`∂f/∂y = 0`)
and `g(y)` (`∂g/∂x = 0`) satisfying the constraint
`f(x) K_0^2 + g(y) H_0^2 = q_n (H_0 A_2 - K_0 A_1)^2`. -/
theorem rogers_schief_membrane_equilibrium_iff
    {U : Set Plane2} (S : CurvatureLineSurface U) (q_n : ℝ)
    (hH₀ : ∀ pt ∈ U, S.H₀ pt ≠ 0) (hK₀ : ∀ pt ∈ U, S.K₀ pt ≠ 0) :
    (∃ T₁ T₂ : Plane2 → ℝ,
      (∀ pt ∈ U, DifferentiableAt ℝ T₁ pt) ∧
      (∀ pt ∈ U, DifferentiableAt ℝ T₂ pt) ∧
      MembraneEquilibrium U S.A₁ S.A₂ S.κ₁ S.κ₂ T₁ T₂ q_n) ↔
    (∃ f g : Plane2 → ℝ,
      (∀ pt ∈ U, DifferentiableAt ℝ f pt) ∧
      (∀ pt ∈ U, DifferentiableAt ℝ g pt) ∧
      DependsOnlyOnX U f ∧
      DependsOnlyOnY U g ∧
      ∀ pt ∈ U,
        f pt * S.K₀ pt ^ 2 + g pt * S.H₀ pt ^ 2 =
          q_n * (S.H₀ pt * S.A₂ pt - S.K₀ pt * S.A₁ pt) ^ 2) :=
  (rogers_schief_membrane_equilibrium_determined S q_n hH₀ hK₀).1

/-- **Remark 3.2 (`main.tex:293-306`) — Guichard surface duality**:
for a surface and its Combescure associate with principal curvatures `κ₁, κ₂` and
`\overline{κ}_1, \overline{κ}_2` related by
`H_0 = -\kappa_1 A_1 = -\overline{\kappa}_1 \overline{A}_1` and
`K_0 = -\kappa_2 A_2 = -\overline{\kappa}_2 \overline{A}_2`, the Guichard condition
`1 / (κ₁ \overline{κ}_2) + 1 / (κ₂ \overline{κ}_1) = c` is equivalent (under the first
integrals `2 \overline{A}_1 A_1 - c H_0^2 = -f` and `2 \overline{A}_2 A_2 - c K_0^2 = -g`)
to `f A_2^2 + g A_1^2 = c (H_0 A_2 - K_0 A_1)^2`, formally obtained from
`\eqref{eq:constraint}` by swapping `(A_1, A_2) ↔ (H_0, K_0)`. -/
theorem guichard_surface_duality
    {A₁ A₂ H₀ K₀ A₁b A₂b κ₁ κ₂ κ₁b κ₂b f g c : ℝ}
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hH₀ : H₀ ≠ 0) (hK₀ : K₀ ≠ 0)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hκ₁b : κ₁b ≠ 0) (hκ₂b : κ₂b ≠ 0)
    (hH_rel₁ : H₀ = -κ₁ * A₁) (hH_rel₂ : H₀ = -κ₁b * A₁b)
    (hK_rel₁ : K₀ = -κ₂ * A₂) (hK_rel₂ : K₀ = -κ₂b * A₂b)
    (hf : 2 * A₁b * A₁ - c * H₀ ^ 2 = -f)
    (hg : 2 * A₂b * A₂ - c * K₀ ^ 2 = -g) :
    1 / (κ₁ * κ₂b) + 1 / (κ₂ * κ₁b) = c ↔
      f * A₂ ^ 2 + g * A₁ ^ 2 = c * (H₀ * A₂ - K₀ * A₁) ^ 2 := by
  have hguich : 1 / (κ₁ * κ₂b) + 1 / (κ₂ * κ₁b) = c ↔
      A₁ * A₂b - c * H₀ * K₀ + A₁b * A₂ = 0 := by
    have hHK : H₀ * K₀ ≠ 0 := mul_ne_zero hH₀ hK₀
    have hsub1 : (1 / (κ₁ * κ₂b)) * (H₀ * K₀) = A₁ * A₂b := by
      rw [hH_rel₁, hK_rel₂]; field_simp [hκ₁, hκ₂b]
    have hsub2 : (1 / (κ₂ * κ₁b)) * (H₀ * K₀) = A₁b * A₂ := by
      rw [hH_rel₂, hK_rel₁]; field_simp [hκ₂, hκ₁b]
    constructor
    · intro h
      have hmul := congrArg (· * (H₀ * K₀)) h
      rw [add_mul, hsub1, hsub2] at hmul; linarith
    · intro h
      rw [← hsub1, ← hsub2] at h
      have hfac : (1 / (κ₁ * κ₂b) + 1 / (κ₂ * κ₁b) - c) * (H₀ * K₀) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hres | hHK0
      · exact sub_eq_zero.mp hres
      · exact False.elim (hHK hHK0)
  rw [hguich, firstIntegrals_constraint_iff hA₁ hA₂ hf hg]
  have hsym : (A₁ * K₀ - A₂ * H₀) ^ 2 = (H₀ * A₂ - K₀ * A₁) ^ 2 := by ring
  rw [hsym]

end Papers.arxiv_2510_19284

end
