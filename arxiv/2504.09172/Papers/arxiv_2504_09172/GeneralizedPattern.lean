module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09172.CuspCirclePattern
public import Papers.arxiv_2504_09172.GeneralizedTriangle
public import Papers.arxiv_2504_09172.HorocyclePattern

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Generalized Hyperbolic Circle Patterns and Unified Combinatorial Flows

Unified single-edge variational potentials, surface-level admissible domains, Guo–Luo's smooth open
embedding theorem, and Xiong–Xu's unified combinatorial Ricci and Calabi flows across all nine
generalized hyperbolic circle pattern types `(ε, ε, δ) ∈ {-1, 0, 1}³`.

## Main declarations

- `GeneralizedCirclePattern.genTriWeightU`, `GeneralizedCirclePattern.genTriJacobianU`,
  `GeneralizedCirclePattern.hasFDerivAt_genTriBetaLeftU`,
  `GeneralizedCirclePattern.hasFDerivAt_genTriBetaRightU`,
  `GeneralizedCirclePattern.genTriJacobianU_negDef`, `GeneralizedCirclePattern.genTriPotentialU`,
  `GeneralizedCirclePattern.hasFDerivAt_genTriPotentialU`,
  `GeneralizedCirclePattern.strictConvexOn_genTriPotentialU`: unified single-edge smoothness,
  symmetric negative-definite angle Jacobian, Glickenstein–Thomas identity, and strictly convex
  potential across all nine types `(ε, ε, δ)`.
- `GeneralizedCirclePattern.genPatternAdmissibleU`,
  `GeneralizedCirclePattern.genPatternAdmissibleR`,
  `GeneralizedCirclePattern.genPatternAdmissibleR_eq_univ_pi`,
  `GeneralizedCirclePattern.const_zero_notMem_genPatternAdmissibleR_twoFaceSurface`: surface-level
  admissible conformal and radius domains, openness, convexity, nonemptiness, product equality for
  `ε ∈ {0, 1}`, and hyper-ideal (`ε = -1`) domain counterexample on `twoFaceSurface`.
- `GeneralizedCirclePattern.genPotentialU`, `GeneralizedCirclePattern.genCurvatureU`,
  `GeneralizedCirclePattern.genCurvature`, `GeneralizedCirclePattern.genLaplacianU`,
  `GeneralizedCirclePattern.strictConvexOn_genPotentialU`,
  `GeneralizedCirclePattern.genCurvature_smooth_open_embedding`: surface variational potential,
  curvature maps, symmetric negative-definite discrete Laplacian, and Guo–Luo smooth open embedding
  across all nine types.
- `GeneralizedCirclePattern.genRadiusFlowField`, `GeneralizedCirclePattern.genRicciFlowU`,
  `GeneralizedCirclePattern.genCalabiFlowU`, `GeneralizedCirclePattern.genRicciFlowR`,
  `GeneralizedCirclePattern.genCalabiFlowR`,
  `GeneralizedCirclePattern.isGlobalForwardODESol_genRadiusFlowField_iff`: unified combinatorial
  Ricci and Calabi flows in conformal and radius coordinates, specialization `@[simp]` bridges to
  `(1, 1, 0)` and `(0, 0, δ)`, and coordinate-transfer ODE equivalence.

## Source correspondence

Corresponds to `20250412.tex`, Section 1 (lines 110–202):
Guo–Luo smooth open embedding (`\label{Thm: GL}`, lines 148–151), unified combinatorial Ricci flow
(`\label{defn of comb flows}`, `\label{Eq: CRF}`, lines 178–190), and combinatorial Calabi flow
(`\label{Eq: CCF}`, lines 191–202).

-/
@[expose] public section
namespace Papers.arxiv_2504_09172
namespace GeneralizedCirclePattern
open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

/-! ### 1. Single-Edge Smoothness, Unified Angle-Variation Jacobian, and Potential -/

/-- Smoothness of `genTriCotOrCothLeftU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriCotOrCothLeftU {ε δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriCotOrCothLeftU ε δ θ p.1 p.2)
      (genTriAdmissibleU ε δ θ) := by
  have hθ_pos := pos_of_mem_angleInterval hθ
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hnum : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ -4 * θ ^ 2 + (ε : ℝ) * (p.1 ^ 2 - p.2 ^ 2))
        (genTriAdmissibleU ε 0 θ) := contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn)
    have hden : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 4 * θ * p.1) (genTriAdmissibleU ε 0 θ) :=
      contDiffOn_const.mul contDiff_fst.contDiffOn
    exact (hnum.div hden fun p hp ↦ mul_ne_zero (by positivity)
      (neg_of_mem_genUInterval hp.1).ne).congr fun _ _ ↦ by simp [genTriCotOrCothLeftU_def]
  · have hnum : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦
        (δ : ℝ) * (genVertexC (ε * δ) p.1 * genAngleC δ θ - genVertexC (ε * δ) p.2))
        (genTriAdmissibleU ε δ θ) := contDiffOn_const.mul
      ((((contDiff_genVertexC (ε * δ)).comp contDiff_fst).mul contDiff_const).sub
        ((contDiff_genVertexC (ε * δ)).comp contDiff_snd)).contDiffOn
    have hden : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genVertexS (ε * δ) p.1 * genAngleS δ θ)
        (genTriAdmissibleU ε δ θ) :=
      (((contDiff_genVertexS (ε * δ)).comp contDiff_fst).mul contDiff_const).contDiffOn
    exact (hnum.div hden fun p hp ↦ mul_ne_zero (genVertexS_neg hp.1).ne
      (genAngleS_pos hθ).ne').congr fun _ _ ↦ by simp [genTriCotOrCothLeftU_def, hδ0]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genTriBetaLeftU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriBetaLeftU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriBetaLeftU ε δ θ p.1 p.2)
      (genTriAdmissibleU ε δ θ) := by
  rcases hε with rfl | rfl | rfl
  · exact (contDiffOn_arccoth.comp (contDiffOn_genTriCotOrCothLeftU hθ)
      fun _ hp ↦ one_lt_genTriCotOrCothLeftU_neg_one hδ hθ hp).congr
      fun _ _ ↦ by simp [genTriBetaLeftU_def]
  · exact ((contDiff_const.mul contDiff_fst).contDiffOn).congr fun _ _ ↦ rfl
  · exact (contDiff_arccot.contDiffOn.comp (contDiffOn_genTriCotOrCothLeftU hθ)
      (mapsTo_univ _ _)).congr fun _ _ ↦ by simp [genTriBetaLeftU_def]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genTriBetaRightU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriBetaRightU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriBetaRightU ε δ θ p.1 p.2) (genTriAdmissibleU ε δ θ) :=
  ((contDiffOn_genTriBetaLeftU hε hδ hθ).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    fun _ hp ↦ swap_mem_genTriAdmissibleU hp).congr fun _ _ ↦ rfl

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genTriBetaLeft` on `genTriAdmissibleR ε δ θ`. -/
theorem contDiffOn_genTriBetaLeft {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ genTriBetaLeft ε δ θ q.1 q.2) (genTriAdmissibleR ε δ θ) :=
  ((contDiffOn_genTriBetaLeftU hε hδ hθ).comp
    (((contDiffOn_genUOfRadius (ε * δ)).comp contDiff_fst.contDiffOn
      fun _ (hq : _ ∈ genTriAdmissibleR ε δ θ) ↦ hq.1).prodMk
      ((contDiffOn_genUOfRadius (ε * δ)).comp contDiff_snd.contDiffOn
        fun _ (hq : _ ∈ genTriAdmissibleR ε δ θ) ↦ hq.2.1))
    fun _ (hq : _ ∈ genTriAdmissibleR ε δ θ) ↦
      (mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ hθ hq.1 hq.2.1).mp hq).congr
    fun _ _ ↦ rfl

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genTriBetaRight` on `genTriAdmissibleR ε δ θ`. -/
theorem contDiffOn_genTriBetaRight {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ genTriBetaRight ε δ θ q.1 q.2) (genTriAdmissibleR ε δ θ) :=
  ((contDiffOn_genTriBetaLeft hε hδ hθ).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    fun _ (hq : _ ∈ genTriAdmissibleR ε δ θ) ↦
      ⟨hq.2.1, hq.1, fun h1 ↦ by rw [genTriCoshLen_symm]; exact hq.2.2 h1⟩).congr fun _ _ ↦ rfl

/-- Smoothness of `genTriCoshLenU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriCoshLenU (ε δ : ℤ) (θ : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriCoshLenU ε δ θ p.1 p.2) (genTriAdmissibleU ε δ θ) := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hn : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 4 * θ ^ 2 + (ε : ℝ) * (p.1 ^ 2 + p.2 ^ 2))
        (genTriAdmissibleU ε 0 θ) := contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn)
    have hd : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2) (genTriAdmissibleU ε 0 θ) :=
      (contDiffOn_const.mul contDiff_fst.contDiffOn).mul contDiff_snd.contDiffOn
    exact (hn.div hd fun p hp ↦ mul_ne_zero
      (mul_ne_zero two_ne_zero (neg_of_mem_genUInterval hp.1).ne)
      (neg_of_mem_genUInterval hp.2.1).ne).congr fun _ _ ↦ by simp [genTriCoshLenU_def]
  · have hn : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (δ : ℝ) *
        (genVertexC (ε * δ) p.1 * genVertexC (ε * δ) p.2 - genAngleC δ θ))
        (genTriAdmissibleU ε δ θ) := contDiffOn_const.mul
      ((((contDiff_genVertexC (ε * δ)).comp contDiff_fst).mul
        ((contDiff_genVertexC (ε * δ)).comp contDiff_snd)).sub contDiff_const).contDiffOn
    have hd : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genVertexS (ε * δ) p.1 * genVertexS (ε * δ) p.2)
        (genTriAdmissibleU ε δ θ) := (((contDiff_genVertexS (ε * δ)).comp contDiff_fst).mul
      ((contDiff_genVertexS (ε * δ)).comp contDiff_snd)).contDiffOn
    exact (hn.div hd fun p hp ↦ mul_ne_zero (genVertexS_neg hp.1).ne
      (genVertexS_neg hp.2.1).ne).congr fun _ _ ↦ by simp [genTriCoshLenU_def, hδ0]

/-- Strictly positive single-edge off-diagonal Jacobian weight `w(u₁, u₂)` for `ε ∈ {-1, 1}`. -/
def genTriWeightU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : ℝ :=
  if δ = 0 then 2 * θ / (u₁ * u₂ * (genTriCoshLenU ε 0 θ u₁ u₂ ^ 2 - 1))
  else genAngleS δ θ /
    (genVertexS (ε * δ) u₁ * genVertexS (ε * δ) u₂ * (genTriCoshLenU ε δ θ u₁ u₂ ^ 2 - 1))
theorem genTriWeightU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriWeightU ε δ θ u₁ u₂ =
      if δ = 0 then 2 * θ / (u₁ * u₂ * (genTriCoshLenU ε 0 θ u₁ u₂ ^ 2 - 1))
      else genAngleS δ θ / (genVertexS (ε * δ) u₁ * genVertexS (ε * δ) u₂ *
        (genTriCoshLenU ε δ θ u₁ u₂ ^ 2 - 1)) := rfl
/-- Symmetry of `genTriWeightU` under swapping conformal coordinates `(u₁, u₂)`. -/
theorem genTriWeightU_symm (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriWeightU ε δ θ u₂ u₁ = genTriWeightU ε δ θ u₁ u₂ := by
  rw [genTriWeightU_def, genTriWeightU_def, genTriCoshLenU_symm ε 0 θ u₂ u₁,
    genTriCoshLenU_symm ε δ θ u₂ u₁]; split_ifs <;> ring
@[simp, grind =] theorem genTriWeightU_one_zero (θ : ℝ) :
    genTriWeightU 1 0 θ = cuspTriWeightU θ := by
  ext u₁ u₂; rw [genTriWeightU_def, cuspTriWeightU_def, genTriCoshLenU_one_zero]; simp

/-- Strict positivity of `genTriWeightU` on `genTriAdmissibleU ε δ θ` for `ε ∈ {-1, 1}`. -/
theorem genTriWeightU_pos {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : ℝ} (hθ : θ ∈ angleInterval δ) {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    0 < genTriWeightU ε δ θ p.1 p.2 := by
  have hc_sq : 0 < genTriCoshLenU ε δ θ p.1 p.2 ^ 2 - 1 := by
    nlinarith [one_lt_genTriCoshLenU_of_mem_admissibleU hε hδ hθ hp]
  have hθ_pos := pos_of_mem_angleInterval hθ
  by_cases hδ0 : δ = 0
  · subst hδ0; rw [genTriWeightU_def]; simp only [↓reduceIte]
    exact div_pos (by positivity) (mul_pos
      (mul_pos_of_neg_of_neg (neg_of_mem_genUInterval hp.1) (neg_of_mem_genUInterval hp.2.1)) hc_sq)
  · rw [genTriWeightU_def]; simp only [hδ0, ↓reduceIte]
    exact div_pos (genAngleS_pos hθ)
      (mul_pos (mul_pos_of_neg_of_neg (genVertexS_neg hp.1) (genVertexS_neg hp.2.1)) hc_sq)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genTriWeightU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriWeightU {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriWeightU ε δ θ p.1 p.2) (genTriAdmissibleU ε δ θ) := by
  have hcsq : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriCoshLenU ε δ θ p.1 p.2 ^ 2 - 1)
      (genTriAdmissibleU ε δ θ) := ((contDiffOn_genTriCoshLenU ε δ θ).pow 2).sub contDiffOn_const
  by_cases hδ0 : δ = 0
  · subst hδ0
    exact ((contDiffOn_const (c := 2 * θ)).div ((contDiff_fst.mul contDiff_snd).contDiffOn.mul hcsq)
      fun p hp ↦ mul_ne_zero (mul_ne_zero (neg_of_mem_genUInterval hp.1).ne
        (neg_of_mem_genUInterval hp.2.1).ne) (by
          have := one_lt_genTriCoshLenU_of_mem_admissibleU hε (Or.inr (Or.inl rfl)) hθ hp
          nlinarith)).congr fun _ _ ↦ by simp [genTriWeightU_def]
  · exact ((contDiffOn_const (c := genAngleS δ θ)).div
      ((((contDiff_genVertexS (ε * δ)).comp contDiff_fst).mul
        ((contDiff_genVertexS (ε * δ)).comp contDiff_snd)).contDiffOn.mul hcsq) fun p hp ↦
      mul_ne_zero (mul_ne_zero (genVertexS_neg hp.1).ne (genVertexS_neg hp.2.1).ne) (by
        have := one_lt_genTriCoshLenU_of_mem_admissibleU hε hδ hθ hp; nlinarith)).congr
      fun _ _ ↦ by simp [genTriWeightU_def, hδ0]

/-- Unified `2 × 2` angle-variation Jacobian `∂(β₁, β₂) / ∂(u₁, u₂)` for all nine types. -/
def genTriJacobianU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ε = 0 then horoTriJacobianU δ θ
  else let w := genTriWeightU ε δ θ u₁ u₂; let c := genTriCoshLenU ε δ θ u₁ u₂
    Matrix.of fun i j ↦ if i = j then -c * w else (ε : ℝ) * w
theorem genTriJacobianU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriJacobianU ε δ θ u₁ u₂ = if ε = 0 then horoTriJacobianU δ θ
      else let w := genTriWeightU ε δ θ u₁ u₂; let c := genTriCoshLenU ε δ θ u₁ u₂
        Matrix.of fun i j ↦ if i = j then -c * w else (ε : ℝ) * w := rfl
@[simp, grind =] theorem genTriJacobianU_zero (δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriJacobianU 0 δ θ u₁ u₂ = horoTriJacobianU δ θ := rfl
@[simp, grind =] theorem genTriJacobianU_one_zero (θ : ℝ) :
    genTriJacobianU 1 0 θ = cuspTriJacobianU θ := by
  ext u₁ u₂ i j; fin_cases i <;> fin_cases j <;> simp [genTriJacobianU_def]
/-- Invariance of `genTriJacobianU` under swapping conformal coordinates `(u₁, u₂)`. -/
theorem genTriJacobianU_swap (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriJacobianU ε δ θ u₂ u₁ = genTriJacobianU ε δ θ u₁ u₂ := by
  by_cases hε : ε = 0
  · subst hε; simp
  · simp only [genTriJacobianU_def, hε, ↓reduceIte, genTriWeightU_symm ε δ θ u₂ u₁,
      genTriCoshLenU_symm ε δ θ u₂ u₁]

/-- Symmetry of the single-edge angle-variation Jacobian `genTriJacobianU` across all nine types. -/
theorem genTriJacobianU_isSymm (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    (genTriJacobianU ε δ θ u₁ u₂).IsSymm := by
  by_cases hε : ε = 0
  · subst hε; simpa using isSymm_horoTriJacobianU δ θ
  · ext i j; fin_cases i <;> fin_cases j <;> simp [genTriJacobianU_def, hε]

/-- Smoothness of each entry of `genTriJacobianU` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriJacobianU_entry {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) (i j : Fin 2) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ genTriJacobianU ε δ θ p.1 p.2 i j)
      (genTriAdmissibleU ε δ θ) := by
  by_cases hε0 : ε = 0
  · subst hε0; simp only [genTriJacobianU_zero]; exact contDiffOn_const
  · have hε_pm : ε = 1 ∨ ε = -1 := by rcases hε with rfl | rfl | rfl <;> simp_all
    have hw := contDiffOn_genTriWeightU hε_pm hδ hθ
    have hc := (contDiffOn_genTriCoshLenU ε δ θ).neg.mul hw
    by_cases hij : i = j
    · exact hc.congr fun p _ ↦ by simp [genTriJacobianU_def, hε0, hij]
    · exact ((contDiffOn_const (c := (ε : ℝ))).mul hw).congr fun p _ ↦ by
        simp [genTriJacobianU_def, hε0, hij]

/-- Strict negative definiteness of `genTriJacobianU` on `genTriAdmissibleU ε δ θ` across all nine
types `(ε, ε, δ) ∈ {-1, 0, 1}³`. -/
theorem genTriJacobianU_negDef {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    dotProduct v ((genTriJacobianU ε δ θ p.1 p.2).mulVec v) < 0 := by
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  rcases hε with rfl | rfl | rfl
  · have hw := genTriWeightU_pos (Or.inr rfl) hδ hθ hp
    have hc := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inr rfl) hδ hθ hp
    simp only [genTriJacobianU_def, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.reduceNeg,
      Int.cast_neg, Int.cast_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    change v 0 * (-genTriCoshLenU (-1) δ θ p.1 p.2 * genTriWeightU (-1) δ θ p.1 p.2 * v 0 +
          -1 * genTriWeightU (-1) δ θ p.1 p.2 * v 1) +
        v 1 * (-1 * genTriWeightU (-1) δ θ p.1 p.2 * v 0 +
          -genTriCoshLenU (-1) δ θ p.1 p.2 * genTriWeightU (-1) δ θ p.1 p.2 * v 1) < 0
    have hinner : 0 < (genTriCoshLenU (-1) δ θ p.1 p.2 - 1) * (v 0 ^ 2 + v 1 ^ 2) +
        (v 0 + v 1) ^ 2 := add_pos_of_pos_of_nonneg (mul_pos (by linarith) hv_sq) (sq_nonneg _)
    nlinarith
  · rw [genTriJacobianU_zero]
    have hθ_ite : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ := by
      by_cases h1 : δ = 1 <;> simpa [angleInterval_def, h1] using hθ
    exact dotProduct_mulVec_horoTriJacobianU_neg hθ_ite hv
  · have hw := genTriWeightU_pos (Or.inl rfl) hδ hθ hp
    have hc := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inl rfl) hδ hθ hp
    simp only [genTriJacobianU_def, one_ne_zero, ↓reduceIte, Int.cast_one, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    change v 0 * (-genTriCoshLenU 1 δ θ p.1 p.2 * genTriWeightU 1 δ θ p.1 p.2 * v 0 +
          1 * genTriWeightU 1 δ θ p.1 p.2 * v 1) +
        v 1 * (1 * genTriWeightU 1 δ θ p.1 p.2 * v 0 +
          -genTriCoshLenU 1 δ θ p.1 p.2 * genTriWeightU 1 δ θ p.1 p.2 * v 1) < 0
    have hinner : 0 < (genTriCoshLenU 1 δ θ p.1 p.2 - 1) * (v 0 ^ 2 + v 1 ^ 2) +
        (v 0 - v 1) ^ 2 := add_pos_of_pos_of_nonneg (mul_pos (by linarith) hv_sq) (sq_nonneg _)
    nlinarith

/-- Glickenstein–Thomas linear-combination identity in conformal coordinates for `ε ∈ {-1, 1}`. -/
theorem genTriJacobianU_row_comb {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) {θ : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    if δ = 0 then
      genTriJacobianU ε 0 θ p.1 p.2 0 0 * p.1 + genTriJacobianU ε 0 θ p.1 p.2 0 1 * p.2 =
        -(4 * θ ^ 2 + (ε : ℝ) * (p.1 ^ 2 - p.2 ^ 2)) * genTriWeightU ε 0 θ p.1 p.2 / (2 * p.2)
    else
      genTriJacobianU ε δ θ p.1 p.2 0 0 * genVertexS (ε * δ) p.1 +
          genTriJacobianU ε δ θ p.1 p.2 0 1 * genVertexS (ε * δ) p.2 =
        genTriWeightU ε δ θ p.1 p.2 *
          ((δ : ℝ) * genAngleC δ θ - (δ : ℝ) * genVertexC (ε * δ) p.1 * genVertexC (ε * δ) p.2 +
            (ε : ℝ) * genVertexS (ε * δ) p.2 ^ 2) / genVertexS (ε * δ) p.2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp only [↓reduceIte, genTriJacobianU_def, hε0, genTriCoshLenU_def]
    change -((4 * θ ^ 2 + (ε : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) / (2 * p.1 * p.2)) *
          genTriWeightU ε 0 θ p.1 p.2 * p.1 +
        (ε : ℝ) * genTriWeightU ε 0 θ p.1 p.2 * p.2 = _
    have := (neg_of_mem_genUInterval hp.1).ne; have := (neg_of_mem_genUInterval hp.2.1).ne
    field_simp; ring
  · simp only [hδ0, ↓reduceIte, genTriJacobianU_def, hε0, genTriCoshLenU_def]
    change -((δ : ℝ) * (genVertexC (ε * δ) p.1 * genVertexC (ε * δ) p.2 - genAngleC δ θ) /
          (genVertexS (ε * δ) p.1 * genVertexS (ε * δ) p.2)) *
          genTriWeightU ε δ θ p.1 p.2 * genVertexS (ε * δ) p.1 +
        (ε : ℝ) * genTriWeightU ε δ θ p.1 p.2 * genVertexS (ε * δ) p.2 = _
    have := (genVertexS_neg hp.1).ne; have := (genVertexS_neg hp.2.1).ne
    field_simp; ring

private lemma hasFDerivAt_genTriCotOrCothLeftU {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ genTriCotOrCothLeftU ε δ θ x.1 x.2)
      ((if δ = 0 then p.2 / (2 * θ * p.1) * genTriCoshLenU ε 0 θ p.1 p.2
        else genVertexS (ε * δ) p.2 / (genVertexS (ε * δ) p.1 * genAngleS δ θ) *
          genTriCoshLenU ε δ θ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (if δ = 0 then -(ε : ℝ) * p.2 / (2 * θ * p.1)
        else -(ε : ℝ) * genVertexS (ε * δ) p.2 / (genVertexS (ε * δ) p.1 * genAngleS δ θ)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hθ_ne := (pos_of_mem_angleInterval hθ).ne'
    have hu1_ne := (neg_of_mem_genUInterval hp.1).ne
    have hu2_ne := (neg_of_mem_genUInterval hp.2.1).ne
    have hden_ne : 4 * θ * p.1 ≠ 0 := mul_ne_zero (by positivity) hu1_ne
    have hnum := (hasFDerivAt_const (-4 * θ ^ 2) p).add
      (((hfst.pow 2).sub (hsnd.pow 2)).const_mul (ε : ℝ))
    have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt p (hfst.const_mul (4 * θ))
    have hmul := hnum.mul hinv
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [genTriCotOrCothLeftU_def, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
    simp only [↓reduceIte, add_apply, sub_apply, smul_apply, zero_apply, Function.comp_apply,
      Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, genTriCoshLenU_def]
    field_simp; rcases hε with rfl | rfl <;> push_cast <;> ring
  · have hδ_pm : δ = 1 ∨ δ = -1 := by
      rcases hδ with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hδ0 rfl)
      · exact Or.inl rfl
    have hμ_pm : ε * δ = 1 ∨ ε * δ = -1 := by
      rcases hε with rfl | rfl <;> rcases hδ_pm with rfl | rfl <;> decide
    have hs1_ne := (genVertexS_neg hp.1).ne; have hs2_ne := (genVertexS_neg hp.2.1).ne
    have hsa_ne := (genAngleS_pos hθ).ne'
    have hden_ne := mul_ne_zero hs1_ne hsa_ne
    have hd_c1 := (hasDerivAt_genVertexC hμ_pm p.1).comp_hasFDerivAt p hfst
    have hd_c2 := (hasDerivAt_genVertexC hμ_pm p.2).comp_hasFDerivAt p hsnd
    have hd_s1 := (hasDerivAt_genVertexS (ε * δ) p.1).comp_hasFDerivAt p hfst
    have hnum := ((hd_c1.mul_const (genAngleC δ θ)).sub hd_c2).const_mul (δ : ℝ)
    have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt p (hd_s1.mul_const (genAngleS δ θ))
    have hmul := hnum.mul hinv
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [genTriCotOrCothLeftU_def, hδ0, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
    simp only [hδ0, ↓reduceIte, add_apply, sub_apply, smul_apply, Function.comp_apply,
      Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, genTriCoshLenU_def]
    have hpyth1 := genVertex_pyth hμ_pm p.1
    rw [Int.cast_mul] at hpyth1 ⊢; field_simp
    rcases hε with rfl | rfl <;> rcases hδ_pm with rfl | rfl <;>
      push_cast at hpyth1 ⊢ <;>
      [linear_combination -genAngleC 1 θ * v₁ * hpyth1;
       linear_combination genAngleC (-1) θ * v₁ * hpyth1;
       linear_combination -genAngleC 1 θ * v₁ * hpyth1;
       linear_combination genAngleC (-1) θ * v₁ * hpyth1]

/-- Fréchet derivative of `genTriBetaLeftU` on `genTriAdmissibleU` across all nine types. -/
theorem hasFDerivAt_genTriBetaLeftU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ genTriBetaLeftU ε δ θ x.1 x.2)
      ((genTriJacobianU ε δ θ p.1 p.2 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (genTriJacobianU ε δ θ p.1 p.2 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hθ_pos := pos_of_mem_angleInterval hθ
  rcases hε with rfl | rfl | rfl
  · have hq_gt := one_lt_genTriCotOrCothLeftU_neg_one hδ hθ hp
    have hd_comp := (hasDerivAt_arccoth hq_gt).comp_hasFDerivAt p
      (hasFDerivAt_genTriCotOrCothLeftU (Or.inr rfl) hδ hθ hp)
    have hpyth := one_add_eps_mul_genTriCotOrCothLeftU_sq (Or.inr rfl) hδ hθ hp.1 hp.2.1
    have hc_gt := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inr rfl) hδ hθ hp
    have hc_ne : genTriCoshLenU (-1) δ θ p.1 p.2 ^ 2 - 1 ≠ 0 := by nlinarith
    have hj00 : genTriJacobianU (-1) δ θ p.1 p.2 0 0 =
        -genTriCoshLenU (-1) δ θ p.1 p.2 * genTriWeightU (-1) δ θ p.1 p.2 := rfl
    have hj01 : genTriJacobianU (-1) δ θ p.1 p.2 0 1 =
        ((-1 : ℤ) : ℝ) * genTriWeightU (-1) δ θ p.1 p.2 := rfl
    refine (hd_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [genTriBetaLeftU_def])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
    rw [hj00, hj01]
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, genTriWeightU_def]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hpyth hc_ne ⊢
      have := (neg_of_mem_genUInterval hp.1).ne; have := (neg_of_mem_genUInterval hp.2.1).ne
      have := hθ_pos.ne'
      have hrad : genTriCotOrCothLeftU (-1) 0 θ p.1 p.2 ^ 2 - 1 =
          (genTriCoshLenU (-1) 0 θ p.1 p.2 ^ 2 - 1) * p.2 ^ 2 / (4 * θ ^ 2) := by
        linear_combination -hpyth
      rw [hrad]; field_simp; ring
    · simp only [hδ0, ↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hpyth ⊢
      have := (genVertexS_neg hp.1).ne; have := (genVertexS_neg hp.2.1).ne
      have := (genAngleS_pos hθ).ne'
      have hrad : genTriCotOrCothLeftU (-1) δ θ p.1 p.2 ^ 2 - 1 =
          (genTriCoshLenU (-1) δ θ p.1 p.2 ^ 2 - 1) *
            genVertexS ((-1 : ℤ) * δ) p.2 ^ 2 / genAngleS δ θ ^ 2 := by linear_combination -hpyth
      rw [hrad]; field_simp; ring
  · have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul
      (-(1 / 2 : ℝ) * horoTriScale δ θ)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [horoTriBetaLeftU_def])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
    simp [genTriJacobianU_zero]
  · have hd_comp := (hasDerivAt_arccot _).comp_hasFDerivAt p
      (hasFDerivAt_genTriCotOrCothLeftU (Or.inl rfl) hδ hθ hp)
    have hpyth := one_add_eps_mul_genTriCotOrCothLeftU_sq (Or.inl rfl) hδ hθ hp.1 hp.2.1
    have hc_gt := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inl rfl) hδ hθ hp
    have hc_ne : genTriCoshLenU 1 δ θ p.1 p.2 ^ 2 - 1 ≠ 0 := by nlinarith
    have hj00 : genTriJacobianU 1 δ θ p.1 p.2 0 0 =
        -genTriCoshLenU 1 δ θ p.1 p.2 * genTriWeightU 1 δ θ p.1 p.2 := rfl
    have hj01 : genTriJacobianU 1 δ θ p.1 p.2 0 1 =
        ((1 : ℤ) : ℝ) * genTriWeightU 1 δ θ p.1 p.2 := rfl
    refine (hd_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [genTriBetaLeftU_def])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
    rw [hj00, hj01]
    simp only [Int.cast_one, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, genTriWeightU_def]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [↓reduceIte, Int.cast_one, one_mul] at hpyth hc_ne ⊢
      have := (neg_of_mem_genUInterval hp.1).ne; have := (neg_of_mem_genUInterval hp.2.1).ne
      have := hθ_pos.ne'; rw [hpyth]; field_simp; ring
    · simp only [hδ0, ↓reduceIte, Int.cast_one, one_mul] at hpyth ⊢
      have hp1_mem : p.1 ∈ genUInterval δ := by simpa only [one_mul] using hp.1
      have hp2_mem : p.2 ∈ genUInterval δ := by simpa only [one_mul] using hp.2.1
      have := (genVertexS_neg hp1_mem).ne; have := (genVertexS_neg hp2_mem).ne
      have := (genAngleS_pos hθ).ne'; rw [hpyth]; field_simp; ring

/-- Fréchet derivative of `genTriBetaRightU` on `genTriAdmissibleU` across all nine types. -/
theorem hasFDerivAt_genTriBetaRightU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ genTriBetaRightU ε δ θ x.1 x.2)
      ((genTriJacobianU ε δ θ p.1 p.2 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (genTriJacobianU ε δ θ p.1 p.2 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let swapCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hd_comp := (hasFDerivAt_genTriBetaLeftU hε hδ hθ
    (p := (p.2, p.1)) (swap_mem_genTriAdmissibleU hp)).comp p swapCLM.hasFDerivAt
  refine (hd_comp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
  have hswap := genTriJacobianU_swap ε δ θ p.1 p.2
  have hsym := genTriJacobianU_isSymm ε δ θ p.1 p.2
  have h00 : genTriJacobianU ε δ θ p.2 p.1 0 0 = genTriJacobianU ε δ θ p.1 p.2 1 1 := by
    rw [congr_fun (congr_fun hswap 0) 0]
    by_cases hε0 : ε = 0 <;> simp [genTriJacobianU_def, hε0]
  have h01 : genTriJacobianU ε δ θ p.2 p.1 0 1 = genTriJacobianU ε δ θ p.1 p.2 1 0 := by
    rw [congr_fun (congr_fun hswap 0) 1]; exact congr_fun (congr_fun hsym 1) 0
  simp only [swapCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, h00, h01]
  ring

/-- Unified single-edge variational potential `ℰ_e(u₁, u₂)` for all nine types `(ε, ε, δ)`. -/
def genTriPotentialU (ε δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if ε = 0 then horoTriPotentialU δ θ p
  else let u₀ := genTriBaseCoord θ; ∫ t in (0 : ℝ)..1,
    -(genTriBetaLeftU ε δ θ (u₀ + t * (p.1 - u₀)) (u₀ + t * (p.2 - u₀)) * (p.1 - u₀) +
      genTriBetaRightU ε δ θ (u₀ + t * (p.1 - u₀)) (u₀ + t * (p.2 - u₀)) * (p.2 - u₀))
theorem genTriPotentialU_def (ε δ : ℤ) (θ : ℝ) (p : ℝ × ℝ) :
    genTriPotentialU ε δ θ p = if ε = 0 then horoTriPotentialU δ θ p
      else let u₀ := genTriBaseCoord θ; ∫ t in (0 : ℝ)..1,
        -(genTriBetaLeftU ε δ θ (u₀ + t * (p.1 - u₀)) (u₀ + t * (p.2 - u₀)) * (p.1 - u₀) +
          genTriBetaRightU ε δ θ (u₀ + t * (p.1 - u₀)) (u₀ + t * (p.2 - u₀)) * (p.2 - u₀)) := rfl
@[simp, grind =] theorem genTriPotentialU_zero (δ : ℤ) (θ : ℝ) :
    genTriPotentialU 0 δ θ = horoTriPotentialU δ θ := rfl
/-- Symmetry of `genTriPotentialU` under swapping conformal coordinates `(u₁, u₂)`. -/
theorem genTriPotentialU_symm (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriPotentialU ε δ θ (u₂, u₁) = genTriPotentialU ε δ θ (u₁, u₂) := by
  by_cases hε0 : ε = 0
  · subst hε0; simp [horoTriPotentialU_def, add_comm]
  · simp only [genTriPotentialU_def, hε0, ↓reduceIte]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [genTriBetaRightU_def]; ring

private lemma genTriSeg_mem_admissibleU {ε δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {x : ℝ × ℝ} (hx : x ∈ genTriAdmissibleU ε δ θ) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    (genTriBaseCoord θ + t * (x.1 - genTriBaseCoord θ),
      genTriBaseCoord θ + t * (x.2 - genTriBaseCoord θ)) ∈ genTriAdmissibleU ε δ θ := by
  rw [uIcc_of_le zero_le_one] at ht
  have hp₀ := genTriBasePoint_mem_admissibleU ε δ (pos_of_mem_angleInterval hθ)
  convert convex_genTriAdmissibleU ε δ θ hp₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    using 1; ext <;> simp <;> ring

private def genTriPotIntegrand (ε δ : ℤ) (θ : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  let u₀ := genTriBaseCoord θ;
  -(genTriBetaLeftU ε δ θ (u₀ + t * (x.1 - u₀)) (u₀ + t * (x.2 - u₀)) * (x.1 - u₀) +
    genTriBetaRightU ε δ θ (u₀ + t * (x.1 - u₀)) (u₀ + t * (x.2 - u₀)) * (x.2 - u₀))

private lemma contDiffOn_genTriPotIntegrand {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (genTriPotIntegrand ε δ θ).uncurry
      (genTriAdmissibleU ε δ θ ×ˢ uIcc (0 : ℝ) 1) := by
  let u₀ := genTriBaseCoord θ
  have hγ : ContDiff ℝ ⊤
      (fun z : (ℝ × ℝ) × ℝ ↦ (u₀ + z.2 * (z.1.1 - u₀), u₀ + z.2 * (z.1.2 - u₀))) :=
    (contDiff_const.add (contDiff_snd.mul (contDiff_fst.fst.sub contDiff_const))).prodMk
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const)))
  have hm : MapsTo (fun z : (ℝ × ℝ) × ℝ ↦ (u₀ + z.2 * (z.1.1 - u₀), u₀ + z.2 * (z.1.2 - u₀)))
      (genTriAdmissibleU ε δ θ ×ˢ uIcc (0 : ℝ) 1) (genTriAdmissibleU ε δ θ) :=
    fun ⟨_, _⟩ ⟨hx, ht⟩ ↦ genTriSeg_mem_admissibleU hθ hx ht
  exact (((((contDiffOn_genTriBetaLeftU hε hδ hθ).comp hγ.contDiffOn hm).mul
      (contDiff_fst.fst.sub contDiff_const).contDiffOn).add
    (((contDiffOn_genTriBetaRightU hε hδ hθ).comp hγ.contDiffOn hm).mul
      (contDiff_fst.snd.sub contDiff_const).contDiffOn)).neg).congr fun ⟨_, _⟩ _ ↦ rfl

/-- Fréchet derivative of `genTriPotentialU ε δ θ` on `genTriAdmissibleU ε δ θ` across all nine
types `(ε, ε, δ) ∈ {-1, 0, 1}³`: `Dℰ_e(u₁, u₂) = (-β₁) du₁ + (-β₂) du₂`. -/
theorem hasFDerivAt_genTriPotentialU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    HasFDerivAt (genTriPotentialU ε δ θ)
      ((-genTriBetaLeftU ε δ θ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-genTriBetaRightU ε δ θ p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  by_cases hε0 : ε = 0
  · subst hε0
    exact (hasFDerivAt_horoTriPotentialU δ θ p).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring)
  · let u₀ := genTriBaseCoord θ
    let γ : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun x t ↦ (u₀ + t * (x.1 - u₀), u₀ + t * (x.2 - u₀))
    have hleib := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      ((isOpen_genTriAdmissibleU ε δ θ).mem_nhds hp)
      ((contDiffOn_genTriPotIntegrand hε hδ hθ).of_le (by simp))
    let c₁ : ℝ → ℝ := fun t ↦ -(genTriBetaLeftU ε δ θ (γ p t).1 (γ p t).2 +
      t * (genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 0 0 * (p.1 - u₀) +
        genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 0 1 * (p.2 - u₀)))
    let c₂ : ℝ → ℝ := fun t ↦ -(genTriBetaRightU ε δ θ (γ p t).1 (γ p t).2 +
      t * (genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 1 0 * (p.1 - u₀) +
        genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 1 1 * (p.2 - u₀)))
    let F' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
      fun t ↦ c₁ t • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ t • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfderiv_eq : ∀ t ∈ uIcc (0 : ℝ) 1,
        fderiv ℝ (fun x ↦ genTriPotIntegrand ε δ θ x t) p = F' t := by
      intro t ht; have hqt := genTriSeg_mem_admissibleU hθ hp ht
      have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
      have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
      have hγx : HasFDerivAt (fun x : ℝ × ℝ ↦ γ x t)
          ((t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (t • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        ((hasFDerivAt_const u₀ p).add ((hfst.sub_const u₀).const_mul t)).prodMk
          ((hasFDerivAt_const u₀ p).add ((hsnd.sub_const u₀).const_mul t)) |>.congr_fderiv
          (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp)
      have hd₁ := ((hasFDerivAt_genTriBetaLeftU hε hδ hθ hqt).comp p hγx).mul (hfst.sub_const u₀)
      have hd₂ := ((hasFDerivAt_genTriBetaRightU hε hδ hθ hqt).comp p hγx).mul (hsnd.sub_const u₀)
      have h01 : genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 1 0 =
          genTriJacobianU ε δ θ (γ p t).1 (γ p t).2 0 1 :=
        congr_fun (congr_fun (genTriJacobianU_isSymm ε δ θ (γ p t).1 (γ p t).2) 0) 1
      refine (((hd₁.add hd₂).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)).fderiv
      dsimp only [Function.comp_apply] at h01 ⊢
      simp only [F', c₁, c₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        add_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      dsimp only [γ, u₀] at h01 ⊢; rw [h01]; ring
    let G : ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun t ↦
      (-(t * genTriBetaLeftU ε δ θ (γ p t).1 (γ p t).2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(t * genTriBetaRightU ε δ θ (γ p t).1 (γ p t).2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (F' t) t := by
      intro t ht; have hqt := genTriSeg_mem_admissibleU hθ hp ht
      have hγt : HasDerivAt (γ p) (p.1 - u₀, p.2 - u₀) t :=
        ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const (p.1 - u₀))).prodMk
          ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const (p.2 - u₀))) |>.congr_deriv
          (by ext <;> simp)
      have hb₁_t := ((hasDerivAt_id t).mul
        ((hasFDerivAt_genTriBetaLeftU hε hδ hθ hqt).comp_hasDerivAt t hγt)).neg
      have hb₂_t := ((hasDerivAt_id t).mul
        ((hasFDerivAt_genTriBetaRightU hε hδ hθ hqt).comp_hasDerivAt t hγt)).neg
      refine ((hb₁_t.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
        (hb₂_t.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr_deriv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      simp only [F', c₁, c₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, id_eq]
      dsimp only [γ, u₀]; ring
    have hγ_cont : ContinuousOn (γ p) (uIcc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)) |>.continuousOn
    have hm_t : MapsTo (γ p) (uIcc (0 : ℝ) 1) (genTriAdmissibleU ε δ θ) :=
      fun _ ht ↦ genTriSeg_mem_admissibleU hθ hp ht
    have hc₁_cont : ContinuousOn c₁ (uIcc (0 : ℝ) 1) :=
      (((contDiffOn_genTriBetaLeftU hε hδ hθ).continuousOn.comp hγ_cont hm_t).add
        (continuousOn_id.mul ((((contDiffOn_genTriJacobianU_entry hε hδ hθ 0 0).continuousOn.comp
          hγ_cont hm_t).mul continuousOn_const).add (((contDiffOn_genTriJacobianU_entry hε hδ hθ
            0 1).continuousOn.comp hγ_cont hm_t).mul continuousOn_const)))).neg
    have hc₂_cont : ContinuousOn c₂ (uIcc (0 : ℝ) 1) :=
      (((contDiffOn_genTriBetaRightU hε hδ hθ).continuousOn.comp hγ_cont hm_t).add
        (continuousOn_id.mul ((((contDiffOn_genTriJacobianU_entry hε hδ hθ 1 0).continuousOn.comp
          hγ_cont hm_t).mul continuousOn_const).add (((contDiffOn_genTriJacobianU_entry hε hδ hθ
            1 1).continuousOn.comp hγ_cont hm_t).mul continuousOn_const)))).neg
    have hint_eq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ genTriPotIntegrand ε δ θ x t) p) =
        G 1 - G 0 := by
      rw [intervalIntegral.integral_congr hfderiv_eq]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        ((hc₁_cont.smul continuousOn_const).add
          (hc₂_cont.smul continuousOn_const)).intervalIntegrable
    refine (hleib.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [genTriPotentialU_def, hε0, genTriPotIntegrand])).congr_fderiv ?_
    rw [hint_eq]; refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    have hγ1 : γ p 1 = p := by ext <;> simp [γ]
    simp [G, hγ1]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `genTriPotentialU ε δ θ` on `genTriAdmissibleU ε δ θ`. -/
theorem contDiffOn_genTriPotentialU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    ContDiffOn ℝ ∞ (genTriPotentialU ε δ θ) (genTriAdmissibleU ε δ θ) := by
  by_cases hε0 : ε = 0
  · subst hε0
    exact (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).contDiffOn.congr
      fun _ _ ↦ horoTriPotentialU_def δ θ _
  · exact (((contDiffOn_genTriPotIntegrand hε hδ hθ).of_le le_top).parametric_intervalIntegral
      (μ := volume) (isOpen_genTriAdmissibleU ε δ θ)).congr fun _ _ ↦ by
        simp only [genTriPotentialU_def, hε0, ↓reduceIte]; rfl

/-- Strict convexity of `genTriPotentialU ε δ θ` on `genTriAdmissibleU ε δ θ` across all nine types
`(ε, ε, δ) ∈ {-1, 0, 1}³`. -/
theorem strictConvexOn_genTriPotentialU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ) :
    StrictConvexOn ℝ (genTriAdmissibleU ε δ θ) (genTriPotentialU ε δ θ) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω₂ : Set (Fin 2 → ℝ) := e ⁻¹' genTriAdmissibleU ε δ θ
  have hΩ₂_conv : Convex ℝ Ω₂ := (convex_genTriAdmissibleU ε δ θ).linear_preimage e.toLinearMap
  let K₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦
    ![genTriBetaLeftU ε δ θ (e x).1 (e x).2, genTriBetaRightU ε δ θ (e x).1 (e x).2]
  let J₂ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    genTriJacobianU ε δ θ (e x).1 (e x).2
  have hΦ : ∀ x ∈ Ω₂, HasFDerivAt (genTriPotentialU ε δ θ ∘ e) (covectorCLM (-K₂ x)) x :=
    fun x hx ↦ ((hasFDerivAt_genTriPotentialU hε hδ hθ hx).comp x e.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [covectorCLM_apply, Fin.sum_univ_two, K₂, e])
  have hK : ∀ x ∈ Ω₂, HasFDerivAt K₂ (LinearMap.toContinuousLinearMap (J₂ x).mulVecLin) x := by
    intro x hx
    let f' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ![(J₂ x 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J₂ x 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          e.toContinuousLinearMap,
        (J₂ x 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J₂ x 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          e.toContinuousLinearMap]
    have hc : ∀ i : Fin 2, HasFDerivAt (fun y ↦ K₂ y i) (f' i) x := fun i ↦ by
      fin_cases i
      · exact (hasFDerivAt_genTriBetaLeftU hε hδ hθ hx).comp x e.hasFDerivAt
      · exact (hasFDerivAt_genTriBetaRightU hε hδ hθ hx).comp x e.hasFDerivAt
    exact (hasFDerivAt_pi.mpr hc).congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
      fin_cases i <;> simp [f', J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e])
  have hsc := strictConvexOn_of_negDef_jacobian hΩ₂_conv hΦ hK
    fun x hx v hv ↦ genTriJacobianU_negDef hε hδ hθ hx hv
  refine ⟨convex_genTriAdmissibleU ε δ θ, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have hne : e.symm p ≠ e.symm q := fun h ↦ hpq (e.symm.injective h)
  simpa only [Function.comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    using hsc.2 (by simpa [Ω₂] using hp) (by simpa [Ω₂] using hq) hne ha hb hab

/-! ### 2. Surface-Level Admissible Domains Across All Nine Types -/

section SurfaceDomains

variable {V E F : Type*}

/-- Surface-level admissible conformal-coordinate domain across all nine types `(ε, ε, δ)`. -/
def genPatternAdmissibleU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) : Set (F → ℝ) :=
  {u : F → ℝ | (∀ f : F, u f ∈ genUInterval (ε * δ)) ∧
    ∀ e : E, (u (S.faceLeft e), u (S.faceRight e)) ∈ genTriAdmissibleU ε δ (θ e)}
theorem genPatternAdmissibleU_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) :
    genPatternAdmissibleU S ε δ θ = {u : F → ℝ | (∀ f : F, u f ∈ genUInterval (ε * δ)) ∧
      ∀ e : E, (u (S.faceLeft e), u (S.faceRight e)) ∈ genTriAdmissibleU ε δ (θ e)} := rfl
@[grind =] theorem mem_genPatternAdmissibleU_iff {S : CellularSurface V E F} {ε δ : ℤ}
    {θ : E → ℝ} {u : F → ℝ} : u ∈ genPatternAdmissibleU S ε δ θ ↔
      (∀ f : F, u f ∈ genUInterval (ε * δ)) ∧
        ∀ e : E, (u (S.faceLeft e), u (S.faceRight e)) ∈ genTriAdmissibleU ε δ (θ e) := Iff.rfl

/-- Surface-level admissible generalized-radius domain across all nine types `(ε, ε, δ)`. -/
def genPatternAdmissibleR (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) : Set (F → ℝ) :=
  {r : F → ℝ | (∀ f : F, r f ∈ radiusInterval (ε * δ)) ∧
    ∀ e : E, (r (S.faceLeft e), r (S.faceRight e)) ∈ genTriAdmissibleR ε δ (θ e)}
theorem genPatternAdmissibleR_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) :
    genPatternAdmissibleR S ε δ θ = {r : F → ℝ | (∀ f : F, r f ∈ radiusInterval (ε * δ)) ∧
      ∀ e : E, (r (S.faceLeft e), r (S.faceRight e)) ∈ genTriAdmissibleR ε δ (θ e)} := rfl
@[grind =] theorem mem_genPatternAdmissibleR_iff {S : CellularSurface V E F} {ε δ : ℤ}
    {θ : E → ℝ} {r : F → ℝ} : r ∈ genPatternAdmissibleR S ε δ θ ↔
      (∀ f : F, r f ∈ radiusInterval (ε * δ)) ∧
        ∀ e : E, (r (S.faceLeft e), r (S.faceRight e)) ∈ genTriAdmissibleR ε δ (θ e) := Iff.rfl

/-- For `ε ≠ -1`, `genPatternAdmissibleU` equals `Set.univ.pi (fun _ ↦ genUInterval (ε * δ))`. -/
theorem genPatternAdmissibleU_of_ne_neg_one (S : CellularSurface V E F) {ε : ℤ} (hε : ε ≠ -1)
    (δ : ℤ) (θ : E → ℝ) :
    genPatternAdmissibleU S ε δ θ = Set.univ.pi fun _ ↦ genUInterval (ε * δ) := by
  ext u; simp only [mem_genPatternAdmissibleU_iff, genTriAdmissibleU_of_ne_neg_one hε,
    mem_prod, mem_univ_pi]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ ⟨h _, h _⟩⟩⟩

/-- For `ε = 0 ∨ ε = 1`, `genPatternAdmissibleR = Set.univ.pi (fun _ ↦ radiusInterval (ε * δ))`. -/
theorem genPatternAdmissibleR_eq_univ_pi (S : CellularSurface V E F) {ε : ℤ}
    (hε : ε = 0 ∨ ε = 1) (δ : ℤ) (θ : E → ℝ) :
    genPatternAdmissibleR S ε δ θ = Set.univ.pi fun _ ↦ radiusInterval (ε * δ) := by
  have hne : ε ≠ -1 := by rcases hε with rfl | rfl <;> decide
  ext r; simp only [mem_genPatternAdmissibleR_iff, genTriAdmissibleR_of_ne_neg_one hne,
    mem_prod, mem_univ_pi]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ ⟨h _, h _⟩⟩⟩

/-- Openness of `genPatternAdmissibleU S ε δ θ` for finite cellular decompositions. -/
theorem isOpen_genPatternAdmissibleU [Finite E] [Finite F] (S : CellularSurface V E F)
    (ε δ : ℤ) (θ : E → ℝ) : IsOpen (genPatternAdmissibleU S ε δ θ) := by
  rw [show genPatternAdmissibleU S ε δ θ =
    (⋂ f : F, (fun u : F → ℝ ↦ u f) ⁻¹' genUInterval (ε * δ)) ∩
      ⋂ e : E, (fun u : F → ℝ ↦ (u (S.faceLeft e), u (S.faceRight e))) ⁻¹'
        genTriAdmissibleU ε δ (θ e) by ext; simp [mem_genPatternAdmissibleU_iff]]
  exact (isOpen_iInter_of_finite fun f ↦
    (isOpen_genUInterval (ε * δ)).preimage (continuous_apply f)).inter
    (isOpen_iInter_of_finite fun e ↦ (isOpen_genTriAdmissibleU ε δ (θ e)).preimage
      ((continuous_apply (S.faceLeft e)).prodMk (continuous_apply (S.faceRight e))))

/-- Convexity of `genPatternAdmissibleU S ε δ θ` across all nine types `(ε, ε, δ)`. -/
theorem convex_genPatternAdmissibleU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) :
    Convex ℝ (genPatternAdmissibleU S ε δ θ) := fun _ hu₁ _ hu₂ _ _ ha hb hab ↦
  ⟨fun f ↦ convex_genUInterval (ε * δ) (hu₁.1 f) (hu₂.1 f) ha hb hab, fun e ↦ by
    simpa using convex_genTriAdmissibleU ε δ (θ e) (hu₁.2 e) (hu₂.2 e) ha hb hab⟩

/-- Openness of `genPatternAdmissibleR S ε δ θ` for finite cellular decompositions. -/
theorem isOpen_genPatternAdmissibleR [Finite E] [Finite F] (S : CellularSurface V E F)
    (ε δ : ℤ) (θ : E → ℝ) : IsOpen (genPatternAdmissibleR S ε δ θ) := by
  rw [show genPatternAdmissibleR S ε δ θ =
    (⋂ f : F, (fun r : F → ℝ ↦ r f) ⁻¹' radiusInterval (ε * δ)) ∩
      ⋂ e : E, (fun r : F → ℝ ↦ (r (S.faceLeft e), r (S.faceRight e))) ⁻¹'
        genTriAdmissibleR ε δ (θ e) by ext; simp [mem_genPatternAdmissibleR_iff]]
  exact (isOpen_iInter_of_finite fun f ↦
    (isOpen_radiusInterval (ε * δ)).preimage (continuous_apply f)).inter
    (isOpen_iInter_of_finite fun e ↦ (isOpen_genTriAdmissibleR ε δ (θ e)).preimage
      ((continuous_apply (S.faceLeft e)).prodMk (continuous_apply (S.faceRight e))))

/-- Diffeomorphic membership correspondence between `genPatternAdmissibleR` and
`genPatternAdmissibleU`. -/
theorem mem_genPatternAdmissibleR_iff_mem_genPatternAdmissibleU (S : CellularSurface V E F)
    {ε δ : ℤ} (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {r : F → ℝ} (hr : ∀ f : F, r f ∈ radiusInterval (ε * δ)) :
    r ∈ genPatternAdmissibleR S ε δ θ ↔
      genUVecOfRadius (ε * δ) r ∈ genPatternAdmissibleU S ε δ θ := by
  simp only [mem_genPatternAdmissibleR_iff, mem_genPatternAdmissibleU_iff, genUVecOfRadius_apply]
  exact ⟨fun h ↦ ⟨fun f ↦ genUOfRadius_mem_genUInterval (hr f), fun e ↦
    (mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ (hθ e) (hr _) (hr _)).mp (h.2 e)⟩,
    fun h ↦ ⟨hr, fun e ↦
    (mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ (hθ e) (hr _) (hr _)).mpr (h.2 e)⟩⟩

/-- `genUVecOfRadius (ε * δ)` maps `genPatternAdmissibleR` into `genPatternAdmissibleU`. -/
theorem genUVecOfRadius_mem_genPatternAdmissibleU (S : CellularSurface V E F) {ε δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) {r : F → ℝ}
    (hr : r ∈ genPatternAdmissibleR S ε δ θ) :
    genUVecOfRadius (ε * δ) r ∈ genPatternAdmissibleU S ε δ θ :=
  (mem_genPatternAdmissibleR_iff_mem_genPatternAdmissibleU S hδ hθ hr.1).mp hr

/-- `genRadiusVecOfU (ε * δ)` maps `genPatternAdmissibleU` into `genPatternAdmissibleR`. -/
theorem genRadiusVecOfU_mem_genPatternAdmissibleR (S : CellularSurface V E F) {ε δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) {u : F → ℝ}
    (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    genRadiusVecOfU (ε * δ) u ∈ genPatternAdmissibleR S ε δ θ := by
  have hr : ∀ f : F, genRadiusVecOfU (ε * δ) u f ∈ radiusInterval (ε * δ) :=
    fun f ↦ genRadiusOfU_mem_radiusInterval (hu.1 f)
  rwa [mem_genPatternAdmissibleR_iff_mem_genPatternAdmissibleU S hδ hθ hr,
    genUVecOfRadius_genRadiusVecOfU hu.1]

/-- `genUVecOfRadius (ε * δ)` maps `genPatternAdmissibleR` onto `genPatternAdmissibleU`. -/
theorem image_genUVecOfRadius_admissible (S : CellularSurface V E F) {ε δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    genUVecOfRadius (ε * δ) '' genPatternAdmissibleR S ε δ θ = genPatternAdmissibleU S ε δ θ := by
  ext u; exact ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ genUVecOfRadius_mem_genPatternAdmissibleU S hδ hθ hr,
    fun hu ↦ ⟨genRadiusVecOfU (ε * δ) u, genRadiusVecOfU_mem_genPatternAdmissibleR S hδ hθ hu,
      genUVecOfRadius_genRadiusVecOfU hu.1⟩⟩

/-- Nonemptiness of `genPatternAdmissibleU S ε δ θ` for finite `E` and `0 < θ e`. -/
theorem nonempty_genPatternAdmissibleU [Finite E] (S : CellularSurface V E F) (ε δ : ℤ)
    {θ : E → ℝ} (hθ : ∀ e : E, 0 < θ e) : (genPatternAdmissibleU S ε δ θ).Nonempty := by
  cases nonempty_fintype E; by_cases hE : (Finset.univ : Finset E).Nonempty
  · let θ_min : ℝ := Finset.univ.inf' hE θ
    have hbase := genTriBasePoint_mem_admissibleU ε δ ((Finset.lt_inf'_iff hE).mpr fun e _ ↦ hθ e)
    refine ⟨fun _ ↦ genTriBaseCoord θ_min, fun _ ↦ hbase.1, fun e ↦ ⟨hbase.1, hbase.1, fun hε ↦ ?_⟩⟩
    have hle := Finset.inf'_le θ (Finset.mem_univ e); have h3 := hbase.2.2 hε
    split_ifs at h3 ⊢ <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    exact ⟨fun _ ↦ -1 / 2, fun _ ↦ mem_genUInterval_iff.mpr ⟨by norm_num, fun _ ↦ by
      linarith [Real.two_le_pi]⟩, fun e ↦
      False.elim (Finset.notMem_empty e (hE ▸ Finset.mem_univ e))⟩

/-- Nonemptiness of `genPatternAdmissibleR S ε δ θ` across all nine types `(ε, ε, δ)`. -/
theorem nonempty_genPatternAdmissibleR [Finite E] (S : CellularSurface V E F) (ε : ℤ) {δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    (genPatternAdmissibleR S ε δ θ).Nonempty :=
  let ⟨u, hu⟩ := nonempty_genPatternAdmissibleU S ε δ fun e ↦ pos_of_mem_angleInterval (hθ e)
  ⟨genRadiusVecOfU (ε * δ) u, genRadiusVecOfU_mem_genPatternAdmissibleR S hδ hθ hu⟩

/-- Ambient product witness `r ≡ 0 ∈ J_{(-1)·0}^F` on `twoFaceSurface`. -/
theorem const_zero_mem_univ_pi_radiusInterval_twoFaceSurface :
    (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ Set.univ.pi fun _ : Fin 2 ↦ radiusInterval ((-1 : ℤ) * 0) := by
  simp

/-- Counterexample for hyper-ideal (`ε = -1`) circle patterns on `twoFaceSurface`:
`r ≡ 0 ∈ J_{(-1)·0}^F` fails `genPatternAdmissibleR twoFaceSurface (-1) 0 (fun _ ↦ 1)`. -/
theorem const_zero_notMem_genPatternAdmissibleR_twoFaceSurface :
    (fun _ : Fin 2 ↦ (0 : ℝ)) ∉
      genPatternAdmissibleR twoFaceSurface (-1) 0 (fun _ : Fin 3 ↦ (1 : ℝ)) :=
  fun hr ↦ zero_zero_notMem_genTriAdmissibleR_neg_one_zero_one (hr.2 0)

end SurfaceDomains

/-! ### 3. Guo–Luo Smooth Open Embedding Across All Nine Types -/

section GuoLuoEmbedding

variable {V E F : Type*} [Fintype E]

/-- Unified global variational potential `ℰ(u) = ∑_{e ∈ E} 2 ℰ_e(u_{e_-}, u_{e_+})` across all
nine types `(ε, ε, δ)`. -/
def genPotentialU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) : ℝ :=
  surfacePotentialFromEdges S (fun e u₁ u₂ ↦ genTriPotentialU ε δ (θ e) (u₁, u₂)) u
theorem genPotentialU_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    genPotentialU S ε δ θ u =
      surfacePotentialFromEdges S (fun e u₁ u₂ ↦ genTriPotentialU ε δ (θ e) (u₁, u₂)) u := rfl
@[grind =] theorem genPotentialU_eq_sum (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (u : F → ℝ) : genPotentialU S ε δ θ u =
      ∑ e : E, 2 * genTriPotentialU ε δ (θ e) (u (S.faceLeft e), u (S.faceRight e)) := rfl
@[simp, grind =] theorem genPotentialU_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    genPotentialU S 0 δ θ = horoPotentialU S δ θ := rfl

variable [DecidableEq F]

/-- Unified combinatorial curvature `K(u)` in conformal coordinates across all nine types
`(ε, ε, δ)`. -/
def genCurvatureU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) : F → ℝ :=
  combCurvatureFromAngles S
    (fun e x ↦ genTriBetaLeftU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
    (fun e x ↦ genTriBetaRightU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u
theorem genCurvatureU_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    genCurvatureU S ε δ θ u = combCurvatureFromAngles S
      (fun e x ↦ genTriBetaLeftU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ genTriBetaRightU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) u := rfl
@[grind =] theorem genCurvatureU_apply (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (u : F → ℝ) (f : F) :
    genCurvatureU S ε δ θ u f = ∑ e : E, ((if S.faceLeft e = f then
        2 * genTriBetaLeftU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
      (if S.faceRight e = f then
        2 * genTriBetaRightU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) := rfl
@[simp, grind =] theorem genCurvatureU_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    genCurvatureU S 0 δ θ = horoCurvatureU S δ θ := by
  ext u; simp only [genCurvatureU_def, horoCurvatureU_def, genTriBetaLeftU_zero,
    genTriBetaRightU_zero]
@[simp, grind =] theorem genCurvatureU_one_zero (S : CellularSurface V E F) (θ : E → ℝ) :
    genCurvatureU S 1 0 θ = cuspCurvatureU S θ := by
  ext u f; simp [genCurvatureU_def, cuspCurvatureU_def, combCurvatureFromAngles_def]

/-- Unified combinatorial curvature `K(r) = K(genUVecOfRadius (ε * δ) r)` in generalized radius
coordinates across all nine types `(ε, ε, δ)`. -/
def genCurvature (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (r : F → ℝ) : F → ℝ :=
  genCurvatureU S ε δ θ (genUVecOfRadius (ε * δ) r)
theorem genCurvature_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (r : F → ℝ) :
    genCurvature S ε δ θ r = genCurvatureU S ε δ θ (genUVecOfRadius (ε * δ) r) := rfl
@[simp, grind =] theorem genCurvature_apply (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (r : F → ℝ) (f : F) :
    genCurvature S ε δ θ r f = genCurvatureU S ε δ θ (genUVecOfRadius (ε * δ) r) f := rfl
@[simp, grind =] theorem genCurvature_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    genCurvature S 0 δ θ = horoCurvature S δ θ := by
  ext r; rw [genCurvature_def, horoCurvature_def, genCurvatureU_zero, Int.zero_mul,
    genUVecOfRadius_zero]
@[simp, grind =] theorem genCurvature_one_zero (S : CellularSurface V E F) (θ : E → ℝ) :
    genCurvature S 1 0 θ = cuspCurvature S θ := by
  ext r; rw [genCurvature_def, cuspCurvature_def, genCurvatureU_one_zero, mul_zero,
    genUVecOfRadius_zero]

/-- Edge-by-edge expression for `genCurvature` in generalized radius coordinates. -/
theorem genCurvature_eq (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (r : F → ℝ) :
    genCurvature S ε δ θ r = combCurvatureFromAngles S
      (fun e x ↦ genTriBetaLeft ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e)))
      (fun e x ↦ genTriBetaRight ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e))) r := by
  ext f; rw [genCurvature_apply, genCurvatureU_apply, combCurvatureFromAngles_def]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [genUVecOfRadius_apply, genUVecOfRadius_apply, ← genTriBetaLeft_def,
      ← genTriBetaRight_eq_rightU]

/-- Evaluating `genCurvature` on `genRadiusVecOfU (ε * δ) u` recovers `genCurvatureU`. -/
theorem genCurvature_genRadiusVecOfU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    {u : F → ℝ} (hu : ∀ f : F, u f ∈ genUInterval (ε * δ)) :
    genCurvature S ε δ θ (genRadiusVecOfU (ε * δ) u) = genCurvatureU S ε δ θ u := by
  rw [genCurvature_def, genUVecOfRadius_genRadiusVecOfU hu]

/-- The image of `genPatternAdmissibleR` under `genCurvature` equals the image of
`genPatternAdmissibleU` under `genCurvatureU`. -/
theorem image_genCurvature_admissible (S : CellularSurface V E F)
    {ε δ : ℤ} (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ =
      genCurvatureU S ε δ θ '' genPatternAdmissibleU S ε δ θ := by
  rw [show genCurvature S ε δ θ = genCurvatureU S ε δ θ ∘ genUVecOfRadius (ε * δ) from rfl,
    Set.image_comp, image_genUVecOfRadius_admissible S hδ hθ]

/-- Unified discrete Laplace / curvature-Jacobian matrix `Δ(u) = (∂K_f / ∂u_g)` across all nine
types `(ε, ε, δ)`. -/
def genLaplacianU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) : Matrix F F ℝ :=
  Matrix.of fun f g ↦ ∑ e : E, 2 * (
    (if S.faceLeft e = f ∧ S.faceLeft e = g then
      genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 0 else 0) +
    (if S.faceLeft e = f ∧ S.faceRight e = g then
      genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 else 0) +
    (if S.faceRight e = f ∧ S.faceLeft e = g then
      genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 else 0) +
    (if S.faceRight e = f ∧ S.faceRight e = g then
      genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1 else 0))
theorem genLaplacianU_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    genLaplacianU S ε δ θ u = Matrix.of fun f g ↦ ∑ e : E, 2 * (
      (if S.faceLeft e = f ∧ S.faceLeft e = g then
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 0 else 0) +
      (if S.faceLeft e = f ∧ S.faceRight e = g then
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 else 0) +
      (if S.faceRight e = f ∧ S.faceLeft e = g then
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 else 0) +
      (if S.faceRight e = f ∧ S.faceRight e = g then
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1 else 0)) := rfl
@[simp, grind =] theorem genLaplacianU_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ)
    (u : F → ℝ) : genLaplacianU S 0 δ θ u = horoLaplacianU S δ θ := by
  ext f g
  have h01 : ∀ e : E, horoTriJacobianU δ (θ e) 0 1 = 0 :=
    fun e ↦ horoTriJacobianU_apply_of_ne δ (θ e) (by decide)
  have h10 : ∀ e : E, horoTriJacobianU δ (θ e) 1 0 = 0 :=
    fun e ↦ horoTriJacobianU_apply_of_ne δ (θ e) (by decide)
  by_cases hfg : f = g
  · subst hfg
    rw [genLaplacianU_def, horoLaplacianU_apply_same, horoFaceScale_def, Matrix.of_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [genTriJacobianU_zero, horoTriJacobianU_apply_same, horoTriJacobianU_apply_same,
      h01 e, h10 e]
    by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;> simp [hL, hR]; ring
  · rw [genLaplacianU_def, horoLaplacianU_apply_of_ne S δ θ hfg, Matrix.of_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hL : ¬(S.faceLeft e = f ∧ S.faceLeft e = g) := fun ⟨h1, h2⟩ ↦ hfg (h1.symm.trans h2)
    have hR : ¬(S.faceRight e = f ∧ S.faceRight e = g) := fun ⟨h1, h2⟩ ↦ hfg (h1.symm.trans h2)
    rw [genTriJacobianU_zero, h01 e, h10 e]; simp [hL, hR]
@[simp, grind =] theorem genLaplacianU_one_zero (S : CellularSurface V E F) (θ : E → ℝ) :
    genLaplacianU S 1 0 θ = cuspLaplacianU S θ := by
  ext u f g; simp [genLaplacianU_def]

/-- Symmetry of `genLaplacianU S ε δ θ u` across all nine types `(ε, ε, δ)`. -/
theorem genLaplacianU_isSymm (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (u : F → ℝ) :
    (genLaplacianU S ε δ θ u).IsSymm := by
  ext f g; simp only [Matrix.transpose_apply, genLaplacianU_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h01 : genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 =
      genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 :=
    congr_fun (congr_fun (genTriJacobianU_isSymm ε δ (θ e)
      (u (S.faceLeft e)) (u (S.faceRight e))) 0) 1
  simp only [and_comm, h01]; ring

private lemma genLaplacianU_mulVec_apply [Fintype F] (S : CellularSurface V E F)
    (ε δ : ℤ) (θ : E → ℝ) (u v : F → ℝ) (f : F) :
    (genLaplacianU S ε δ θ u).mulVec v f = ∑ e : E, (
      (if S.faceLeft e = f then 2 * (
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 0 * v (S.faceLeft e) +
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1 * v (S.faceRight e))
      else 0) +
      (if S.faceRight e = f then 2 * (
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 0 * v (S.faceLeft e) +
        genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1 * v (S.faceRight e))
      else 0)) := by
  simp only [Matrix.mulVec, dotProduct, genLaplacianU_def, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [hL, hR, mul_add, add_mul, Finset.sum_add_distrib] <;> ring

private lemma genLaplacianU_quadForm_eq [Fintype F] (S : CellularSurface V E F)
    (ε δ : ℤ) (θ : E → ℝ) (u v : F → ℝ) :
    dotProduct v ((genLaplacianU S ε δ θ u).mulVec v) =
      ∑ e : E, 2 * dotProduct ![v (S.faceLeft e), v (S.faceRight e)]
        ((genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e))).mulVec
          ![v (S.faceLeft e), v (S.faceRight e)]) := by
  rw [dotProduct]; simp_rw [genLaplacianU_mulVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Strict negative definiteness of `genLaplacianU S ε δ θ u` on `genPatternAdmissibleU S ε δ θ`
across all nine types `(ε, ε, δ) ∈ {-1, 0, 1}³`. -/
theorem genLaplacianU_negDef [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ)
    {v : F → ℝ} (hv : v ≠ 0) : dotProduct v ((genLaplacianU S ε δ θ u).mulVec v) < 0 := by
  rw [genLaplacianU_quadForm_eq]
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hv; obtain ⟨e₀, he₀⟩ := S.face_incident f₀
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · let w : Fin 2 → ℝ := ![v (S.faceLeft e), v (S.faceRight e)]
    by_cases hw : w = 0
    · simp [w, hw]
    · linarith [genTriJacobianU_negDef hε hδ (hθ e) (hu.2 e) hw]
  · let w₀ : Fin 2 → ℝ := ![v (S.faceLeft e₀), v (S.faceRight e₀)]
    have hw₀ : w₀ ≠ 0 := fun h0 ↦
      he₀.elim (fun hL ↦ hf₀ (hL ▸ congrFun h0 0)) (fun hR ↦ hf₀ (hR ▸ congrFun h0 1))
    linarith [genTriJacobianU_negDef hε hδ (hθ e₀) (hu.2 e₀) hw₀]

/-- The negated discrete Laplacian `-genLaplacianU S ε δ θ u` is symmetric positive definite. -/
theorem posDef_neg_genLaplacianU [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    (-genLaplacianU S ε δ θ u).PosDef := by
  cases nonempty_fintype F
  exact posDef_neg_of_isSymm_negDef (genLaplacianU_isSymm S ε δ θ u)
    fun _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv

/-- Hurwitz stability of `genLaplacianU S ε δ θ u` on `genPatternAdmissibleU S ε δ θ`. -/
theorem isHurwitzStable_genLaplacianU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    (genLaplacianU S ε δ θ u).IsHurwitzStable :=
  isHurwitzStable_of_dotProduct_mulVec_neg fun _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv

/-- Fréchet derivative of `genPotentialU` on `genPatternAdmissibleU`: `∇ℰ(u) = -K(u)`. -/
theorem hasFDerivAt_genPotentialU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    HasFDerivAt (genPotentialU S ε δ θ) (covectorCLM (-genCurvatureU S ε δ θ u)) u := by
  rw [funext (genPotentialU_def S ε δ θ), genCurvatureU_def]
  refine hasFDerivAt_surfacePotentialFromEdges S
    (fun e u₁ u₂ ↦ genTriPotentialU ε δ (θ e) (u₁, u₂))
    (fun e ↦ genTriBetaLeftU ε δ (θ e)) (fun e ↦ genTriBetaRightU ε δ (θ e)) u fun e ↦ ?_
  have heta : (fun p : ℝ × ℝ ↦ genTriPotentialU ε δ (θ e) (p.1, p.2)) =
      genTriPotentialU ε δ (θ e) := funext fun ⟨_, _⟩ ↦ rfl
  rw [heta]
  exact hasFDerivAt_genTriPotentialU hε hδ (hθ e) (p := (u (S.faceLeft e), u (S.faceRight e)))
    (hu.2 e)

/-- Fréchet derivative of `genCurvatureU` on `genPatternAdmissibleU`:
`DK(u) = genLaplacianU S ε δ θ u`. -/
theorem hasFDerivAt_genCurvatureU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    HasFDerivAt (genCurvatureU S ε δ θ)
      (LinearMap.toContinuousLinearMap (genLaplacianU S ε δ θ u).mulVecLin) u := by
  let projPair (e : E) : (F → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceLeft e)).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceRight e))
  let dL (e : E) (f : F) : (F → ℝ) →L[ℝ] ℝ :=
    if S.faceLeft e = f then (2 : ℝ) • (((genTriJacobianU ε δ (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 0 1) •
        ContinuousLinearMap.snd ℝ ℝ ℝ).comp (projPair e)) else 0
  let dR (e : E) (f : F) : (F → ℝ) →L[ℝ] ℝ :=
    if S.faceRight e = f then (2 : ℝ) • (((genTriJacobianU ε δ (θ e) (u (S.faceLeft e))
        (u (S.faceRight e)) 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (genTriJacobianU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) 1 1) •
        ContinuousLinearMap.snd ℝ ℝ ℝ).comp (projPair e)) else 0
  have hcoord : ∀ f : F, HasFDerivAt (fun x ↦ genCurvatureU S ε δ θ x f)
      (∑ e : E, (dL e f + dR e f)) u := fun f ↦ by
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ genCurvatureU_apply S ε δ θ x f)
    have h1 : HasFDerivAt (fun x : F → ℝ ↦ if S.faceLeft e = f then
        2 * genTriBetaLeftU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e)) else 0)
        (dL e f) u := by
      by_cases hL : S.faceLeft e = f
      · convert (((hasFDerivAt_genTriBetaLeftU hε hδ (hθ e) (hu.2 e)).comp u
          (projPair e).hasFDerivAt).const_mul 2) using 1 <;> simp [dL, hL, projPair]
      · convert hasFDerivAt_const (0 : ℝ) u using 1 <;> simp [dL, hL]
    have h2 : HasFDerivAt (fun x : F → ℝ ↦ if S.faceRight e = f then
        2 * genTriBetaRightU ε δ (θ e) (x (S.faceLeft e)) (x (S.faceRight e)) else 0)
        (dR e f) u := by
      by_cases hR : S.faceRight e = f
      · convert (((hasFDerivAt_genTriBetaRightU hε hδ (hθ e) (hu.2 e)).comp u
          (projPair e).hasFDerivAt).const_mul 2) using 1 <;> simp [dR, hR, projPair]
      · convert hasFDerivAt_const (0 : ℝ) u using 1 <;> simp [dR, hR]
    exact h1.add h2
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ funext fun f ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, genLaplacianU_mulVec_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hL : S.faceLeft e = f <;> by_cases hR : S.faceRight e = f <;>
    simp [dL, dR, hL, hR, projPair, smul_eq_mul] <;> ring

omit [DecidableEq F] in
/-- Strict convexity of `genPotentialU S ε δ θ` on `genPatternAdmissibleU S ε δ θ` across all nine
types `(ε, ε, δ) ∈ {-1, 0, 1}³`. -/
theorem strictConvexOn_genPotentialU [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    StrictConvexOn ℝ (genPatternAdmissibleU S ε δ θ) (genPotentialU S ε δ θ) := by
  cases nonempty_fintype F; classical
  exact strictConvexOn_of_negDef_jacobian (convex_genPatternAdmissibleU S ε δ θ)
    (fun _ hu ↦ hasFDerivAt_genPotentialU S hε hδ hθ hu)
    (fun _ hu ↦ hasFDerivAt_genCurvatureU S hε hδ hθ hu)
    (fun _ hu _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genCurvatureU` on `genPatternAdmissibleU S ε δ θ`. -/
theorem contDiffOn_genCurvatureU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (genCurvatureU S ε δ θ) (genPatternAdmissibleU S ε δ θ) := by
  refine contDiffOn_pi.mpr fun f ↦ ?_
  simp_rw [genCurvatureU_apply]; refine ContDiffOn.sum fun e _ ↦ ?_
  have hpair : ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ (u (S.faceLeft e), u (S.faceRight e)))
      (genPatternAdmissibleU S ε δ θ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceLeft e)).contDiff.contDiffOn
      |>.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) (S.faceRight e)).contDiff.contDiffOn
  have hbL : ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ if S.faceLeft e = f then
      2 * genTriBetaLeftU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)
      (genPatternAdmissibleU S ε δ θ) := by
    by_cases hL : S.faceLeft e = f
    · simpa [hL] using contDiffOn_const.mul
        ((contDiffOn_genTriBetaLeftU hε hδ (hθ e)).comp hpair fun _ hu ↦ hu.2 e)
    · simpa [hL] using contDiffOn_const
  have hbR : ContDiffOn ℝ ⊤ (fun u : F → ℝ ↦ if S.faceRight e = f then
      2 * genTriBetaRightU ε δ (θ e) (u (S.faceLeft e)) (u (S.faceRight e)) else 0)
      (genPatternAdmissibleU S ε δ θ) := by
    by_cases hR : S.faceRight e = f
    · simpa [hR] using contDiffOn_const.mul
        ((contDiffOn_genTriBetaRightU hε hδ (hθ e)).comp hpair fun _ hu ↦ hu.2 e)
    · simpa [hR] using contDiffOn_const
  exact hbL.add hbR

/-- Global injectivity of `genCurvatureU` on `genPatternAdmissibleU S ε δ θ`. -/
theorem injOn_genCurvatureU [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    Set.InjOn (genCurvatureU S ε δ θ) (genPatternAdmissibleU S ε δ θ) := by
  cases nonempty_fintype F
  exact injOn_of_negDef_jacobian (convex_genPatternAdmissibleU S ε δ θ)
    (fun _ hu ↦ hasFDerivAt_genCurvatureU S hε hδ hθ hu)
    (fun _ hu _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv)

/-- Openness of the curvature image `genCurvatureU S ε δ θ '' genPatternAdmissibleU S ε δ θ`. -/
theorem isOpen_image_genCurvatureU [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    IsOpen (genCurvatureU S ε δ θ '' genPatternAdmissibleU S ε δ θ) := by
  cases nonempty_fintype F
  exact isOpen_image_of_negDef_jacobian (isOpen_genPatternAdmissibleU S ε δ θ)
    (contDiffOn_genCurvatureU S hε hδ hθ)
    (fun _ hu ↦ hasFDerivAt_genCurvatureU S hε hδ hθ hu)
    (fun _ hu _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `Function.invFunOn (genCurvatureU S ε δ θ)` on its image. -/
theorem contDiffOn_invFunOn_genCurvatureU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (Function.invFunOn (genCurvatureU S ε δ θ) (genPatternAdmissibleU S ε δ θ))
      (genCurvatureU S ε δ θ '' genPatternAdmissibleU S ε δ θ) :=
  contDiffOn_invFunOn_of_negDef_jacobian (isOpen_genPatternAdmissibleU S ε δ θ)
    (convex_genPatternAdmissibleU S ε δ θ) (contDiffOn_genCurvatureU S hε hδ hθ)
    (fun _ hu ↦ hasFDerivAt_genCurvatureU S hε hδ hθ hu)
    (fun _ hu _ hv ↦ genLaplacianU_negDef S hε hδ hθ hu hv)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genCurvature` on `genPatternAdmissibleR S ε δ θ`. -/
theorem contDiffOn_genCurvature [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ) :=
  (contDiffOn_genCurvatureU S hε hδ hθ).comp
    ((contDiffOn_genUVecOfRadius (F := F) (ε * δ)).mono fun _ hr ↦ hr.1)
    fun _ hr ↦ genUVecOfRadius_mem_genPatternAdmissibleU S hδ hθ hr

/-- Global injectivity of `genCurvature` on `genPatternAdmissibleR S ε δ θ` across all nine types
`(ε, ε, δ) ∈ {-1, 0, 1}³` (Guo–Luo global rigidity). -/
theorem injOn_genCurvature [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    Set.InjOn (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ) := fun _ hr₁ _ hr₂ heq ↦ by
  have hu_eq := injOn_genCurvatureU S hε hδ hθ
    (genUVecOfRadius_mem_genPatternAdmissibleU S hδ hθ hr₁)
    (genUVecOfRadius_mem_genPatternAdmissibleU S hδ hθ hr₂) heq
  rw [← genRadiusVecOfU_genUVecOfRadius hr₁.1, hu_eq, genRadiusVecOfU_genUVecOfRadius hr₂.1]

/-- Openness of `genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ` across all nine types. -/
theorem isOpen_image_genCurvature [Finite F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    IsOpen (genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ) :=
  image_genCurvature_admissible S hδ hθ ▸ isOpen_image_genCurvatureU S hε hδ hθ

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `Function.invFunOn (genCurvature S ε δ θ)` on its image. -/
theorem contDiffOn_invFunOn_genCurvature [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (Function.invFunOn (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ))
      (genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ) := by
  rw [image_genCurvature_admissible S hδ hθ]
  have hleftU := (injOn_genCurvatureU S hε hδ hθ).leftInvOn_invFunOn
  have hleftR := (injOn_genCurvature S hε hδ hθ).leftInvOn_invFunOn
  refine ((contDiffOn_genRadiusVecOfU (F := F) (ε * δ)).comp
    (contDiffOn_invFunOn_genCurvatureU S hε hδ hθ) fun _ ⟨u, hu, hK⟩ ↦ by
      rw [← hK, hleftU hu]; exact hu.1).congr fun _ ⟨u, hu, hK⟩ ↦ ?_
  rw [← hK, Function.comp_apply, hleftU hu, ← genCurvature_genRadiusVecOfU S ε δ θ hu.1,
    hleftR (genRadiusVecOfU_mem_genPatternAdmissibleR S hδ hθ hu)]

/-- **Guo–Luo Smooth Open Embedding**: for all nine generalized circle pattern types
`(ε, ε, δ) ∈ {-1, 0, 1}³` and edge angles `θ e ∈ angleInterval δ`, `genCurvature S ε δ θ` is a
smooth injective map on `genPatternAdmissibleR S ε δ θ` with open image and smooth inverse. -/
theorem genCurvature_smooth_open_embedding [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    ContDiffOn ℝ ⊤ (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ) ∧
      Set.InjOn (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ) ∧
      IsOpen (genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ) ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (genCurvature S ε δ θ) (genPatternAdmissibleR S ε δ θ))
        (genCurvature S ε δ θ '' genPatternAdmissibleR S ε δ θ) :=
  ⟨contDiffOn_genCurvature S hε hδ hθ, injOn_genCurvature S hε hδ hθ,
    isOpen_image_genCurvature S hε hδ hθ, contDiffOn_invFunOn_genCurvature S hε hδ hθ⟩

/-- For the six circle/horocycle face types `ε = 0 ∨ ε = 1`, `genCurvature S ε δ θ` is a smooth
open embedding on the full Cartesian product `Set.univ.pi (fun _ ↦ radiusInterval (ε * δ))`. -/
theorem genCurvature_smooth_open_embedding_univ_pi [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) :
    let J := Set.univ.pi fun _ : F ↦ radiusInterval (ε * δ)
    ContDiffOn ℝ ⊤ (genCurvature S ε δ θ) J ∧ Set.InjOn (genCurvature S ε δ θ) J ∧
      IsOpen (genCurvature S ε δ θ '' J) ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn (genCurvature S ε δ θ) J) (genCurvature S ε δ θ '' J) := by
  have hε3 : ε = -1 ∨ ε = 0 ∨ ε = 1 := hε.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  simpa only [← genPatternAdmissibleR_eq_univ_pi S hε δ θ] using
    genCurvature_smooth_open_embedding S hε3 hδ hθ

end GuoLuoEmbedding

/-! ### 4. Unified Combinatorial Ricci and Calabi Flows Across All Nine Types -/

section UnifiedFlows

variable {V E F : Type*} [Fintype E]

/-- Generalized radius-coordinate ODE vector field across all nine types `(ε, ε, δ)`. -/
def genRadiusFlowField {F : Type*} (ε δ : ℤ) (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) (f : F) : ℝ :=
  w (genUVecOfRadius (ε * δ) r) f * genRadiusFlowFactor ε δ (r f)
theorem genRadiusFlowField_def {F : Type*} (ε δ : ℤ) (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) :
    genRadiusFlowField ε δ w r =
      fun f ↦ w (genUVecOfRadius (ε * δ) r) f * genRadiusFlowFactor ε δ (r f) := rfl
@[simp, grind =] theorem genRadiusFlowField_apply {F : Type*} (ε δ : ℤ)
    (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) (f : F) : genRadiusFlowField ε δ w r f =
      w (genUVecOfRadius (ε * δ) r) f * genRadiusFlowFactor ε δ (r f) := rfl
@[simp, grind =] theorem genRadiusFlowField_zero_left {F : Type*} (δ : ℤ)
    (w : (F → ℝ) → (F → ℝ)) : genRadiusFlowField 0 δ w = radiusFlowField w := by
  ext r f; simp [genRadiusFlowField_apply, radiusFlowField_apply, mul_comm]
@[simp, grind =] theorem genRadiusFlowField_zero_right {F : Type*} (ε : ℤ)
    (w : (F → ℝ) → (F → ℝ)) : genRadiusFlowField ε 0 w = radiusFlowField w := by
  ext r f; simp [genRadiusFlowField_apply, radiusFlowField_apply, mul_comm]

/-- Unified modified Ricci energy `ℰ̃(u) = ℰ(u) + ∑_f K̂_f u_f` in conformal coordinates. -/
def genRicciEnergyU [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : ℝ := ricciEnergy (genPotentialU S ε δ θ) KHat u
theorem genRicciEnergyU_def [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) :
    genRicciEnergyU S ε δ θ KHat u = ricciEnergy (genPotentialU S ε δ θ) KHat u := rfl
@[simp, grind =] theorem genRicciEnergyU_zero [Fintype F] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) : genRicciEnergyU S 0 δ θ = horoRicciEnergyU S δ θ := rfl

variable [DecidableEq F]

/-- Unified combinatorial Calabi energy `𝒞(u) = 1/2 * ∑_f (K_f(u) - K̂_f)²`. -/
def genCalabiEnergyU [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : ℝ := calabiEnergy (genCurvatureU S ε δ θ) KHat u
theorem genCalabiEnergyU_def [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) :
    genCalabiEnergyU S ε δ θ KHat u = calabiEnergy (genCurvatureU S ε δ θ) KHat u := rfl
@[simp, grind =] theorem genCalabiEnergyU_zero [Fintype F] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) : genCalabiEnergyU S 0 δ θ = horoCalabiEnergyU S δ θ := by
  ext KHat u; rw [genCalabiEnergyU_def, horoCalabiEnergyU_def, genCurvatureU_zero]
@[simp, grind =] theorem genCalabiEnergyU_one_zero [Fintype F] (S : CellularSurface V E F)
    (θ : E → ℝ) : genCalabiEnergyU S 1 0 θ = cuspCalabiEnergyU S θ := by
  ext KHat u; rw [genCalabiEnergyU_def, cuspCalabiEnergyU_def, genCurvatureU_one_zero]

/-- Unified combinatorial Ricci flow vector field `u_f' = K_f(u) - K̂_f` across all nine types. -/
def genRicciFlowU (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ) : F → ℝ :=
  ricciFlowField (genCurvatureU S ε δ θ) KHat u
theorem genRicciFlowU_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (KHat u : F → ℝ) :
    genRicciFlowU S ε δ θ KHat u = ricciFlowField (genCurvatureU S ε δ θ) KHat u := rfl
@[simp, grind =] theorem genRicciFlowU_apply (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) (f : F) :
    genRicciFlowU S ε δ θ KHat u f = genCurvatureU S ε δ θ u f - KHat f := rfl
@[simp, grind =] theorem genRicciFlowU_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    genRicciFlowU S 0 δ θ = horoRicciFlowU S δ θ := by
  ext KHat u; rw [genRicciFlowU_def, horoRicciFlowU_def, genCurvatureU_zero]
@[simp, grind =] theorem genRicciFlowU_one_zero (S : CellularSurface V E F) (θ : E → ℝ) :
    genRicciFlowU S 1 0 θ = cuspRicciFlowU S θ := by
  ext KHat u; rw [genRicciFlowU_def, cuspRicciFlowU_def, genCurvatureU_one_zero]

/-- Unified combinatorial Calabi flow vector field `u' = -Δ(u)(K(u) - K̂)` in conformal coordinates
across all nine types `(ε, ε, δ)`. -/
def genCalabiFlowU [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : F → ℝ :=
  calabiFlowField (genLaplacianU S ε δ θ) (genCurvatureU S ε δ θ) KHat u
theorem genCalabiFlowU_def [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat u : F → ℝ) : genCalabiFlowU S ε δ θ KHat u =
      calabiFlowField (genLaplacianU S ε δ θ) (genCurvatureU S ε δ θ) KHat u := rfl
@[simp, grind =] theorem genCalabiFlowU_apply [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ)
    (θ : E → ℝ) (KHat u : F → ℝ) (f : F) : genCalabiFlowU S ε δ θ KHat u f =
      -((genLaplacianU S ε δ θ u).mulVec (genCurvatureU S ε δ θ u - KHat) f) := rfl
@[simp, grind =] theorem genCalabiFlowU_zero [Fintype F] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) : genCalabiFlowU S 0 δ θ = horoCalabiFlowU S δ θ := by
  have hL : genLaplacianU S 0 δ θ = fun _ ↦ horoLaplacianU S δ θ :=
    funext (genLaplacianU_zero S δ θ)
  ext KHat u; rw [genCalabiFlowU_def, horoCalabiFlowU_def, genCurvatureU_zero, hL]
@[simp, grind =] theorem genCalabiFlowU_one_zero [Fintype F] (S : CellularSurface V E F)
    (θ : E → ℝ) : genCalabiFlowU S 1 0 θ = cuspCalabiFlowU S θ := by
  ext KHat u; rw [genCalabiFlowU_def, cuspCalabiFlowU_def, genLaplacianU_one_zero,
    genCurvatureU_one_zero]

/-- Unified combinatorial Ricci flow vector field in generalized radius coordinates across all nine
types `(ε, ε, δ)`. -/
def genRicciFlowR (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (KHat r : F → ℝ) : F → ℝ :=
  genRadiusFlowField ε δ (genRicciFlowU S ε δ θ KHat) r
theorem genRicciFlowR_def (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ) (KHat r : F → ℝ) :
    genRicciFlowR S ε δ θ KHat r = genRadiusFlowField ε δ (genRicciFlowU S ε δ θ KHat) r := rfl
@[simp, grind =] theorem genRicciFlowR_apply (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat r : F → ℝ) (f : F) : genRicciFlowR S ε δ θ KHat r f =
      (genCurvature S ε δ θ r f - KHat f) * genRadiusFlowFactor ε δ (r f) := rfl
@[simp, grind =] theorem genRicciFlowR_zero (S : CellularSurface V E F) (δ : ℤ) (θ : E → ℝ) :
    genRicciFlowR S 0 δ θ = horoRicciFlowR S δ θ := by
  ext KHat r; rw [genRicciFlowR_def, horoRicciFlowR_def, genRadiusFlowField_zero_left,
    genRicciFlowU_zero]
@[simp, grind =] theorem genRicciFlowR_one_zero (S : CellularSurface V E F) (θ : E → ℝ) :
    genRicciFlowR S 1 0 θ = cuspRicciFlowR S θ := by
  ext KHat r; rw [genRicciFlowR_def, cuspRicciFlowR_def, genRadiusFlowField_zero_right,
    genRicciFlowU_one_zero]

/-- Unified combinatorial Calabi flow vector field in generalized radius coordinates across all nine
types `(ε, ε, δ)`. -/
def genCalabiFlowR [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat r : F → ℝ) : F → ℝ := genRadiusFlowField ε δ (genCalabiFlowU S ε δ θ KHat) r
theorem genCalabiFlowR_def [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ) (θ : E → ℝ)
    (KHat r : F → ℝ) : genCalabiFlowR S ε δ θ KHat r =
      genRadiusFlowField ε δ (genCalabiFlowU S ε δ θ KHat) r := rfl
@[simp, grind =] theorem genCalabiFlowR_apply [Fintype F] (S : CellularSurface V E F) (ε δ : ℤ)
    (θ : E → ℝ) (KHat r : F → ℝ) (f : F) : genCalabiFlowR S ε δ θ KHat r f =
      -((genLaplacianU S ε δ θ (genUVecOfRadius (ε * δ) r)).mulVec
        (genCurvature S ε δ θ r - KHat) f) * genRadiusFlowFactor ε δ (r f) := rfl
@[simp, grind =] theorem genCalabiFlowR_zero [Fintype F] (S : CellularSurface V E F) (δ : ℤ)
    (θ : E → ℝ) : genCalabiFlowR S 0 δ θ = horoCalabiFlowR S δ θ := by
  ext KHat r; rw [genCalabiFlowR_def, horoCalabiFlowR_def, genRadiusFlowField_zero_left,
    genCalabiFlowU_zero]
@[simp, grind =] theorem genCalabiFlowR_one_zero [Fintype F] (S : CellularSurface V E F)
    (θ : E → ℝ) : genCalabiFlowR S 1 0 θ = cuspCalabiFlowR S θ := by
  ext KHat r; rw [genCalabiFlowR_def, cuspCalabiFlowR_def, genRadiusFlowField_zero_right,
    genCalabiFlowU_one_zero]

/-- Gradient identity `∇ℰ̃(u) = K̂ - K(u) = -genRicciFlowU(u)` for `genRicciEnergyU`. -/
theorem hasFDerivAt_genRicciEnergyU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    HasFDerivAt (genRicciEnergyU S ε δ θ KHat)
      (covectorCLM (KHat - genCurvatureU S ε δ θ u)) u :=
  hasFDerivAt_ricciEnergy (hasFDerivAt_genPotentialU S hε hδ hθ hu)

omit [DecidableEq F] in
/-- Strict convexity of `genRicciEnergyU` on `genPatternAdmissibleU S ε δ θ`. -/
theorem strictConvexOn_genRicciEnergyU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ) :
    StrictConvexOn ℝ (genPatternAdmissibleU S ε δ θ) (genRicciEnergyU S ε δ θ KHat) :=
  strictConvexOn_ricciEnergy KHat (strictConvexOn_genPotentialU S hε hδ hθ)

/-- Gradient identity `∇𝒞(u) = Δ(u)(K(u) - K̂) = -genCalabiFlowU(u)` for `genCalabiEnergyU`. -/
theorem hasFDerivAt_genCalabiEnergyU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ)
    {u : F → ℝ} (hu : u ∈ genPatternAdmissibleU S ε δ θ) :
    HasFDerivAt (genCalabiEnergyU S ε δ θ KHat)
      (covectorCLM (-genCalabiFlowU S ε δ θ KHat u)) u :=
  (hasFDerivAt_calabiEnergy (KHat := KHat) (hasFDerivAt_genCurvatureU S hε hδ hθ hu)
    (genLaplacianU_isSymm S ε δ θ u)).congr_fderiv (by ext v; simp [genCalabiFlowU_apply])

omit [Fintype E] [DecidableEq F] in
/-- Pushing a global forward ODE solution `r` on `genPatternAdmissibleR S ε δ θ` through
`genUVecOfRadius (ε * δ)` yields a global forward solution of `w` on
`genPatternAdmissibleU S ε δ θ`. -/
theorem isGlobalForwardODESol_genUVecOfRadius [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {w : (F → ℝ) → (F → ℝ)} {r₀ : F → ℝ} {r : ℝ → F → ℝ}
    (hr : ODE.IsGlobalForwardODESol (genRadiusFlowField ε δ w)
      (genPatternAdmissibleR S ε δ θ) r₀ r) :
    ODE.IsGlobalForwardODESol w (genPatternAdmissibleU S ε δ θ)
      (genUVecOfRadius (ε * δ) r₀) (fun t ↦ genUVecOfRadius (ε * δ) (r t)) := by
  refine ⟨by dsimp; rw [hr.apply_zero],
    fun t ht ↦ genUVecOfRadius_mem_genPatternAdmissibleU S hδ hθ (hr.mem_domain ht), fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro f
  have hrf := (hr.mem_domain ht).1 f
  refine ((hasDerivAt_genUOfRadius hε hδ hrf).comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (hr.hasDerivWithinAt ht) f)).congr_deriv ?_
  simp only [genRadiusFlowField_apply]; field_simp [(genRadiusFlowFactor_pos hε hδ hrf).ne']

omit [Fintype E] [DecidableEq F] in
/-- Pushing a global forward ODE solution `u` on `genPatternAdmissibleU S ε δ θ` through
`genRadiusVecOfU (ε * δ)` yields a global forward solution of `genRadiusFlowField ε δ w` on
`genPatternAdmissibleR S ε δ θ`. -/
theorem isGlobalForwardODESol_genRadiusVecOfU [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {w : (F → ℝ) → (F → ℝ)} {u₀ : F → ℝ} {u : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol w (genPatternAdmissibleU S ε δ θ) u₀ u) :
    ODE.IsGlobalForwardODESol (genRadiusFlowField ε δ w)
      (genPatternAdmissibleR S ε δ θ) (genRadiusVecOfU (ε * δ) u₀)
      (fun t ↦ genRadiusVecOfU (ε * δ) (u t)) := by
  refine ⟨by dsimp; rw [hu.apply_zero],
    fun t ht ↦ genRadiusVecOfU_mem_genPatternAdmissibleR S hδ hθ (hu.mem_domain ht), fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro f
  refine ((hasDerivAt_genRadiusOfU hε hδ ((hu.mem_domain ht).1 f)).comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (hu.hasDerivWithinAt ht) f)).congr_deriv ?_
  dsimp only
  rw [genRadiusFlowField_apply, genUVecOfRadius_genRadiusVecOfU (hu.mem_domain ht).1,
    genRadiusVecOfU_apply, mul_comm]

omit [Fintype E] [DecidableEq F] in
/-- **Coordinate-transfer ODE equivalence** between `genPatternAdmissibleR` and
`genPatternAdmissibleU` across all nine generalized circle pattern types `(ε, ε, δ)`. -/
theorem isGlobalForwardODESol_genRadiusFlowField_iff [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ)
    {w : (F → ℝ) → (F → ℝ)} {r₀ : F → ℝ} {r : ℝ → F → ℝ}
    (hr₀ : ∀ f : F, r₀ f ∈ radiusInterval (ε * δ)) :
    ODE.IsGlobalForwardODESol (genRadiusFlowField ε δ w)
        (genPatternAdmissibleR S ε δ θ) r₀ r ↔
      (∀ t ≥ (0 : ℝ), ∀ f : F, r t f ∈ radiusInterval (ε * δ)) ∧
        ODE.IsGlobalForwardODESol w (genPatternAdmissibleU S ε δ θ)
          (genUVecOfRadius (ε * δ) r₀) (fun t ↦ genUVecOfRadius (ε * δ) (r t)) := by
  refine ⟨fun hr ↦ ⟨fun t ht f ↦ (hr.mem_domain ht).1 f,
    isGlobalForwardODESol_genUVecOfRadius S hε hδ hθ hr⟩, fun ⟨hr_int, hu⟩ ↦ ?_⟩
  have hpush := isGlobalForwardODESol_genRadiusVecOfU S hε hδ hθ hu
  have heq : EqOn (fun t ↦ genRadiusVecOfU (ε * δ) (genUVecOfRadius (ε * δ) (r t))) r (Ici 0) :=
    fun t ht ↦ genRadiusVecOfU_genUVecOfRadius (hr_int t ht)
  refine ⟨?_, fun t ht ↦ heq ht ▸ hpush.mem_domain ht, fun t ht ↦ ?_⟩
  · have h0 : genRadiusVecOfU (ε * δ) (genUVecOfRadius (ε * δ) (r 0)) =
        genRadiusVecOfU (ε * δ) (genUVecOfRadius (ε * δ) r₀) := hpush.apply_zero
    have heq0 : genRadiusVecOfU (ε * δ) (genUVecOfRadius (ε * δ) (r 0)) = r 0 :=
      heq (le_rfl : (0 : ℝ) ∈ Ici 0)
    rwa [heq0, genRadiusVecOfU_genUVecOfRadius hr₀] at h0
  · rw [← heq ht]; exact (hpush.hasDerivWithinAt ht).congr heq.symm (heq ht).symm

/-- Coordinate-transfer ODE equivalence for the unified combinatorial Ricci flow. -/
theorem isGlobalForwardODESol_genRicciFlowR_iff [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ)
    {r₀ : F → ℝ} {r : ℝ → F → ℝ} (hr₀ : ∀ f : F, r₀ f ∈ radiusInterval (ε * δ)) :
    ODE.IsGlobalForwardODESol (genRicciFlowR S ε δ θ KHat)
        (genPatternAdmissibleR S ε δ θ) r₀ r ↔
      (∀ t ≥ (0 : ℝ), ∀ f : F, r t f ∈ radiusInterval (ε * δ)) ∧
        ODE.IsGlobalForwardODESol (genRicciFlowU S ε δ θ KHat) (genPatternAdmissibleU S ε δ θ)
          (genUVecOfRadius (ε * δ) r₀) (fun t ↦ genUVecOfRadius (ε * δ) (r t)) :=
  isGlobalForwardODESol_genRadiusFlowField_iff S hε hδ hθ hr₀

/-- Coordinate-transfer ODE equivalence for the unified combinatorial Calabi flow. -/
theorem isGlobalForwardODESol_genCalabiFlowR_iff [Fintype F] (S : CellularSurface V E F)
    {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : E → ℝ} (hθ : ∀ e : E, θ e ∈ angleInterval δ) (KHat : F → ℝ)
    {r₀ : F → ℝ} {r : ℝ → F → ℝ} (hr₀ : ∀ f : F, r₀ f ∈ radiusInterval (ε * δ)) :
    ODE.IsGlobalForwardODESol (genCalabiFlowR S ε δ θ KHat)
        (genPatternAdmissibleR S ε δ θ) r₀ r ↔
      (∀ t ≥ (0 : ℝ), ∀ f : F, r t f ∈ radiusInterval (ε * δ)) ∧
        ODE.IsGlobalForwardODESol (genCalabiFlowU S ε δ θ KHat) (genPatternAdmissibleU S ε δ θ)
          (genUVecOfRadius (ε * δ) r₀) (fun t ↦ genUVecOfRadius (ε * δ) (r t)) :=
  isGlobalForwardODESol_genRadiusFlowField_iff S hε hδ hθ hr₀

end UnifiedFlows

end

end GeneralizedCirclePattern

end arxiv_2504_09172

end Papers
