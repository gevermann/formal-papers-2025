module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ExtrapolatedChambollePock
public import Papers.arxiv_2508_16806.LPFormulation

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Analysis Preliminaries and LP Saddle-Point Embedding

Lean 4 formalization of Appendix A (`appendixA.tex`) and Appendix C (`\label{appendixC}`,
`appendixC.tex`) of Xiyan Hu, Titus Parker, Connor Phillips, and Yifa Yu,
*Accelerating a Linear Programming Algorithm on AMD GPUs* (`arXiv:2508.16806v1`,
`{appendixA.tex,appendixC.tex}`), embedding the general linear
program `GeneralLP` into the operator-coupled saddle-point and Chambolle–Pock framework of
`PaperLib.Optimization.FirstOrder.{OperatorSaddlePoint,ExtrapolatedChambollePock}`.

## Main declarations

- **Appendix A examples and optimality bridges**: `fenchelConjugate_half_sq_real`,
  `mem_subdifferential_abs_iff`, `subdifferential_abs_zero_eq_Icc`,
  `subdifferential_eq_singleton_of_hasGradientAt`, `subdifferential_eq_singleton_gradient`,
  `mem_subdifferential_inner_add_iff`, `isMinOn_iff_zero_mem_subdifferential`,
  `fenchel_weak_duality`, `saddlePoint_zero_duality_gap_iff`,
  `saddlePoint_inequality_iff_subdifferential`, `saddlePoint_subdifferential_iff`,
  `proximalOp_iff_subdifferential_resolvent`, `eq_of_sub_smul_mem_subdifferential`,
  `moreau_identity_lp`.
- **Appendix C LP embedding operators and potentials**: `lpCouplingOp`, `lpCouplingOp_apply`,
  `adjoint_lpCouplingOp`, `adjoint_lpCouplingOp_apply`, `norm_lpCouplingOp`, `lpG`, `lpG_of_mem`,
  `lpG_of_notMem`, `isProperPotential_lpG`, `convex_epigraph_lpG`, `lowerSemicontinuous_lpG`,
  `lpFStar`, `lpF`, `fenchelConjugate_lpF_eq_lpFStar`, `isProperPotential_lpF`,
  `convex_epigraph_lpF`, `lowerSemicontinuous_lpF`, `lpF_of_mem_primalCone`,
  `lpF_of_notMem_primalCone`, `lpG_add_lpF_lpCouplingOp_of_feasible`,
  `lpG_add_lpF_lpCouplingOp_of_not_feasible`, `lp_fenchelDual_eq_lpDualFun`.
- **Lagrangian identity and saddle-point equivalence**:
  `operatorLagrangian_lp_eq_lpLagrangian`, `saddleGap_lp_eq`,
  `isSaddlePoint_lp_iff_isLagrangianSaddlePoint`, `isSaddlePoint_lp_iff_isPrimalDualOptimal`.
- **Closed-form proximal steps and LP Chambolle–Pock iteration**:
  `proximalOp_lpG`, `proximalOp_lpFStar`, `extendedEuclideanBoxProj_dualBox_eq`,
  `proximalOp_lpG_step_eq`, `proximalOp_lpFStar_step_eq`,
  `chambollePockStep_lp_fst`, `chambollePockStep_lp_snd`, `chambollePockStep_lp_eq_self_iff`.
- **Two-dimensional verification witnesses**:
  `exists_fin2_lp_saddlePoint_witness`, `fin2MixedLP_chambollePockStep_witness`,
  `exists_fin2_lp_not_isSaddlePoint_witness`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`{appendixA.tex,appendixC.tex}`):
- **Appendix A (`appendixA.tex`)**: quadratic conjugate example (`fenchelConjugate_half_sq_real`),
  absolute-value subdifferential example (`mem_subdifferential_abs_iff`,
  `subdifferential_abs_zero_eq_Icc`), differentiable convex singleton subdifferential
  (`subdifferential_eq_singleton_of_hasGradientAt`, `subdifferential_eq_singleton_gradient`),
  linear-shift subdifferential rule (`mem_subdifferential_inner_add_iff`), Fermat optimality
  (`isMinOn_iff_zero_mem_subdifferential`), Fenchel–Rockafellar weak duality and zero-gap
  saddle-point characterization (`fenchel_weak_duality`, `saddlePoint_zero_duality_gap_iff`),
  saddle-point subdifferential equivalences (`saddlePoint_inequality_iff_subdifferential`,
  `saddlePoint_subdifferential_iff`), proximal resolvent equivalence
  (`proximalOp_iff_subdifferential_resolvent`), uniqueness of `x - τ u ∈ ∂ψ(u)`
  (`eq_of_sub_smul_mem_subdifferential`), and Moreau's identity (`moreau_identity_lp`).
- **Appendix C (`appendixC.tex`)**: coupling operator `K` (`lpCouplingOp`,
  `adjoint_lpCouplingOp`, `norm_lpCouplingOp`), primal potential `G` (`lpG` and regularity),
  dual conjugate `F^*` and primal potential `F` (`lpFStar`, `lpF`,
  `fenchelConjugate_lpF_eq_lpFStar`, regularity, composite primal/dual bridges), Lagrangian
  identification (`operatorLagrangian_lp_eq_lpLagrangian`), saddle-point equivalence
  (`isSaddlePoint_lp_iff_isPrimalDualOptimal`), closed-form proximal steps
  (`proximalOp_lpG`, `proximalOp_lpFStar`, `proximalOp_lpG_step_eq`, `proximalOp_lpFStar_step_eq`),
  Algorithm 1 for LP (`chambollePockStep_lp_fst`, `chambollePockStep_lp_snd`,
  `chambollePockStep_lp_eq_self_iff`), and `fin2MixedLP` witnesses.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2508_16806

/-! ### Appendix A: Convex Analysis Examples, Optimality Bridges, and Moreau Identity -/

section AppendixA

/-- Self-conjugacy of the scalar quadratic `y ↦ y ^ 2 / 2` on `ℝ`. -/
theorem fenchelConjugate_half_sq_real (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) y =
      ((y ^ 2 / 2 : ℝ) : EReal) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    PrimalDualSplitting.fenchelConjugate_half_norm_sq (H := ℝ) y

/-- Subdifferential characterization of `|·|` on `ℝ`: `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and
`[-1, 1]` at `0`. -/
theorem mem_subdifferential_abs_iff (t w : ℝ) :
    w ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) t ↔
      (0 < t → w = 1) ∧ (t < 0 → w = -1) ∧ (t = 0 → w ∈ Set.Icc (-1 : ℝ) 1) :=
  PrimalDualSplitting.mem_subdifferential_abs_iff t w

/-- At `0`, the subdifferential of `|·|` on `ℝ` equals `[-1, 1]`. -/
theorem subdifferential_abs_zero_eq_Icc :
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 =
      Set.Icc (-1 : ℝ) 1 := by
  ext w
  rw [mem_subdifferential_abs_iff]
  simp

/-- For a globally convex real-valued function `f` on a real Hilbert space, if `f` has gradient `g`
at `x`, then `∂f(x) = {g}`. -/
theorem subdifferential_eq_singleton_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x g : H} (hg : HasGradientAt f g x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x = {g} := by
  ext w
  rw [Set.mem_singleton_iff]
  constructor
  · intro hw
    have hdom : ∀ᶠ z in nhds x, (f z : EReal) ≠ ⊤ :=
      Filter.Eventually.of_forall fun z ↦ EReal.coe_ne_top (f z)
    have hd' : DifferentiableAt ℝ (fun z ↦ ((f z : EReal)).toReal) x := by
      simpa only [EReal.toReal_coe] using hg.differentiableAt
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hw hdom hd'
    have htoReal : (fun z ↦ ((f z : EReal)).toReal) = f := funext fun _ ↦ EReal.toReal_coe _
    rw [htoReal, hg.gradient] at hgrad
    exact hgrad.symm
  · rintro rfl
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) f]
    intro z
    have hle := ConvexOn.inner_gradient_sub_le hf hg.differentiableAt z
    rw [hg.gradient, real_inner_comm] at hle
    rw [innerₗ_apply_apply]
    linarith

/-- For a globally convex real-valued function `f` on a real Hilbert space that is differentiable
at `x`, `∂f(x) = {gradient f x}`. -/
theorem subdifferential_eq_singleton_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : H} (hdiff : DifferentiableAt ℝ f x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x = {gradient f x} :=
  subdifferential_eq_singleton_of_hasGradientAt hf hdiff.hasGradientAt

/-- Subdifferential translation rule under addition of a continuous linear functional `⟪v, ·⟫_ℝ`:
`w ∈ ∂(⟪v, ·⟫_ℝ + g)(x)` if and only if `w - v ∈ ∂g(x)`. -/
theorem mem_subdifferential_inner_add_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) (v x w : H) :
    w ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ ((⟪v, z⟫_ℝ : ℝ) : EReal) + g z) x ↔
      w - v ∈ TauCeti.subdifferential (innerₗ H) g x := by
  have h := TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (f := g) (x := x) (y := w) v 0
  simpa only [innerₗ_apply_apply, real_inner_comm, add_zero, add_comm] using h

/-- Fermat's optimality condition: for a proper potential `φ` on a real inner product space,
`x` is a global minimizer if and only if `0 ∈ ∂φ(x)`. -/
theorem isMinOn_iff_zero_mem_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {x : E} :
    IsMinOn φ Set.univ x ↔ (0 : E) ∈ TauCeti.subdifferential (innerₗ E) φ x :=
  (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ E) hφ).symm

/-- Fenchel–Rockafellar weak duality between the primal objective `G(x) + F(K x)` and the dual
objective `-(G^*(-K^* y) + F^*(y))`. -/
theorem fenchel_weak_duality {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : X →L[ℝ] Y) {F : Y → EReal} {G : X → EReal}
    (hF_bot : ∀ y, F y ≠ ⊥) (hG_bot : ∀ x, G x ≠ ⊥) (x : X) (y : Y) :
    -(TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) +
        TauCeti.fenchelConjugate (innerₗ Y) F y) ≤ G x + F (K x) :=
  PrimalDualSplitting.weak_duality K hF_bot hG_bot x y

/-- Zero-duality-gap characterization of operator-coupled saddle points: `(x, y)` is a saddle
point of `(K, F, G)` if and only if `G(x)`, `F(K x)`, `G^*(-K^* y)`, and `F^*(y)` are finite and
`G(x) + F(K x) = -(G^*(-K^* y) + F^*(y))`. -/
theorem saddlePoint_zero_duality_gap_iff {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {K : X →L[ℝ] Y} {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G) {x : X} {y : Y} :
    PrimalDualSplitting.IsSaddlePoint K F G x y ↔
      G x ≠ ⊤ ∧ F (K x) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤ ∧
            G x + F (K x) =
              -(TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) +
                  TauCeti.fenchelConjugate (innerₗ Y) F y) :=
  PrimalDualSplitting.isSaddlePoint_iff_zero_duality_gap hF hF_conv hF_lsc hG

/-- Equivalence between the saddle-point inequality for `operatorLagrangian K F G` and the
conjugate subdifferential inclusions `-K^* y ∈ ∂G(x)` and `K x ∈ ∂F^*(y)`. -/
theorem saddlePoint_inequality_iff_subdifferential {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    (hG_bot : ∀ z, G z ≠ ⊥) (hFs_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) F w ≠ ⊥)
    {x : X} {y : Y} :
    (G x ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤ ∧
      ∀ x', G x' ≠ ⊤ → ∀ y', TauCeti.fenchelConjugate (innerₗ Y) F y' ≠ ⊤ →
        PrimalDualSplitting.operatorLagrangian K F G x y' ≤
          PrimalDualSplitting.operatorLagrangian K F G x y ∧
        PrimalDualSplitting.operatorLagrangian K F G x y ≤
          PrimalDualSplitting.operatorLagrangian K F G x' y) ↔
      (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
        K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y := by
  rw [← PrimalDualSplitting.isSaddlePoint_iff_saddle_inequality hG_bot hFs_bot,
    PrimalDualSplitting.isSaddlePoint_iff]

/-- When `F` is proper, convex, and lower semicontinuous and `G` never attains `⊥`, the
saddle-point inequality for `operatorLagrangian K F G` is equivalent to `-K^* y ∈ ∂G(x)` and
`y ∈ ∂F(K x)`. -/
theorem saddlePoint_subdifferential_iff {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {K : X →L[ℝ] Y} {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG_bot : ∀ z, G z ≠ ⊥) {x : X} {y : Y} :
    (G x ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤ ∧
      ∀ x', G x' ≠ ⊤ → ∀ y', TauCeti.fenchelConjugate (innerₗ Y) F y' ≠ ⊤ →
        PrimalDualSplitting.operatorLagrangian K F G x y' ≤
          PrimalDualSplitting.operatorLagrangian K F G x y ∧
        PrimalDualSplitting.operatorLagrangian K F G x y ≤
          PrimalDualSplitting.operatorLagrangian K F G x' y) ↔
      (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
        y ∈ TauCeti.subdifferential (innerₗ Y) F (K x) := by
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  rw [← PrimalDualSplitting.isSaddlePoint_iff_saddle_inequality hG_bot hFs.1.ne_bot,
    PrimalDualSplitting.isSaddlePoint_iff_mem_subdifferential_apply hF hF_conv hF_lsc]

/-- Resolvent characterization of the proximal operator: `p = prox_{τ φ}(y)` if and only if
`y ∈ (I + τ ∂φ)(p)`, i.e., `∃ g ∈ ∂φ(p), p + τ • g = y`. -/
theorem proximalOp_iff_subdifferential_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {y p : H} :
    p = VariationalAnalysis.proximalOp φ τ y ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) φ p, p + (τ : ℝ) • g = y := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hτ]
  constructor
  · intro hsub
    refine ⟨(τ : ℝ)⁻¹ • (y - p), hsub, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hτ_ne, one_smul, add_sub_cancel]
  · rintro ⟨g, hg, rfl⟩
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]

/-- Uniqueness of the Moreau subdifferential inclusion `x - τ • u ∈ ∂ψ(u)` for `0 < τ`:
any two solutions `u₁, u₂` satisfy `u₁ = u₂`. -/
theorem eq_of_sub_smul_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ : H → EReal} {τ : ℝ} (hτ : 0 < τ) {x u₁ u₂ : H}
    (hu₁ : x - τ • u₁ ∈ TauCeti.subdifferential (innerₗ H) ψ u₁)
    (hu₂ : x - τ • u₂ ∈ TauCeti.subdifferential (innerₗ H) ψ u₂) : u₁ = u₂ := by
  have h1top : ψ u₁ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu₁
  have h2top : ψ u₂ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu₂
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu₁ h2top
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu₂ h1top
  rw [innerₗ_apply_apply] at h1 h2
  have hsum : ⟪u₂ - u₁, x - τ • u₁⟫_ℝ + ⟪u₁ - u₂, x - τ • u₂⟫_ℝ ≤ 0 := by linarith
  have hcalc : ⟪u₂ - u₁, x - τ • u₁⟫_ℝ + ⟪u₁ - u₂, x - τ • u₂⟫_ℝ = τ * ‖u₁ - u₂‖ ^ 2 := by
    rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_left,
      show -(⟪u₁ - u₂, x - τ • u₁⟫_ℝ) + ⟪u₁ - u₂, x - τ • u₂⟫_ℝ =
        ⟪u₁ - u₂, (x - τ • u₂) - (x - τ • u₁)⟫_ℝ by
        rw [inner_sub_right (u₁ - u₂) (x - τ • u₂) (x - τ • u₁)]; ring,
      show (x - τ • u₂) - (x - τ • u₁) = τ • (u₁ - u₂) by module,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hcalc] at hsum
  have hsq : ‖u₁ - u₂‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsum hτ) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Moreau's proximal decomposition identity `x = prox_{τ φ}(x) + τ • prox_{τ⁻¹ φ^*}(τ⁻¹ • x)`
for `τ > 0`. -/
theorem moreau_identity_lp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    x = VariationalAnalysis.proximalOp φ τ x +
      (τ : ℝ) • VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ)
        τ⁻¹ ((τ : ℝ)⁻¹ • x) :=
  VariationalAnalysis.moreau_decomposition_proximalOp hφ hconv hlsc hτ x

end AppendixA

/-! ### Appendix C: Embedding General LP into the Saddle-Point Framework -/

section AppendixC

variable {m₁ m₂ n : ℕ}

section CouplingAndPotentials

/-- Coupling linear operator `K x = (-G x, -A x) = -K' x` embedding `GeneralLP` into the
Chambolle–Pock saddle-point framework. -/
def lpCouplingOp (P : GeneralLP m₁ m₂ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  -(matrixToEuclideanCLM P.stackedMatrix)

/-- Definitional unfolding of `lpCouplingOp`. -/
theorem lpCouplingOp_def (P : GeneralLP m₁ m₂ n) :
    lpCouplingOp P = -(matrixToEuclideanCLM P.stackedMatrix) := rfl

/-- Pointwise evaluation `lpCouplingOp P x = -(matrixToEuclideanCLM P.stackedMatrix x)`. -/
@[simp, grind =]
theorem lpCouplingOp_apply (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    lpCouplingOp P x = -(matrixToEuclideanCLM P.stackedMatrix x) := rfl

/-- Inequality-block restriction of `lpCouplingOp P x` equals `-G x`. -/
theorem sumLeft_lpCouplingOp (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    sumLeft (lpCouplingOp P x) = -(matrixToEuclideanCLM P.G x) := by
  ext i
  rw [sumLeft_apply, lpCouplingOp_apply, PiLp.neg_apply, PiLp.neg_apply, ← sumLeft_apply,
    P.sumLeft_matrixToEuclideanCLM_stackedMatrix]

/-- Equality-block restriction of `lpCouplingOp P x` equals `-A x`. -/
theorem sumRight_lpCouplingOp (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    sumRight (lpCouplingOp P x) = -(matrixToEuclideanCLM P.A x) := by
  ext j
  rw [sumRight_apply, lpCouplingOp_apply, PiLp.neg_apply, PiLp.neg_apply, ← sumRight_apply,
    P.sumRight_matrixToEuclideanCLM_stackedMatrix]

/-- Block decomposition `K x = (-G x, -A x)`. -/
theorem lpCouplingOp_eq_sumCombine (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    lpCouplingOp P x = sumCombine (-(matrixToEuclideanCLM P.G x)) (-(matrixToEuclideanCLM P.A x))
    := by
  rw [← sumCombine_sumLeft_sumRight (lpCouplingOp P x), sumLeft_lpCouplingOp,
    sumRight_lpCouplingOp]

/-- Adjoint of the LP coupling operator: `K^* = -K'^*`. -/
@[simp]
theorem adjoint_lpCouplingOp (P : GeneralLP m₁ m₂ n) :
    (lpCouplingOp P).adjoint = -(matrixToEuclideanCLM P.stackedMatrix).adjoint := by
  rw [lpCouplingOp_def, map_neg]

/-- Split adjoint formula `K^* y = -Gᵀ y_{ineq} - Aᵀ y_{eq}`. -/
theorem adjoint_lpCouplingOp_apply (P : GeneralLP m₁ m₂ n)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (lpCouplingOp P).adjoint y =
      -(matrixToEuclideanCLM P.G).adjoint (sumLeft y) -
        (matrixToEuclideanCLM P.A).adjoint (sumRight y) := by
  rw [adjoint_lpCouplingOp, neg_apply, P.adjoint_stackedMatrix_apply]
  abel

/-- Spectral norm invariance `‖lpCouplingOp P‖ = ‖matrixToEuclideanCLM P.stackedMatrix‖`. -/
@[simp]
theorem norm_lpCouplingOp (P : GeneralLP m₁ m₂ n) :
    ‖lpCouplingOp P‖ = ‖matrixToEuclideanCLM P.stackedMatrix‖ := by
  rw [lpCouplingOp_def, norm_neg]

/-- Primal potential `G(x) = cᵀ x + ι_X(x)` for `GeneralLP`. -/
def lpG (P : GeneralLP m₁ m₂ n) : EuclideanSpace ℝ (Fin n) → EReal :=
  PrimalDualSplitting.tiltedIndicator P.primalBox P.c

/-- Definitional unfolding of `lpG`. -/
theorem lpG_def (P : GeneralLP m₁ m₂ n) :
    lpG P = PrimalDualSplitting.tiltedIndicator P.primalBox P.c := rfl

/-- On `P.primalBox`, `lpG P x` evaluates to `(⟪P.c, x⟫_ℝ : EReal)`. -/
@[simp, grind =]
theorem lpG_of_mem (P : GeneralLP m₁ m₂ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.primalBox) : lpG P x = ((⟪P.c, x⟫_ℝ : ℝ) : EReal) := by
  rw [lpG_def, PrimalDualSplitting.tiltedIndicator_of_mem P.c hx]

/-- Outside `P.primalBox`, `lpG P x` evaluates to `⊤`. -/
@[simp, grind =]
theorem lpG_of_notMem (P : GeneralLP m₁ m₂ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ P.primalBox) : lpG P x = ⊤ := by
  rw [lpG_def, PrimalDualSplitting.tiltedIndicator_of_notMem P.c hx]

/-- `lpG P` never takes the value `⊥`. -/
@[simp]
theorem lpG_ne_bot (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : lpG P x ≠ ⊥ := by
  rw [lpG_def]
  exact PrimalDualSplitting.tiltedIndicator_ne_bot _ _ _

/-- The effective domain of `lpG P` is `P.primalBox`. -/
@[simp]
theorem lpG_ne_top_iff (P : GeneralLP m₁ m₂ n) {x : EuclideanSpace ℝ (Fin n)} :
    lpG P x ≠ ⊤ ↔ x ∈ P.primalBox := by
  by_cases hx : x ∈ P.primalBox
  · simp [hx]
  · simp [hx]

/-- `lpG P` is a proper potential if and only if `(P.l, P.u)` is a valid extended box. -/
theorem isProperPotential_lpG_iff (P : GeneralLP m₁ m₂ n) :
    VariationalAnalysis.IsProperPotential (lpG P) ↔ BoxProjection.IsExtendedBox P.l P.u := by
  rw [lpG_def, PrimalDualSplitting.isProperPotential_tiltedIndicator_iff, P.primalBox_nonempty_iff]

/-- Under `BoxProjection.IsExtendedBox P.l P.u`, `lpG P` is a proper potential. -/
theorem isProperPotential_lpG {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) :
    VariationalAnalysis.IsProperPotential (lpG P) :=
  (isProperPotential_lpG_iff P).mpr hBox

/-- `lpG P` always has a convex real epigraph. -/
theorem convex_epigraph_lpG (P : GeneralLP m₁ m₂ n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | lpG P q.1 ≤ q.2} := by
  rw [lpG_def]
  exact PrimalDualSplitting.convex_epigraph_tiltedIndicator P.convex_primalBox P.c

/-- `lpG P` is always lower semicontinuous. -/
theorem lowerSemicontinuous_lpG (P : GeneralLP m₁ m₂ n) : LowerSemicontinuous (lpG P) := by
  rw [lpG_def]
  exact PrimalDualSplitting.lowerSemicontinuous_tiltedIndicator P.isClosed_primalBox P.c

/-- Dual conjugate potential `F^*(y) = -qᵀ y + ι_Y(y)` for `GeneralLP`. -/
def lpFStar (P : GeneralLP m₁ m₂ n) : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) → EReal :=
  PrimalDualSplitting.tiltedIndicator P.dualBox (-P.rhs)

/-- Definitional unfolding of `lpFStar`. -/
theorem lpFStar_def (P : GeneralLP m₁ m₂ n) :
    lpFStar P = PrimalDualSplitting.tiltedIndicator P.dualBox (-P.rhs) := rfl

/-- On `P.dualBox`, `lpFStar P y` evaluates to `((-⟪P.rhs, y⟫_ℝ : ℝ) : EReal)`. -/
@[simp, grind =]
theorem lpFStar_of_mem (P : GeneralLP m₁ m₂ n) {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hy : y ∈ P.dualBox) : lpFStar P y = ((-⟪P.rhs, y⟫_ℝ : ℝ) : EReal) := by
  rw [lpFStar_def, PrimalDualSplitting.tiltedIndicator_of_mem (-P.rhs) hy, inner_neg_left]

/-- Outside `P.dualBox`, `lpFStar P y` evaluates to `⊤`. -/
@[simp, grind =]
theorem lpFStar_of_notMem (P : GeneralLP m₁ m₂ n) {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hy : y ∉ P.dualBox) : lpFStar P y = ⊤ := by
  rw [lpFStar_def, PrimalDualSplitting.tiltedIndicator_of_notMem (-P.rhs) hy]

/-- `lpFStar P` never takes the value `⊥`. -/
@[simp]
theorem lpFStar_ne_bot (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpFStar P y ≠ ⊥ := by
  rw [lpFStar_def]
  exact PrimalDualSplitting.tiltedIndicator_ne_bot _ _ _

/-- The effective domain of `lpFStar P` is `P.dualBox`. -/
@[simp]
theorem lpFStar_ne_top_iff (P : GeneralLP m₁ m₂ n) {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    lpFStar P y ≠ ⊤ ↔ y ∈ P.dualBox := by
  by_cases hy : y ∈ P.dualBox
  · simp [hy]
  · simp [hy]

/-- `lpFStar P` is unconditionally a proper potential because `P.dualBox` is always nonempty. -/
theorem isProperPotential_lpFStar (P : GeneralLP m₁ m₂ n) :
    VariationalAnalysis.IsProperPotential (lpFStar P) := by
  rw [lpFStar_def, PrimalDualSplitting.isProperPotential_tiltedIndicator_iff]
  exact P.dualBox_nonempty

/-- `lpFStar P` always has a convex real epigraph. -/
theorem convex_epigraph_lpFStar (P : GeneralLP m₁ m₂ n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) × ℝ | lpFStar P q.1 ≤ q.2} := by
  rw [lpFStar_def]
  exact PrimalDualSplitting.convex_epigraph_tiltedIndicator P.convex_dualBox (-P.rhs)

/-- `lpFStar P` is always lower semicontinuous. -/
theorem lowerSemicontinuous_lpFStar (P : GeneralLP m₁ m₂ n) : LowerSemicontinuous (lpFStar P) := by
  rw [lpFStar_def]
  exact PrimalDualSplitting.lowerSemicontinuous_tiltedIndicator P.isClosed_dualBox (-P.rhs)

/-- Primal constraint potential `F := (F^*)^*` associated to `lpFStar P`. -/
def lpF (P : GeneralLP m₁ m₂ n) : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpFStar P)

/-- Definitional unfolding of `lpF`. -/
theorem lpF_def (P : GeneralLP m₁ m₂ n) :
    lpF P = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpFStar P) :=
  rfl

/-- By Fenchel–Moreau biconjugacy, `(lpF P)^* = lpFStar P` unconditionally. -/
@[simp]
theorem fenchelConjugate_lpF_eq_lpFStar (P : GeneralLP m₁ m₂ n) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpF P) = lpFStar P := by
  rw [lpF_def]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_lpFStar P) (lowerSemicontinuous_lpFStar P) (lpFStar_ne_bot P)

/-- `lpF P` is unconditionally a proper potential. -/
theorem isProperPotential_lpF (P : GeneralLP m₁ m₂ n) :
    VariationalAnalysis.IsProperPotential (lpF P) := by
  rw [lpF_def]
  exact VariationalAnalysis.isProperPotential_fenchelConjugate_innerₗ
    (isProperPotential_lpFStar P) (convex_epigraph_lpFStar P) (lowerSemicontinuous_lpFStar P)

/-- `lpF P` always has a convex real epigraph. -/
theorem convex_epigraph_lpF (P : GeneralLP m₁ m₂ n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) × ℝ | lpF P q.1 ≤ q.2} := by
  rw [lpF_def]
  exact TauCeti.convex_epigraph_fenchelConjugate _ _

/-- `lpF P` is always lower semicontinuous. -/
theorem lowerSemicontinuous_lpF (P : GeneralLP m₁ m₂ n) : LowerSemicontinuous (lpF P) := by
  rw [lpF_def]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

/-- Explicit evaluation of `lpF P z`: it equals `0` on the constraint cone
`z_{ineq} ≤ -h`, `z_{eq} = -b`, and `⊤` otherwise. -/
theorem lpF_of_mem_primalCone (P : GeneralLP m₁ m₂ n)
    {z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hineq : ∀ i, z (.inl i) ≤ -P.h i) (heq : ∀ j, z (.inr j) = -P.b j) :
    lpF P z = 0 := by
  rw [lpF_def]
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_) ?_
  · by_cases hy : y ∈ P.dualBox
    · have hcomm : inner ℝ P.rhs y = inner ℝ y P.rhs := real_inner_comm _ _
      rw [lpFStar_of_mem P hy, innerₗ_apply_apply, ← EReal.coe_sub, sub_neg_eq_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, hcomm, ← inner_add_right]
      simp only [PiLp.inner_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_sum_type, P.rhs_inl, P.rhs_inr]
      have hy_nonneg := P.mem_dualBox_iff.mp hy
      have h1 : ∑ i : Fin m₁, (z (.inl i) + P.h i) * y (.inl i) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq i])
          (hy_nonneg i)
      have h2 : ∑ j : Fin m₂, (z (.inr j) + P.b j) * y (.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [heq j, neg_add_cancel, zero_mul]
      linarith
    · rw [lpFStar_of_notMem P hy, EReal.sub_top]
      exact bot_le
  · have hy0 : (0 : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) ∈ P.dualBox :=
      P.mem_dualBox_iff.mpr fun _ ↦ le_rfl
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpFStar P) 0 z
    simpa [lpFStar_of_mem P hy0] using hsub

/-- Outside the primal constraint cone (`z_{ineq} ≤ -h`, `z_{eq} = -b`), `lpF P z = ⊤`. -/
theorem lpF_of_notMem_primalCone (P : GeneralLP m₁ m₂ n)
    {z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hnot : ¬ ((∀ i, z (.inl i) ≤ -P.h i) ∧ (∀ j, z (.inr j) = -P.b j))) :
    lpF P z = ⊤ := by
  classical
  rw [lpF_def, EReal.eq_top_iff_forall_lt]
  intro r
  have hnot' : (∃ i, -P.h i < z (.inl i)) ∨ (∃ j, z (.inr j) ≠ -P.b j) := by
    by_contra hcon
    push Not at hcon
    exact hnot hcon
  rcases hnot' with ⟨i, hi⟩ | ⟨j, hj⟩
  · set δ : ℝ := z (.inl i) + P.h i
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set c : ℝ := (|r| + 1) / δ
    have hc : 0 ≤ c := div_nonneg (by positivity) hδ.le
    set y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) := c • EuclideanSpace.single (.inl i) (1 : ℝ)
    have hy : y ∈ P.dualBox := P.mem_dualBox_iff.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [y, hc]
      · simp [y, hki]
    have hval : inner ℝ y z + inner ℝ P.rhs y = |r| + 1 := by
      have hcomm : inner ℝ P.rhs y = inner ℝ y P.rhs := real_inner_comm _ _
      rw [hcomm, ← inner_add_right]
      simp only [y, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
        one_mul, PiLp.add_apply, P.rhs_inl]
      dsimp only [c]
      exact div_mul_cancel₀ _ hδ.ne'
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpFStar P) y z
    rw [lpFStar_of_mem P hy, innerₗ_apply_apply, ← EReal.coe_sub, sub_neg_eq_add, hval] at hsub
    exact (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self r])).trans_le hsub
  · set δ : ℝ := z (.inr j) + P.b j
    have hδ : δ ≠ 0 := by dsimp only [δ]; intro h0; exact hj (by linarith)
    set y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
      ((|r| + 1) / δ) • EuclideanSpace.single (.inr j) (1 : ℝ)
    have hy : y ∈ P.dualBox := P.mem_dualBox_iff.mpr fun k ↦ by simp [y]
    have hval : inner ℝ y z + inner ℝ P.rhs y = |r| + 1 := by
      have hcomm : inner ℝ P.rhs y = inner ℝ y P.rhs := real_inner_comm _ _
      rw [hcomm, ← inner_add_right]
      simp only [y, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
        one_mul, PiLp.add_apply, P.rhs_inr]
      exact div_mul_cancel₀ _ hδ
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpFStar P) y z
    rw [lpFStar_of_mem P hy, innerₗ_apply_apply, ← EReal.coe_sub, sub_neg_eq_add, hval] at hsub
    exact (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self r])).trans_le hsub

private lemma lpCouplingOp_ineq_iff (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, lpCouplingOp P x (.inl i) ≤ -P.h i) ↔
      ∀ i, P.h i ≤ (matrixToEuclideanCLM P.G x) i := by
  refine forall_congr' fun i ↦ ?_
  have hG := congrArg (fun v ↦ v i) (sumLeft_lpCouplingOp P x)
  rw [sumLeft_apply, PiLp.neg_apply] at hG
  rw [hG, neg_le_neg_iff]

private lemma lpCouplingOp_eq_iff (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ j, lpCouplingOp P x (.inr j) = -P.b j) ↔ matrixToEuclideanCLM P.A x = P.b := by
  constructor
  · intro h; ext j
    have hA := congrArg (fun v ↦ v j) (sumRight_lpCouplingOp P x)
    rw [sumRight_apply, PiLp.neg_apply] at hA
    linarith [h j]
  · intro h j
    have hA := congrArg (fun v ↦ v j) (sumRight_lpCouplingOp P x)
    rw [sumRight_apply, PiLp.neg_apply] at hA
    rw [hA, h]

/-- Composite primal objective on feasible points: `lpG P x + lpF P (lpCouplingOp P x)` equals
`(primalObj P x : EReal)` whenever `IsPrimalFeasible P x`. -/
theorem lpG_add_lpF_lpCouplingOp_of_feasible {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsPrimalFeasible P x) :
    lpG P x + lpF P (lpCouplingOp P x) = (primalObj P x : EReal) := by
  rw [lpG_of_mem P hx.2.2,
    lpF_of_mem_primalCone P ((lpCouplingOp_ineq_iff P x).mpr hx.1)
      ((lpCouplingOp_eq_iff P x).mpr hx.2.1),
    add_zero, primalObj_def]

/-- Composite primal objective off the feasible set: `lpG P x + lpF P (lpCouplingOp P x) = ⊤`
whenever `¬ IsPrimalFeasible P x`. -/
theorem lpG_add_lpF_lpCouplingOp_of_not_feasible {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ¬ IsPrimalFeasible P x) :
    lpG P x + lpF P (lpCouplingOp P x) = ⊤ := by
  by_cases hbox : x ∈ P.primalBox
  · have hnot : ¬ ((∀ i, lpCouplingOp P x (.inl i) ≤ -P.h i) ∧
        (∀ j, lpCouplingOp P x (.inr j) = -P.b j)) := fun h ↦
      hx ⟨(lpCouplingOp_ineq_iff P x).mp h.1, (lpCouplingOp_eq_iff P x).mp h.2, hbox⟩
    rw [lpF_of_notMem_primalCone P hnot, EReal.add_top_of_ne_bot (lpG_ne_bot P x)]
  · rw [lpG_of_notMem P hbox, EReal.top_add_of_ne_bot ((isProperPotential_lpF P).ne_bot _)]

private lemma coe_sub_iSup_eq_iInf {ι : Sort*} (a : ℝ) (f : ι → EReal) :
    (a : EReal) - ⨆ i, f i = ⨅ i, ((a : EReal) - f i) := by
  have hcomm : ∀ {x y : EReal}, x ≤ (a : EReal) - y ↔ y ≤ (a : EReal) - x := by
    intro x y
    cases x with
    | bot => cases y <;> simp [← EReal.coe_sub]
    | top => cases y <;> simp [← EReal.coe_sub]
    | coe r =>
      cases y with
      | bot => simp
      | top => simp [← EReal.coe_sub]
      | coe s =>
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        exact le_sub_comm
  refine le_antisymm (le_iInf fun i ↦ EReal.sub_le_sub le_rfl (le_iSup f i)) ?_
  exact hcomm.mp (iSup_le fun i ↦ hcomm.mpr (iInf_le (fun j ↦ (a : EReal) - f j) i))

/-- The Fenchel dual objective `-(G^*(-K^* y) + F^*(y))` coincides with `lpDualFun P y` for every
`y ∈ P.dualBox`. -/
theorem lp_fenchelDual_eq_lpDualFun {P : GeneralLP m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} (hy : y ∈ P.dualBox) :
    -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lpG P)
        (-((lpCouplingOp P).adjoint y)) + lpFStar P y) = lpDualFun P y := by
  have hneg : -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lpG P)
      (-((lpCouplingOp P).adjoint y)) + lpFStar P y) =
      ((⟪P.rhs, y⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lpG P)
          (-((lpCouplingOp P).adjoint y)) := by
    rw [lpFStar_of_mem P hy]
    generalize TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lpG P)
      (-((lpCouplingOp P).adjoint y)) = g
    induction g with
    | bot => simp
    | top => simp
    | coe r =>
      simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
  rw [hneg, lpDualFun_def, TauCeti.fenchelConjugate_apply]
  have hiSup_box : (⨆ x : EuclideanSpace ℝ (Fin n),
      ((innerₗ (EuclideanSpace ℝ (Fin n)) x (-((lpCouplingOp P).adjoint y)) : EReal) - lpG P x)) =
      ⨆ x : {x // x ∈ P.primalBox},
        ((-⟪P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y, x.1⟫_ℝ : ℝ) : EReal) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
    · by_cases hx : x ∈ P.primalBox
      · refine le_iSup_of_le ⟨x, hx⟩ ?_
        have hcomm : inner ℝ x ((matrixToEuclideanCLM P.stackedMatrix).adjoint y) =
            inner ℝ ((matrixToEuclideanCLM P.stackedMatrix).adjoint y) x := real_inner_comm _ _
        rw [lpG_of_mem P hx, innerₗ_apply_apply, adjoint_lpCouplingOp, neg_apply, neg_neg,
          ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left, hcomm]
        linarith
      · rw [lpG_of_notMem P hx, EReal.sub_top]; exact bot_le
    · refine le_iSup_of_le x.1 ?_
      have hcomm : inner ℝ x.1 ((matrixToEuclideanCLM P.stackedMatrix).adjoint y) =
          inner ℝ ((matrixToEuclideanCLM P.stackedMatrix).adjoint y) x.1 := real_inner_comm _ _
      rw [lpG_of_mem P x.2, innerₗ_apply_apply, adjoint_lpCouplingOp, neg_apply, neg_neg,
        ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left, hcomm]
      linarith
  rw [hiSup_box, coe_sub_iSup_eq_iInf]
  refine iInf_congr fun x ↦ ?_
  rw [← EReal.coe_sub, sub_neg_eq_add, lpLagrangian_eq_add_inner_sub_adjoint]

end CouplingAndPotentials

/-! ### Lagrangian Identity and Saddle-Point Equivalence -/

section SaddlePointEquivalence

/-- **Lagrangian identity**: for `x ∈ P.primalBox` and `y ∈ P.dualBox`,
`operatorLagrangian (lpCouplingOp P) (lpF P) (lpG P) x y = lpLagrangian P x y`. -/
theorem operatorLagrangian_lp_eq_lpLagrangian (P : GeneralLP m₁ m₂ n)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) :
    PrimalDualSplitting.operatorLagrangian (lpCouplingOp P) (lpF P) (lpG P) x y =
      lpLagrangian P x y := by
  have hcomm1 : inner ℝ (matrixToEuclideanCLM P.stackedMatrix x) y =
      inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x) := real_inner_comm _ _
  have hcomm2 : inner ℝ P.rhs y = inner ℝ y P.rhs := real_inner_comm _ _
  rw [PrimalDualSplitting.operatorLagrangian_apply, fenchelConjugate_lpF_eq_lpFStar,
    lpG_of_mem P hx, lpFStar_of_mem P hy, EReal.toReal_coe, EReal.toReal_coe, lpCouplingOp_apply,
    inner_neg_left, hcomm1, hcomm2, lpLagrangian_def, inner_sub_right]
  ring

/-- On `P.primalBox × P.dualBox`, the operator saddle gap equals the LP Lagrangian difference
`lpLagrangian P x y' - lpLagrangian P x' y`. -/
theorem saddleGap_lp_eq (P : GeneralLP m₁ m₂ n)
    {x x' : EuclideanSpace ℝ (Fin n)} {y y' : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hx' : x' ∈ P.primalBox)
    (hy : y ∈ P.dualBox) (hy' : y' ∈ P.dualBox) :
    PrimalDualSplitting.saddleGap (lpCouplingOp P) (lpF P) (lpG P) x y x' y' =
      lpLagrangian P x y' - lpLagrangian P x' y := by
  rw [PrimalDualSplitting.saddleGap_apply, operatorLagrangian_lp_eq_lpLagrangian P hx hy',
    operatorLagrangian_lp_eq_lpLagrangian P hx' hy]

/-- Equivalence between `PrimalDualSplitting.IsSaddlePoint` for `(lpCouplingOp P, lpF P, lpG P)`
and `IsLagrangianSaddlePoint P`. -/
theorem isSaddlePoint_lp_iff_isLagrangianSaddlePoint {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    PrimalDualSplitting.IsSaddlePoint (lpCouplingOp P) (lpF P) (lpG P) x y ↔
      IsLagrangianSaddlePoint P x y := by
  have hFs_bot : ∀ w, TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpF P) w ≠ ⊥ := by
    intro w
    rw [fenchelConjugate_lpF_eq_lpFStar]
    exact lpFStar_ne_bot P w
  rw [PrimalDualSplitting.isSaddlePoint_iff_saddle_inequality (lpG_ne_bot P) hFs_bot,
    isLagrangianSaddlePoint_iff]
  simp only [fenchelConjugate_lpF_eq_lpFStar, lpG_ne_top_iff, lpFStar_ne_top_iff]
  constructor
  · rintro ⟨hx, hy, hineq⟩
    refine ⟨hx, hy, fun x' hx' y' hy' ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hineq x' hx' y' hy'
    rw [operatorLagrangian_lp_eq_lpLagrangian P hx hy',
      operatorLagrangian_lp_eq_lpLagrangian P hx hy] at h1
    rw [operatorLagrangian_lp_eq_lpLagrangian P hx hy,
      operatorLagrangian_lp_eq_lpLagrangian P hx' hy] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hx, hy, hineq⟩
    refine ⟨hx, hy, fun x' hx' y' hy' ↦ ?_⟩
    rw [operatorLagrangian_lp_eq_lpLagrangian P hx hy',
      operatorLagrangian_lp_eq_lpLagrangian P hx hy,
      operatorLagrangian_lp_eq_lpLagrangian P hx' hy]
    exact hineq x' hx' y' hy'

/-- **Saddle-point optimality equivalence**: `(x, y)` is an operator-coupled
saddle point of `(lpCouplingOp P, lpF P, lpG P)` if and only if `(x, y, c - K'ᵀ y)` is
jointly primal-dual optimal for `P`. -/
theorem isSaddlePoint_lp_iff_isPrimalDualOptimal {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    PrimalDualSplitting.IsSaddlePoint (lpCouplingOp P) (lpF P) (lpG P) x y ↔
      IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) :=
  isSaddlePoint_lp_iff_isLagrangianSaddlePoint.trans
    isPrimalDualOptimal_iff_isLagrangianSaddlePoint.symm

end SaddlePointEquivalence

/-! ### Closed-Form Proximal Steps and Algorithm 1 for LP -/

section ProximalSteps

private lemma dualLower_inl (P : GeneralLP m₁ m₂ n) (i : Fin m₁) :
    P.dualLower (.inl i) = (0 : EReal) := rfl

private lemma dualLower_inr (P : GeneralLP m₁ m₂ n) (j : Fin m₂) :
    P.dualLower (.inr j) = ⊥ := rfl

private lemma dualUpper_apply (P : GeneralLP m₁ m₂ n) (k : Fin m₁ ⊕ Fin m₂) :
    P.dualUpper k = ⊤ := rfl

/-- Closed-form primal proximal step `prox_{τ G}(v) = proj_X(v - τ c)`. -/
theorem proximalOp_lpG {P : GeneralLP m₁ m₂ n} (hBox : BoxProjection.IsExtendedBox P.l P.u)
    {τ : ℝ≥0} (hτ : 0 < τ) (v : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (lpG P) τ v =
      BoxProjection.extendedEuclideanBoxProj P.l P.u (v - (τ : ℝ) • P.c) := by
  rw [lpG_def, P.primalBox_def]
  exact PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox hBox P.c v hτ

/-- Closed-form dual proximal step `prox_{σ F^*}(w) = proj_Y(w + σ q)`. -/
theorem proximalOp_lpFStar (P : GeneralLP m₁ m₂ n) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    VariationalAnalysis.proximalOp
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpF P)) σ w =
      BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper (w + (σ : ℝ) • P.rhs) := by
  rw [fenchelConjugate_lpF_eq_lpFStar, lpFStar_def, P.dualBox_def,
    PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox P.isExtendedBox_dualBox (-P.rhs)
      w hσ,
    smul_neg, sub_neg_eq_add]

/-- Block formula for the dual box projection: `posPart` on inequality coordinates and identity on
equality coordinates. -/
theorem extendedEuclideanBoxProj_dualBox_eq (P : GeneralLP m₁ m₂ n)
    (z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper z =
      sumCombine (posPart (sumLeft z)) (sumRight z) := by
  ext (i | j)
  · rw [BoxProjection.extendedEuclideanBoxProj_apply, dualLower_inl, dualUpper_apply,
      BoxProjection.extendedScalarBoxProj_zero_top, sumCombine_apply_inl, posPart_apply,
      sumLeft_apply, max_comm]
  · rw [BoxProjection.extendedEuclideanBoxProj_apply, dualLower_inr, dualUpper_apply,
      BoxProjection.extendedScalarBoxProj_bot_top, sumCombine_apply_inr, sumRight_apply]

/-- Primal PDHG step simplification for LP: substituting `v = x - τ K^* y` yields
`proj_X(x - τ (c - K'ᵀ y))`. -/
theorem proximalOp_lpG_step_eq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    VariationalAnalysis.proximalOp (lpG P) τ (x - (τ : ℝ) • (lpCouplingOp P).adjoint y) =
      BoxProjection.extendedEuclideanBoxProj P.l P.u
        (x - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y)) := by
  rw [proximalOp_lpG hBox hτ, adjoint_lpCouplingOp, neg_apply, smul_neg, sub_neg_eq_add, smul_sub]
  congr 1
  abel

/-- Dual PDHG step simplification for LP: substituting `w = y + σ K xBar` yields
`proj_Y(y + σ (q - K' xBar))`. -/
theorem proximalOp_lpFStar_step_eq (P : GeneralLP m₁ m₂ n) {σ : ℝ≥0} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (xBar : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpF P)) σ
      (y + (σ : ℝ) • lpCouplingOp P xBar) =
      BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
        (y + (σ : ℝ) • (P.rhs - matrixToEuclideanCLM P.stackedMatrix xBar)) := by
  rw [proximalOp_lpFStar P hσ, lpCouplingOp_apply, smul_neg, smul_sub]
  congr 1
  abel

/-- Primal coordinate of `PrimalDualSplitting.chambollePockStep` specialized to the embedded LP. -/
theorem chambollePockStep_lp_fst {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ : ℝ≥0} (hτ : 0 < τ)
    (σ : ℝ≥0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (PrimalDualSplitting.chambollePockStep (lpCouplingOp P) (lpF P) (lpG P) τ σ θ (x, y)).1 =
      BoxProjection.extendedEuclideanBoxProj P.l P.u
        (x - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y)) := by
  rw [PrimalDualSplitting.chambollePockStep_fst, proximalOp_lpG_step_eq hBox hτ]

/-- Dual coordinate of `PrimalDualSplitting.chambollePockStep` specialized to the embedded LP. -/
theorem chambollePockStep_lp_snd {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    let xPlus := BoxProjection.extendedEuclideanBoxProj P.l P.u
      (x - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y))
    let xBar := xPlus + θ • (xPlus - x)
    (PrimalDualSplitting.chambollePockStep (lpCouplingOp P) (lpF P) (lpG P) τ σ θ (x, y)).2 =
      BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
        (y + (σ : ℝ) • (P.rhs - matrixToEuclideanCLM P.stackedMatrix xBar)) := by
  intro xPlus xBar
  rw [PrimalDualSplitting.chambollePockStep_snd]
  dsimp only
  rw [proximalOp_lpG_step_eq hBox hτ x y]
  exact proximalOp_lpFStar_step_eq P hσ y _

/-- Fixed-point equivalence for the LP-embedded Chambolle–Pock step. -/
theorem chambollePockStep_lp_eq_self_iff {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    PrimalDualSplitting.chambollePockStep (lpCouplingOp P) (lpF P) (lpG P) τ σ θ (x, y) =
        (x, y) ↔
      IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  rw [PrimalDualSplitting.chambollePockStep_eq_self_iff (lpCouplingOp P)
      (isProperPotential_lpF P) (convex_epigraph_lpF P) (lowerSemicontinuous_lpF P)
      (isProperPotential_lpG hBox) (convex_epigraph_lpG P) (lowerSemicontinuous_lpG P)
      hτ hσ θ x y,
    isSaddlePoint_lp_iff_isPrimalDualOptimal]

end ProximalSteps

end AppendixC

/-! ### Two-Dimensional Verification Witnesses on `fin2MixedLP` -/

section Witnesses

private lemma fin2MixedLP_G : fin2MixedLP.G = Matrix.of ![![1, 2]] := rfl
private lemma fin2MixedLP_A : fin2MixedLP.A = Matrix.of ![![1, -1]] := rfl
private lemma fin2MixedLP_c : fin2MixedLP.c = !₂[4, -1] := rfl
private lemma fin2MixedLP_h : fin2MixedLP.h = !₂[3] := rfl
private lemma fin2MixedLP_b : fin2MixedLP.b = !₂[0] := rfl
private lemma fin2MixedLP_l : fin2MixedLP.l = ![(1 : EReal), ⊥] := rfl
private lemma fin2MixedLP_u : fin2MixedLP.u = ![⊤, (4 : EReal)] := rfl

/-- Positive saddle-point embedding witness on `fin2MixedLP`: the embedded potentials are proper,
convex, and lower semicontinuous, `(x*, y*) = ((1, 1), (1/2, 2))` is an operator-coupled saddle
point with `operatorLagrangian = lpLagrangian = 3`, fixed by `chambollePockStep`, and
`0 < ‖lpCouplingOp fin2MixedLP‖`. -/
theorem exists_fin2_lp_saddlePoint_witness :
    VariationalAnalysis.IsProperPotential (lpF fin2MixedLP) ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) × ℝ | lpF fin2MixedLP q.1 ≤ q.2} ∧
    LowerSemicontinuous (lpF fin2MixedLP) ∧
    VariationalAnalysis.IsProperPotential (lpG fin2MixedLP) ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | lpG fin2MixedLP q.1 ≤ q.2} ∧
    LowerSemicontinuous (lpG fin2MixedLP) ∧
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
        (lpG fin2MixedLP) x y ∧
      PrimalDualSplitting.operatorLagrangian (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
        (lpG fin2MixedLP) x y = lpLagrangian fin2MixedLP x y ∧
      lpLagrangian fin2MixedLP x y = 3 ∧
      (∀ {τ σ : ℝ≥0}, 0 < τ → 0 < σ → ∀ θ : ℝ,
        PrimalDualSplitting.chambollePockStep (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
          (lpG fin2MixedLP) τ σ θ (x, y) = (x, y)) ∧
      0 < ‖lpCouplingOp fin2MixedLP‖ := by
  obtain ⟨x, y, lam, hopt, hsad, -, -, hobj, hnorm⟩ := exists_fin2_primalDualOptimal
  have hlam : lam = fin2MixedLP.c -
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y := hopt.2.1.1.1
  have hopt' : IsPrimalDualOptimal fin2MixedLP x y
      (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) :=
    hlam ▸ hopt
  have hsp : PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
      (lpG fin2MixedLP) x y := isSaddlePoint_lp_iff_isPrimalDualOptimal.mpr hopt'
  have hL_eq : lpLagrangian fin2MixedLP x y = 3 := by
    have h0_box : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈ fin2MixedLP.dualBox :=
      fin2MixedLP.mem_dualBox_iff.mpr fun _ ↦ le_rfl
    have h2_box : (2 : ℝ) • y ∈ fin2MixedLP.dualBox := fin2MixedLP.mem_dualBox_iff.mpr fun i ↦ by
      simpa using mul_nonneg zero_le_two (fin2MixedLP.mem_dualBox_iff.mp hsad.2.1 i)
    have hle0 := (hsad.2.2 x hsad.1 0 h0_box).1
    have hle2 := (hsad.2.2 x hsad.1 ((2 : ℝ) • y) h2_box).1
    rw [lpLagrangian_def, lpLagrangian_def, inner_zero_left] at hle0
    rw [lpLagrangian_def, lpLagrangian_def, real_inner_smul_left] at hle2
    have hzero : inner ℝ y (matrixToEuclideanCLM fin2MixedLP.stackedMatrix x - fin2MixedLP.rhs) =
        0 := by linarith
    rw [lpLagrangian_def, hzero, sub_zero, ← primalObj_def, hobj]
  refine ⟨isProperPotential_lpF fin2MixedLP, convex_epigraph_lpF fin2MixedLP,
    lowerSemicontinuous_lpF fin2MixedLP, isProperPotential_lpG isExtendedBox_fin2MixedLP,
    convex_epigraph_lpG fin2MixedLP, lowerSemicontinuous_lpG fin2MixedLP,
    x, y, hsp, operatorLagrangian_lp_eq_lpLagrangian fin2MixedLP hsad.1 hsad.2.1, hL_eq,
    fun hτ hσ θ ↦ (chambollePockStep_lp_eq_self_iff isExtendedBox_fin2MixedLP hτ hσ θ x y).mpr
      hopt',
    by rw [norm_lpCouplingOp]; exact hnorm⟩

/-- Concrete closed-form Chambolle–Pock iteration witness on `fin2MixedLP`: starting at
`x₀ = (0, 5)`, `y₀ = (-1, 1)` with `τ = σ = 1/4` and `θ = 1`, one step produces
`x₁ = (1, 4)` and `y₁ = (0, 5/4)`, exercising both primal box bounds, dual nonnegativity clipping,
and unconstrained equality updates. -/
theorem fin2MixedLP_chambollePockStep_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 5]
    let y₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumCombine (!₂[-1] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1))
    let τ : ℝ≥0 := ⟨(1 : ℝ) / 4, by norm_num⟩
    PrimalDualSplitting.chambollePockStep (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
        (lpG fin2MixedLP) τ τ 1 (x₀, y₀) =
      (!₂[1, 4],
        sumCombine (!₂[0] : EuclideanSpace ℝ (Fin 1)) (!₂[(5 : ℝ) / 4] : EuclideanSpace ℝ (Fin 1)))
    := by
  intro x₀ y₀ τ
  have hτ : (0 : ℝ≥0) < τ := by change (0 : ℝ) < 1 / 4; norm_num
  have hτ_coe : (τ : ℝ) = (1 : ℝ) / 4 := rfl
  have hx1 : (PrimalDualSplitting.chambollePockStep (lpCouplingOp fin2MixedLP)
      (lpF fin2MixedLP) (lpG fin2MixedLP) τ τ 1 (x₀, y₀)).1 = !₂[1, 4] := by
    rw [chambollePockStep_lp_fst isExtendedBox_fin2MixedLP hτ]
    have hpre : x₀ - (τ : ℝ) • (fin2MixedLP.c -
        (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y₀) = !₂[-1, (9 : ℝ) / 2] := by
      rw [fin2MixedLP.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM,
        adjoint_matrixToEuclideanCLM, hτ_coe]
      ext i; fin_cases i <;>
        simp [x₀, y₀, fin2MixedLP_c, fin2MixedLP_G, fin2MixedLP_A]; norm_num
    rw [hpre]
    ext i; rw [BoxProjection.extendedEuclideanBoxProj_apply]; fin_cases i
    · change BoxProjection.extendedScalarBoxProj (fin2MixedLP.l 0) (fin2MixedLP.u 0) (-1) = 1
      rw [fin2MixedLP_l, fin2MixedLP_u]
      change BoxProjection.extendedScalarBoxProj ((1 : ℝ) : EReal) ⊤ (-1) = 1
      rw [BoxProjection.extendedScalarBoxProj_coe_top]; norm_num
    · change BoxProjection.extendedScalarBoxProj (fin2MixedLP.l 1) (fin2MixedLP.u 1)
        ((9 : ℝ) / 2) = 4
      rw [fin2MixedLP_l, fin2MixedLP_u]
      change BoxProjection.extendedScalarBoxProj ⊥ ((4 : ℝ) : EReal) ((9 : ℝ) / 2) = 4
      rw [BoxProjection.extendedScalarBoxProj_bot_coe]; norm_num
  have hy1 : (PrimalDualSplitting.chambollePockStep (lpCouplingOp fin2MixedLP)
      (lpF fin2MixedLP) (lpG fin2MixedLP) τ τ 1 (x₀, y₀)).2 =
      sumCombine (!₂[0] : EuclideanSpace ℝ (Fin 1))
        (!₂[(5 : ℝ) / 4] : EuclideanSpace ℝ (Fin 1)) := by
    rw [chambollePockStep_lp_snd isExtendedBox_fin2MixedLP hτ hτ]
    have hstep1 : BoxProjection.extendedEuclideanBoxProj fin2MixedLP.l fin2MixedLP.u
        (x₀ - (τ : ℝ) • (fin2MixedLP.c -
          (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y₀)) = !₂[1, 4] := by
      rw [← chambollePockStep_lp_fst isExtendedBox_fin2MixedLP hτ τ 1 x₀ y₀]; exact hx1
    rw [hstep1, one_smul, extendedEuclideanBoxProj_dualBox_eq]
    have hL : sumLeft (y₀ + (τ : ℝ) • (fin2MixedLP.rhs -
        matrixToEuclideanCLM fin2MixedLP.stackedMatrix (!₂[1, 4] + (!₂[1, 4] - x₀)))) =
        !₂[(-9 : ℝ) / 4] := by
      ext i; fin_cases i; rw [hτ_coe]; simp [x₀, y₀, fin2MixedLP_h, fin2MixedLP_G]; norm_num
    have hR : sumRight (y₀ + (τ : ℝ) • (fin2MixedLP.rhs -
        matrixToEuclideanCLM fin2MixedLP.stackedMatrix (!₂[1, 4] + (!₂[1, 4] - x₀)))) =
        !₂[(5 : ℝ) / 4] := by
      ext j; fin_cases j; rw [hτ_coe]; simp [x₀, y₀, fin2MixedLP_b, fin2MixedLP_A]; norm_num
    rw [hL, hR]; congr 1; ext i; fin_cases i; simp; norm_num
  exact Prod.ext hx1 hy1

/-- Negative witnesses on `fin2MixedLP`: `(0, 0)` fails `IsSaddlePoint` (outside `primalBox`), and
the in-domain pair `((2, 2), 0)` also fails `IsSaddlePoint` with strictly positive saddle gap
relative to the optimal pair. -/
theorem exists_fin2_lp_not_isSaddlePoint_witness :
    ¬ PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
        (lpG fin2MixedLP) 0 0 ∧
    (∃ (x' : EuclideanSpace ℝ (Fin 2)) (y' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      x' ∈ fin2MixedLP.primalBox ∧ y' ∈ fin2MixedLP.dualBox ∧
      ¬ PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
        (lpG fin2MixedLP) x' y' ∧
      ∃ (xStar : EuclideanSpace ℝ (Fin 2)) (yStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
          (lpG fin2MixedLP) xStar yStar ∧
        0 < PrimalDualSplitting.saddleGap (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
          (lpG fin2MixedLP) x' y' xStar yStar) := by
  have hnot0 : ¬ PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
      (lpG fin2MixedLP) 0 0 := fun h ↦ by
    have hmem := (isSaddlePoint_lp_iff_isPrimalDualOptimal.mp h).1.1.2.2 0
    rw [fin2MixedLP_l, fin2MixedLP_u] at hmem
    have hle := EReal.coe_le_coe_iff.mp hmem.1
    change (1 : ℝ) ≤ 0 at hle; norm_num at hle
  let x' : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  have hx' : x' ∈ fin2MixedLP.primalBox := fun i ↦ by
    fin_cases i <;> rw [fin2MixedLP_l, fin2MixedLP_u]
    · exact ⟨EReal.coe_le_coe_iff.mpr (by simp [x']), le_top⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp [x']; norm_num)⟩
  have hy' : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈ fin2MixedLP.dualBox :=
    fin2MixedLP.mem_dualBox_iff.mpr fun _ ↦ le_rfl
  have hnot_x' : ¬ PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
      (lpG fin2MixedLP) x' 0 := fun h ↦ by
    have hgap := (isSaddlePoint_lp_iff_isPrimalDualOptimal.mp h).2.2
    have hp : primalObj fin2MixedLP x' = 6 := by
      simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fin.isValue, fin2MixedLP_c, x']; norm_num
    have hd : dualObj fin2MixedLP 0 (fin2MixedLP.c -
        (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint 0) = 0 := by
      rw [map_zero, sub_zero, dualObj_def, inner_zero_right, zero_add, Fin.sum_univ_two,
        fin2MixedLP_l, fin2MixedLP_u, fin2MixedLP_c]
      change dualBoundTerm ((1 : ℝ) : EReal) ⊤ 4 + dualBoundTerm ⊥ ((4 : ℝ) : EReal) (-1) = 0
      rw [dualBoundTerm_coe_top_of_nonneg (by norm_num),
        dualBoundTerm_bot_coe_of_nonpos (by norm_num)]
      norm_num
    linarith
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let yStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[(1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 1)) (!₂[2] : EuclideanSpace ℝ (Fin 1))
  have hxStar_box : xStar ∈ fin2MixedLP.primalBox := fun i ↦ by
    fin_cases i <;> rw [fin2MixedLP_l, fin2MixedLP_u]
    · exact ⟨le_rfl, le_top⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp [xStar])⟩
  have hyStar_box : yStar ∈ fin2MixedLP.dualBox :=
    fin2MixedLP.mem_dualBox_iff.mpr fun i ↦ by fin_cases i; simp [yStar]
  have hxStar_slack : matrixToEuclideanCLM fin2MixedLP.stackedMatrix xStar -
      fin2MixedLP.rhs = 0 := by
    ext (i | j)
    · fin_cases i; simp [xStar, fin2MixedLP_G, fin2MixedLP_h]; norm_num
    · fin_cases j; simp [xStar, fin2MixedLP_A, fin2MixedLP_b]
  have hL_const : ∀ y', lpLagrangian fin2MixedLP xStar y' = 3 := fun y' ↦ by
    rw [lpLagrangian_def, hxStar_slack, inner_zero_right, sub_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Fin.isValue, fin2MixedLP_c, xStar]; norm_num
  have hsp : PrimalDualSplitting.IsSaddlePoint (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
      (lpG fin2MixedLP) xStar yStar := by
    rw [isSaddlePoint_lp_iff_isLagrangianSaddlePoint]
    refine ⟨hxStar_box, hyStar_box, fun z hz y'' _ ↦ ⟨by rw [hL_const y'', hL_const yStar], ?_⟩⟩
    rw [hL_const yStar, lpLagrangian_eq_add_inner_sub_adjoint]
    have hlam : fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint yStar =
        !₂[(3 : ℝ) / 2, 0] := by
      rw [fin2MixedLP.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM,
        adjoint_matrixToEuclideanCLM]
      ext i; fin_cases i <;> simp [yStar, fin2MixedLP_c, fin2MixedLP_G, fin2MixedLP_A] <;> norm_num
    have hinn : inner ℝ fin2MixedLP.rhs yStar = (3 : ℝ) / 2 := by
      rw [inner_sum_eq_add, fin2MixedLP.sumLeft_rhs, fin2MixedLP.sumRight_rhs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumLeft_apply, sumRight_apply,
        sumCombine_apply_inl, sumCombine_apply_inr, fin2MixedLP_h, fin2MixedLP_b, yStar]
      norm_num
    have hz0 : 1 ≤ z 0 := by
      have h0 := (hz 0).1; rw [fin2MixedLP_l] at h0; exact EReal.coe_le_coe_iff.mp h0
    rw [hlam, hinn]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hgap_pos : 0 < PrimalDualSplitting.saddleGap (lpCouplingOp fin2MixedLP) (lpF fin2MixedLP)
      (lpG fin2MixedLP) x' 0 xStar yStar := by
    rw [saddleGap_lp_eq fin2MixedLP hx' hxStar_box hy' hyStar_box, hL_const 0,
      lpLagrangian_eq_split]
    have hc_x' : inner ℝ fin2MixedLP.c x' = 6 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Fin.isValue, fin2MixedLP_c, x']; norm_num
    have hGx'_h : inner ℝ (sumLeft yStar) (matrixToEuclideanCLM fin2MixedLP.G x' -
        fin2MixedLP.h) = (3 : ℝ) / 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumLeft_apply,
        sumCombine_apply_inl, PiLp.sub_apply, matrixToEuclideanCLM_apply, Fin.sum_univ_two,
        yStar, x', fin2MixedLP_G, fin2MixedLP_h]
      norm_num
    have hAx'_b : inner ℝ (sumRight yStar) (matrixToEuclideanCLM fin2MixedLP.A x' -
        fin2MixedLP.b) = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumRight_apply,
        sumCombine_apply_inr, PiLp.sub_apply, matrixToEuclideanCLM_apply, Fin.sum_univ_two,
        yStar, x', fin2MixedLP_A, fin2MixedLP_b]
      norm_num
    rw [hc_x', hGx'_h, hAx'_b]; norm_num
  exact ⟨hnot0, x', 0, hx', hy', hnot_x', xStar, yStar, hsp, hgap_pos⟩

end Witnesses

end Papers.arxiv_2508_16806

end
