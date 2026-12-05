module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2506_08616.Dataset
public import Papers.arxiv_2506_08616.Laplacian
public import Papers.arxiv_2506_08616.RootLaw

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Linear Generalized Bradley–Terry Models with Diffusion Prior and Neutrality

Formalization under standard Lean axioms of the Linear Generalized Bradley–Terry (GBT) model
with diffusion prior, global strong convexity and unique parameter/score inference, the classical
GBT special case and its non-generalization to uncompared alternatives, covariant neutrality under
alternative relabeling, and the non-involutive permutation counterexample to contravariant
reindexing.

## Main declarations

1. **Linear score, diffusion regularizer, GBT loss, and unique minimizer**:
   - `linearScore`, `gbtRegularizer`, `empiricalPairLoss`, `empiricalCgfEnergy`, `gbtLoss`.
   - `gbtRegularizer_eq_norm_sq_add_dirichlet`, `strongConvexOn_univ_gbtLoss_of_posSemidef`,
     `strongConvexOn_univ_gbtLoss`, `existsUnique_isMinOn_gbtLoss_of_posSemidef`,
     `existsUnique_isMinOn_gbtLoss`, `betaStar`, `isMinOn_betaStar`, `betaStar_unique`,
     `gbtGrad`, `hasGradientAt_gbtLoss`, `isMinOn_gbtLoss_iff_gbtGrad_eq_zero`,
     `gbtGrad_betaStar`, `eq_betaStar_of_gbtGrad_eq_zero`.
   - `linearGBT`, `classicalGBT`, `classicalGBT_eq_zero_of_uncompared`.
2. **Neutrality and non-involutive permutation counterexample**:
   - `gbtLoss_push_perm`, `betaStar_push_perm`, `linearGBT_neutral`,
     `permScore_linearGBT_push_perm`, `isNeutralModel_classicalGBT`,
     `not_permEmbedding_neutrality_fin3`.

## Source correspondence

- `monotonicity.tex` (lines 120–160): `classicalGBT`,
  `classicalGBT_eq_zero_of_uncompared`, `isNeutralModel_classicalGBT`.
- `learning.tex` (lines 24–89): `linearScore`, `gbtRegularizer`,
  `gbtRegularizer_eq_norm_sq_add_dirichlet`, `empiricalPairLoss`, `empiricalCgfEnergy`, `gbtLoss`,
  `betaStar`, `linearGBT`, `linearGBT_neutral`.
- `app_neutrality.tex` (lines 1–46): `gbtLoss_push_perm`,
  `betaStar_push_perm`, `linearGBT_neutral`, `not_permEmbedding_neutrality_fin3`.

## Formalization Notes

- In `app_neutrality.tex` (lines 12–20 and 32–35,
  `arXiv:2506.08616`), pairing `(τ · D)_n = (τ(a_n), τ(b_n), r_n)` with contravariant
  `(τ · x)_a = x_{τ(a)}` and `(τ · L)_{ab} = L_{τ(a)τ(b)}` fails for non-involutive permutations
  (`τ^2 ≠ id`), whereas the covariant pushforwards `(τ • x)_a = x_{τ⁻¹(a)}` and
  `(τ • L)_{ab} = L_{τ⁻¹(a)τ⁻¹(b)}` restore neutrality (`not_permEmbedding_neutrality_fin3`,
  `linearGBT_neutral`).
-/

@[expose] public section

open Matrix Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2506_08616

/-! ### 1. Linear score, diffusion regularizer, GBT loss, and unique minimizer -/

section LinearGBTDefs

variable {Alt Feat : Type*} {R : Set ℝ}

/-- Linear preference score `θ(β) = xᵀ *ᵥ β` associated with embedding `x : Matrix Feat Alt ℝ`
and parameter vector `β : EuclideanSpace ℝ Feat`. -/
noncomputable def linearScore [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (β : EuclideanSpace ℝ Feat) : Alt → ℝ :=
  xᵀ *ᵥ β.ofLp

/-- Definitional expansion of `linearScore`. -/
theorem linearScore_def [Fintype Feat] (x : Matrix Feat Alt ℝ) (β : EuclideanSpace ℝ Feat) :
    linearScore x β = xᵀ *ᵥ β.ofLp := rfl

/-- Coordinatewise evaluation of `linearScore x β` at alternative `a`. -/
@[simp, grind =] theorem linearScore_apply [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (β : EuclideanSpace ℝ Feat) (a : Alt) :
    linearScore x β a = ∑ d : Feat, x d a * β d := by
  simp [linearScore, mulVec, dotProduct]

/-- Additivity of `linearScore x` in `β`. -/
@[simp] theorem linearScore_add [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (β₁ β₂ : EuclideanSpace ℝ Feat) :
    linearScore x (β₁ + β₂) = linearScore x β₁ + linearScore x β₂ := by
  ext a; simp [linearScore_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearScore x` in `β`. -/
@[simp] theorem linearScore_smul [Fintype Feat] (x : Matrix Feat Alt ℝ) (c : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    linearScore x (c • β) = c • linearScore x β := by
  ext a; simp [linearScore_apply, Finset.mul_sum, mul_left_comm]

/-- `linearScore x` vanishes at `β = 0`. -/
@[simp] theorem linearScore_zero [Fintype Feat] (x : Matrix Feat Alt ℝ) :
    linearScore x 0 = 0 := by
  ext a; simp [linearScore_apply]

/-- Score difference `θ(β)_a - θ(β)_b` expressed as the inner product of `β` with column
difference `x_{ab}`. -/
theorem linearScore_sub_eq_inner [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (β : EuclideanSpace ℝ Feat) (a b : Alt) :
    linearScore x β a - linearScore x β b =
      ⟪WithLp.toLp 2 (fun d : Feat ↦ x d a - x d b), β⟫ := by
  simp only [linearScore_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm,
    sub_mul, Finset.sum_sub_distrib]

/-- `linearScore` for the identity embedding `1 : Matrix Alt Alt ℝ` equals `β.ofLp`. -/
@[simp] theorem linearScore_one [Fintype Alt] [DecidableEq Alt]
    (β : EuclideanSpace ℝ Alt) :
    linearScore (1 : Matrix Alt Alt ℝ) β = β.ofLp := by
  ext a; simp [linearScore_apply, Matrix.one_apply]

/-- Diffusion-prior quadratic regularizer
`(1 / (2 σ²)) ∑_d β_d² + (1 / 2) ∑_{a,b} θ(β)_a L_{ab} θ(β)_b`. -/
noncomputable def gbtRegularizer [Fintype Alt] [Fintype Feat] (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (β : EuclideanSpace ℝ Feat) : ℝ :=
  (1 / (2 * σ ^ 2)) * ∑ d : Feat, (β d) ^ 2 +
    (1 / 2) * ∑ a : Alt, ∑ b : Alt, linearScore x β a * L a b * linearScore x β b

/-- Definitional expansion of `gbtRegularizer`. -/
theorem gbtRegularizer_def [Fintype Alt] [Fintype Feat] (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (β : EuclideanSpace ℝ Feat) :
    gbtRegularizer σ x L β = (1 / (2 * σ ^ 2)) * ∑ d : Feat, (β d) ^ 2 +
      (1 / 2) * ∑ a : Alt, ∑ b : Alt, linearScore x β a * L a b * linearScore x β b := rfl

/-- Dirichlet-form identity for `gbtRegularizer`: for any Laplacian `L`,
`gbtRegularizer σ x L β = (1 / (2 σ²)) ‖β‖² + (1 / 4) ∑_a ∑_{b ≠ a} |L_{ab}| (θ_a - θ_b)²`. -/
theorem gbtRegularizer_eq_norm_sq_add_dirichlet [Fintype Alt] [DecidableEq Alt] [Fintype Feat]
    (σ : ℝ) (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (β : EuclideanSpace ℝ Feat) :
    gbtRegularizer σ x L β = (1 / (2 * σ ^ 2)) * ‖β‖ ^ 2 +
      (1 / 4 : ℝ) * ∑ a : Alt, ∑ b ∈ Finset.univ.erase a,
        |L a b| * (linearScore x β a - linearScore x β b) ^ 2 := by
  rw [gbtRegularizer_def, EuclideanSpace.real_norm_sq_eq,
    hL.quadraticForm_eq_half_sum_erase (linearScore x β)]
  ring

/-- The Laplacian quadratic term in `gbtRegularizer` expressed as
`(1 / 2) * ⟪WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp), β⟫`. -/
theorem gbtRegularizer_eq_inner [Fintype Alt] [Fintype Feat] (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (β : EuclideanSpace ℝ Feat) :
    gbtRegularizer σ x L β = (1 / (2 * σ ^ 2)) * ‖β‖ ^ 2 +
      (1 / 2) * ⟪WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp), β⟫ := by
  rw [gbtRegularizer_def, EuclideanSpace.real_norm_sq_eq]
  congr 1; congr 1
  have hLsum : ∑ a : Alt, ∑ b : Alt, linearScore x β a * L a b * linearScore x β b =
      (xᵀ *ᵥ β.ofLp) ⬝ᵥ (L *ᵥ (xᵀ *ᵥ β.ofLp)) := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hrhs : ⟪WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp), β⟫ =
      (xᵀ *ᵥ β.ofLp) ⬝ᵥ (L *ᵥ (xᵀ *ᵥ β.ofLp)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change β.ofLp ⬝ᵥ ((x * L * xᵀ) *ᵥ β.ofLp) = (xᵀ *ᵥ β.ofLp) ⬝ᵥ (L *ᵥ (xᵀ *ᵥ β.ofLp))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  rw [hLsum, hrhs]

/-- Empirical pairwise GBT log-likelihood term
`∑_{(a,b,r) ∈ D} (Φ_f(θ_a - θ_b) - r (θ_a - θ_b))`. -/
noncomputable def empiricalPairLoss (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) : ℝ :=
  (D.map fun s ↦ f.phi (θ s.fst - θ s.snd) - s.val * (θ s.fst - θ s.snd)).sum

/-- Definitional expansion of `empiricalPairLoss`. -/
theorem empiricalPairLoss_def (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) :
    empiricalPairLoss f D θ =
      (D.map fun s ↦ f.phi (θ s.fst - θ s.snd) - s.val * (θ s.fst - θ s.snd)).sum := rfl

/-- Empirical CGF energy `ℰ(θ | D) = ∑_{(a,b,r) ∈ D} Φ_f(θ_a - θ_b)`. -/
noncomputable def empiricalCgfEnergy (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) : ℝ :=
  (D.map fun s ↦ f.phi (θ s.fst - θ s.snd)).sum

/-- Definitional expansion of `empiricalCgfEnergy`. -/
theorem empiricalCgfEnergy_def (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) :
    empiricalCgfEnergy f D θ = (D.map fun s ↦ f.phi (θ s.fst - θ s.snd)).sum := rfl

/-- Total GBT training loss `ℒ(β | D) = ℛ(β) + ∑_{(a,b,r) ∈ D} (Φ_f(θ_{ab}(β)) - r θ_{ab}(β))`. -/
noncomputable def gbtLoss [Fintype Alt] [Fintype Feat] (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) : ℝ :=
  gbtRegularizer σ x L β + empiricalPairLoss f D (linearScore x β)

/-- Definitional expansion of `gbtLoss`. -/
theorem gbtLoss_def [Fintype Alt] [Fintype Feat] (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ x L D β = gbtRegularizer σ x L β + empiricalPairLoss f D (linearScore x β) := rfl

/-- For the classical GBT setting (`Feat = Alt`, `x = 1`, `L = 0`), `gbtLoss` simplifies to the
original GBT objective
`(1 / (2 σ²)) ∑_a θ_a² + ∑_{(a,b,r) ∈ D} (Φ_f(θ_a - θ_b) - r (θ_a - θ_b))`. -/
theorem gbtLoss_one_zero [Fintype Alt] [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (D : Dataset Alt R) (β : EuclideanSpace ℝ Alt) :
    gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D β =
      (1 / (2 * σ ^ 2)) * ∑ a : Alt, (β a) ^ 2 + empiricalPairLoss f D β.ofLp := by
  simp [gbtLoss_def, gbtRegularizer_def, linearScore_one]

end LinearGBTDefs

section ConvexityAndMinimizer

variable {Alt Feat : Type*} [Fintype Alt] [Fintype Feat] {R : Set ℝ}

omit [Fintype Alt] in
/-- Continuity of coordinate evaluation `β ↦ linearScore x β a` on `EuclideanSpace ℝ Feat`. -/
@[fun_prop]
theorem continuous_linearScore_apply (x : Matrix Feat Alt ℝ) (a : Alt) :
    Continuous (fun β : EuclideanSpace ℝ Feat ↦ linearScore x β a) := by
  have heq : (fun β : EuclideanSpace ℝ Feat ↦ linearScore x β a) =
      fun β ↦ ∑ d : Feat, x d a * β d := funext fun β ↦ linearScore_apply x β a
  rw [heq]
  fun_prop

omit [Fintype Alt] in
private lemma continuous_empiricalPairLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) :
    Continuous (fun β : EuclideanSpace ℝ Feat ↦ empiricalPairLoss f D (linearScore x β)) := by
  induction D with
  | nil => simp only [empiricalPairLoss, List.map_nil, List.sum_nil]; exact continuous_const
  | cons s D ih =>
    simp only [empiricalPairLoss, List.map_cons, List.sum_cons]
    have hdiff : Continuous (fun β : EuclideanSpace ℝ Feat ↦
        linearScore x β s.fst - linearScore x β s.snd) :=
      (continuous_linearScore_apply x s.fst).sub (continuous_linearScore_apply x s.snd)
    exact ((f.continuous_phi.comp hdiff).sub (continuous_const.mul hdiff)).add ih

private lemma continuous_gbtRegularizer (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) :
    Continuous (gbtRegularizer σ x L) := by
  have heq : gbtRegularizer σ x L = fun β ↦
      (1 / (2 * σ ^ 2)) * ‖β‖ ^ 2 +
        (1 / 2) * ∑ a : Alt, ∑ b : Alt, linearScore x β a * L a b * linearScore x β b := by
    ext β; rw [gbtRegularizer_def, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  have h1 : ∀ a b : Alt,
      Continuous (fun β : EuclideanSpace ℝ Feat ↦
        linearScore x β a * L a b * linearScore x β b) := fun a b ↦
    ((continuous_linearScore_apply x a).mul continuous_const).mul
      (continuous_linearScore_apply x b)
  fun_prop

/-- Continuity of `gbtLoss f σ x L D` on `EuclideanSpace ℝ Feat`. -/
@[fun_prop]
theorem continuous_gbtLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) :
    Continuous (gbtLoss f σ x L D) :=
  (continuous_gbtRegularizer σ x L).add (continuous_empiricalPairLoss f x D)

private lemma convexOn_univ_gbtRegularizer_sub {σ : ℝ} (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) :
    ConvexOn ℝ Set.univ (fun β : EuclideanSpace ℝ Feat ↦
      gbtRegularizer σ x L β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) := by
  have heq : (fun β : EuclideanSpace ℝ Feat ↦
      gbtRegularizer σ x L β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) =
      fun β ↦ (1 / 2) * (linearScore x β ⬝ᵥ (L *ᵥ linearScore x β)) := by
    ext β
    rw [gbtRegularizer_def, EuclideanSpace.real_norm_sq_eq]
    have hdot : linearScore x β ⬝ᵥ (L *ᵥ linearScore x β) =
        ∑ a : Alt, ∑ b : Alt, linearScore x β a * L a b * linearScore x β b := by
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [hdot]; ring
  rw [heq]
  refine ⟨convex_univ, fun β₁ _ β₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  let θ₁ := linearScore x β₁
  let θ₂ := linearScore x β₂
  have hθ : linearScore x (t₁ • β₁ + t₂ • β₂) = t₁ • θ₁ + t₂ • θ₂ := by
    rw [linearScore_add, linearScore_smul, linearScore_smul]
  rw [hθ]
  have hquad : (t₁ • θ₁ + t₂ • θ₂) ⬝ᵥ (L *ᵥ (t₁ • θ₁ + t₂ • θ₂)) =
      t₁ * (θ₁ ⬝ᵥ (L *ᵥ θ₁)) + t₂ * (θ₂ ⬝ᵥ (L *ᵥ θ₂)) -
        t₁ * t₂ * ((θ₁ - θ₂) ⬝ᵥ (L *ᵥ (θ₁ - θ₂))) := by
    have hsym : θ₁ ⬝ᵥ (L *ᵥ θ₂) = θ₂ ⬝ᵥ (L *ᵥ θ₁) := by
      rw [dotProduct_mulVec, dotProduct_comm]
      congr 1
      have hLsym : Lᵀ = L := by
        simpa [conjTranspose_eq_transpose_of_trivial] using hL.isHermitian.eq
      rw [← mulVec_transpose, hLsym]
    have hsum1 : t₁ * t₁ = t₁ - t₁ * t₂ := by
      calc t₁ * t₁ = t₁ * (1 - t₂) := by rw [← hsum]; ring
        _ = t₁ - t₁ * t₂ := by ring
    have hsum2 : t₂ * t₂ = t₂ - t₁ * t₂ := by
      calc t₂ * t₂ = t₂ * (1 - t₁) := by rw [← hsum]; ring
        _ = t₂ - t₁ * t₂ := by ring
    simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, dotProduct_sub, sub_dotProduct, mulVec_sub, hsym]
    calc t₁ * (t₁ * (θ₁ ⬝ᵥ L *ᵥ θ₁) + t₂ * (θ₂ ⬝ᵥ L *ᵥ θ₁)) +
          t₂ * (t₁ * (θ₂ ⬝ᵥ L *ᵥ θ₁) + t₂ * (θ₂ ⬝ᵥ L *ᵥ θ₂))
        = (t₁ * t₁) * (θ₁ ⬝ᵥ L *ᵥ θ₁) + 2 * (t₁ * t₂) * (θ₂ ⬝ᵥ L *ᵥ θ₁) +
            (t₂ * t₂) * (θ₂ ⬝ᵥ L *ᵥ θ₂) := by ring
      _ = (t₁ - t₁ * t₂) * (θ₁ ⬝ᵥ L *ᵥ θ₁) + 2 * (t₁ * t₂) * (θ₂ ⬝ᵥ L *ᵥ θ₁) +
            (t₂ - t₁ * t₂) * (θ₂ ⬝ᵥ L *ᵥ θ₂) := by rw [hsum1, hsum2]
      _ = t₁ * (θ₁ ⬝ᵥ L *ᵥ θ₁) + t₂ * (θ₂ ⬝ᵥ L *ᵥ θ₂) -
            t₁ * t₂ * ((θ₁ ⬝ᵥ L *ᵥ θ₁ - θ₂ ⬝ᵥ L *ᵥ θ₁) -
              (θ₂ ⬝ᵥ L *ᵥ θ₁ - θ₂ ⬝ᵥ L *ᵥ θ₂)) := by ring
  have hpsd : 0 ≤ (θ₁ - θ₂) ⬝ᵥ (L *ᵥ (θ₁ - θ₂)) := by
    simpa using hL.dotProduct_mulVec_nonneg (θ₁ - θ₂)
  rw [hquad]
  nlinarith [mul_nonneg (mul_nonneg ht₁ ht₂) hpsd]

omit [Fintype Alt] in
/-- Convexity of `β ↦ empiricalPairLoss f D (linearScore x β)` on `EuclideanSpace ℝ Feat`. -/
theorem convexOn_univ_empiricalPairLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) :
    ConvexOn ℝ Set.univ (fun β : EuclideanSpace ℝ Feat ↦
      empiricalPairLoss f D (linearScore x β)) := by
  induction D with
  | nil =>
    simp only [empiricalPairLoss, List.map_nil, List.sum_nil]
    exact convexOn_const 0 convex_univ
  | cons s D ih =>
    have heq : (fun β : EuclideanSpace ℝ Feat ↦
        empiricalPairLoss f (s :: D) (linearScore x β)) =
        (fun β ↦ f.phi (linearScore x β s.fst - linearScore x β s.snd)) +
          (fun β ↦ -(s.val * (linearScore x β s.fst - linearScore x β s.snd))) +
          (fun β ↦ empiricalPairLoss f D (linearScore x β)) := by
      ext β; simp [empiricalPairLoss]; ring
    rw [heq]
    let gₗ : EuclideanSpace ℝ Feat →ₗ[ℝ] ℝ :=
      { toFun := fun β ↦ linearScore x β s.fst - linearScore x β s.snd
        map_add' := fun β₁ β₂ ↦ by
          change linearScore x (β₁ + β₂) s.fst - linearScore x (β₁ + β₂) s.snd =
            (linearScore x β₁ s.fst - linearScore x β₁ s.snd) +
              (linearScore x β₂ s.fst - linearScore x β₂ s.snd)
          rw [linearScore_add]; simp [Pi.add_apply]; ring
        map_smul' := fun c β ↦ by
          change linearScore x (c • β) s.fst - linearScore x (c • β) s.snd =
            c * (linearScore x β s.fst - linearScore x β s.snd)
          rw [linearScore_smul]; simp [Pi.smul_apply, smul_eq_mul]; ring }
    have hphi : ConvexOn ℝ Set.univ
        (fun β : EuclideanSpace ℝ Feat ↦ f.phi (linearScore x β s.fst - linearScore x β s.snd)) :=
      (f.convexOn_univ_phi.comp_linearMap gₗ).subset (Set.subset_univ _) convex_univ
    have hlin : ConvexOn ℝ Set.univ
        (fun β : EuclideanSpace ℝ Feat ↦
          -(s.val * (linearScore x β s.fst - linearScore x β s.snd))) := by
      have hfn : (fun β : EuclideanSpace ℝ Feat ↦
          -(s.val * (linearScore x β s.fst - linearScore x β s.snd))) = ⇑((-s.val) • gₗ) := by
        ext β; simp [gₗ]
      rw [hfn]
      exact ((-s.val) • gₗ).convexOn convex_univ
    exact (hphi.add hlin).add ih

/-- Strong convexity of `gbtLoss f σ x L D` with modulus `1 / σ²` whenever `L` is positive
semidefinite (in particular, whenever `IsLaplacian L`). -/
theorem strongConvexOn_univ_gbtLoss_of_posSemidef (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (gbtLoss f σ x L D) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun β : EuclideanSpace ℝ Feat ↦
      gbtLoss f σ x L D β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) =
      (fun β ↦ gbtRegularizer σ x L β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) +
        fun β ↦ empiricalPairLoss f D (linearScore x β) := by
    ext β; simp only [gbtLoss_def, Pi.add_apply]; ring
  rw [heq]
  exact (convexOn_univ_gbtRegularizer_sub x hL).add (convexOn_univ_empiricalPairLoss f x D)

/-- Global `(1 / σ²)`-strong convexity of `gbtLoss f σ x L D` whenever `IsLaplacian L`. -/
theorem strongConvexOn_univ_gbtLoss [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (D : Dataset Alt R) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (gbtLoss f σ x L D) :=
  strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL.posSemidef D

omit [Fintype Alt] in
/-- Every differentiable `m`-strongly convex function on `EuclideanSpace ℝ Feat` with `0 < m` is
coercive and admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_continuous_strongConvexOn
    {φ : EuclideanSpace ℝ Feat → ℝ} {m : ℝ} (hm : 0 < m)
    (hcont : Continuous φ) (hstrong : StrongConvexOn Set.univ m φ)
    (hdiff : Differentiable ℝ φ) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn φ Set.univ β := by
  have h1 : ∀ β : EuclideanSpace ℝ Feat,
      φ 0 + fderiv ℝ φ 0 β + (m / 2) * ‖β‖ ^ 2 ≤ φ β := fun β ↦ by
    have hfo := hstrong.add_add_le_of_hasFDerivWithinAt (Set.mem_univ (0 : EuclideanSpace ℝ Feat))
      (Set.mem_univ β) (hdiff 0).hasFDerivAt.hasFDerivWithinAt
    simpa only [sub_zero] using hfo
  have hcocompact : Tendsto φ (cocompact (EuclideanSpace ℝ Feat)) atTop := by
    rw [tendsto_atTop]
    intro M
    let C : ℝ := ‖fderiv ℝ φ 0‖
    have hlim : Tendsto (fun t : ℝ ↦ φ 0 - C * t + (m / 2) * t ^ 2) atTop atTop := by
      have hrewrite : (fun t : ℝ ↦ φ 0 - C * t + (m / 2) * t ^ 2) =
          fun t ↦ φ 0 + t * ((m / 2) * t + (-C)) := by ext t; ring
      rw [hrewrite]
      have hlin : Tendsto (fun t : ℝ ↦ (m / 2) * t + (-C)) atTop atTop :=
        (tendsto_id.const_mul_atTop (half_pos hm)).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_atTop₀ hlin)
    obtain ⟨R, hR⟩ := (tendsto_atTop.mp hlim M).exists_forall_of_atTop
    rw [Filter.Eventually, mem_cocompact]
    refine ⟨Metric.closedBall 0 R, ProperSpace.isCompact_closedBall 0 R, fun β hβ ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_compl_iff] at hβ
    have hnorm : |fderiv ℝ φ 0 β| ≤ C * ‖β‖ := by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ φ 0).le_opNorm β
    have hlower : φ 0 - C * ‖β‖ + (m / 2) * ‖β‖ ^ 2 ≤ φ β := by
      linarith [(abs_le.mp hnorm).1, h1 β]
    exact (hR ‖β‖ hβ.le).trans hlower
  obtain ⟨βstar, hmin⟩ := hcont.exists_forall_le hcocompact
  refine ⟨βstar, fun y _ ↦ hmin y, fun β hβ ↦ ?_⟩
  exact (hstrong.strictConvexOn hm).eq_of_isMinOn hβ (fun y _ ↦ hmin y)
    (Set.mem_univ β) (Set.mem_univ βstar)

omit [Fintype Alt] in
private lemma hasGradientAt_linearScore_apply (x : Matrix Feat Alt ℝ) (a : Alt)
    (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (fun v : EuclideanSpace ℝ Feat ↦ linearScore x v a)
      (WithLp.toLp 2 fun d : Feat ↦ x d a) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ Feat →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)
      (WithLp.toLp 2 fun d : Feat ↦ x d a)
  have hfun : (fun v : EuclideanSpace ℝ Feat ↦ linearScore x v a) = L := by
    ext v
    simp only [L, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, linearScore_apply, mul_comm]
  rw [hfun]
  exact L.hasFDerivAt

omit [Fintype Alt] in
/-- Hilbert-space gradient of the score difference `v ↦ linearScore x v a - linearScore x v b`. -/
theorem hasGradientAt_linearScore_sub (x : Matrix Feat Alt ℝ) (a b : Alt)
    (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (fun v : EuclideanSpace ℝ Feat ↦ linearScore x v a - linearScore x v b)
      (WithLp.toLp 2 fun d : Feat ↦ x d a - x d b) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub := (hasGradientAt_linearScore_apply x a β).hasFDerivAt.sub
    (hasGradientAt_linearScore_apply x b β).hasFDerivAt
  convert hsub using 1
  simp only [← map_sub]
  rfl

private lemma hasGradientAt_gbtRegularizer (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.IsSymm) (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (gbtRegularizer σ x L)
      ((1 / σ ^ 2) • β + WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp)) β := by
  classical
  have hnorm : HasGradientAt (fun v : EuclideanSpace ℝ Feat ↦ (1 / (2 * σ ^ 2)) * ‖v‖ ^ 2)
      ((1 / σ ^ 2) • β) β := by
    have h0 := (hasStrictFDerivAt_norm_sq β).hasFDerivAt.const_smul (1 / (2 * σ ^ 2))
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h0 using 1
    ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, two_smul, add_apply, innerSL_apply_apply]
    ring
  have hquad : HasGradientAt
      (fun v : EuclideanSpace ℝ Feat ↦ (1 / 2) * ⟪WithLp.toLp 2 ((x * L * xᵀ) *ᵥ v.ofLp), v⟫)
      (WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp)) β := by
    let A : Matrix Feat Feat ℝ := x * L * xᵀ
    let T : EuclideanSpace ℝ Feat →L[ℝ] EuclideanSpace ℝ Feat :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hT_sym : T.IsSymmetric := by
      rw [LinearMap.IsSymmetric]
      intro u v
      have hAsym : A.IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]
        ext i j
        simp only [A, transpose_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hL.apply b a]; ring
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAsym) u v
      simpa [T, A] using hsym
    have hTfun : (fun v : EuclideanSpace ℝ Feat ↦
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ v.ofLp), v⟫) =
        fun v ↦ (1 / 2 : ℝ) * ⟪T v, v⟫ := by
      ext v; rfl
    rw [hTfun, hasGradientAt_iff_hasFDerivAt]
    have hd := (T.hasFDerivAt (x := β)).inner ℝ (ContinuousLinearMap.id ℝ _).hasFDerivAt
    have hd' := hd.const_smul (1 / 2 : ℝ)
    refine hd'.congr_fderiv ?_
    ext v
    have hsym_uv : ⟪T v, β⟫ = ⟪v, T β⟫ := hT_sym v β
    have hsym2 : ⟪T v, β⟫ = ⟪T β, v⟫ := by rw [hsym_uv, real_inner_comm]
    have hTv : ⟪T β, v⟫ = ⟪WithLp.toLp 2 (A *ᵥ β.ofLp), v⟫ := rfl
    change ((1 / 2 : ℝ) •
      (fderivInnerCLM ℝ (T β, β) ∘SL T.prod (ContinuousLinearMap.id ℝ _))) v =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)) (WithLp.toLp 2 (A *ᵥ β.ofLp)) v
    rw [InnerProductSpace.toDual_apply_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, hsym2, hTv]
    ring
  have hfun : gbtRegularizer σ x L = fun v ↦
      (1 / (2 * σ ^ 2)) * ‖v‖ ^ 2 + (1 / 2) * ⟪WithLp.toLp 2 ((x * L * xᵀ) *ᵥ v.ofLp), v⟫ :=
    funext (gbtRegularizer_eq_inner σ x L)
  rw [hfun, hasGradientAt_iff_hasFDerivAt, map_add]
  exact hnorm.hasFDerivAt.add hquad.hasFDerivAt

/-- Gradient vector `∇_β ℒ(β | D)` of `gbtLoss f σ x L D` in `EuclideanSpace ℝ Feat`. -/
noncomputable def gbtGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    EuclideanSpace ℝ Feat :=
  (1 / σ ^ 2) • β + WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp) +
    WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
      (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) *
        (x d s.fst - x d s.snd)).sum)

/-- Definitional expansion of `gbtGrad`. -/
theorem gbtGrad_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ)
    (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    gbtGrad f σ x L D β = (1 / σ ^ 2) • β + WithLp.toLp 2 ((x * L * xᵀ) *ᵥ β.ofLp) +
      WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) *
          (x d s.fst - x d s.snd)).sum) := rfl

omit [Fintype Alt] in
private lemma hasGradientAt_empiricalPairLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (fun v : EuclideanSpace ℝ Feat ↦ empiricalPairLoss f D (linearScore x v))
      (WithLp.toLp 2 (fun d : Feat ↦ (D.map fun s ↦
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) *
          (x d s.fst - x d s.snd)).sum)) β := by
  induction D with
  | nil =>
    simp only [empiricalPairLoss, List.map_nil, List.sum_nil]
    have hz : (WithLp.toLp 2 (fun _ : Feat ↦ (0 : ℝ))) = 0 := rfl
    rw [hz, hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 β
  | cons s D ih =>
    have hfun : (fun v : EuclideanSpace ℝ Feat ↦ empiricalPairLoss f (s :: D) (linearScore x v)) =
        fun v ↦ (f.phi (linearScore x v s.fst - linearScore x v s.snd) -
          s.val * (linearScore x v s.fst - linearScore x v s.snd)) +
          empiricalPairLoss f D (linearScore x v) := by
      ext v; simp [empiricalPairLoss]
    rw [hfun]
    have hg1 : HasGradientAt
        (fun v : EuclideanSpace ℝ Feat ↦ f.phi (linearScore x v s.fst - linearScore x v s.snd))
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) •
          WithLp.toLp 2 fun d : Feat ↦ x d s.fst - x d s.snd) β :=
      (f.hasDerivAt_phi _).comp_hasGradientAt (hasGradientAt_linearScore_sub x s.fst s.snd β)
    have hg2 : HasGradientAt
        (fun v : EuclideanSpace ℝ Feat ↦ s.val * (linearScore x v s.fst - linearScore x v s.snd))
        (s.val • WithLp.toLp 2 fun d : Feat ↦ x d s.fst - x d s.snd) β := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_linearScore_sub x s.fst s.snd β).hasFDerivAt.const_smul s.val
    have hterm : HasGradientAt
        (fun v : EuclideanSpace ℝ Feat ↦ f.phi (linearScore x v s.fst - linearScore x v s.snd) -
          s.val * (linearScore x v s.fst - linearScore x v s.snd))
        ((f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) •
          WithLp.toLp 2 fun d : Feat ↦ x d s.fst - x d s.snd) β := by
      rw [hasGradientAt_iff_hasFDerivAt, sub_smul, map_sub]
      exact hg1.hasFDerivAt.sub hg2.hasFDerivAt
    have hsum := hterm.hasFDerivAt.add ih.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, ← map_add] at *
    refine hsum.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, List.map_cons, List.sum_cons,
      mul_add, sub_mul, mul_sub]

/-- Exact Hilbert-space gradient of `gbtLoss f σ x L D` at `β` whenever `L.IsSymm`. -/
theorem hasGradientAt_gbtLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.IsSymm) (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (gbtLoss f σ x L D) (gbtGrad f σ x L D β) β := by
  have hfun : gbtLoss f σ x L D = fun v ↦
      gbtRegularizer σ x L v + empiricalPairLoss f D (linearScore x v) :=
    funext (gbtLoss_def f σ x L D)
  rw [hfun, hasGradientAt_iff_hasFDerivAt, gbtGrad_def, map_add]
  exact (hasGradientAt_gbtRegularizer σ x hL β).hasFDerivAt.add
    (hasGradientAt_empiricalPairLoss f x D β).hasFDerivAt

/-- Existence and uniqueness of the global minimizer of `gbtLoss f σ x L D` for `0 < σ` and
positive semidefinite `L`. -/
theorem existsUnique_isMinOn_gbtLoss_of_posSemidef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β :=
  existsUnique_isMinOn_of_continuous_strongConvexOn (by positivity)
    (continuous_gbtLoss f σ x L D)
    (strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL D)
    fun β ↦ (hasGradientAt_gbtLoss f σ x (isHermitian_iff_isSymm.mp hL.isHermitian) D
      β).hasFDerivAt.differentiableAt

/-- Existence and uniqueness of the global minimizer of `gbtLoss f σ x L D` for `0 < σ` and any
Laplacian matrix `L`. -/
theorem existsUnique_isMinOn_gbtLoss [DecidableEq Alt] (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (D : Dataset Alt R) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β :=
  existsUnique_isMinOn_gbtLoss_of_posSemidef f hσ x hL.posSemidef D

/-- First-order stationarity characterization: for convex `gbtLoss` (e.g., `L.PosSemidef`), `β` is
a global minimizer of `gbtLoss f σ x L D` if and only if `gbtGrad f σ x L D β = 0`. -/
theorem isMinOn_gbtLoss_iff_gbtGrad_eq_zero (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    IsMinOn (gbtLoss f σ x L D) Set.univ β ↔ gbtGrad f σ x L D β = 0 := by
  have hsym : L.IsSymm := isHermitian_iff_isSymm.mp hL.isHermitian
  have hconv : ConvexOn ℝ Set.univ (gbtLoss f σ x L D) :=
    strongConvexOn_zero.mp ((strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL D).mono
      (by positivity))
  have hg := hasGradientAt_gbtLoss f σ x hsym D β
  constructor
  · intro hmin
    have hderiv := (hmin.isLocalMin
      (Filter.Eventually.of_forall fun _ ↦ trivial)).hasFDerivAt_eq_zero hg.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)).injective (by
      simpa only [map_zero] using hderiv)
  · intro hgrad0 z _
    have hfo := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ β) (Set.mem_univ z) hg.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, hgrad0, inner_zero_left, zero_div, zero_mul,
      add_zero] at hfo
    exact hfo

/-- Global minimizer `β*(D) = argmin_β ℒ(β | D)` of the Linear GBT loss (defaulting to `0` when
no unique minimizer exists). -/
noncomputable def betaStar (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) : EuclideanSpace ℝ Feat := by
  classical
  exact if h : ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β then
    Classical.choose h
  else 0

/-- Congruence for `betaStar` when two objectives coincide pointwise
(`gbtLoss ... = gbtLoss ...`). -/
theorem betaStar_congr_loss {f₁ f₂ : RootLaw R} {σ₁ σ₂ : ℝ}
    {x₁ x₂ : Matrix Feat Alt ℝ} {L₁ L₂ : Matrix Alt Alt ℝ} {D₁ D₂ : Dataset Alt R}
    (hloss : gbtLoss f₁ σ₁ x₁ L₁ D₁ = gbtLoss f₂ σ₂ x₂ L₂ D₂) :
    betaStar f₁ σ₁ x₁ L₁ D₁ = betaStar f₂ σ₂ x₂ L₂ D₂ := by
  unfold betaStar
  rw [hloss]

/-- Definitional expansion of `betaStar`. -/
theorem betaStar_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) :
    betaStar f σ x L D = by
      classical
      exact if h : ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β then
        Classical.choose h
      else 0 := rfl

/-- `betaStar f σ x L D` is a global minimizer of `gbtLoss f σ x L D` whenever `0 < σ` and `L` is
positive semidefinite. -/
theorem isMinOn_betaStar_of_posSemidef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R) :
    IsMinOn (gbtLoss f σ x L D) Set.univ (betaStar f σ x L D) := by
  classical
  have hex := existsUnique_isMinOn_gbtLoss_of_posSemidef f hσ x hL D
  rw [betaStar, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- `betaStar f σ x L D` is a global minimizer of `gbtLoss f σ x L D` whenever `0 < σ` and
`IsLaplacian L`. -/
theorem isMinOn_betaStar [DecidableEq Alt] (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (D : Dataset Alt R) :
    IsMinOn (gbtLoss f σ x L D) Set.univ (betaStar f σ x L D) :=
  isMinOn_betaStar_of_posSemidef f hσ x hL.posSemidef D

/-- Uniqueness characterization of `betaStar f σ x L D` via global minimization. -/
theorem eq_betaStar_of_isMinOn_of_posSemidef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R)
    {β : EuclideanSpace ℝ Feat} (hmin : IsMinOn (gbtLoss f σ x L D) Set.univ β) :
    β = betaStar f σ x L D := by
  classical
  have hex := existsUnique_isMinOn_gbtLoss_of_posSemidef f hσ x hL D
  have hb := isMinOn_betaStar_of_posSemidef f hσ x hL D
  exact (Classical.choose_spec hex).2 β hmin |>.trans
    ((Classical.choose_spec hex).2 (betaStar f σ x L D) hb).symm

/-- Uniqueness characterization of `betaStar f σ x L D` via global minimization for a Laplacian
matrix `L`. -/
theorem betaStar_unique [DecidableEq Alt] (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (D : Dataset Alt R)
    {β : EuclideanSpace ℝ Feat} (hmin : IsMinOn (gbtLoss f σ x L D) Set.univ β) :
    β = betaStar f σ x L D :=
  eq_betaStar_of_isMinOn_of_posSemidef f hσ x hL.posSemidef D hmin

/-- First-order optimality condition: `gbtGrad f σ x L D (betaStar f σ x L D) = 0`. -/
theorem gbtGrad_betaStar (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R) :
    gbtGrad f σ x L D (betaStar f σ x L D) = 0 :=
  (isMinOn_gbtLoss_iff_gbtGrad_eq_zero f σ x hL D _).mp
    (isMinOn_betaStar_of_posSemidef f hσ x hL D)

/-- Uniqueness characterization of `betaStar` via vanishing gradient `gbtGrad = 0`. -/
theorem eq_betaStar_of_gbtGrad_eq_zero (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (D : Dataset Alt R)
    {β : EuclideanSpace ℝ Feat} (hgrad : gbtGrad f σ x L D β = 0) :
    β = betaStar f σ x L D :=
  eq_betaStar_of_isMinOn_of_posSemidef f hσ x hL D
    ((isMinOn_gbtLoss_iff_gbtGrad_eq_zero f σ x hL D β).mpr hgrad)

/-- **Linear GBT with Diffusion Prior** (`GBT_{f, σ, x, L}(D) = xᵀ β*(D)`). -/
noncomputable def linearGBT (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) : Alt → ℝ :=
  linearScore x (betaStar f σ x L D)

/-- Definitional expansion of `linearGBT`. -/
theorem linearGBT_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ)
    (D : Dataset Alt R) :
    linearGBT f σ x L D = linearScore x (betaStar f σ x L D) := rfl

/-- **Classical Generalized Bradley–Terry model** (`GBT_{f, σ}`), obtained as the special case
`Feat = Alt`, `x = 1`, `L = 0` of `linearGBT`. -/
noncomputable def classicalGBT [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (D : Dataset Alt R) : Alt → ℝ :=
  linearGBT f σ (1 : Matrix Alt Alt ℝ) 0 D

/-- Definitional expansion of `classicalGBT`. -/
theorem classicalGBT_def [DecidableEq Alt] (f : RootLaw R) (σ : ℝ) (D : Dataset Alt R) :
    classicalGBT f σ D = linearGBT f σ (1 : Matrix Alt Alt ℝ) 0 D := rfl

/-- In `classicalGBT f σ D`, `classicalGBT f σ D` equals `(betaStar f σ 1 0 D).ofLp`. -/
theorem classicalGBT_eq_betaStar [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (D : Dataset Alt R) :
    classicalGBT f σ D = (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D).ofLp := by
  rw [classicalGBT_def, linearGBT_def, linearScore_one]

/-- **No-generalization property of classical GBT**: any alternative `a` that never appears in `D`
receives score `classicalGBT f σ D a = 0`. -/
theorem classicalGBT_eq_zero_of_uncompared [DecidableEq Alt] (f : RootLaw R) {σ : ℝ}
    (hσ : 0 < σ) (D : Dataset Alt R) {a : Alt} (ha : ∀ s ∈ D, s.fst ≠ a ∧ s.snd ≠ a) :
    classicalGBT f σ D a = 0 := by
  have hgrad := congr_arg (fun β : EuclideanSpace ℝ Alt ↦ β a)
    (gbtGrad_betaStar f hσ (1 : Matrix Alt Alt ℝ) (Matrix.PosSemidef.zero) D)
  have hsum0 : (D.map fun s ↦
      (f.phiDeriv (linearScore (1 : Matrix Alt Alt ℝ)
        (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D) s.fst -
        linearScore (1 : Matrix Alt Alt ℝ)
        (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D) s.snd) - s.val) *
        ((1 : Matrix Alt Alt ℝ) a s.fst - (1 : Matrix Alt Alt ℝ) a s.snd)).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    obtain ⟨hfst, hsnd⟩ := ha s hs
    simp [Matrix.one_apply, hfst.symm, hsnd.symm]
  simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, hsum0,
    PiLp.zero_apply] at hgrad
  have hinv : (1 / σ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [classicalGBT_eq_betaStar]
  exact (mul_eq_zero.mp hgrad).resolve_left hinv

end ConvexityAndMinimizer

/-! ### 2. Neutrality and non-involutive permutation counterexample -/

section Neutrality

variable {Alt Feat : Type*} [Fintype Alt] [Fintype Feat] {R : Set ℝ}

omit [Fintype Alt] in
private lemma linearScore_pushEmbedding_perm (τ : Equiv.Perm Alt) (x : Matrix Feat Alt ℝ)
    (β : EuclideanSpace ℝ Feat) (a : Alt) :
    linearScore (pushEmbedding τ x) β (τ a) = linearScore x β a := by
  simp [linearScore_apply, pushEmbedding_apply]

private lemma gbtRegularizer_pushEmbedding_pushLaplacian (τ : Equiv.Perm Alt) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (β : EuclideanSpace ℝ Feat) :
    gbtRegularizer σ (pushEmbedding τ x) (pushLaplacian τ L) β = gbtRegularizer σ x L β := by
  rw [gbtRegularizer_def, gbtRegularizer_def]
  congr 1; congr 1
  rw [← Equiv.sum_comp τ (fun a ↦ ∑ b : Alt,
    linearScore (pushEmbedding τ x) β a * pushLaplacian τ L a b *
      linearScore (pushEmbedding τ x) β b)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp τ (fun b ↦
    linearScore (pushEmbedding τ x) β (τ a) * pushLaplacian τ L (τ a) b *
      linearScore (pushEmbedding τ x) β b)]
  simp only [linearScore_pushEmbedding_perm, pushLaplacian_apply_perm]

omit [Fintype Alt] in
private lemma empiricalPairLoss_perm (τ : Equiv.Perm Alt) (f : RootLaw R)
    (x : Matrix Feat Alt ℝ) (D : Dataset Alt R) (β : EuclideanSpace ℝ Feat) :
    empiricalPairLoss f (Dataset.perm τ D) (linearScore (pushEmbedding τ x) β) =
      empiricalPairLoss f D (linearScore x β) := by
  simp only [empiricalPairLoss_def, Dataset.perm_def, List.map_map, Function.comp_def,
    CompSample.perm_fst, CompSample.perm_snd, CompSample.perm_val, linearScore_pushEmbedding_perm]

/-- Full loss invariance under simultaneous covariant relabeling of `D`, `x`, and `L`. -/
theorem gbtLoss_push_perm (τ : Equiv.Perm Alt) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) β =
      gbtLoss f σ x L D β := by
  rw [gbtLoss_def, gbtLoss_def, gbtRegularizer_pushEmbedding_pushLaplacian, empiricalPairLoss_perm]

/-- Parameter minimizer invariance under simultaneous covariant relabeling of `D`, `x`, and `L`. -/
theorem betaStar_push_perm (τ : Equiv.Perm Alt) (f : RootLaw R)
    (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) :
    betaStar f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) =
      betaStar f σ x L D := by
  classical
  have hloss : gbtLoss f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) =
      gbtLoss f σ x L D :=
    funext (gbtLoss_push_perm τ f σ x L D)
  by_cases hex : ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β
  · obtain ⟨β₀, hmin₀, huniq₀⟩ := hex
    have hex' : ∃! β : EuclideanSpace ℝ Feat,
        IsMinOn (gbtLoss f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D))
          Set.univ β := by
      refine ⟨β₀, ?_, ?_⟩
      · simpa only [hloss] using hmin₀
      · intro y hy
        rw [hloss] at hy
        exact huniq₀ y hy
    have hmin1 : IsMinOn (gbtLoss f σ x L D) Set.univ
        (betaStar f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D)) := by
      rw [betaStar, dite_eq_left hex']
      simpa only [hloss] using (Classical.choose_spec hex').1
    have hmin2 : IsMinOn (gbtLoss f σ x L D) Set.univ (betaStar f σ x L D) := by
      rw [betaStar, dite_eq_left ⟨β₀, hmin₀, huniq₀⟩]
      exact (Classical.choose_spec (⟨β₀, hmin₀, huniq₀⟩ :
        ∃! β : EuclideanSpace ℝ Feat, IsMinOn (gbtLoss f σ x L D) Set.univ β)).1
    exact (huniq₀ _ hmin1).trans (huniq₀ _ hmin2).symm
  · have hex' : ¬ ∃! β : EuclideanSpace ℝ Feat,
        IsMinOn (gbtLoss f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D))
          Set.univ β := by
      simpa only [hloss] using hex
    have h1 : betaStar f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) = 0 := by
      rw [betaStar, dite_eq_right hex']
    have h2 : betaStar f σ x L D = 0 := by
      rw [betaStar, dite_eq_right hex]
    exact h1.trans h2.symm

/-- **Covariant neutrality of Linear GBT**: relabeling `D`, `x`, and `L` by `τ : Equiv.Perm Alt`
(via covariant pushforwards `pushEmbedding τ x` and `pushLaplacian τ L`) permutes the Linear GBT
scores covariantly:
`linearGBT f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) (τ a) =
linearGBT f σ x L D a`. -/
theorem linearGBT_neutral (τ : Equiv.Perm Alt) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (a : Alt) :
    linearGBT f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D) (τ a) =
      linearGBT f σ x L D a := by
  rw [linearGBT_def, linearGBT_def, betaStar_push_perm, linearScore_pushEmbedding_perm]

/-- Score-vector form of covariant neutrality using `permScore`. -/
theorem permScore_linearGBT_push_perm (τ : Equiv.Perm Alt) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) :
    permScore τ (linearGBT f σ (pushEmbedding τ x) (pushLaplacian τ L) (Dataset.perm τ D)) =
      linearGBT f σ x L D :=
  funext fun a ↦ linearGBT_neutral τ f σ x L D a

private lemma betaStar_one_zero_perm_eq [DecidableEq Alt] (τ : Equiv.Perm Alt)
    (f : RootLaw R) (σ : ℝ) (D : Dataset Alt R) :
    (WithLp.toLp 2 fun d : Alt ↦
      betaStar f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D) (τ d)) =
      betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D := by
  classical
  let e : EuclideanSpace ℝ Alt ≃ EuclideanSpace ℝ Alt :=
    { toFun := fun β ↦ WithLp.toLp 2 fun d ↦ β (τ d)
      invFun := fun β ↦ WithLp.toLp 2 fun d ↦ β (τ.symm d)
      left_inv := fun β ↦ by ext d; simp
      right_inv := fun β ↦ by ext d; simp }
  have heq_loss : ∀ β : EuclideanSpace ℝ Alt,
      gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D) β =
        gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D (e β) := fun β ↦ by
    have hnorm : ∑ d : Alt, (β d) ^ 2 = ∑ d : Alt, (β (τ d)) ^ 2 :=
      (Equiv.sum_comp τ fun d ↦ (β d) ^ 2).symm
    simp only [gbtLoss_one_zero, hnorm]
    congr 1
    simp only [empiricalPairLoss_def, Dataset.perm_def, List.map_map, Function.comp_def,
      CompSample.perm_fst, CompSample.perm_snd, CompSample.perm_val]
    rfl
  change e (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) =
    betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D
  by_cases hex : ∃! β : EuclideanSpace ℝ Alt,
      IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D) Set.univ β
  · obtain ⟨β₀, hmin₀, huniq₀⟩ := hex
    have hex' : ∃! β : EuclideanSpace ℝ Alt,
        IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) Set.univ β := by
      refine ⟨e.symm β₀, fun γ _ ↦ ?_, fun γ hγ ↦ ?_⟩
      · have hle := hmin₀ (Set.mem_univ (e γ))
        dsimp only [Set.mem_ofPred_eq] at hle ⊢
        rw [heq_loss, heq_loss, e.apply_symm_apply]
        exact hle
      · have hmin_e : IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D) Set.univ (e γ) :=
          fun δ _ ↦ by
            have hstep := hγ (Set.mem_univ (e.symm δ))
            dsimp only [Set.mem_ofPred_eq] at hstep ⊢
            rw [heq_loss, heq_loss, e.apply_symm_apply] at hstep
            exact hstep
        exact e.eq_symm_apply.mpr (huniq₀ (e γ) hmin_e)
    have hmin_perm : IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) Set.univ
        (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) := by
      rw [betaStar, dite_eq_left hex']
      exact (Classical.choose_spec hex').1
    have hmin_e : IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D) Set.univ
        (e (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D))) := by
      intro δ _
      have hstep := hmin_perm (Set.mem_univ (e.symm δ))
      dsimp only [Set.mem_ofPred_eq] at hstep ⊢
      rw [heq_loss, heq_loss, e.apply_symm_apply] at hstep
      exact hstep
    have hmin_D : IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 D) Set.univ
        (betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D) := by
      rw [betaStar, dite_eq_left ⟨β₀, hmin₀, huniq₀⟩]
      exact (Classical.choose_spec (⟨β₀, hmin₀, huniq₀⟩ :
        ∃! β : EuclideanSpace ℝ Alt, IsMinOn (gbtLoss f σ 1 0 D) Set.univ β)).1
    exact (huniq₀ _ hmin_e).trans (huniq₀ _ hmin_D).symm
  · have hex' : ¬ ∃! β : EuclideanSpace ℝ Alt,
        IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) Set.univ β := by
      intro ⟨β₀, hmin₀, huniq₀⟩
      refine hex ⟨e β₀, fun δ _ ↦ ?_, fun δ hδ ↦ ?_⟩
      · have hstep := hmin₀ (Set.mem_univ (e.symm δ))
        dsimp only [Set.mem_ofPred_eq] at hstep ⊢
        rw [heq_loss, heq_loss, e.apply_symm_apply] at hstep
        exact hstep
      · have hmin_e : IsMinOn (gbtLoss f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D)) Set.univ
            (e.symm δ) := fun γ _ ↦ by
          dsimp only [Set.mem_ofPred_eq]
          rw [heq_loss, heq_loss, e.apply_symm_apply]
          exact hδ (Set.mem_univ (e γ))
        exact e.symm_apply_eq.mp (huniq₀ (e.symm δ) hmin_e)
    have h1 : betaStar f σ (1 : Matrix Alt Alt ℝ) 0 (Dataset.perm τ D) = 0 := by
      rw [betaStar, dite_eq_right hex']
    have h2 : betaStar f σ (1 : Matrix Alt Alt ℝ) 0 D = 0 := by
      rw [betaStar, dite_eq_right hex]
    rw [h1, h2]
    ext d; rfl

/-- Classical GBT (`x = 1`, `L = 0`) is neutral in the sense of `IsNeutralModel`. -/
theorem isNeutralModel_classicalGBT [DecidableEq Alt] (f : RootLaw R) (σ : ℝ) :
    IsNeutralModel (classicalGBT (Alt := Alt) (R := R) f σ) := by
  intro τ D a
  rw [classicalGBT_eq_betaStar, classicalGBT_eq_betaStar]
  simpa using congr_arg (fun β : EuclideanSpace ℝ Alt ↦ β a)
    (betaStar_one_zero_perm_eq τ f σ D)

/-- **Source erratum witness for contravariant permutation action**: on `Alt = Fin 3`,
`Feat = Fin 1`, `τ = threeCycleFin3`, `x = [[0, 1, 3]]`, `L = 0`, `σ = 1`, `f = gaussianRootLaw`,
and `D = [(0, 1, 1)]`, pairing `Dataset.perm τ D` with the literal contravariant `permEmbedding τ x`
gives `GBT_{τ · x}(τ · D)_{τ⁻¹(1)} = 3/10 ≠ -1/2 = GBT_x(D)_1` and
`GBT_{τ · x}(τ · D)_{τ⁻¹(2)} = 9/10 ≠ -3/2 = GBT_x(D)_2`. -/
theorem not_permEmbedding_neutrality_fin3 :
    let x : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 3]]
    let D : Dataset (Fin 3) Set.univ := [CompSample.ofTriple 0 1 1 (by decide) (Set.mem_univ 1)]
    let θ_orig := linearGBT gaussianRootLaw 1 x 0 D
    let θ_contra := linearGBT gaussianRootLaw 1 (permEmbedding threeCycleFin3 x)
      (permLaplacian threeCycleFin3 0) (Dataset.perm threeCycleFin3 D)
    θ_contra (threeCycleFin3.symm 1) ≠ θ_orig 1 ∧
      θ_contra (threeCycleFin3.symm 2) ≠ θ_orig 2 := by
  intro x D θ_orig θ_contra
  have hβ₁ : betaStar gaussianRootLaw 1 x 0 D = !₂[-(1 / 2 : ℝ)] := by
    refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos x Matrix.PosSemidef.zero D
      ?_).symm
    ext d; fin_cases d
    simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
      one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv,
      linearScore_apply, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_fin_one, PiLp.zero_apply, x]
    change -(1 / 2 : ℝ) + ((0 * -(1 / 2) - 1 * -(1 / 2)) - 1) * (0 - 1) = 0
    norm_num
  have hperm_zero : threeCycleFin3 0 = 1 := by decide
  have hperm_one : threeCycleFin3 1 = 2 := by decide
  have hperm_two : threeCycleFin3 2 = 0 := by decide
  have hsymm_one : threeCycleFin3.symm 1 = 0 := by decide
  have hsymm_two : threeCycleFin3.symm 2 = 1 := by decide
  have hβ₂ : betaStar gaussianRootLaw 1 (permEmbedding threeCycleFin3 x)
      (permLaplacian threeCycleFin3 0) (Dataset.perm threeCycleFin3 D) = !₂[(3 / 10 : ℝ)] := by
    have hL : permLaplacian threeCycleFin3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := rfl
    rw [hL]
    refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos
      (permEmbedding threeCycleFin3 x) Matrix.PosSemidef.zero (Dataset.perm threeCycleFin3 D)
      ?_).symm
    ext d; fin_cases d
    simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
      one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D,
      Dataset.perm_cons, Dataset.perm_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, CompSample.perm_fst, CompSample.perm_snd, CompSample.perm_val,
      gaussianRootLaw_phiDeriv, linearScore_apply, Fin.sum_univ_one, Fin.isValue,
      permEmbedding_apply, Matrix.of_apply, Matrix.cons_val_fin_one, PiLp.zero_apply, x]
    rw [CompSample.ofTriple_fst, CompSample.ofTriple_snd, CompSample.ofTriple_val,
      hperm_zero, hperm_one, hperm_two]
    change (3 / 10 : ℝ) + ((3 * (3 / 10) - 0 * (3 / 10)) - 1) * (3 - 0) = 0
    norm_num
  have hval_orig_1 : θ_orig 1 = -(1 / 2 : ℝ) := by
    change linearScore x (betaStar gaussianRootLaw 1 x 0 D) 1 = -(1 / 2 : ℝ)
    rw [hβ₁, linearScore_apply]
    simp [x]
  have hval_orig_2 : θ_orig 2 = -(3 / 2 : ℝ) := by
    change linearScore x (betaStar gaussianRootLaw 1 x 0 D) 2 = -(3 / 2 : ℝ)
    rw [hβ₁, linearScore_apply]
    simp [x]; norm_num
  have hval_contra_0 : θ_contra 0 = 3 / 10 := by
    change linearScore (permEmbedding threeCycleFin3 x)
      (betaStar gaussianRootLaw 1 (permEmbedding threeCycleFin3 x)
        (permLaplacian threeCycleFin3 0) (Dataset.perm threeCycleFin3 D)) 0 = 3 / 10
    rw [hβ₂, linearScore_apply]
    simp [permEmbedding_apply, hperm_zero, x]
  have hval_contra_1 : θ_contra 1 = 9 / 10 := by
    change linearScore (permEmbedding threeCycleFin3 x)
      (betaStar gaussianRootLaw 1 (permEmbedding threeCycleFin3 x)
        (permLaplacian threeCycleFin3 0) (Dataset.perm threeCycleFin3 D)) 1 = 9 / 10
    rw [hβ₂, linearScore_apply]
    simp [permEmbedding_apply, hperm_one, x]; norm_num
  constructor
  · rw [hsymm_one, hval_contra_0, hval_orig_1]; norm_num
  · rw [hsymm_two, hval_contra_1, hval_orig_2]; norm_num

end Neutrality

end Papers.arxiv_2506_08616

end
