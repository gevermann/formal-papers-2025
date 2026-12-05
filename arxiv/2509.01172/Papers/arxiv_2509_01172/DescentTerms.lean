module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.Algorithm


/-!
# Error Metric, Descent Decomposition Terms, and $L^1$ Integrability

This module defines the quadratic saddle-point error metric `wError` ($\Delta^k$), the
deterministic/delay pairing decomposition `a1Term` and `a2Term` ($A_1^k, A_2^k$), the repaired
step-variance constants `c1Rep` and `c2Rep` (`\label{eq:def_C12}`), pointwise norm bounds, and
$\mathcal{F}_k$-measurability and $L^1(P)$ integrability of the `Asyn-PD` trajectory terms in
`arXiv:2509.01172v1`, Section 3.

## Main declarations

* `wError`, `wError_eq_sum`, `wError_le_two_mul_sq`:
  saddle-point squared distance $\Delta(\theta, \lambda) = \|\theta - \theta^\star\|^2 +
  \|\lambda - \lambda^\star\|^2$.
* `a1Term`, `a2Term`, `a1Term_add_a2Term`,
  `abs_a1Term_le`, `abs_a1Term_add_a2Term_le`: non-delayed monotone
  pairing $A_1^k$, delayed-gradient discrepancy pairing $A_2^k$, and pointwise bounds.
* `c1Rep`, `c2Rep`: repaired Lemma 2 step-variance constants
  $\mathcal{C}_{1,\mathrm{rep}}$ and $\mathcal{C}_{2,\mathrm{rep}}$.
* `integrable_wError`, `integrable_primalErrSq`,
  `integrable_dualErrSq`, `integrable_a1Term`,
  `integrable_a2Term`, `integrable_primal_delayed_inner`,
  `integrable_dual_delayed_inner`: $L^1(P)$ integrability of iterates and pairings.

## Source correspondence

* `\label{eq:def_C12}` (`main_cdc.tex` ll. 628–630): `c1Rep`, `c2Rep`.
* `\label{eq:w_des}` (`main_cdc.tex` ll. 640–654): `wError`, `a1Term`,
  `a2Term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Saddle-Point Error Metric, Decomposition Terms $A_1^k, A_2^k$, and Repaired Constants -/

section ErrorAndConstants

variable {n d m : ℕ}

/-- Squared distance `Δ(θ, λ) = ‖θ - θ⋆‖² + ‖λ - λ⋆‖²` to the unique saddle point. -/
noncomputable def wError (θ : PrimalVec n d) (lam : DualVec m)
    (θStar : PrimalVec n d) (lamStar : DualVec m) : ℝ :=
  ‖θ - θStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2

/-- Definitional unfolding of `wError`. -/
theorem wError_def (θ : PrimalVec n d) (lam : DualVec m)
    (θStar : PrimalVec n d) (lamStar : DualVec m) :
    wError θ lam θStar lamStar = ‖θ - θStar‖ ^ 2 + ‖lam - lamStar‖ ^ 2 := rfl

/-- Coordinate sum decomposition `wError θ lam θStar lamStar = (∑ i, ‖θ i - θStar i‖²) +
‖lam - lamStar‖²`. -/
theorem wError_eq_sum (θ : PrimalVec n d) (lam : DualVec m)
    (θStar : PrimalVec n d) (lamStar : DualVec m) :
    wError θ lam θStar lamStar = (∑ i : Fin n, ‖θ i - θStar i‖ ^ 2) + ‖lam - lamStar‖ ^ 2 := by
  rw [wError_def, PiLp.norm_sq_eq_of_L2]
  rfl

/-- Nonnegativity of `wError`. -/
theorem wError_nonneg (θ : PrimalVec n d) (lam : DualVec m)
    (θStar : PrimalVec n d) (lamStar : DualVec m) :
    0 ≤ wError θ lam θStar lamStar := by
  rw [wError_def]; positivity

/-- Diameter bound `wError θ lam θStar lamStar ≤ 2 * D²` when `‖θ - θStar‖ ≤ D` and
`‖lam - lamStar‖ ≤ D`. -/
theorem wError_le_two_mul_sq {θ θStar : PrimalVec n d} {lam lamStar : DualVec m} {D : ℝ}
    (hθ : ‖θ - θStar‖ ≤ D) (hlam : ‖lam - lamStar‖ ≤ D) :
    wError θ lam θStar lamStar ≤ 2 * D ^ 2 := by
  rw [wError_def]
  have h1 : ‖θ - θStar‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθ 2
  have h2 : ‖lam - lamStar‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlam 2
  linarith

/-- Non-delayed primal-dual monotone pairing term `A₁^k` from `(eq:w_des)`. -/
noncomputable def a1Term (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PrimalVec n d) (lamStar : DualVec m)
    (actP : Fin n → Prop) (actD : Prop)
    (θ : PrimalVec n d) (lam : DualVec m) : ℝ :=
  (∑ i : Fin n, (@ite ℝ (actP i) (Classical.propDecidable _) 1 0) *
      ⟪θ i - θStar i,
        gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) +
    (@ite ℝ actD (Classical.propDecidable _) 1 0) *
      ⟪lam - lamStar, -gradDualL υ g θ lam + gradDualL υ g θStar lamStar⟫_ℝ

/-- Definitional unfolding of `a1Term`. -/
theorem a1Term_def (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PrimalVec n d) (lamStar : DualVec m)
    (actP : Fin n → Prop) (actD : Prop)
    (θ : PrimalVec n d) (lam : DualVec m) :
    a1Term υ gradf gradg g θStar lamStar actP actD θ lam =
      (∑ i : Fin n, (@ite ℝ (actP i) (Classical.propDecidable _) 1 0) *
          ⟪θ i - θStar i,
            gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) +
        (@ite ℝ actD (Classical.propDecidable _) 1 0) *
          ⟪lam - lamStar, -gradDualL υ g θ lam + gradDualL υ g θStar lamStar⟫_ℝ := rfl

/-- Delayed-gradient discrepancy pairing term `A₂^k` from `(eq:w_des)`. -/
noncomputable def a2Term (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PrimalVec n d) (lamStar : DualVec m)
    (actP : ℕ → Fin n → Prop) (actD : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ)
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m) (k : ℕ) : ℝ :=
  (∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
      ⟪(θ k) i - θStar i,
        delayedPrimalGrad gradf gradg θ lam τP τS k i -
          gradPrimalL gradf gradg (θ k) (lam k) i⟫_ℝ) +
    (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
      ⟪lam k - lamStar, -delayedDualGrad υ g θ lam τP k + gradDualL υ g (θ k) (lam k)⟫_ℝ

/-- Definitional unfolding of `a2Term`. -/
theorem a2Term_def (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PrimalVec n d) (lamStar : DualVec m)
    (actP : ℕ → Fin n → Prop) (actD : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ)
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m) (k : ℕ) :
    a2Term υ gradf gradg g θStar lamStar actP actD τP τS θ lam k =
      (∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg (θ k) (lam k) i⟫_ℝ) +
        (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar,
            -delayedDualGrad υ g θ lam τP k + gradDualL υ g (θ k) (lam k)⟫_ℝ := rfl

/-- Sum `a1Term + a2Term` collapses to the delayed-vs-optimal pairing. -/
theorem a1Term_add_a2Term (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PrimalVec n d) (lamStar : DualVec m)
    (actP : ℕ → Fin n → Prop) (actD : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ)
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m) (k : ℕ) :
    a1Term υ gradf gradg g θStar lamStar (actP k) (actD k) (θ k) (lam k) +
        a2Term υ gradf gradg g θStar lamStar actP actD τP τS θ lam k =
      (∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) -
        (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar,
            delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar⟫_ℝ := by
  rw [a1Term_def, a2Term_def]
  have hpr : ∀ i : Fin n,
      (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            gradPrimalL gradf gradg (θ k) (lam k) i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ +
        (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg (θ k) (lam k) i⟫_ℝ =
      (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ k) i - θStar i,
          delayedPrimalGrad gradf gradg θ lam τP τS k i -
            gradPrimalL gradf gradg θStar lamStar i⟫_ℝ := fun i ↦ by
    rw [← mul_add, ← inner_add_right]
    congr 2
    abel
  have hdu :
      (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar,
            -gradDualL υ g (θ k) (lam k) + gradDualL υ g θStar lamStar⟫_ℝ +
        (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar, -delayedDualGrad υ g θ lam τP k + gradDualL υ g (θ k) (lam k)⟫_ℝ =
      -((@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
        ⟪lam k - lamStar, delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar⟫_ℝ) := by
    rw [← mul_add, ← inner_add_right, ← mul_neg, ← inner_neg_right]
    congr 2
    abel
  calc
    (∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
        ⟪(θ k) i - θStar i,
          gradPrimalL gradf gradg (θ k) (lam k) i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) +
      (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
        ⟪lam k - lamStar, -gradDualL υ g (θ k) (lam k) + gradDualL υ g θStar lamStar⟫_ℝ +
      ((∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg (θ k) (lam k) i⟫_ℝ) +
        (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar,
            -delayedDualGrad υ g θ lam τP k + gradDualL υ g (θ k) (lam k)⟫_ℝ)
      = (∑ i : Fin n, ((@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
            ⟪(θ k) i - θStar i,
              gradPrimalL gradf gradg (θ k) (lam k) i -
                gradPrimalL gradf gradg θStar lamStar i⟫_ℝ +
          (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
            ⟪(θ k) i - θStar i,
              delayedPrimalGrad gradf gradg θ lam τP τS k i -
                gradPrimalL gradf gradg (θ k) (lam k) i⟫_ℝ)) +
        ((@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
            ⟪lam k - lamStar,
              -gradDualL υ g (θ k) (lam k) + gradDualL υ g θStar lamStar⟫_ℝ +
          (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
            ⟪lam k - lamStar,
              -delayedDualGrad υ g θ lam τP k + gradDualL υ g (θ k) (lam k)⟫_ℝ) := by
          rw [Finset.sum_add_distrib]; ring
    _ = (∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) -
        (@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar, delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar⟫_ℝ := by
          simp_rw [hpr, hdu]; ring

/-- Repaired Lemma 2 primal step-variance constant
`3 * (σ_max² + (σ_max² + L_max²) * D² + 6 * m * M² * D_Λ² / n²)`. -/
noncomputable def c1Rep (m n : ℕ) (σ_max_sq L_max D M D_Λ : ℝ) : ℝ :=
  3 * (σ_max_sq + (σ_max_sq + L_max ^ 2) * D ^ 2 + 6 * m * M ^ 2 * D_Λ ^ 2 / n ^ 2)

/-- Definitional unfolding of `c1Rep`. -/
theorem c1Rep_def (m n : ℕ) (σ_max_sq L_max D M D_Λ : ℝ) :
    c1Rep m n σ_max_sq L_max D M D_Λ =
      3 * (σ_max_sq + (σ_max_sq + L_max ^ 2) * D ^ 2 + 6 * m * M ^ 2 * D_Λ ^ 2 / n ^ 2) := rfl

/-- Nonnegativity of `c1Rep` when `0 ≤ σ_max_sq`. -/
theorem c1Rep_nonneg (m n : ℕ) {σ_max_sq : ℝ} (hσ : 0 ≤ σ_max_sq) (L_max D M D_Λ : ℝ) :
    0 ≤ c1Rep m n σ_max_sq L_max D M D_Λ := by
  rw [c1Rep_def]; positivity

/-- Repaired Lemma 2 dual step-variance constant `2 * D² * (m * M² + 2 * υ²)`. -/
def c2Rep (m : ℕ) (M D υ : ℝ) : ℝ :=
  2 * D ^ 2 * (m * M ^ 2 + 2 * υ ^ 2)

/-- Definitional unfolding of `c2Rep`. -/
theorem c2Rep_def (m : ℕ) (M D υ : ℝ) :
    c2Rep m M D υ = 2 * D ^ 2 * (m * M ^ 2 + 2 * υ ^ 2) := rfl

/-- Nonnegativity of `c2Rep`. -/
theorem c2Rep_nonneg (m : ℕ) (M D υ : ℝ) : 0 ≤ c2Rep m M D υ := by
  rw [c2Rep_def]; positivity

end ErrorAndConstants

/-! ### Uniform Bounds on $A_1^k$ and $A_2^k$ -/

section TermBounds

private lemma abs_ite_one_zero_le_one (P : Prop) :
    |@ite ℝ P (Classical.propDecidable _) 1 0| ≤ 1 := by
  by_cases h : P
  · rw [ite_eq_left h, abs_one]
  · rw [ite_eq_right h, abs_zero]; exact zero_le_one

private lemma abs_ite_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Prop) (u v : E) {B₁ B₂ : ℝ} (hu : ‖u‖ ≤ B₁) (hv : ‖v‖ ≤ B₂) (hB₁ : 0 ≤ B₁) :
    |(@ite ℝ P (Classical.propDecidable _) 1 0) * ⟪u, v⟫_ℝ| ≤ B₁ * B₂ := by
  rw [abs_mul]
  have h1 : |@ite ℝ P (Classical.propDecidable _) 1 0| ≤ 1 := abs_ite_one_zero_le_one P
  have h2 : |⟪u, v⟫_ℝ| ≤ B₁ * B₂ :=
    (abs_real_inner_le_norm u v).trans (mul_le_mul hu hv (norm_nonneg _) hB₁)
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

/-- Pointwise bound `|a1Term ...| ≤ 2 * (n + 1) * D * M` on `productSet C × Λ`. -/
theorem abs_a1Term_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θ θStar : PrimalVec n d} (hθ : θ ∈ productSet C) (hθStar : θStar ∈ productSet C)
    {lam lamStar : DualVec m} (hlam : lam ∈ Λ) (hlamStar : lamStar ∈ Λ)
    (actP : Fin n → Prop) (actD : Prop) :
    |a1Term υ gradf gradg g θStar lamStar actP actD θ lam| ≤ 2 * (n + 1) * D * M := by
  have hD : 0 ≤ D := hA1.1.le
  have hθ_bd : ∀ i, ‖θ i - θStar i‖ ≤ D := fun i ↦
    (PiLp.norm_apply_le (θ - θStar) i).trans (hA1.2.2.1 θ hθ θStar hθStar)
  have hlam_bd : ‖lam - lamStar‖ ≤ D := hA1.2.2.2.1 lam hlam lamStar hlamStar
  have hpr_grad : ∀ i, ‖gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i‖ ≤
      2 * M := fun i ↦ by
    have h1 := norm_gradPrimalL_le hA1 h_unbiased hθ hlam i
    have h2 := norm_gradPrimalL_le hA1 h_unbiased hθStar hlamStar i
    exact (norm_sub_le _ _).trans (by linarith)
  have hdu_grad : ‖-gradDualL υ g θ lam + gradDualL υ g θStar lamStar‖ ≤ 2 * M := by
    have h1 := norm_gradDualL_le hA1 hθ hlam
    have h2 := norm_gradDualL_le hA1 hθStar hlamStar
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  rw [a1Term_def]
  refine (abs_add_le _ _).trans ?_
  have hs1 : |∑ i : Fin n, (@ite ℝ (actP i) (Classical.propDecidable _) 1 0) *
      ⟪θ i - θStar i,
        gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ| ≤
      (n : ℝ) * (2 * D * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |(@ite ℝ (actP i) (Classical.propDecidable _) 1 0) *
            ⟪θ i - θStar i,
              gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ|
        ≤ ∑ _i : Fin n, (D * (2 * M)) := Finset.sum_le_sum fun i _ ↦
            abs_ite_mul_inner_le (actP i) _ _ (hθ_bd i) (hpr_grad i) hD
      _ = (n : ℝ) * (2 * D * M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs2 : |(@ite ℝ actD (Classical.propDecidable _) 1 0) *
      ⟪lam - lamStar, -gradDualL υ g θ lam + gradDualL υ g θStar lamStar⟫_ℝ| ≤ 2 * D * M :=
    (abs_ite_mul_inner_le actD _ _ hlam_bd hdu_grad hD).trans_eq (by ring)
  calc |∑ i : Fin n, (@ite ℝ (actP i) (Classical.propDecidable _) 1 0) *
          ⟪θ i - θStar i,
            gradPrimalL gradf gradg θ lam i - gradPrimalL gradf gradg θStar lamStar i⟫_ℝ| +
        |(@ite ℝ actD (Classical.propDecidable _) 1 0) *
          ⟪lam - lamStar, -gradDualL υ g θ lam + gradDualL υ g θStar lamStar⟫_ℝ|
      ≤ (n : ℝ) * (2 * D * M) + 2 * D * M := add_le_add hs1 hs2
    _ = 2 * (n + 1) * D * M := by ring

/-- Pointwise bound `|a1Term + a2Term| ≤ (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D`. -/
theorem abs_a1Term_add_a2Term_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_ne : ∀ r, (C r).Nonempty)
    {Λ : Set (DualVec m)} {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θ : ℕ → PrimalVec n d} (hθ : ∀ t, θ t ∈ productSet C)
    {lam : ℕ → DualVec m} (hlam : ∀ t, lam t ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (actP : ℕ → Fin n → Prop) (actD : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) :
    |a1Term υ gradf gradg g θStar lamStar (actP k) (actD k) (θ k) (lam k) +
        a2Term υ gradf gradg g θStar lamStar actP actD τP τS θ lam k| ≤
      (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D := by
  have hD : 0 ≤ D := hA1.1.le
  rw [a1Term_add_a2Term]
  refine (abs_sub _ _).trans ?_
  have hs1 : |∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
      ⟪(θ k) i - θStar i,
        delayedPrimalGrad gradf gradg θ lam τP τS k i -
          gradPrimalL gradf gradg θStar lamStar i⟫_ℝ| ≤
      (n : ℝ) * (primalGradBound m n M D_Λ + M) * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |(@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
            ⟪(θ k) i - θStar i,
              delayedPrimalGrad gradf gradg θ lam τP τS k i -
                gradPrimalL gradf gradg θStar lamStar i⟫_ℝ|
        ≤ ∑ _i : Fin n, (D * (primalGradBound m n M D_Λ + M)) := Finset.sum_le_sum fun i _ ↦ by
            have hθ_bd : ‖(θ k) i - θStar i‖ ≤ D :=
              (PiLp.norm_apply_le (θ k - θStar) i).trans (hA1.2.2.1 (θ k) (hθ k) θStar hθStar)
            have hg_bd : ‖delayedPrimalGrad gradf gradg θ lam τP τS k i -
                gradPrimalL gradf gradg θStar lamStar i‖ ≤ primalGradBound m n M D_Λ + M := by
              have h1 := norm_delayedPrimalGrad_le hC_ne hΛ_bd hA1 h_unbiased hθ hlam τP τS k i
              have h2 := norm_gradPrimalL_le hA1 h_unbiased hθStar hlamStar i
              exact (norm_sub_le _ _).trans (add_le_add h1 h2)
            exact abs_ite_mul_inner_le (actP k i) _ _ hθ_bd hg_bd hD
      _ = (n : ℝ) * (primalGradBound m n M D_Λ + M) * D := by simp [nsmul_eq_mul]; ring
  have hs2 : |(@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
      ⟪lam k - lamStar, delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar⟫_ℝ| ≤
      2 * M * D := by
    have hlam_bd : ‖lam k - lamStar‖ ≤ D := hA1.2.2.2.1 (lam k) (hlam k) lamStar hlamStar
    have hg_bd : ‖delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar‖ ≤ 2 * M := by
      have h1 := norm_delayedDualGrad_le hA1 hθ hlam τP k
      have h2 := norm_gradDualL_le hA1 hθStar hlamStar
      exact (norm_sub_le _ _).trans (by linarith)
    exact (abs_ite_mul_inner_le (actD k) _ _ hlam_bd hg_bd hD).trans_eq (by ring)
  calc |∑ i : Fin n, (@ite ℝ (actP k i) (Classical.propDecidable _) 1 0) *
          ⟪(θ k) i - θStar i,
            delayedPrimalGrad gradf gradg θ lam τP τS k i -
              gradPrimalL gradf gradg θStar lamStar i⟫_ℝ| +
        |(@ite ℝ (actD k) (Classical.propDecidable _) 1 0) *
          ⟪lam k - lamStar, delayedDualGrad υ g θ lam τP k - gradDualL υ g θStar lamStar⟫_ℝ|
      ≤ (n : ℝ) * (primalGradBound m n M D_Λ + M) * D + 2 * M * D := add_le_add hs1 hs2
    _ = (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D := by ring

/-- Coordinatewise diameter bound `‖x - θStar i‖ ≤ D` from `IsBoundedResourceAlloc`. -/
theorem norm_sub_le_diam_coord {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C i) :
    ‖x - θStar i‖ ≤ D := by
  classical
  let θx : PrimalVec n d := WithLp.toLp 2 (Function.update (WithLp.ofLp θStar) i x)
  have hθx : θx ∈ productSet C := fun r ↦ by
    change Function.update (WithLp.ofLp θStar) i x r ∈ C r
    by_cases hr : r = i
    · subst hr; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hr]; exact hθStar r
  have hdiff : (θx - θStar) i = x - θStar i := by
    change Function.update (WithLp.ofLp θStar) i x i - θStar i = x - θStar i
    rw [Function.update_self]
  rw [← hdiff]
  exact (PiLp.norm_apply_le _ i).trans (hA1.2.2.1 θx hθx θStar hθStar)


end TermBounds

/-! ### Measurability and Integrability Helpers for Expectations -/

section Integrability

private lemma continuous_avgPrimal_local {n d : ℕ} (hn : 0 < n) :
    Continuous (avgPrimal (n := n) (d := d)) :=
  LipschitzWith.continuous (K := 1) fun x y ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (norm_avgPrimal_sub_le_norm hn x y)

/-- Measurability of the piecewise-zero extension of `gradf i` outside `C i`. -/
theorem measurable_gradfExt {n d : ℕ}
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_cl : ∀ i, IsClosed (C i))
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f) (i : Fin n)
    [∀ x, Decidable (x ∈ C i)] :
    Measurable ((C i).piecewise (gradf i) (fun _ ↦ 0)) := by
  have hlip : LipschitzOnWith (Real.toNNReal (L_f i)) (gradf i) (C i) := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal ((hA2 i).2.2.2.1 x hx y hy)).trans_eq ?_
    rw [ENNReal.ofReal_mul (hA2 i).1]
    rfl
  exact hlip.continuousOn.measurable_piecewise continuousOn_const (hC_cl i).measurableSet

private lemma measurable_avg_ext {n d m : ℕ}
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i))
    {D : ℝ} (hC_bd : ∀ θ ∈ productSet C, ∀ θ' ∈ productSet C, ‖θ - θ'‖ ≤ D)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    [∀ x, Decidable (x ∈ avgPrimal '' productSet C)] :
    (∀ j, Measurable ((avgPrimal '' productSet C).piecewise (g j) (fun _ ↦ 0))) ∧
    (∀ j, Measurable ((avgPrimal '' productSet C).piecewise (gradg j) (fun _ ↦ 0))) := by
  have hS_comp : IsCompact (avgPrimal '' productSet C) := by
    let θ₁ : PrimalVec n d := WithLp.toLp 2 (fun i ↦ (hC_ne i).some)
    have hθ₁ : θ₁ ∈ productSet C := fun i ↦ (hC_ne i).some_mem
    have hsub : productSet C ⊆ Metric.closedBall θ₁ D := fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hC_bd θ hθ θ₁ hθ₁
    have hcomp : IsCompact (productSet C) :=
      (isCompact_closedBall θ₁ D).of_isClosed_subset (isClosed_productSet hC_cl) hsub
    exact hcomp.image (continuous_avgPrimal_local hn)
  have hS_meas : MeasurableSet (avgPrimal '' productSet C) := hS_comp.isClosed.measurableSet
  have hS_sub : avgPrimal '' productSet C ⊆ convexHull ℝ (⋃ i : Fin n, C i) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact avgPrimal_mem_convexHull hn hθ
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hcont : ContinuousOn (g j) (avgPrimal '' productSet C) := fun x hx ↦
      ((hA3 j).2.2.1 x (hS_sub hx)).continuousAt.continuousWithinAt
    exact hcont.measurable_piecewise continuousOn_const hS_meas
  · have hlip : LipschitzOnWith (Real.toNNReal (L_g j)) (gradg j) (avgPrimal '' productSet C) :=
        fun x hx y hy ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      refine (ENNReal.ofReal_le_ofReal ((hA3 j).2.2.2 x (hS_sub hx) y (hS_sub hy))).trans_eq ?_
      rw [ENNReal.ofReal_mul (hA3 j).1]
      rfl
    exact hlip.continuousOn.measurable_piecewise continuousOn_const hS_meas

private lemma measurable_delayedIdx_sub {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Measurable[ℱ k] (fun ω ↦ serverBufAvg (θ ω) (τP ω) (k - τS ω k)) ∧
    Measurable[ℱ k] (fun ω ↦ lam ω (k - τS ω k)) := by
  classical
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hsum : ∀ {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
      (f : ℕ → Ω → E), (∀ s ≤ k, Measurable[ℱ k] (f s)) →
      Measurable[ℱ k] (fun ω ↦ f (k - τS ω k) ω) := fun f hf ↦ by
    have heq : (fun ω ↦ f (k - τS ω k) ω) =
        fun ω ↦ ∑ s ∈ Finset.range (k + 1), if k - τS ω k = s then f s ω else 0 := by
      funext ω
      symm
      have hmem : k - τS ω k ∈ Finset.range (k + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k (τS ω k)))
      simpa only [eq_comm, hmem, ite_true] using
        Finset.sum_ite_eq' (Finset.range (k + 1)) (k - τS ω k) (fun s ↦ f s ω)
    rw [heq]
    refine Finset.measurable_sum (m := ℱ k) (Finset.range (k + 1)) fun s hs ↦ ?_
    have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hset : MeasurableSet[ℱ k] {ω | k - τS ω k = s} :=
      (measurable_const.sub (h_filt.2.2.2.2.2.1 k)) (MeasurableSet.singleton s)
    exact Measurable.ite (m := ℱ k) hset (hf s hs_le) measurable_const
  refine ⟨hsum (E := EuclideanSpace ℝ (Fin d)) (fun s ω ↦ serverBufAvg (θ ω) (τP ω) s)
      fun s hs ↦ ?_,
    hsum (E := DualVec m) (fun s ω ↦ lam ω s) fun s hs ↦ ?_⟩
  · exact (measurable_serverBufAvg hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ s).mono
      (ℱ.mono hs) le_rfl
  · exact (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ s).mono
      (ℱ.mono hs) le_rfl

private lemma measurable_primalGradExpr {n d m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (hn : 0 < n) {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i))
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ} (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {D : ℝ} (hC_bd : ∀ θ ∈ productSet C, ∀ θ' ∈ productSet C, ‖θ - θ'‖ ≤ D)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θk : Ω → PrimalVec n d} (hθ_m : Measurable[m0] θk) (hθ_mem : ∀ ω, θk ω ∈ productSet C)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx_m : Measurable[m0] x)
    (hx_mem : ∀ ω, x ω ∈ avgPrimal '' productSet C)
    {mu : Ω → DualVec m} (hmu_m : Measurable[m0] mu) (i : Fin n) :
    Measurable[m0] (fun ω ↦ gradf i ((θk ω) i) + ((n : ℝ)⁻¹) • jacMul gradg (x ω) (mu ω)) := by
  classical
  have hext := measurable_avg_ext hn hC_ne hC_cl hC_bd hA3
  have heq : (fun ω ↦ gradf i ((θk ω) i) + ((n : ℝ)⁻¹) • jacMul gradg (x ω) (mu ω)) =
      fun ω ↦ (C i).piecewise (gradf i) 0 ((θk ω) i) + ((n : ℝ)⁻¹) • ∑ j : Fin m,
        (mu ω) j • (avgPrimal '' productSet C).piecewise (gradg j) 0 (x ω) := by
    funext ω
    rw [jacMul_def, Set.piecewise_eq_of_mem _ _ _ (hθ_mem ω i)]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Set.piecewise_eq_of_mem _ _ _ (hx_mem ω)]
  rw [heq]
  have h1 := (measurable_gradfExt hC_cl hA2 i).comp
    ((PiLp.continuous_apply 2 _ i).measurable.comp hθ_m)
  have h2 := (continuous_const_smul ((n : ℝ)⁻¹)).measurable.comp
    (Finset.measurable_sum (m := m0) Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).measurable.comp hmu_m).smul ((hext.2 j).comp hx_m))
  exact h1.add h2

private lemma measurable_dualGradExpr {n d m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (hn : 0 < n) {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i))
    {D : ℝ} (hC_bd : ∀ θ ∈ productSet C, ∀ θ' ∈ productSet C, ‖θ - θ'‖ ≤ D)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_g : Fin m → ℝ}
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g) (υ : ℝ)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx_m : Measurable[m0] x)
    (hx_mem : ∀ ω, x ω ∈ avgPrimal '' productSet C)
    {mu : Ω → DualVec m} (hmu_m : Measurable[m0] mu) :
    Measurable[m0] (fun ω ↦ gVec g (x ω) - υ • mu ω) := by
  classical
  have hext := measurable_avg_ext hn hC_ne hC_cl hC_bd hA3
  have heq : (fun ω ↦ gVec g (x ω) - υ • mu ω) = fun ω ↦
      WithLp.toLp 2 (fun j ↦ (avgPrimal '' productSet C).piecewise (g j) 0 (x ω)) -
        υ • mu ω := by
    funext ω; rw [gVec_def]; congr 2; funext j
    exact (Set.piecewise_eq_of_mem _ _ _ (hx_mem ω)).symm
  rw [heq]
  exact ((WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
    (@Measurable.of_eval _ _ _ m0 _ _ fun j ↦ (hext.1 j).comp hx_m)).sub
      ((continuous_const_smul υ).measurable.comp hmu_m)

private lemma measurable_gradPrimalL_iter {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Measurable[ℱ k] (fun ω ↦ gradPrimalL gradf gradg (θ ω k) (lam ω k) i) := by
  dsimp only
  simp_rw [gradPrimalL_def]
  have hθ_m := measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hlam_m := measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hθ_mem : ∀ ω, asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) k
  exact measurable_primalGradExpr hn hC_ne hC_cl hA2 hA1.2.2.1 hA3 hθ_m hθ_mem
    ((continuous_avgPrimal_local hn).measurable.comp hθ_m)
    (fun ω ↦ ⟨_, hθ_mem ω, rfl⟩) hlam_m i

private lemma measurable_delayedPrimalGrad_iter {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Measurable[ℱ k] (fun ω ↦ delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i) := by
  dsimp only
  simp_rw [delayedPrimalGrad_def]
  have hθ_m := measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hdel := measurable_delayedIdx_sub hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hθ_mem : ∀ ω t, asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  exact measurable_primalGradExpr hn hC_ne hC_cl hA2 hA1.2.2.1 hA3 hθ_m (fun ω ↦ hθ_mem ω k)
    hdel.1 (fun ω ↦ ⟨_, serverBuf_mem_productSet (hθ_mem ω) (τP ω) (k - τS ω k), rfl⟩)
    hdel.2 i

private lemma measurable_gradDualL_iter {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (γ : ℕ → ℝ) (k : ℕ) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Measurable[ℱ k] (fun ω ↦ gradDualL υ g (θ ω k) (lam ω k)) := by
  dsimp only
  simp_rw [gradDualL_def]
  have hθ_m := measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hlam_m := measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hθ_mem : ∀ ω, asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) k
  exact measurable_dualGradExpr hn hC_ne hC_cl hA1.2.2.1 hA3 υ
    ((continuous_avgPrimal_local hn).measurable.comp hθ_m)
    (fun ω ↦ ⟨_, hθ_mem ω, rfl⟩) hlam_m

private lemma measurable_delayedDualGrad_iter {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (γ : ℕ → ℝ) (k : ℕ) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Measurable[ℱ k] (fun ω ↦ delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k) := by
  dsimp only
  simp_rw [delayedDualGrad_def]
  have hlam_m := measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hbuf_m := measurable_serverBufAvg hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  have hθ_mem : ∀ ω t, asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  exact measurable_dualGradExpr hn hC_ne hC_cl hA1.2.2.1 hA3 υ hbuf_m
    (fun ω ↦ ⟨_, serverBuf_mem_productSet (hθ_mem ω) (τP ω) k, rfl⟩) hlam_m

/-- Integrability of `wError (θ^k) (λ^k) θ⋆ λ⋆` under `IsAsynPDFiltration`, A1, and A3. -/
theorem integrable_wError {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ wError
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)
      θStar lamStar) P := by
  have hθ_m : Measurable (fun ω ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω)
      (activeDual ω) (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) :=
    (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hlam_m : Measurable (fun ω ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω)
      (activeDual ω) (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) :=
    (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hmeas : Measurable (fun ω ↦ wError
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)
      θStar lamStar) := by
    simp_rw [wError_def]
    exact (((hθ_m.sub measurable_const).norm.pow_const 2).add
      ((hlam_m.sub measurable_const).norm.pow_const 2))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * D ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hθ_mem := asynPDPrimal_mem_productSet (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (lam₀ := lam₀ ω) hC_ne hC_cl hC_cv (hθ₀ ω) k
  have hlam_mem := asynPDDual_mem (C := C) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (θ₀ := θ₀ ω) hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω) k
  have hle := wError_le_two_mul_sq
    (hA1.2.2.1 _ hθ_mem θStar hθStar) (hA1.2.2.2.1 _ hlam_mem lamStar hlamStar)
  rw [Real.norm_of_nonneg (wError_nonneg _ _ _ _)]
  exact hle

/-- Integrability of `‖θᵢ^k - θᵢ⋆‖²` under `IsAsynPDFiltration`, A1, and A3. -/
theorem integrable_primalErrSq {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (θStar : PrimalVec n d) (hθStar : θStar ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ ‖(asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) i - θStar i‖ ^ 2) P := by
  have hθ_m : Measurable (fun ω ↦ (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω)
      (activeDual ω) (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      ((measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl)
  refine Integrable.of_bound ((hθ_m.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (D ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hθ_mem := asynPDPrimal_mem_productSet (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (lam₀ := lam₀ ω) hC_ne hC_cl hC_cv (hθ₀ ω) k
  have hbd : ‖(asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) i - θStar i‖ ≤ D :=
    (PiLp.norm_apply_le _ i).trans (hA1.2.2.1 _ hθ_mem θStar hθStar)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hbd 2

/-- Integrability of `‖λ^k - λ⋆‖²` under `IsAsynPDFiltration`, A1, and A3. -/
theorem integrable_dualErrSq {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    (lamStar : DualVec m) (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k - lamStar‖ ^ 2) P := by
  have hlam_m : Measurable (fun ω ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω)
      (activeDual ω) (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) :=
    (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  refine Integrable.of_bound ((hlam_m.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (D ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hlam_mem := asynPDDual_mem (C := C) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (θ₀ := θ₀ ω) hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω) k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA1.2.2.2.1 _ hlam_mem lamStar hlamStar) 2

/-- Integrability of `a1Term` at iteration `k` under `IsAsynPDFiltration`, A1–A3. -/
theorem integrable_a1Term {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ a1Term υ gradf gradg g θStar lamStar
      (activePrimal ω k) (activeDual ω k)
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k)) P := by
  let θ := fun ω ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k
  let lam := fun ω ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k
  have hθ_m : Measurable θ :=
    (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hlam_m : Measurable lam :=
    (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hpr_m : ∀ i : Fin n, Measurable (fun ω ↦ gradPrimalL gradf gradg (θ ω) (lam ω) i) :=
    fun i ↦ (measurable_gradPrimalL_iter hn hC_ne hC_cl hC_cv hA2 hA1 hA3 h_filt hθ₀ γ k i).mono
      (ℱ.le k) le_rfl
  have hdu_m : Measurable (fun ω ↦ gradDualL υ g (θ ω) (lam ω)) :=
    (measurable_gradDualL_iter hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hmeas : Measurable (fun ω ↦ a1Term υ gradf gradg g θStar lamStar
      (activePrimal ω k) (activeDual ω k) (θ ω) (lam ω)) := by
    simp_rw [a1Term_def]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).add ?_
    · have hact : Measurable (fun ω ↦
          @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) :=
        Measurable.ite (ℱ.le k _ (h_filt.2.2.1 k i)) measurable_const measurable_const
      have hsub1 : Measurable (fun ω ↦ (θ ω) i - θStar i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp hθ_m).sub measurable_const
      exact hact.mul
        (continuous_inner.measurable.comp (hsub1.prodMk ((hpr_m i).sub measurable_const)))
    · have hact : Measurable (fun ω ↦
          @ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) :=
        Measurable.ite (ℱ.le k _ (h_filt.2.2.2.1 k)) measurable_const measurable_const
      exact hact.mul (continuous_inner.measurable.comp
        ((hlam_m.sub measurable_const).prodMk (hdu_m.neg.add measurable_const)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * (n + 1) * D * M)
    (ae_of_all _ fun ω ↦ ?_)
  have hθ_mem := asynPDPrimal_mem_productSet (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (lam₀ := lam₀ ω) hC_ne hC_cl hC_cv (hθ₀ ω) k
  have hlam_mem := asynPDDual_mem (C := C) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal ω) (activeDual := activeDual ω)
    (τP := τP ω) (τS := τS ω) (Z := Z ω) (θ₀ := θ₀ ω) hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω) k
  exact abs_a1Term_le hA1 h_filt.2.2.2.2.2.2.2.2.2.2 hθ_mem hθStar hlam_mem hlamStar _ _

/-- Integrability of `a2Term` at iteration `k` under `IsAsynPDFiltration`, A1–A3. -/
theorem integrable_a2Term {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ a2Term υ gradf gradg g θStar lamStar
      (activePrimal ω) (activeDual ω) (τP ω) (τS ω)
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω))
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω)) k) P := by
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hθ_m : Measurable (fun ω ↦ θ ω k) :=
    (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hlam_m : Measurable (fun ω ↦ lam ω k) :=
    (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hdel_pr_m : ∀ i : Fin n,
      Measurable (fun ω ↦ delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i) :=
    fun i ↦
      (measurable_delayedPrimalGrad_iter hn hC_ne hC_cl hC_cv hA2 hA1 hA3 h_filt hθ₀ γ k i).mono
      (ℱ.le k) le_rfl
  have hpr_m : ∀ i : Fin n, Measurable (fun ω ↦ gradPrimalL gradf gradg (θ ω k) (lam ω k) i) :=
    fun i ↦ (measurable_gradPrimalL_iter hn hC_ne hC_cl hC_cv hA2 hA1 hA3 h_filt hθ₀ γ k i).mono
      (ℱ.le k) le_rfl
  have hdel_du_m : Measurable (fun ω ↦ delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k) :=
    (measurable_delayedDualGrad_iter hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono
      (ℱ.le k) le_rfl
  have hdu_m : Measurable (fun ω ↦ gradDualL υ g (θ ω k) (lam ω k)) :=
    (measurable_gradDualL_iter hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hmeas : Measurable (fun ω ↦ a2Term υ gradf gradg g θStar lamStar
      (activePrimal ω) (activeDual ω) (τP ω) (τS ω) (θ ω) (lam ω) k) := by
    simp_rw [a2Term_def]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).add ?_
    · have hact : Measurable (fun ω ↦
          @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) :=
        Measurable.ite (ℱ.le k _ (h_filt.2.2.1 k i)) measurable_const measurable_const
      have hsub1 : Measurable (fun ω ↦ (θ ω k) i - θStar i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp hθ_m).sub measurable_const
      exact hact.mul
        (continuous_inner.measurable.comp (hsub1.prodMk ((hdel_pr_m i).sub (hpr_m i))))
    · have hact : Measurable (fun ω ↦
          @ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) :=
        Measurable.ite (ℱ.le k _ (h_filt.2.2.2.1 k)) measurable_const measurable_const
      exact hact.mul (continuous_inner.measurable.comp
        ((hlam_m.sub measurable_const).prodMk (hdel_du_m.neg.add hdu_m)))
  have hθ_mem : ∀ ω t, θ ω t ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  have hlam_mem : ∀ ω t, lam ω t ∈ Λ := fun ω ↦
    asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv (hlam₀ ω)
  let D_Λ : ℝ := D + ‖lamStar‖
  have hΛ_bd : ∀ mu ∈ Λ, ‖mu‖ ≤ D_Λ := fun mu hmu ↦ by
    calc ‖mu‖ = ‖(mu - lamStar) + lamStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖mu - lamStar‖ + ‖lamStar‖ := norm_add_le _ _
      _ ≤ D + ‖lamStar‖ := add_le_add (hA1.2.2.2.1 mu hmu lamStar hlamStar) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((n * (primalGradBound m n M D_Λ + M) + 2 * M) * D + 2 * (n + 1) * D * M)
    (ae_of_all _ fun ω ↦ ?_)
  have h1 := abs_a1Term_add_a2Term_le hC_ne hΛ_bd hA1 h_filt.2.2.2.2.2.2.2.2.2.2
    (hθ_mem ω) (hlam_mem ω) hθStar hlamStar (activePrimal ω) (activeDual ω) (τP ω) (τS ω) k
  have h2 := abs_a1Term_le hA1 h_filt.2.2.2.2.2.2.2.2.2.2 (hθ_mem ω k) hθStar (hlam_mem ω k)
    hlamStar (activePrimal ω k) (activeDual ω k)
  rw [Real.norm_eq_abs]
  have htri : |a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (θ ω) (lam ω) k| ≤
      |a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k) (θ ω k) (lam ω k) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (θ ω) (lam ω) k| +
      |a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
        (θ ω k) (lam ω k)| := by
    calc |a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) k|
        = |(a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
              (θ ω k) (lam ω k) +
            a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
              (τP ω) (τS ω) (θ ω) (lam ω) k) -
            a1Term υ gradf gradg g θStar lamStar (activePrimal ω k) (activeDual ω k)
              (θ ω k) (lam ω k)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  exact htri.trans (add_le_add h1 h2)

/-- Integrability of the active delayed primal inner product at iteration `k`. -/
theorem integrable_primal_delayed_inner {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Integrable (fun ω ↦ (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
      ⟪(θ ω k) i - θStar i,
        delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
          gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) P := by
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hθ_m : Measurable (fun ω ↦ θ ω k) :=
    (measurable_asynPDPrimal hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hdel_pr_m : Measurable (fun ω ↦
      delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i) :=
    (measurable_delayedPrimalGrad_iter hn hC_ne hC_cl hC_cv hA2 hA1 hA3 h_filt hθ₀ γ k i).mono
      (ℱ.le k) le_rfl
  have hact : Measurable (fun ω ↦
      @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) :=
    Measurable.ite (ℱ.le k _ (h_filt.2.2.1 k i)) measurable_const measurable_const
  have hsub1 : Measurable (fun ω ↦ (θ ω k) i - θStar i) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hθ_m).sub measurable_const
  have hmeas : Measurable (fun ω ↦ (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) 1 0) *
      ⟪(θ ω k) i - θStar i,
        delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
          gradPrimalL gradf gradg θStar lamStar i⟫_ℝ) :=
    hact.mul (continuous_inner.measurable.comp (hsub1.prodMk (hdel_pr_m.sub measurable_const)))
  let D_Λ : ℝ := D + ‖lamStar‖
  have hΛ_bd : ∀ mu ∈ Λ, ‖mu‖ ≤ D_Λ := fun mu hmu ↦ by
    calc ‖mu‖ = ‖(mu - lamStar) + lamStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖mu - lamStar‖ + ‖lamStar‖ := norm_add_le _ _
      _ ≤ D + ‖lamStar‖ := add_le_add (hA1.2.2.2.1 mu hmu lamStar hlamStar) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (D * (primalGradBound m n M D_Λ + M)) (ae_of_all _ fun ω ↦ ?_)
  have hθ_mem : ∀ t, θ ω t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  have hlam_mem : ∀ t, lam ω t ∈ Λ := asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv (hlam₀ ω)
  have hθ_bd : ‖(θ ω k) i - θStar i‖ ≤ D :=
    (PiLp.norm_apply_le (θ ω k - θStar) i).trans (hA1.2.2.1 _ (hθ_mem k) θStar hθStar)
  have hg_bd : ‖delayedPrimalGrad gradf gradg (θ ω) (lam ω) (τP ω) (τS ω) k i -
      gradPrimalL gradf gradg θStar lamStar i‖ ≤ primalGradBound m n M D_Λ + M := by
    have h1 := norm_delayedPrimalGrad_le hC_ne hΛ_bd hA1 h_filt.2.2.2.2.2.2.2.2.2.2
      hθ_mem hlam_mem (τP ω) (τS ω) k i
    have h2 := norm_gradPrimalL_le hA1 h_filt.2.2.2.2.2.2.2.2.2.2 hθStar hlamStar i
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [Real.norm_eq_abs]
  exact abs_ite_mul_inner_le (activePrimal ω k i) _ _ hθ_bd hg_bd hA1.1.le

/-- Integrability of the active delayed dual inner product at iteration `k`. -/
theorem integrable_dual_delayed_inner {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    (γ : ℕ → ℝ) (k : ℕ) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    Integrable (fun ω ↦ (@ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) *
      ⟪lam ω k - lamStar,
        delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k - gradDualL υ g θStar lamStar⟫_ℝ) P := by
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hlam_m : Measurable (fun ω ↦ lam ω k) :=
    (measurable_asynPDDual hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono (ℱ.le k) le_rfl
  have hdel_du_m : Measurable (fun ω ↦ delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k) :=
    (measurable_delayedDualGrad_iter hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).mono
      (ℱ.le k) le_rfl
  have hact : Measurable (fun ω ↦
      @ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) :=
    Measurable.ite (ℱ.le k _ (h_filt.2.2.2.1 k)) measurable_const measurable_const
  have hmeas : Measurable (fun ω ↦ (@ite ℝ (activeDual ω k) (Classical.propDecidable _) 1 0) *
      ⟪lam ω k - lamStar,
        delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k - gradDualL υ g θStar lamStar⟫_ℝ) :=
    hact.mul (continuous_inner.measurable.comp
      ((hlam_m.sub measurable_const).prodMk (hdel_du_m.sub measurable_const)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (D * (2 * M)) (ae_of_all _ fun ω ↦ ?_)
  have hθ_mem : ∀ t, θ ω t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  have hlam_mem : ∀ t, lam ω t ∈ Λ := asynPDDual_mem hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω)
  have hlam_bd : ‖lam ω k - lamStar‖ ≤ D := hA1.2.2.2.1 _ (hlam_mem k) lamStar hlamStar
  have hg_bd : ‖delayedDualGrad υ g (θ ω) (lam ω) (τP ω) k - gradDualL υ g θStar lamStar‖ ≤
      2 * M := by
    have h1 := norm_delayedDualGrad_le hA1 hθ_mem hlam_mem (τP ω) k
    have h2 := norm_gradDualL_le hA1 hθStar hlamStar
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Real.norm_eq_abs]
  exact abs_ite_mul_inner_le (activeDual ω k) _ _ hlam_bd hg_bd hA1.1.le

end Integrability


end Papers.arxiv_2509_01172
