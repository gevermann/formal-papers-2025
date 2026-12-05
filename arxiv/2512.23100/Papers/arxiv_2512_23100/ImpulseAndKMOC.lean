module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23100.ScatteringAndLimits

import Mathlib.Tactic.FieldSimp

/-!
# Impulse Operators and KMOC Superclassical Cancellation

Formalization of classical, quantum, and operator impulse operators (`\Sec{IMPULSE}`), their
third-order nested-bracket expansions, trace expectation transfer, classical limits, and the
KMOC impulse identity with all-orders superclassical cancellation and order-2 pole obstructions
(`\eqref{kmoc}`) from Joon-Hwi Kim, *Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`),
under standard Lean axioms.

## Main declarations

- `classicalImpulse`, `quantumImpulse`, `opImpulse`
- `coeff_le_three_classicalImpulse_C`, `coeff_le_three_quantumImpulse_C`
- `liftedTrace_coeff_scatteringStarFlow_mul_impulse`, `map_quantize_quantumImpulse`,
  `map_evalZero_quantumImpulse`
- `kmocTStar`, `kmocTDagStar`, `kmocBracket`, `kmocQuadratic`
- `kmocTDagStar_sub_kmocTStar`, `kmoc_quantumImpulse_identity`,
  `kmoc_superclassical_cancellation`
- `not_isRegularAtZero_coeff_two_kmocTStar`, `not_isRegularAtZero_coeff_two_kmoc_terms`
-/

public section

namespace Papers.arxiv_2512_23100

private theorem algebraMap_rat_eq_map {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B]
    [Algebra R B] [Algebra ℚ B] (q : ℚ) :
    algebraMap R B (algebraMap ℚ R q) = algebraMap ℚ B q :=
  DFunLike.congr_fun
    (RingHom.ext_rat ((algebraMap R B).comp (algebraMap ℚ R)) (algebraMap ℚ B)) q

private theorem coeff_le_three_expSeriesDeriv_neg_C {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd : d 0 = 0)
    (brac : A → A → A) (g : ℕ → A) (hneg : ∀ m a, (d m : Module.End R A) a = brac a (g m))
    (f : A) :
    PowerSeries.coeff 1 (expSeriesDeriv d hd (PowerSeries.C f) - PowerSeries.C f) = brac f (g 1) ∧
      PowerSeries.coeff 2 (expSeriesDeriv d hd (PowerSeries.C f) - PowerSeries.C f) =
        brac f (g 2) + algebraMap ℚ R (2 : ℚ)⁻¹ • brac (brac f (g 1)) (g 1) ∧
      PowerSeries.coeff 3 (expSeriesDeriv d hd (PowerSeries.C f) - PowerSeries.C f) =
        brac f (g 3) + algebraMap ℚ R (2 : ℚ)⁻¹ •
          (brac (brac f (g 2)) (g 1) + brac (brac f (g 1)) (g 2)) +
        algebraMap ℚ R (6 : ℚ)⁻¹ • brac (brac (brac f (g 1)) (g 1)) (g 1) := by
  have hc1 : PowerSeries.coeff 1 (PowerSeries.C f) = 0 := by simp
  have hc2 : PowerSeries.coeff 2 (PowerSeries.C f) = 0 := by simp
  have hc3 : PowerSeries.coeff 3 (PowerSeries.C f) = 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, coeff_one_expSeriesDeriv_C, hc1, sub_zero, hneg]
  · rw [map_sub, coeff_two_expSeriesDeriv_C, hc2, sub_zero, hneg, hneg, hneg]
  · rw [map_sub, coeff_three_expSeriesDeriv_C, hc3, sub_zero]; simp only [hneg]

section ImpulseAndKMOC

variable {R P Ops : Type*} [CommRing R] [CommRing P] [Algebra R P]
  (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] [Ring Ops] [Algebra R Ops]

/-- Classical impulse operator `Δ = (S^{-1})^* - id` (`\eqref{impulse}`). -/
noncomputable def classicalImpulse [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (χ : PowerSeries P) (hχ : PowerSeries.constantCoeff χ = 0) :
    PowerSeries P →ₗ[R] PowerSeries P := (classicalFlow hB χ hχ).symm.toLinearMap - LinearMap.id
/-- Quantum impulse operator `Δ^⋆ = (S^⋆)⁻¹ - id` (`\eqref{impulse.qu}`). -/
noncomputable def quantumImpulse [Algebra ℚ R] (κ : R) (χstar : PowerSeries (FormalStarSeries c))
    (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries (FormalStarSeries c) →ₗ[R] PowerSeries (FormalStarSeries c) :=
  (fuzzyFlow c κ χstar hχ).symm.toLinearMap - LinearMap.id
/-- Operator impulse `Ad_{Ŝ⁻¹} - id` (`\eqref{limitDel}`). -/
noncomputable def opImpulse [Algebra ℚ R] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χop : PowerSeries Ops) (hχ : PowerSeries.constantCoeff χop = 0) :
    PowerSeries Ops →ₗ[R] PowerSeries Ops := (opAdFlow Q κ χop hχ).symm.toLinearMap - LinearMap.id

@[simp, grind =] theorem classicalImpulse_apply [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (χ : PowerSeries P) (hχ : PowerSeries.constantCoeff χ = 0)
    (p : PowerSeries P) : classicalImpulse hB χ hχ p = (classicalFlow hB χ hχ).symm p - p := by rfl
@[simp, grind =] theorem quantumImpulse_apply [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    quantumImpulse c κ χstar hχ ψ = (fuzzyFlow c κ χstar hχ).symm ψ - ψ := by rfl
@[simp, grind =] theorem opImpulse_apply [Algebra ℚ R] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χop : PowerSeries Ops) (hχ : PowerSeries.constantCoeff χop = 0) (p : PowerSeries Ops) :
    opImpulse c Q κ χop hχ p = (opAdFlow Q κ χop hχ).symm p - p := by rfl

/-- Nested-bracket expansion `\eqref{Del}` through order 3 for `classicalImpulse`. -/
theorem coeff_le_three_classicalImpulse_C [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (χ : PowerSeries P) (hχ : PowerSeries.constantCoeff χ = 0) (f : P) :
    PowerSeries.coeff 1 (classicalImpulse hB χ hχ (PowerSeries.C f)) = B f (PowerSeries.coeff 1 χ) ∧
      PowerSeries.coeff 2 (classicalImpulse hB χ hχ (PowerSeries.C f)) =
        B f (PowerSeries.coeff 2 χ) +
        algebraMap ℚ R (2 : ℚ)⁻¹ • B (B f (PowerSeries.coeff 1 χ)) (PowerSeries.coeff 1 χ) ∧
      PowerSeries.coeff 3 (classicalImpulse hB χ hχ (PowerSeries.C f)) =
        B f (PowerSeries.coeff 3 χ) +
        algebraMap ℚ R (2 : ℚ)⁻¹ • (B (B f (PowerSeries.coeff 2 χ)) (PowerSeries.coeff 1 χ) +
          B (B f (PowerSeries.coeff 1 χ)) (PowerSeries.coeff 2 χ)) +
        algebraMap ℚ R (6 : ℚ)⁻¹ •
          B (B (B f (PowerSeries.coeff 1 χ)) (PowerSeries.coeff 1 χ)) (PowerSeries.coeff 1 χ) := by
  rw [classicalImpulse_apply, classicalFlow_symm, classicalFlow_def]
  exact coeff_le_three_expSeriesDeriv_neg_C _ _ (fun a b ↦ B a b) (fun m ↦ PowerSeries.coeff m χ)
    (fun m g ↦ by rw [hamDerivSeq_apply, map_neg, map_neg, LinearMap.neg_apply, hB.skew g]) f

/-- Nested-bracket expansion `\eqref{Del.qu}` through order 3 for `quantumImpulse`. -/
theorem coeff_le_three_quantumImpulse_C [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (f : FormalStarSeries c) :
    let brac := FormalStarSeries.deformedPoissonBracket c κ
    PowerSeries.coeff 1 (quantumImpulse c κ χstar hχ (PowerSeries.C f)) =
        brac f (PowerSeries.coeff 1 χstar) ∧
      PowerSeries.coeff 2 (quantumImpulse c κ χstar hχ (PowerSeries.C f)) =
        brac f (PowerSeries.coeff 2 χstar) + algebraMap ℚ R (2 : ℚ)⁻¹ •
          brac (brac f (PowerSeries.coeff 1 χstar)) (PowerSeries.coeff 1 χstar) ∧
      PowerSeries.coeff 3 (quantumImpulse c κ χstar hχ (PowerSeries.C f)) =
        brac f (PowerSeries.coeff 3 χstar) + algebraMap ℚ R (2 : ℚ)⁻¹ •
          (brac (brac f (PowerSeries.coeff 2 χstar)) (PowerSeries.coeff 1 χstar) +
            brac (brac f (PowerSeries.coeff 1 χstar)) (PowerSeries.coeff 2 χstar)) +
        algebraMap ℚ R (6 : ℚ)⁻¹ • brac (brac (brac f (PowerSeries.coeff 1 χstar))
          (PowerSeries.coeff 1 χstar)) (PowerSeries.coeff 1 χstar) := by
  intro brac; rw [quantumImpulse_apply, fuzzyFlow_symm, fuzzyFlow_def]
  exact coeff_le_three_expSeriesDeriv_neg_C _ _ (fun a b ↦ brac a b)
    (fun m ↦ PowerSeries.coeff m χstar)
    (fun m g ↦ by rw [deformedHamDerivSeq_apply, deformedHamVecField_apply c κ, map_neg, map_neg,
      LinearMap.neg_apply, FormalStarSeries.deformedPoissonBracket_skew κ g]) f

/-- Trace expectation transfer `\eqref{smeared.a}`: `∫ (S^⋆ ρ) ⋆ f = ∫ ρ ⋆ (f + Δ^⋆[f])`. -/
theorem liftedTrace_coeff_scatteringStarFlow_mul_impulse [Algebra ℚ R] {τ₀ : P →ₗ[R] R}
    (hτ : ∀ f g : FormalStarSeries c, liftedTrace c τ₀ (f * g) = liftedTrace c τ₀ (g * f))
    (κ : R) (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ρ f : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    liftedTrace c τ₀ (PowerSeries.coeff n (scatteringStarFlow c κ χstar hχ ρ * f)) =
      liftedTrace c τ₀ (PowerSeries.coeff n (ρ * (f + quantumImpulse c κ χstar hχ f))) := by
  rw [scatteringStarFlow_def, show f + quantumImpulse c κ χstar hχ f =
    (fuzzyFlow c κ χstar hχ).symm f by rw [quantumImpulse_apply]; abel]
  exact liftedTrace_coeff_fuzzyFlow_mul c hτ κ χstar hχ ρ f n

/-- Intertwining `\eqref{limitDel.a}`: `Q ∘ Δ^⋆ = (Ad_{Ŝ⁻¹} - id) ∘ Q`. -/
theorem map_quantize_quantumImpulse [Algebra ℚ R] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* Ops) (quantumImpulse c κ χstar hχ ψ) =
      opImpulse c Q κ (eikonalOp c Q χstar) (constantCoeff_eikonalOp c Q hχ)
        (PowerSeries.map (Q : FormalStarSeries c →+* Ops) ψ) := by
  rw [quantumImpulse_apply, opImpulse_apply, map_sub]; congr 1
  symm; rw [AlgEquiv.symm_apply_eq]
  have hop : ∀ χ₁ (h₁ : PowerSeries.constantCoeff χ₁ = 0) χ₂ (h₂ : PowerSeries.constantCoeff χ₂ =
    0),
      χ₁ = χ₂ → opAdFlow Q κ χ₁ h₁ = opAdFlow Q κ χ₂ h₂ := fun _ _ _ _ h ↦ by cases h; rfl
  rw [hop (eikonalOp c Q χstar) (constantCoeff_eikonalOp c Q hχ)
      (PowerSeries.map (Q : FormalStarSeries c →+* Ops) χstar)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        RingHom.coe_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hχ, map_zero])
      (eikonalOp_def c Q χstar),
    ← map_quantize_fuzzyFlow Q κ χstar hχ, AlgEquiv.apply_symm_apply]

/-- Classical limit `\eqref{limitDel.b}`: `lim_{ħ→0} Δ^⋆[ψ] = Δ[lim_{ħ→0} ψ]`. -/
theorem map_evalZero_quantumImpulse [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)
        (quantumImpulse c κ χstar hχ ψ) =
      classicalImpulse (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        (eikonalCl c χstar) (constantCoeff_eikonalCl c hχ)
        (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) ψ) := by
  rw [quantumImpulse_apply, classicalImpulse_apply, map_sub, fuzzyFlow_symm, classicalFlow_symm]
  have h1 := map_evalZero_fuzzyFlow c κ (-χstar) (by rw [map_neg, hχ, neg_zero]) ψ
  have hc : ∀ χ₁ (h₁ : PowerSeries.constantCoeff χ₁ = 0) χ₂ (h₂ : PowerSeries.constantCoeff χ₂ = 0),
      χ₁ = χ₂ → classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) χ₁ h₁ =
      classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) χ₂ h₂ :=
    fun _ _ _ _ h ↦ by cases h; rfl
  rw [hc _ _ (-eikonalCl c χstar)
      (by rw [map_neg, neg_eq_zero]; exact constantCoeff_eikonalCl c hχ)
      (by rw [map_neg, eikonalCl_def])] at h1
  exact congrArg (· - _) h1

/-- Coupling-Planck prefactor `κ ħ⁻¹` in `FormalLaurentStar c`. -/
noncomputable def kmocScale (κ : R) : FormalLaurentStar c :=
  algebraMap R (FormalLaurentStar c) κ * invFormalParam
theorem kmocScale_def (κ : R) :
    kmocScale c κ = algebraMap R (FormalLaurentStar c) κ * invFormalParam := by rfl

/-- Inverse coupling-Planck factor `κ⁻¹ ħ` in `FormalLaurentStar c`. -/
noncomputable def kmocScaleInv {κ : R} (hκ : IsUnit κ) : FormalLaurentStar c :=
  algebraMap R (FormalLaurentStar c) (hκ.unit⁻¹ : Rˣ) * ofRegular (FormalStarSeries.formalParam c)
theorem kmocScaleInv_def {κ : R} (hκ : IsUnit κ) : kmocScaleInv c hκ =
    algebraMap R (FormalLaurentStar c) (hκ.unit⁻¹ : Rˣ) *
      ofRegular (FormalStarSeries.formalParam c) := by rfl

/-- Right inverse identity `(κ ħ⁻¹) * (κ⁻¹ ħ) = 1` in `FormalLaurentStar c`. -/
theorem kmocScale_mul_inv {κ : R} (hκ : IsUnit κ) : kmocScale c κ * kmocScaleInv c hκ = 1 := by
  rw [kmocScale_def, kmocScaleInv_def, mul_assoc, ← mul_assoc invFormalParam,
    (commute_invFormalParam _).eq, mul_assoc, invFormalParam_mul_ofRegular_formalParam, mul_one,
    ← map_mul, hκ.mul_val_inv, map_one]

/-- Left inverse identity `(κ⁻¹ ħ) * (κ ħ⁻¹) = 1` in `FormalLaurentStar c`. -/
theorem kmocScale_inv_mul {κ : R} (hκ : IsUnit κ) : kmocScaleInv c hκ * kmocScale c κ = 1 := by
  rw [kmocScale_def, kmocScaleInv_def, (Algebra.commute_algebraMap_left κ invFormalParam).eq,
    mul_assoc, ← mul_assoc (ofRegular _), ofRegular_formalParam_mul_invFormalParam, one_mul,
    ← map_mul, hκ.val_inv_mul, map_one]

private theorem commute_kmocScale (κ : R) (z : FormalLaurentStar c) : Commute (kmocScale c κ) z :=
  Commute.mul_left (Algebra.commute_algebraMap_left κ z) (commute_invFormalParam z)
private theorem commute_C_kmocScale (κ : R) (p : PowerSeries (FormalLaurentStar c)) :
    Commute (PowerSeries.C (kmocScale c κ)) p := by
  ext n; simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, (commute_kmocScale c κ _).eq]

/-- KMOC `T`-matrix `Q⁻¹(T̂) = κ⁻¹ ħ (1 - Q⁻¹(Ŝ))` (`\eqref{kmoc}`). -/
noncomputable def kmocTStar [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) : PowerSeries (FormalLaurentStar c) :=
  PowerSeries.C (kmocScaleInv c hκ) * (1 - scatteringStarExp c κ χstar)
/-- KMOC adjoint `T`-matrix `Q⁻¹(T̂†) = κ⁻¹ ħ (Q⁻¹(Ŝ⁻¹) - 1)` (`\eqref{kmoc}`). -/
noncomputable def kmocTDagStar [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) : PowerSeries (FormalLaurentStar c) :=
  PowerSeries.C (kmocScaleInv c hκ) * (PowerSeries.formalExp (-scaledEikonal c κ χstar) - 1)
/-- KMOC commutator term `{Q⁻¹(T̂), p}^⋆`. -/
noncomputable def kmocBracket [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) (p : PowerSeries (FormalLaurentStar c)) :
    PowerSeries (FormalLaurentStar c) :=
  PowerSeries.C (kmocScale c κ) * (kmocTStar c hκ χstar * p - p * kmocTStar c hκ χstar)
/-- KMOC quadratic term `(κ ħ⁻¹) Q⁻¹(T̂†) ⋆ {Q⁻¹(T̂), p}^⋆`. -/
noncomputable def kmocQuadratic [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) (p : PowerSeries (FormalLaurentStar c)) :
    PowerSeries (FormalLaurentStar c) :=
  PowerSeries.C (kmocScale c κ) * (kmocTDagStar c hκ χstar * kmocBracket c hκ χstar p)

/-- Defining KMOC relation `Q⁻¹(Ŝ) = 1 - (κ ħ⁻¹) Q⁻¹(T̂)` (`\eqref{kmoc}`). -/
theorem scatteringStarExp_eq_one_sub_kmocTStar [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) :
    scatteringStarExp c κ χstar = 1 - PowerSeries.C (kmocScale c κ) * kmocTStar c hκ χstar := by
  rw [kmocTStar, ← mul_assoc, ← map_mul, kmocScale_mul_inv c hκ, map_one, one_mul]; abel

private theorem kmocBracket_eq_comm [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    (χstar : PowerSeries (FormalStarSeries c)) (p : PowerSeries (FormalLaurentStar c)) :
    kmocBracket c hκ χstar p =
      p * scatteringStarExp c κ χstar - scatteringStarExp c κ χstar * p := by
  have hAT : PowerSeries.C (kmocScale c κ) * kmocTStar c hκ χstar =
    1 - scatteringStarExp c κ χstar := by
    rw [scatteringStarExp_eq_one_sub_kmocTStar c hκ χstar]; abel
  rw [kmocBracket, mul_sub, ← mul_assoc, ← mul_assoc _ p, (commute_C_kmocScale c κ p).eq,
    mul_assoc p, hAT]; noncomm_ring

/-- Unitarity optical-theorem identity `T̂† - T̂ = (κ ħ⁻¹) T̂† T̂`. -/
theorem kmocTDagStar_sub_kmocTStar [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0) :
    kmocTDagStar c hκ χstar - kmocTStar c hκ χstar =
      PowerSeries.C (kmocScale c κ) * kmocTDagStar c hκ χstar * kmocTStar c hκ χstar := by
  have hAT : PowerSeries.C (kmocScale c κ) * kmocTStar c hκ χstar =
    1 - scatteringStarExp c κ χstar := by
    rw [scatteringStarExp_eq_one_sub_kmocTStar c hκ χstar]; abel
  have hAD : PowerSeries.C (kmocScale c κ) * kmocTDagStar c hκ χstar =
      PowerSeries.formalExp (-scaledEikonal c κ χstar) - 1 := by
    rw [kmocTDagStar, ← mul_assoc, ← map_mul, kmocScale_mul_inv c hκ, map_one, one_mul]
  have hL : PowerSeries.C (kmocScale c κ) * (kmocTDagStar c hκ χstar - kmocTStar c hκ χstar) =
      PowerSeries.C (kmocScale c κ) *
        (PowerSeries.C (kmocScale c κ) * kmocTDagStar c hκ χstar * kmocTStar c hκ χstar) := by
    rw [mul_sub, hAD, hAT, (commute_C_kmocScale c κ _).eq,
      mul_assoc ((-scaledEikonal c κ χstar).formalExp - 1),
      (commute_C_kmocScale c κ (kmocTStar c hκ χstar)).symm.eq, hAT, sub_mul, mul_sub, mul_sub,
      one_mul, one_mul, mul_one, scatteringStarExp_def,
      PowerSeries.formalExp_neg_mul (constantCoeff_scaledEikonal_of_eq_zero κ hχ)]
  simpa only [← mul_assoc, ← map_mul, kmocScale_inv_mul c hκ, map_one, one_mul] using
    congrArg (PowerSeries.C (kmocScaleInv c hκ) * ·) hL

/-- Exact KMOC impulse identity `\eqref{kmoc}`. -/
theorem kmoc_quantumImpulse_identity [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        (quantumImpulse c κ χstar hχ ψ) =
      kmocBracket c hκ χstar
          (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) ψ) +
        kmocQuadratic c hκ χstar
          (PowerSeries.map (ofRegular (c :=
            c) : FormalStarSeries c →+* FormalLaurentStar c) ψ) := by
  let p := PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) ψ
  have hSinv : PowerSeries.formalExp (-scaledEikonal c κ χstar) * p * scatteringStarExp c κ χstar =
      PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        ((fuzzyFlow c κ χstar hχ).symm ψ) := by
    have hc := formalExp_scaledEikonal_conj κ (-χstar) (by rw [map_neg, hχ, neg_zero]) ψ
    rw [show scaledEikonal c κ (-χstar) = -scaledEikonal c κ χstar by
      rw [scaledEikonal_def, scaledEikonal_def, map_neg, mul_neg], neg_neg,
      ← scatteringStarExp_def] at hc
    rw [fuzzyFlow_symm]; exact hc
  have hAD : PowerSeries.C (kmocScale c κ) * kmocTDagStar c hκ χstar =
      PowerSeries.formalExp (-scaledEikonal c κ χstar) - 1 := by
    rw [kmocTDagStar, ← mul_assoc, ← map_mul, kmocScale_mul_inv c hκ, map_one, one_mul]
  rw [quantumImpulse_apply, map_sub, ← hSinv, kmocQuadratic, ← mul_assoc, hAD,
    kmocBracket_eq_comm c hκ χstar p]
  have hneg := PowerSeries.formalExp_neg_mul (constantCoeff_scaledEikonal_of_eq_zero κ hχ)
  rw [← scatteringStarExp_def] at hneg
  calc PowerSeries.formalExp (-scaledEikonal c κ χstar) * p * scatteringStarExp c κ χstar - p
      = PowerSeries.formalExp (-scaledEikonal c κ χstar) * (p * scatteringStarExp c κ χstar) -
        (PowerSeries.formalExp (-scaledEikonal c κ χstar) * scatteringStarExp c κ χstar) * p := by
        rw [hneg, one_mul, mul_assoc]
    _ = (p * scatteringStarExp c κ χstar - scatteringStarExp c κ χstar * p) +
        (PowerSeries.formalExp (-scaledEikonal c κ χstar) - 1) *
          (p * scatteringStarExp c κ χstar - scatteringStarExp c κ χstar * p) := by noncomm_ring

/-- All-orders KMOC superclassical cancellation: `kmocBracket + kmocQuadratic` is regular. -/
theorem kmoc_superclassical_cancellation [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    IsRegularAtZero (PowerSeries.coeff n (kmocBracket c hκ χstar
        (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c) ψ) +
      kmocQuadratic c hκ χstar
        (PowerSeries.map (ofRegular (c :=
          c) : FormalStarSeries c →+* FormalLaurentStar c) ψ))) := by
  rw [← kmoc_quantumImpulse_identity c hκ hχ ψ, PowerSeries.coeff_map, RingHom.coe_coe]
  exact isRegularAtZero_ofRegular _

private theorem coeff_two_scatteringStarExp [Algebra ℚ R] (κ : R)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries.coeff 2 (scatteringStarExp c κ χstar) =
      kmocScale c κ * ofRegular (PowerSeries.coeff 2 χstar) + algebraMap ℚ R (2 : ℚ)⁻¹ •
        (kmocScale c κ ^ 2 * ofRegular (PowerSeries.coeff 1 χstar ^ 2)) := by
  rw [scatteringStarExp_def, PowerSeries.coeff_formalExp, show Finset.range 3 = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hsq : PowerSeries.coeff 2 (scaledEikonal c κ χstar ^ 2) =
      kmocScale c κ ^ 2 * ofRegular (PowerSeries.coeff 1 χstar ^ 2) := by
    rw [pow_two, PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by
      decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; dsimp only
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_scaledEikonal_of_eq_zero κ hχ,
      zero_mul, mul_zero, add_zero, zero_add, coeff_scaledEikonal, ← kmocScale_def, pow_two,
      pow_two, map_mul, mul_assoc (kmocScale c κ), ← mul_assoc (ofRegular _),
      (commute_kmocScale c κ _).symm.eq, mul_assoc (kmocScale c κ), ← mul_assoc (kmocScale c κ)]
  rw [pow_zero, pow_one, show PowerSeries.coeff 2 (1 : PowerSeries (FormalLaurentStar c)) = 0 by
      simp, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
    coeff_scaledEikonal, hsq, ← kmocScale_def, show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat,
    ← algebraMap_rat_eq_map (R := R), ← Algebra.smul_def, add_comm]

/-- Order-2 superclassical pole of `Q⁻¹(T̂)` (`\eqref{kmoc}`). -/
theorem not_isRegularAtZero_coeff_two_kmocTStar [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0)
    (hne : (PowerSeries.coeff 1 χstar).coeff 0 ^ 2 ≠ 0) :
    ¬ IsRegularAtZero (PowerSeries.coeff 2 (kmocTStar c hκ χstar)) := by
  have hT2 : PowerSeries.coeff 2 (kmocTStar c hκ χstar) =
      FormalLaurentStar.mk (1, -(FormalStarSeries.formalParam c * PowerSeries.coeff 2 χstar) -
        (algebraMap ℚ R (2 : ℚ)⁻¹ * κ) • (PowerSeries.coeff 1 χstar ^ 2)) := by
    rw [kmocTStar, PowerSeries.coeff_C_mul, map_sub,
      show PowerSeries.coeff 2 (1 : PowerSeries (FormalLaurentStar c)) = 0 by simp,
      zero_sub, mul_neg, coeff_two_scatteringStarExp c κ hχ, mul_add, mul_smul_comm, ← mul_assoc,
      kmocScale_inv_mul c hκ, one_mul, pow_two, ← mul_assoc (kmocScaleInv c hκ),
      ← mul_assoc (kmocScaleInv c hκ), kmocScale_inv_mul c hκ, one_mul,
      ← invFormalParam_pow_mul_ofRegular 1, pow_one, map_sub, mul_sub, map_neg, mul_neg, map_mul,
      ← mul_assoc, invFormalParam_mul_ofRegular_formalParam, one_mul, neg_add, sub_eq_add_neg]
    congr 1
    rw [map_smul, kmocScale_def, (Algebra.commute_algebraMap_left κ invFormalParam).eq, mul_assoc,
      ← Algebra.smul_def (R := R) κ, mul_smul_comm, smul_smul, ← mul_smul_comm]
  rw [hT2, not_isRegularAtZero_mk_iff]; refine ⟨0, by decide, fun hz ↦ hne ?_⟩
  simp only [FormalStarSeries.coeff_sub, FormalStarSeries.coeff_neg,
    FormalStarSeries.coeff_zero_mul, FormalStarSeries.coeff_zero_formalParam, zero_mul, neg_zero,
    zero_sub, FormalStarSeries.coeff_smul, neg_eq_zero] at hz
  have hpos := congrArg ((algebraMap ℚ R (2 : ℚ) * (hκ.unit⁻¹ : Rˣ)) • ·) hz
  rw [smul_zero, smul_smul, show (algebraMap ℚ R (2 : ℚ) * (hκ.unit⁻¹ : Rˣ) : R) *
      (algebraMap ℚ R (2 : ℚ)⁻¹ * κ) = 1 by
    calc _ = (algebraMap ℚ R (2 : ℚ) * algebraMap ℚ R (2 : ℚ)⁻¹) * ((hκ.unit⁻¹ : Rˣ) * κ) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one, hκ.val_inv_mul, mul_one],
    one_smul, pow_two, FormalStarSeries.coeff_zero_mul, ← pow_two] at hpos
  exact hpos

/-- Both individual KMOC pieces have order-2 poles whenever `χ₁.coeff 0 * {χ₁.coeff 0, f} ≠ 0`. -/
theorem not_isRegularAtZero_coeff_two_kmoc_terms [Algebra ℚ R] {κ : R} (hκ : IsUnit κ)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0) (f : P)
    (hne : (PowerSeries.coeff 1 χstar).coeff 0 *
      FormalStarSeries.starPoissonBracket c ((PowerSeries.coeff 1 χstar).coeff 0) f ≠ 0) :
    ¬ IsRegularAtZero (PowerSeries.coeff 2 (kmocBracket c hκ χstar
        (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
          (PowerSeries.C (FormalStarSeries.constLinear c f))))) ∧
      ¬ IsRegularAtZero (PowerSeries.coeff 2 (kmocQuadratic c hκ χstar
        (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
          (PowerSeries.C (FormalStarSeries.constLinear c f))))) := by
  let cf := FormalStarSeries.constLinear c f
  let p := PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
    (PowerSeries.C cf)
  have hcomm_fn : ∀ g : FormalStarSeries c,
      kmocScale c κ * (ofRegular g * ofRegular cf - ofRegular cf * ofRegular g) =
        ofRegular (FormalStarSeries.deformedPoissonBracket c κ g cf) := fun g ↦ by
    rw [← map_mul, ← map_mul, ← map_sub, kmocScale_def,
      (Algebra.commute_algebraMap_left κ invFormalParam).eq, mul_assoc, ← Algebra.smul_def,
      ← AlgHom.map_smul_of_tower, ← FormalStarSeries.formalParam_mul_deformedPoissonBracket,
      map_mul, ← mul_assoc, invFormalParam_mul_ofRegular_formalParam, one_mul]
  have hp : p = PowerSeries.C (ofRegular cf) := by simp [p]
  have hbr : ¬ IsRegularAtZero (PowerSeries.coeff 2 (kmocBracket c hκ χstar p)) := by
    have hkm : PowerSeries.coeff 2 (kmocBracket c hκ χstar p) = FormalLaurentStar.mk (1,
        -(FormalStarSeries.formalParam c * FormalStarSeries.deformedPoissonBracket c κ
          (PowerSeries.coeff 2 χstar) cf) - (algebraMap ℚ R (2 : ℚ)⁻¹ * κ) •
            FormalStarSeries.deformedPoissonBracket c κ (PowerSeries.coeff 1 χstar ^ 2) cf) := by
      rw [kmocBracket_eq_comm c hκ χstar p, hp, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_C, coeff_two_scatteringStarExp c κ hχ, mul_add, add_mul,
        ← mul_assoc (ofRegular cf), (commute_kmocScale c κ (ofRegular cf)).symm.eq,
        mul_assoc (kmocScale c κ), mul_smul_comm, smul_mul_assoc,
        ← mul_assoc (ofRegular cf), ((commute_kmocScale c κ (ofRegular cf)).pow_left 2).symm.eq,
        pow_two (kmocScale c κ), mul_assoc (kmocScale c κ) (kmocScale c κ),
        mul_assoc (kmocScale c κ) (kmocScale c κ * _), add_sub_add_comm,
        show kmocScale c κ * (ofRegular cf * ofRegular (PowerSeries.coeff 2 χstar)) -
            kmocScale c κ * ofRegular (PowerSeries.coeff 2 χstar) * ofRegular cf =
          -(kmocScale c κ * (ofRegular (PowerSeries.coeff 2 χstar) * ofRegular cf -
            ofRegular cf * ofRegular (PowerSeries.coeff 2 χstar))) by noncomm_ring,
        ← smul_sub,
        show kmocScale c κ * (kmocScale c κ * ofRegular cf *
            ofRegular (PowerSeries.coeff 1 χstar ^ 2)) -
            kmocScale c κ * kmocScale c κ * ofRegular (PowerSeries.coeff 1 χstar ^ 2) *
              ofRegular cf =
          -(kmocScale c κ * (kmocScale c κ *
            (ofRegular (PowerSeries.coeff 1 χstar ^ 2) * ofRegular cf -
              ofRegular cf * ofRegular (PowerSeries.coeff 1 χstar ^ 2)))) by noncomm_ring,
        smul_neg, hcomm_fn, hcomm_fn, ← invFormalParam_pow_mul_ofRegular 1, pow_one, map_sub,
        ← sub_eq_add_neg, mul_sub]
      congr 1
      · rw [map_neg, mul_neg, map_mul, ← mul_assoc, invFormalParam_mul_ofRegular_formalParam,
        one_mul]
      · rw [map_smul, mul_smul_comm, kmocScale_def,
          (Algebra.commute_algebraMap_left κ invFormalParam).eq, mul_assoc,
          ← Algebra.smul_def (R := R) κ, mul_smul_comm, smul_smul]
    rw [hkm, not_isRegularAtZero_mk_iff]; refine ⟨0, by decide, fun hz ↦ hne ?_⟩
    simp only [FormalStarSeries.coeff_sub, FormalStarSeries.coeff_neg,
      FormalStarSeries.coeff_zero_mul, FormalStarSeries.coeff_zero_formalParam, zero_mul, neg_zero,
      zero_sub, FormalStarSeries.coeff_smul, neg_eq_zero] at hz
    rw [← FormalStarSeries.evalZero_apply, FormalStarSeries.evalZero_deformedPoissonBracket κ,
      FormalStarSeries.evalZero_constLinear, map_pow, pow_two,
      (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)).leibniz_left,
      mul_comm _ (FormalStarSeries.evalZero c _), ← two_smul R, smul_smul, smul_smul,
      show algebraMap ℚ R (2 : ℚ)⁻¹ * κ * κ * (2 : R) = κ ^ 2 by
        rw [← map_ofNat (algebraMap ℚ R) 2]
        calc _ = (algebraMap ℚ R (2 : ℚ)⁻¹ * algebraMap ℚ R 2) * (κ * κ) := by ring
          _ = κ ^ 2 := by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul,
              ← pow_two]] at hz
    simp only [FormalStarSeries.evalZero_apply] at hz
    have hcan := congrArg ((((hκ.unit⁻¹ : Rˣ) : R) ^ 2) • ·) hz
    rwa [smul_zero, smul_smul, ← mul_pow, hκ.val_inv_mul, one_pow, one_smul] at hcan
  refine ⟨hbr, fun hq ↦ hbr ?_⟩
  have hsum := kmoc_superclassical_cancellation c hκ hχ (PowerSeries.C cf) 2
  rw [map_add] at hsum
  have hq' : IsRegularAtZero (PowerSeries.coeff 2 (kmocQuadratic c hκ χstar
      (PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        (PowerSeries.C cf)))) := hq
  simpa only [p, add_sub_cancel_right] using IsRegularAtZero.sub hsum hq'

end ImpulseAndKMOC
end Papers.arxiv_2512_23100
