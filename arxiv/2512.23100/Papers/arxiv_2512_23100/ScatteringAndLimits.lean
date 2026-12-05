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

public import Papers.arxiv_2512_23100.LaurentIntertwiners

import Mathlib.Tactic.FieldSimp

/-!
# Scattering Theory, Dyson–Magnus Expansion, and the 9-Node Classical Limit Diagram

Formalization of `\Secs{SCA, LIMIT}` and Fig. `\ref{S-summary}` (interaction-picture evolution,
Dyson = Magnus expansion through order 3, the 9-node classical-limit diagram, and `LIM3` dead-end
poles) from Joon-Hwi Kim, *Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`), under
standard Lean axioms.

## Main declarations

- `TimeFlowGroupoid`, `finiteScatteringMap`, `interactionConj`, `classicalPullback_rho_gym`
- `interactionTimeDeriv_of_liouville`, `interactionTimeDeriv_classical`,
  `interactionTimeDeriv_quantum`
- `magnusOne`, `magnusTwo`, `magnusThree`, `timeOrderedExpProd`, `coeff_le_three_timeOrderedExpProd`
- `coeff_le_three_timeOrdered_classicalFlow`, `coeff_le_three_timeOrdered_fuzzyFlow`,
  `coeff_le_three_timeOrdered_opAdFlow`
- `eikonalOp`, `eikonalCl`, `scatteringOpFlow`, `scatteringStarFlow`, `scatteringClFlow`,
  `scatteringStarExp`
- `map_quantize_scatteringStarFlow`, `map_evalZero_scatteringStarFlow`,
  `scatteringStarExp_conj`, `not_isRegularAtZero_coeff_scatteringStarExp`
-/

public section

namespace Papers.arxiv_2512_23100

private theorem algebraMap_rat_eq_map {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B]
    [Algebra R B] [Algebra ℚ B] (q : ℚ) :
    algebraMap R B (algebraMap ℚ R q) = algebraMap ℚ B q :=
  DFunLike.congr_fun
    (RingHom.ext_rat ((algebraMap R B).comp (algebraMap ℚ R)) (algebraMap ℚ B)) q

/-! ### 1. Interaction Picture & Asymptotic Scattering Conjugation -/

section InteractionPicture

/-- Two-parameter evolution groupoid (`U t t = 1`, `U t₁ t₂ * U t₂ t₃ = U t₁ t₃`). -/
structure TimeFlowGroupoid (τ G : Type*) [Group G] where
  /-- Evolution map `U(t₁, t₂)`. -/
  flow : τ → τ → G
  flow_self : ∀ t : τ, flow t t = 1
  flow_comp : ∀ t₁ t₂ t₃ : τ, flow t₁ t₂ * flow t₂ t₃ = flow t₁ t₃

instance {τ G : Type*} [Group G] :
    CoeFun (TimeFlowGroupoid τ G) (fun _ ↦ τ → τ → G) := ⟨(·.flow)⟩

section
variable {τ G M : Type*} [Group G] (U₀ U : TimeFlowGroupoid τ G)
@[simp, grind =] theorem TimeFlowGroupoid.apply_self (t : τ) : U₀ t t = 1 := U₀.flow_self t
@[simp, grind =] theorem TimeFlowGroupoid.apply_comp (t₁ t₂ t₃ : τ) :
    U₀ t₁ t₂ * U₀ t₂ t₃ = U₀ t₁ t₃ := U₀.flow_comp t₁ t₂ t₃
/-- Time-reversal inverse law `U(t₁, t₂) = U(t₂, t₁)⁻¹`. -/
theorem TimeFlowGroupoid.flow_inv (t₁ t₂ : τ) : U₀ t₁ t₂ = (U₀ t₂ t₁)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [U₀.apply_comp, U₀.apply_self])
@[simp, grind =] theorem TimeFlowGroupoid.inv_flow (t₁ t₂ : τ) : (U₀ t₁ t₂)⁻¹ = U₀ t₂ t₁ := by
  rw [U₀.flow_inv t₂ t₁]
/-- Finite-time interaction-picture scattering map `U₀ t₀ t₊ * U t₊ t₋ * U₀ t₋ t₀`. -/
def finiteScatteringMap (t₀ tPlus tMinus : τ) : G := U₀ t₀ tPlus * U tPlus tMinus * U₀ tMinus t₀
theorem finiteScatteringMap_def (t₀ tPlus tMinus : τ) : finiteScatteringMap U₀ U t₀ tPlus tMinus =
    U₀ t₀ tPlus * U tPlus tMinus * U₀ tMinus t₀ := by rfl
/-- Interaction-picture conjugation `U₀(t₀, t) * ρ * U₀(t₀, t)⁻¹`. -/
def interactionConj (t₀ t : τ) (ρ : G) : G := U₀ t₀ t * ρ * (U₀ t₀ t)⁻¹
theorem interactionConj_def (t₀ t : τ) (ρ : G) :
    interactionConj U₀ t₀ t ρ = U₀ t₀ t * ρ * (U₀ t₀ t)⁻¹ := by rfl
/-- Rearrangement `\eqref{rho-gym}` / `\eqref{rho-gym.qu}`. -/
theorem flow_mul_eq_finiteScatteringMap_mul (t₀ tPlus tMinus : τ) :
    U₀ t₀ tPlus * U tPlus tMinus = finiteScatteringMap U₀ U t₀ tPlus tMinus * U₀ t₀ tMinus := by
  rw [finiteScatteringMap_def, mul_assoc, mul_assoc, U₀.apply_comp, U₀.apply_self, mul_one]
/-- Interaction-picture evolution in a `MulAction G M`. -/
theorem interactionPicture_mulAction [MulAction G M] (t₀ tPlus tMinus : τ) {ρPlus ρMinus : M}
    (hρ : ρPlus = U tPlus tMinus • ρMinus) : U₀ t₀ tPlus • ρPlus =
      finiteScatteringMap U₀ U t₀ tPlus tMinus • (U₀ t₀ tMinus • ρMinus) := by
  rw [hρ, ← mul_smul, ← mul_smul, flow_mul_eq_finiteScatteringMap_mul]
/-- Conjugation version `\eqref{rho-gym.qu}` / `\Sec{S-MAT}`. -/
theorem interactionConj_finiteScatteringMap (t₀ tPlus tMinus : τ) {ρPlus ρMinus : G}
    (hρ : ρPlus = U tPlus tMinus * ρMinus * (U tPlus tMinus)⁻¹) :
    interactionConj U₀ t₀ tPlus ρPlus = finiteScatteringMap U₀ U t₀ tPlus tMinus *
      interactionConj U₀ t₀ tMinus ρMinus * (finiteScatteringMap U₀ U t₀ tPlus tMinus)⁻¹ := by
  simp only [interactionConj_def, hρ, finiteScatteringMap_def, mul_inv_rev, U₀.inv_flow, mul_assoc]
  rw [← mul_assoc (U₀ tMinus t₀) (U₀ t₀ tMinus), U₀.apply_comp, U₀.apply_self, one_mul,
    ← mul_assoc (U₀ tMinus t₀) (U₀ t₀ tMinus), U₀.apply_comp, U₀.apply_self, one_mul]
end

/-- Classical pullback version `\eqref{rho-gym}` for `Equiv.Perm α`. -/
theorem classicalPullback_rho_gym {τ α β : Type*} (U₀ U : TimeFlowGroupoid τ (Equiv.Perm α))
    (t₀ tPlus tMinus : τ) {ρPlus ρMinus : α → β} (hρ : ρPlus = ρMinus ∘ ⇑(U tMinus tPlus)) :
    ρPlus ∘ ⇑(U₀ tPlus t₀) =
      (ρMinus ∘ ⇑(U₀ tMinus t₀)) ∘ ⇑(finiteScatteringMap U₀ U t₀ tPlus tMinus)⁻¹ := by
  ext x; simp only [Function.comp_apply, hρ, finiteScatteringMap_def, mul_inv_rev, U₀.inv_flow,
    U.inv_flow, Equiv.Perm.mul_apply]
  rw [← Equiv.Perm.mul_apply (U₀ tMinus t₀), U₀.apply_comp, U₀.apply_self, Equiv.Perm.one_apply]

/-- Non-vacuity witness for `TimeFlowGroupoid` on `PowerSeries A ≃ₐ[R] PowerSeries A`. -/
theorem timeFlowGroupoid_formalExpDeriv_witness {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (D : TauCeti.derivationLieAlgebra R A) :
    ∃ U : TimeFlowGroupoid R (PowerSeries A ≃ₐ[R] PowerSeries A),
      ∀ t₁ t₂ : R, U t₁ t₂ = PowerSeries.formalExpDeriv ((t₁ - t₂) • D) := by
  refine ⟨⟨fun t₁ t₂ ↦ PowerSeries.formalExpDeriv ((t₁ - t₂) • D),
    fun t ↦ AlgEquiv.ext fun f ↦ by simp [PowerSeries.formalExpDeriv_def,
      PowerSeries.formalExpDerivFun_zero], fun t₁ t₂ t₃ ↦ AlgEquiv.ext fun f ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  rw [AlgEquiv.mul_apply, PowerSeries.formalExpDeriv_def, PowerSeries.formalExpDeriv_def,
    PowerSeries.formalExpDeriv_def, PowerSeries.formalExpDerivFun_comp_apply (by
      rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]),
    add_comm ((t₂ - t₃) • D), ← add_smul, show (t₁ - t₂) + (t₂ - t₃) = t₁ - t₃ by ring]

section
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Coefficientwise lifted bracket on `PowerSeries A` induced by an `R`-bilinear map `B`. -/
noncomputable def liftedBracket (B : A →ₗ[R] A →ₗ[R] A) :
    PowerSeries A →ₗ[R] PowerSeries A →ₗ[R] PowerSeries A :=
  LinearMap.mk₂ R (fun f₁ f₂ ↦ PowerSeries.mk fun n ↦
    ∑ ij ∈ Finset.antidiagonal n, B (PowerSeries.coeff ij.1 f₁) (PowerSeries.coeff ij.2 f₂))
    (fun _ _ _ ↦ by ext; simp [Finset.sum_add_distrib]) (fun _ _ _ ↦ by ext; simp [Finset.smul_sum])
    (fun _ _ _ ↦ by ext; simp [Finset.sum_add_distrib]) (fun _ _ _ ↦ by ext; simp [Finset.smul_sum])

@[simp, grind =] theorem coeff_liftedBracket (B : A →ₗ[R] A →ₗ[R] A) (f₁ f₂ : PowerSeries A)
    (n : ℕ) : PowerSeries.coeff n (liftedBracket B f₁ f₂) =
      ∑ ij ∈ Finset.antidiagonal n, B (PowerSeries.coeff ij.1 f₁) (PowerSeries.coeff ij.2 f₂) := by
  dsimp only [liftedBracket, LinearMap.mk₂_apply]; rw [PowerSeries.coeff_mk]

/-- Formal time-derivative `(d/dt)(∑ a_n t^n) = ∑ (n + 1) a_{n+1} t^n` on `PowerSeries A`. -/
noncomputable def formalTimeDeriv : PowerSeries A →ₗ[R] PowerSeries A where
  toFun p := PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : R) • PowerSeries.coeff (n + 1) p
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' r _ := by ext; simp [smul_comm _ r]

@[simp, grind =] theorem coeff_formalTimeDeriv (p : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (formalTimeDeriv (R := R) p) =
      ((n + 1 : ℕ) : R) • PowerSeries.coeff (n + 1) p := by
  change PowerSeries.coeff n (PowerSeries.mk fun n ↦
    ((n + 1 : ℕ) : R) • PowerSeries.coeff (n + 1) p) = _
  rw [PowerSeries.coeff_mk]

/-- Algebraic interaction-picture identity `\eqref{intdot}` / `\eqref{intdot.qu}`. -/
theorem interactionTimeDeriv_of_liouville (B : A →ₗ[R] A →ₗ[R] A) (hskew : ∀ x y : A, B x y =
    -B y x)
    {H₀Tilde VTilde ρTilde tildeDotρ dotρTilde : A} (hliouv : tildeDotρ =
      B (H₀Tilde + VTilde) ρTilde)
    (hintdot : dotρTilde = tildeDotρ + B ρTilde H₀Tilde) : dotρTilde = B VTilde ρTilde := by
  rw [hintdot, hliouv, map_add, LinearMap.add_apply, hskew ρTilde H₀Tilde]; abel

/-- Formal time-derivative commutation law for `exp(-t D)`. -/
theorem formalTimeDeriv_formalExpDeriv_neg [Algebra ℚ R] (D : TauCeti.derivationLieAlgebra R A)
    (ρ : PowerSeries A) : formalTimeDeriv (R := R) (PowerSeries.formalExpDeriv (-D) ρ) =
      PowerSeries.formalExpDeriv (-D) (formalTimeDeriv (R := R) ρ) -
        (PowerSeries.mapDerivation D : Module.End R (PowerSeries A))
          (PowerSeries.formalExpDeriv (-D) ρ) := by
  ext n; let T : ℕ → ℕ → A := fun k m ↦ algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ •
    ((((-D : TauCeti.derivationLieAlgebra R A) : Module.End R A) ^ k) (PowerSeries.coeff m ρ))
  rw [coeff_formalTimeDeriv, PowerSeries.coeff_formalExpDeriv, map_sub,
    PowerSeries.coeff_formalExpDeriv, PowerSeries.coeff_mapDerivation,
    PowerSeries.coeff_formalExpDeriv]
  have hsplit : ((n + 1 : ℕ) : R) • (∑ km ∈ Finset.antidiagonal (n + 1), T km.1 km.2) =
      (∑ km ∈ Finset.antidiagonal (n + 1), (km.1 : R) • T km.1 km.2) +
        (∑ km ∈ Finset.antidiagonal (n + 1), (km.2 : R) • T km.1 km.2) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun km hkm ↦ by
      rw [Finset.mem_antidiagonal] at hkm; rw [← hkm, Nat.cast_add, add_smul]
  have h1 : (∑ km ∈ Finset.antidiagonal (n + 1), (km.1 : R) • T km.1 km.2) =
      -((D : Module.End R A) (∑ ab ∈ Finset.antidiagonal n, T ab.1 ab.2)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ (k : R) • T k m) (n + 1),
      Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ T n, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show n + 1 - (k + 1) = n - k by omega]; dsimp only [T]
    rw [pow_succ', mul_apply_eq_comp, smul_smul, show ((k + 1 : ℕ) : R) *
        algebraMap ℚ R (Nat.factorial (k + 1) : ℚ)⁻¹ = algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]; have : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp]
    rw [show ((-D : TauCeti.derivationLieAlgebra R A) : Module.End R A) _ =
      -((D : Module.End R A) _) by rfl, smul_neg, map_smul]
  have h2 : (∑ km ∈ Finset.antidiagonal (n + 1), (km.2 : R) • T km.1 km.2) =
      ∑ ab ∈ Finset.antidiagonal n, algebraMap ℚ R (Nat.factorial ab.1 : ℚ)⁻¹ •
        ((((-D : TauCeti.derivationLieAlgebra R A) : Module.End R A) ^ ab.1)
          (PowerSeries.coeff ab.2 (formalTimeDeriv (R := R) ρ))) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ (m : R) • T k m) (n + 1),
      Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_smul, add_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ algebraMap ℚ R
        (Nat.factorial a : ℚ)⁻¹ • ((((-D : TauCeti.derivationLieAlgebra R A) : Module.End R A) ^ a)
          (PowerSeries.coeff b (formalTimeDeriv (R := R) ρ)))) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show n + 1 - k = n - k + 1 by omega]; dsimp only [T]
    rw [coeff_formalTimeDeriv, map_smul, smul_comm]
  rw [hsplit, h1, h2, add_comm, sub_eq_add_neg]

private theorem interactionTimeDeriv_of_ham [Algebra ℚ R] (B : A →ₗ[R] A →ₗ[R] A)
    (hskew : ∀ x y : A, B x y = -B y x) (D : TauCeti.derivationLieAlgebra R A) (H₀ : A)
    (hD : ∀ x, (D : Module.End R A) x = B H₀ x) (ρ : PowerSeries A) :
    formalTimeDeriv (R := R) (PowerSeries.formalExpDeriv (-D) ρ) =
      PowerSeries.formalExpDeriv (-D) (formalTimeDeriv (R := R) ρ) +
        liftedBracket B (PowerSeries.formalExpDeriv (-D) ρ) (PowerSeries.C H₀) := by
  rw [formalTimeDeriv_formalExpDeriv_neg D ρ, sub_eq_add_neg]; congr 1; ext n
  rw [map_neg, PowerSeries.coeff_mapDerivation, coeff_liftedBracket, Finset.sum_eq_single (n, 0)]
  · rw [PowerSeries.coeff_C, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hD, hskew, neg_neg]
  · rintro ⟨a, _ | b⟩ hm hne
    · rw [Finset.mem_antidiagonal, add_zero] at hm; exact (hne (Prod.ext hm rfl)).elim
    · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega), map_zero]
  · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (add_zero n))).elim
end

/-- Classical interaction-picture identity `\eqref{intdot}` for `D = hamVecField hB H₀`. -/
theorem interactionTimeDeriv_classical {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (H₀ : P)
    (ρ : PowerSeries P) : formalTimeDeriv (R := R) (PowerSeries.formalExpDeriv
        (-TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB H₀)) ρ) =
      PowerSeries.formalExpDeriv (-TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB H₀))
        (formalTimeDeriv (R := R) ρ) + liftedBracket B (PowerSeries.formalExpDeriv
          (-TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB H₀)) ρ)
            (PowerSeries.C H₀) :=
  interactionTimeDeriv_of_ham B hB.skew _ H₀ (fun _ ↦ by
    rw [TauCeti.derivationEquivDerivationLieAlgebra_apply, hamVecField_apply]) ρ

/-- Quantum phase-space interaction-picture identity `\eqref{intdot.qu}`. -/
theorem interactionTimeDeriv_quantum {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (H₀ : FormalStarSeries c) (ρ : PowerSeries (FormalStarSeries c)) :
    formalTimeDeriv (R := R) (PowerSeries.formalExpDeriv (-deformedHamVecField c κ H₀) ρ) =
      PowerSeries.formalExpDeriv (-deformedHamVecField c κ H₀) (formalTimeDeriv (R := R) ρ) +
        liftedBracket (FormalStarSeries.deformedPoissonBracket c κ)
          (PowerSeries.formalExpDeriv (-deformedHamVecField c κ H₀) ρ) (PowerSeries.C H₀) :=
  interactionTimeDeriv_of_ham _ (FormalStarSeries.deformedPoissonBracket_skew κ) _ H₀
    (fun _ ↦ deformedHamVecField_apply c κ H₀ _) ρ

end InteractionPicture

/-! ### 2. Dyson = Magnus Series through Order 3 -/

section DysonMagnus

attribute [local instance 100] LieRing.ofAssociativeRing

/-- First-order Magnus generator `∑_{i < n} a_i`. -/
def magnusOne {A : Type*} [AddCommMonoid A] (a : ℕ → A) (n : ℕ) : A := ∑ i ∈ Finset.range n, a i
theorem magnusOne_def {A : Type*} [AddCommMonoid A] (a : ℕ → A) (n : ℕ) :
    magnusOne a n = ∑ i ∈ Finset.range n, a i := by rfl

/-- Second-order Magnus generator `(1/2) ∑_{i > j} [a_i, a_j]`. -/
noncomputable def magnusTwo {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [Module R L]
    (a : ℕ → L) (n : ℕ) : L :=
  algebraMap ℚ R (2 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ⁅a i, a j⁆
theorem magnusTwo_def {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [Module R L]
    (a : ℕ → L) (n : ℕ) : magnusTwo (R := R) a n =
      algebraMap ℚ R (2 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ⁅a i, a j⁆ := by rfl

/-- Third-order Magnus generator. -/
noncomputable def magnusThree {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [Module R L]
    (a : ℕ → L) (n : ℕ) : L :=
  algebraMap ℚ R (12 : ℚ)⁻¹ •
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (⁅a i, ⁅a i, a j⁆⁆ + ⁅a j, ⁅a j, a i⁆⁆) +
    algebraMap ℚ R (6 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
      ∑ k ∈ Finset.range j, (⁅a i, ⁅a j, a k⁆⁆ + ⁅a k, ⁅a j, a i⁆⁆)
theorem magnusThree_def {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [Module R L]
    (a : ℕ → L) (n : ℕ) : magnusThree (R := R) a n = algebraMap ℚ R (12 : ℚ)⁻¹ •
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (⁅a i, ⁅a i, a j⁆⁆ + ⁅a j, ⁅a j, a i⁆⁆) +
    algebraMap ℚ R (6 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
      ∑ k ∈ Finset.range j, (⁅a i, ⁅a j, a k⁆⁆ + ⁅a k, ⁅a j, a i⁆⁆) := by rfl

private theorem sum_range_sq_split {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j) = (∑ i ∈ Finset.range n, F i i) +
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (F i j + F j i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, Finset.sum_add_distrib]; abel

/-- Time-ordered `n`-step Dyson exponential product `∏_{i=n-1}^0 exp(X a_i)`. -/
noncomputable def timeOrderedExpProd {A : Type*} [Ring A] [Algebra ℚ A] (a : ℕ → A) :
    ℕ → PowerSeries A
  | 0 => 1
  | n + 1 => PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (a n)) * timeOrderedExpProd a n
@[simp, grind =] theorem timeOrderedExpProd_zero {A : Type*} [Ring A] [Algebra ℚ A]
    (a : ℕ → A) : timeOrderedExpProd a 0 = 1 := by rfl
@[simp, grind =] theorem timeOrderedExpProd_succ {A : Type*} [Ring A] [Algebra ℚ A]
    (a : ℕ → A) (n : ℕ) : timeOrderedExpProd a (n + 1) =
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (a n)) * timeOrderedExpProd a n := by rfl

private theorem magnusThree_succ {A : Type*} [Ring A] [Algebra ℚ A] (a : ℕ → A) (n : ℕ) :
    magnusThree (R := ℚ) a (n + 1) = magnusThree (R := ℚ) a n +
      (∑ j ∈ Finset.range n, (12 : ℚ)⁻¹ • (⁅a n, ⁅a n, a j⁆⁆ + ⁅a j, ⁅a j, a n⁆⁆)) +
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
        (6 : ℚ)⁻¹ • (⁅a n, ⁅a i, a j⁆⁆ + ⁅a j, ⁅a i, a n⁆⁆) := by
  simp only [magnusThree_def, Finset.sum_range_succ, Algebra.algebraMap_self, RingHom.id_apply,
    smul_add, Finset.smul_sum]; abel

/-- Exact third-order Magnus expansion for `timeOrderedExpProd a n`. -/
theorem coeff_le_three_timeOrderedExpProd {A : Type*} [Ring A] [Algebra ℚ A]
    (a : ℕ → A) (n : ℕ) {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (timeOrderedExpProd a n) =
      PowerSeries.coeff k (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (magnusOne a n) +
        PowerSeries.X ^ 2 * PowerSeries.C (magnusTwo (R := ℚ) a n) +
        PowerSeries.X ^ 3 * PowerSeries.C (magnusThree (R := ℚ) a n))) := by
  induction n generalizing k with
  | zero => simp [magnusOne_def, magnusTwo_def, magnusThree_def]
  | succ n ih =>
    have hc : PowerSeries.coeff k (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (a n)) *
          timeOrderedExpProd a n) =
        PowerSeries.coeff k (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (a n)) *
          PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (magnusOne a n) +
            PowerSeries.X ^ 2 * PowerSeries.C (magnusTwo (R := ℚ) a n) +
            PowerSeries.X ^ 3 * PowerSeries.C (magnusThree (R := ℚ) a n))) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun ij hij ↦ by
        rw [Finset.mem_antidiagonal] at hij; rw [ih (by omega)]
    rw [timeOrderedExpProd_succ, hc, show PowerSeries.X * PowerSeries.C (a n) =
        PowerSeries.X * PowerSeries.C (a n) + PowerSeries.X ^ 2 * PowerSeries.C (0 : A) +
          PowerSeries.X ^ 3 * PowerSeries.C (0 : A) by simp,
      PowerSeries.coeff_le_three_formalExp_mul (a n) 0 0 (magnusOne a n)
        (magnusTwo (R := ℚ) a n) (magnusThree (R := ℚ) a n) hk]
    congr 1; rw [PowerSeries.bchTruncThree_def]
    have hm1 : a n + magnusOne a n = magnusOne a (n + 1) := by
      simp [magnusOne_def, Finset.sum_range_succ, add_comm]
    have hm2 : (0 : A) + magnusTwo (R := ℚ) a n +
        algebraMap ℚ A (2 : ℚ)⁻¹ * ⁅a n, magnusOne a n⁆ = magnusTwo (R := ℚ) a (n + 1) := by
      simp only [zero_add, magnusTwo_def, magnusOne_def, Finset.sum_range_succ, Algebra.smul_def,
        Algebra.algebraMap_self, RingHom.id_apply, lie_sum, ← mul_add]
    have hm3 : (0 : A) + magnusThree (R := ℚ) a n +
        algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a n, magnusTwo (R := ℚ) a n⁆ + ⁅(0 : A), magnusOne a n⁆) +
        algebraMap ℚ A (12 : ℚ)⁻¹ *
          (⁅a n, ⁅a n, magnusOne a n⁆⁆ + ⁅magnusOne a n, ⁅magnusOne a n, a n⁆⁆) =
        magnusThree (R := ℚ) a (n + 1) := by
      simp only [zero_add, zero_lie, add_zero, ← Algebra.smul_def]
      have hcross : (2 : ℚ)⁻¹ • ⁅a n, magnusTwo (R := ℚ) a n⁆ =
          (4 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ⁅a n, ⁅a i, a j⁆⁆ := by
        simp only [magnusTwo_def, Algebra.algebraMap_self, RingHom.id_apply, lie_sum, lie_smul,
          smul_smul]; norm_num
      have hself2 : ⁅magnusOne a n, ⁅magnusOne a n, a n⁆⁆ =
          (∑ j ∈ Finset.range n, ⁅a j, ⁅a j, a n⁆⁆) + ∑ i ∈ Finset.range n,
            ∑ j ∈ Finset.range i, (⁅a i, ⁅a j, a n⁆⁆ + ⁅a j, ⁅a i, a n⁆⁆) := by
        simp only [magnusOne_def, sum_lie, lie_sum]; rw [Finset.sum_comm]
        exact sum_range_sq_split n (fun i j ↦ ⁅a i, ⁅a j, a n⁆⁆)
      have hjac (i j : ℕ) : (4 : ℚ)⁻¹ • ⁅a n, ⁅a i, a j⁆⁆ +
            (12 : ℚ)⁻¹ • (⁅a i, ⁅a j, a n⁆⁆ + ⁅a j, ⁅a i, a n⁆⁆) =
          (6 : ℚ)⁻¹ • (⁅a n, ⁅a i, a j⁆⁆ + ⁅a j, ⁅a i, a n⁆⁆) := by
        have hij : ⁅a i, ⁅a j, a n⁆⁆ = ⁅a j, ⁅a i, a n⁆⁆ - ⁅a n, ⁅a i, a j⁆⁆ := by
          have hJ := lie_jacobi (a i) (a n) (a j)
          rw [(lie_skew (a n) (a j)).symm, lie_neg, (lie_skew (a j) (a i)).symm, lie_neg] at hJ
          exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hJ]; abel)
        rw [hij, sub_eq_add_neg, smul_add, smul_add, smul_neg]
        have h1 : (4 : ℚ)⁻¹ • ⁅a n, ⁅a i, a j⁆⁆ + -((12 : ℚ)⁻¹ • ⁅a n, ⁅a i, a j⁆⁆) =
            (6 : ℚ)⁻¹ • ⁅a n, ⁅a i, a j⁆⁆ := by rw [← neg_smul, ← add_smul]; norm_num
        have h2 : (12 : ℚ)⁻¹ • ⁅a j, ⁅a i, a n⁆⁆ + (12 : ℚ)⁻¹ • ⁅a j, ⁅a i, a n⁆⁆ =
            (6 : ℚ)⁻¹ • ⁅a j, ⁅a i, a n⁆⁆ := by rw [← add_smul]; norm_num
        rw [smul_add, ← h1, ← h2]; abel
      have h13 : (12 : ℚ)⁻¹ • ⁅a n, ⁅a n, magnusOne a n⁆⁆ =
          ∑ j ∈ Finset.range n, (12 : ℚ)⁻¹ • ⁅a n, ⁅a n, a j⁆⁆ := by
        simp [magnusOne_def, lie_sum, Finset.smul_sum]
      rw [hcross, hself2, smul_add, smul_add, h13, magnusThree_succ]; simp only [Finset.smul_sum]
      have ha : (∑ x ∈ Finset.range n, (12 : ℚ)⁻¹ • ⁅a n, ⁅a n, a x⁆⁆) +
            (∑ x ∈ Finset.range n, (12 : ℚ)⁻¹ • ⁅a x, ⁅a x, a n⁆⁆) =
          ∑ x ∈ Finset.range n, (12 : ℚ)⁻¹ • (⁅a n, ⁅a n, a x⁆⁆ + ⁅a x, ⁅a x, a n⁆⁆) := by
        simp only [smul_add, Finset.sum_add_distrib]
      have hb : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range x, (4 : ℚ)⁻¹ • ⁅a n, ⁅a x, a y⁆⁆) +
            (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range x,
              (12 : ℚ)⁻¹ • (⁅a x, ⁅a y, a n⁆⁆ + ⁅a y, ⁅a x, a n⁆⁆)) =
          ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range x,
            (6 : ℚ)⁻¹ • (⁅a n, ⁅a x, a y⁆⁆ + ⁅a y, ⁅a x, a n⁆⁆) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hjac i j
      rw [← ha, ← hb]; abel
    rw [hm1, hm2, hm3]

/-- Three-step Dyson = Magnus expansion through order 3. -/
theorem coeff_le_three_formalExp_mul_three {A : Type*} [Ring A] [Algebra ℚ A] (a₁ a₂ a₃ : A)
    {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₁) *
        PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₂) *
        PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₃)) =
      PowerSeries.coeff k (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (a₁ + a₂ + a₃) +
        PowerSeries.X ^ 2 * PowerSeries.C (algebraMap ℚ A (2 : ℚ)⁻¹ *
          (⁅a₁, a₂⁆ + ⁅a₁, a₃⁆ + ⁅a₂, a₃⁆)) +
        PowerSeries.X ^ 3 * PowerSeries.C (algebraMap ℚ A (12 : ℚ)⁻¹ *
            (⁅a₂, ⁅a₂, a₃⁆⁆ + ⁅a₃, ⁅a₃, a₂⁆⁆ + (⁅a₁, ⁅a₁, a₃⁆⁆ + ⁅a₃, ⁅a₃, a₁⁆⁆) +
              (⁅a₁, ⁅a₁, a₂⁆⁆ + ⁅a₂, ⁅a₂, a₁⁆⁆)) +
          algebraMap ℚ A (6 : ℚ)⁻¹ * (⁅a₁, ⁅a₂, a₃⁆⁆ + ⁅a₃, ⁅a₂, a₁⁆⁆)))) := by
  let a : ℕ → A := fun i ↦ if i = 0 then a₃ else if i = 1 then a₂ else if i = 2 then a₁ else 0
  rw [show PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₁) *
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₂) *
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C a₃) = timeOrderedExpProd a 3 by
    simp [timeOrderedExpProd_succ, timeOrderedExpProd_zero, mul_one, ← mul_assoc, a],
    coeff_le_three_timeOrderedExpProd a 3 hk,
    show magnusOne a 3 = a₁ + a₂ + a₃ by simp [magnusOne_def, a, Finset.sum_range_succ]; abel,
    show magnusTwo (R := ℚ) a 3 = algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a₁, a₂⁆ + ⁅a₁, a₃⁆ + ⁅a₂, a₃⁆) by
      simp [magnusTwo_def, Algebra.smul_def, Finset.sum_range_succ, a]; congr 1; abel]
  simp [magnusThree_def, Algebra.smul_def, Finset.sum_range_succ, a, add_assoc]

private def EndQAlg (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] := Module.End R M
private instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    Ring (EndQAlg R M) := inferInstanceAs (Ring (Module.End R M))
private instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    Module R (EndQAlg R M) := inferInstanceAs (Module R (Module.End R M))
private instance {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] :
    Algebra ℚ (EndQAlg R M) := RingHom.toAlgebra'
  ((algebraMap R (Module.End R M)).comp (algebraMap ℚ R))
  fun q (f : Module.End R M) ↦ Algebra.commute_algebraMap_left (algebraMap ℚ R q) f
private def EndQAlg.toEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    EndQAlg R M →+* Module.End R M where
  toFun f := f; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
private def EndQAlg.ofEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) : EndQAlg R M := f
private theorem EndQAlg.toEnd_rat_smul {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A]
    [Algebra R A] (q : ℚ) (f : EndQAlg R A) (x : A) :
    EndQAlg.toEnd (q • f) x = algebraMap ℚ R q • EndQAlg.toEnd f x := by
  rw [Algebra.smul_def]
  change ((algebraMap ℚ R q • LinearMap.id : Module.End R A) * EndQAlg.toEnd f) x = _
  simp

private noncomputable def applyEndSeries {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : PowerSeries (EndQAlg R A)) (p : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ ∑ km ∈ Finset.antidiagonal n,
    EndQAlg.toEnd (PowerSeries.coeff km.1 T) (PowerSeries.coeff km.2 p)

private theorem applyEndSeries_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (p : PowerSeries A) : applyEndSeries (R := R) 1 p = p := by
  refine PowerSeries.ext fun n ↦ ?_; dsimp only [applyEndSeries]
  rw [PowerSeries.coeff_mk, Finset.sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_one, map_one]; rfl
  · rintro ⟨_ | k, m⟩ hm hne
    · rw [Finset.mem_antidiagonal, zero_add] at hm; exact (hne (Prod.ext rfl hm)).elim
    · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
        map_zero]; rfl
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem applyEndSeries_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T₁ T₂ : PowerSeries (EndQAlg R A)) (p : PowerSeries A) :
    applyEndSeries (T₁ * T₂) p = applyEndSeries T₁ (applyEndSeries T₂ p) := by
  refine PowerSeries.ext fun n ↦ ?_; dsimp only [applyEndSeries]; rw [PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mul, map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun ⟨⟨_, b⟩, ⟨i, j⟩⟩ ↦ ⟨(i, j + b), (j, b)⟩)
    (fun ⟨⟨i, _⟩, ⟨j, b⟩⟩ ↦ ⟨(i + j, b), (i, j)⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hx; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, by simp⟩
  · rintro ⟨⟨i, c⟩, ⟨j, b⟩⟩ hy; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, by simp⟩
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hx; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl)
  · rintro ⟨⟨i, c⟩, ⟨j, b⟩⟩ hy; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl)

private theorem applyEndSeries_formalExp_X_C {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (D : TauCeti.derivationLieAlgebra R A) (p : PowerSeries A) :
    applyEndSeries (PowerSeries.formalExp
        (PowerSeries.X * PowerSeries.C (EndQAlg.ofEnd (D : Module.End R A)))) p =
      PowerSeries.formalExpDeriv D p := by
  refine PowerSeries.ext fun n ↦ ?_; dsimp only [applyEndSeries]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_formalExpDeriv]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  rw [PowerSeries.coeff_formalExp_of_le (by simp) (m := km.1) le_rfl, map_sum,
    LinearMap.sum_apply]
  have hpow : ∀ j : ℕ, PowerSeries.coeff km.1
      ((PowerSeries.X * PowerSeries.C (EndQAlg.ofEnd (D : Module.End R A))) ^ j) =
      if km.1 = j then EndQAlg.ofEnd ((D : Module.End R A) ^ j) else 0 := fun j ↦ by
    have hp : (PowerSeries.X * PowerSeries.C (EndQAlg.ofEnd (D : Module.End R A))) ^ j =
        PowerSeries.X ^ j * PowerSeries.C (EndQAlg.ofEnd ((D : Module.End R A) ^ j)) := by
      induction j with
      | zero => simp; rfl
      | succ j ih =>
        rw [pow_succ, ih, ← mul_assoc, mul_assoc (PowerSeries.X ^ j),
          (PowerSeries.commute_X _).eq, ← mul_assoc (PowerSeries.X ^ j), ← pow_succ,
          mul_assoc, ← map_mul PowerSeries.C]; rfl
    rw [hp, (PowerSeries.commute_X_pow _ j).symm.eq, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single km.1]
  · rw [hpow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← Algebra.smul_def,
      EndQAlg.toEnd_rat_smul]; rfl
  · intro b _ hne
    rw [hpow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero, map_zero,
      LinearMap.zero_apply]
  · exact fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn

/-- Time-ordered `n`-step composition of `PowerSeries.formalExpDeriv` automorphisms. -/
noncomputable def timeOrderedDerivFlow {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    ℕ → (PowerSeries A ≃ₐ[R] PowerSeries A)
  | 0 => 1
  | n + 1 => PowerSeries.formalExpDeriv (d n) * timeOrderedDerivFlow d n
@[simp, grind =] theorem timeOrderedDerivFlow_zero {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    timeOrderedDerivFlow d 0 = 1 := by rfl
@[simp, grind =] theorem timeOrderedDerivFlow_succ {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (d : ℕ → TauCeti.derivationLieAlgebra R A) (n : ℕ) :
    timeOrderedDerivFlow d (n + 1) =
      PowerSeries.formalExpDeriv (d n) * timeOrderedDerivFlow d n := by rfl

/-- Second-order Magnus generator `(1/2) ∑_{i > j} B (V i) (V j)` for a bilinear bracket `B`. -/
noncomputable def magnusBracTwo {R G : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup G]
    [Module R G] (B : G →ₗ[R] G →ₗ[R] G) (V : ℕ → G) (n : ℕ) : G :=
  algebraMap ℚ R (2 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, B (V i) (V j)

/-- Third-order Magnus generator for a bilinear bracket `B`. -/
noncomputable def magnusBracThree {R G : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup G]
    [Module R G] (B : G →ₗ[R] G →ₗ[R] G) (V : ℕ → G) (n : ℕ) : G :=
  algebraMap ℚ R (12 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
      (B (V i) (B (V i) (V j)) + B (V j) (B (V j) (V i))) +
    algebraMap ℚ R (6 : ℚ)⁻¹ • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
      ∑ m ∈ Finset.range j, (B (V i) (B (V j) (V m)) + B (V m) (B (V j) (V i)))

private theorem coeff_le_three_timeOrdered_gen {R A G : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] [Ring G] [Algebra R G]
    (brac : G →ₗ[R] G →ₗ[R] G) (Xmap : G →ₗ[R] TauCeti.derivationLieAlgebra R A)
    (hlie : ∀ x y : G, ⁅Xmap x, Xmap y⁆ = Xmap (brac x y))
    (seq : PowerSeries G → ℕ → TauCeti.derivationLieAlgebra R A)
    (hseq : ∀ χ m, seq χ m = Xmap (PowerSeries.coeff m χ)) (V : ℕ → G) (n : ℕ)
    (p : PowerSeries A) {k : ℕ} (hk : k ≤ 3) :
    let χ : PowerSeries G := PowerSeries.X * PowerSeries.C (magnusOne V n) +
      PowerSeries.X ^ 2 * PowerSeries.C (magnusBracTwo brac V n) +
      PowerSeries.X ^ 3 * PowerSeries.C (magnusBracThree brac V n)
    ∀ (hχ0 : seq χ 0 = 0), PowerSeries.coeff k (timeOrderedDerivFlow (fun i ↦ Xmap (V i)) n p) =
      PowerSeries.coeff k (expSeriesDeriv (seq χ) hχ0 p) := by
  intro χ hχ0
  let toE : TauCeti.derivationLieAlgebra R A →ₗ[R] EndQAlg R A :=
    { toFun := fun x ↦ EndQAlg.ofEnd (x : Module.End R A)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrat (q : ℚ) (d : TauCeti.derivationLieAlgebra R A) :
      q • toE d = toE (algebraMap ℚ R q • d) := by
    refine LinearMap.ext fun v ↦ ?_
    change EndQAlg.toEnd (q • toE d) v = _; rw [EndQAlg.toEnd_rat_smul]; rfl
  have htoE_lie (x y : TauCeti.derivationLieAlgebra R A) : ⁅toE x, toE y⁆ = toE ⁅x, y⁆ :=
    LinearMap.ext fun _ ↦ rfl
  let a : ℕ → EndQAlg R A := fun i ↦ toE (Xmap (V i))
  have hflow : ∀ m ψ, timeOrderedDerivFlow (fun i ↦ Xmap (V i)) m ψ =
      applyEndSeries (timeOrderedExpProd a m) ψ := fun m ↦ by
    induction m with
    | zero => intro ψ; simp [applyEndSeries_one]
    | succ m ih => intro ψ; rw [timeOrderedDerivFlow_succ, AlgEquiv.mul_apply, ih,
        timeOrderedExpProd_succ, applyEndSeries_mul]; exact (applyEndSeries_formalExp_X_C _ _).symm
  have h1 : magnusOne a n = toE (Xmap (magnusOne V n)) := by simp [magnusOne_def, map_sum, a]
  have h2 : magnusTwo (R := ℚ) a n = toE (Xmap (magnusBracTwo brac V n)) := by
    simp only [magnusTwo_def, magnusBracTwo, Algebra.algebraMap_self, RingHom.id_apply, a,
      htoE_lie, hlie, map_smul, map_sum]
    simpa only [map_smul, map_sum] using hrat (2 : ℚ)⁻¹
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, Xmap (brac (V i) (V j)))
  have h3 : magnusThree (R := ℚ) a n = toE (Xmap (magnusBracThree brac V n)) := by
    simp only [magnusThree_def, magnusBracThree, Algebra.algebraMap_self, RingHom.id_apply, a,
      htoE_lie, hlie, map_add, map_smul, map_sum]
    simpa only [map_add, map_smul, map_sum] using congrArg₂ (· + ·)
      (hrat (12 : ℚ)⁻¹ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
        (Xmap (brac (V i) (brac (V i) (V j))) + Xmap (brac (V j) (brac (V j) (V i))))))
      (hrat (6 : ℚ)⁻¹ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ∑ m ∈ Finset.range j,
        (Xmap (brac (V i) (brac (V j) (V m))) + Xmap (brac (V m) (brac (V j) (V i))))))
  let F : PowerSeries (EndQAlg R A) := PowerSeries.X * PowerSeries.C (toE (Xmap (magnusOne V n))) +
    PowerSeries.X ^ 2 * PowerSeries.C (toE (Xmap (magnusBracTwo brac V n))) +
    PowerSeries.X ^ 3 * PowerSeries.C (toE (Xmap (magnusBracThree brac V n)))
  have hFc : ∀ m ≤ 3, PowerSeries.coeff m F = toE (seq χ m) := fun m hm ↦ by
    rw [hseq]; rcases m with _ | _ | _ | _ | m
    · simp [F, χ]
    · simp [F, χ, (PowerSeries.commute_X _).symm.eq, (PowerSeries.commute_X_pow _ _).symm.eq]
    · simp [F, χ, (PowerSeries.commute_X _).symm.eq, (PowerSeries.commute_X_pow _ _).symm.eq]
    · simp [F, χ, (PowerSeries.commute_X _).symm.eq, (PowerSeries.commute_X_pow _ _).symm.eq]
    · omega
  have hpow : ∀ j r, r ≤ 3 → PowerSeries.coeff r (applyEndSeries (F ^ j) p) =
      PowerSeries.coeff r (((seriesDeriv (seq χ) : Module.End R (PowerSeries A)) ^ j) p) := by
    intro j; induction j with
    | zero => intro r _; simp [applyEndSeries_one]
    | succ j ih =>
      intro r hr; rw [pow_succ', applyEndSeries_mul, pow_succ', mul_apply_eq_comp]
      change PowerSeries.coeff r (PowerSeries.mk fun n ↦ ∑ km ∈ Finset.antidiagonal n,
        EndQAlg.toEnd (PowerSeries.coeff km.1 F)
          (PowerSeries.coeff km.2 (applyEndSeries (F ^ j) p))) = _
      rw [PowerSeries.coeff_mk, coeff_seriesDeriv]
      exact Finset.sum_congr rfl fun ab hab ↦ by
        rw [Finset.mem_antidiagonal] at hab; rw [hFc ab.1 (by omega), ih ab.2 (by omega)]; rfl
  rw [hflow, show PowerSeries.coeff k (applyEndSeries (timeOrderedExpProd a n) p) =
      PowerSeries.coeff k (applyEndSeries (PowerSeries.formalExp F) p) by
    dsimp only [applyEndSeries]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij
      rw [coeff_le_three_timeOrderedExpProd a n (by omega), h1, h2, h3]]
  dsimp only [applyEndSeries]; rw [PowerSeries.coeff_mk, coeff_expSeriesDeriv]
  have hs : (∑ km ∈ Finset.antidiagonal k,
      EndQAlg.toEnd (PowerSeries.coeff km.1 (PowerSeries.formalExp F)) (PowerSeries.coeff km.2 p)) =
      ∑ km ∈ Finset.antidiagonal k, ∑ j ∈ Finset.range (k + 1),
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ •
          (EndQAlg.toEnd (PowerSeries.coeff km.1 (F ^ j)) (PowerSeries.coeff km.2 p)) :=
    Finset.sum_congr rfl fun km hkm ↦ by
      rw [Finset.mem_antidiagonal] at hkm
      rw [PowerSeries.coeff_formalExp_of_le (by simp [F]) (m := k) (by omega),
        map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Algebra.smul_def, EndQAlg.toEnd_rat_smul]
  rw [hs, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← hpow j k hk]; dsimp only [applyEndSeries]; rw [PowerSeries.coeff_mk, Finset.smul_sum]

/-- Operator divided-commutator bracket `opDivBracket Q κ x y = κ • commutatorDiv x y`. -/
noncomputable def opDivBracket {R P Ops : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    [Ring Ops] [Algebra R Ops] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) :
    Ops →ₗ[R] Ops →ₗ[R] Ops := κ • (isCentralRegularQuantization_of_algEquiv Q).commutatorDiv

@[simp, grind =] theorem opDivBracket_eq_opAdDiv {R P Ops : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    [Ring Ops] [Algebra R Ops] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x y : Ops) :
    opDivBracket Q κ x y = (opAdDiv Q κ x : Module.End R Ops) y := by rw [opAdDiv_apply]; rfl

/-- Lie commutator closure `[opAdDiv Q κ x, opAdDiv Q κ y] = opAdDiv Q κ (opDivBracket Q κ x y)`. -/
theorem lie_opAdDiv {R P Ops : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    [Ring Ops] [Algebra R Ops] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (x y : Ops) :
    ⁅opAdDiv Q κ x, opAdDiv Q κ y⁆ = opAdDiv Q κ (opDivBracket Q κ x y) := by
  refine Subtype.ext (LinearMap.ext fun z ↦ ?_)
  obtain ⟨fx, rfl⟩ := Q.surjective x; obtain ⟨fy, rfl⟩ := Q.surjective y
  obtain ⟨fz, rfl⟩ := Q.surjective z
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    opAdDiv_apply_quantize, ← map_sub]
  rw [show opDivBracket Q κ (Q fx) (Q fy) = Q (FormalStarSeries.deformedPoissonBracket c κ fx fy)
    by rw [opDivBracket_eq_opAdDiv, opAdDiv_apply_quantize, deformedHamVecField_apply c κ fx fy],
    opAdDiv_apply_quantize, ← lie_deformedHamVecField c κ fx fy]; rfl

/-- Classical Poisson-bracket Dyson = Magnus expansion through order 3 (`\eqref{U.sol}`). -/
theorem coeff_le_three_timeOrdered_classicalFlow {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (V : ℕ → P) (n : ℕ) (p : PowerSeries P) {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (timeOrderedDerivFlow (fun i ↦
        TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB (V i))) n p) =
      PowerSeries.coeff k (classicalFlow hB (PowerSeries.X * PowerSeries.C (magnusOne V n) +
        PowerSeries.X ^ 2 * PowerSeries.C (magnusBracTwo B V n) +
        PowerSeries.X ^ 3 * PowerSeries.C (magnusBracThree B V n)) (by simp) p) := by
  rw [classicalFlow_def]
  let Xham : P →ₗ[R] TauCeti.derivationLieAlgebra R P :=
    { toFun := fun f ↦ TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB f)
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by
        simp [TauCeti.derivationEquivDerivationLieAlgebra_apply, hamVecField_apply])
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by
        simp [TauCeti.derivationEquivDerivationLieAlgebra_apply, hamVecField_apply]) }
  exact coeff_le_three_timeOrdered_gen B Xham
    (fun f g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp]
      change (TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB f) : Module.End R P)
          ((TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB g) : Module.End R P) x) -
        (TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB g) : Module.End R P)
          ((TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB f) : Module.End R P) x) =
        (TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB (B f g)) : Module.End R P) x
      rw [TauCeti.derivationEquivDerivationLieAlgebra_apply,
        TauCeti.derivationEquivDerivationLieAlgebra_apply,
        TauCeti.derivationEquivDerivationLieAlgebra_apply,
        TauCeti.derivationEquivDerivationLieAlgebra_apply,
        TauCeti.derivationEquivDerivationLieAlgebra_apply,
        hamVecField_apply, hamVecField_apply, hamVecField_apply, hamVecField_apply,
        hamVecField_apply, hB.leibniz_bracket]; abel))
    (hamDerivSeq hB) (fun χ m ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      change (hamDerivSeq hB χ m : Module.End R P) x =
        (TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB (PowerSeries.coeff m χ)) :
          Module.End R P) x
      rw [hamDerivSeq_apply, TauCeti.derivationEquivDerivationLieAlgebra_apply, hamVecField_apply]))
    V n p hk (Subtype.ext (LinearMap.ext fun _ ↦ by simp [hamDerivSeq_apply]))

/-- Deformed-Poisson-bracket Dyson = Magnus expansion through order 3 (`\eqref{sS.sol}`). -/
theorem coeff_le_three_timeOrdered_fuzzyFlow {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (Vstar : ℕ → FormalStarSeries c) (n : ℕ) (ψ : PowerSeries (FormalStarSeries c))
    {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (timeOrderedDerivFlow (fun i ↦ deformedHamVecField c κ (Vstar i)) n ψ) =
      PowerSeries.coeff k (fuzzyFlow c κ (PowerSeries.X * PowerSeries.C (magnusOne Vstar n) +
        PowerSeries.X ^ 2 * PowerSeries.C (magnusBracTwo
          (FormalStarSeries.deformedPoissonBracket c κ) Vstar n) +
        PowerSeries.X ^ 3 * PowerSeries.C (magnusBracThree
          (FormalStarSeries.deformedPoissonBracket c κ) Vstar n)) (by simp) ψ) := by
  rw [fuzzyFlow_def]
  let Xdef : FormalStarSeries c →ₗ[R] TauCeti.derivationLieAlgebra R (FormalStarSeries c) :=
    { toFun := deformedHamVecField c κ
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by
        simp [deformedHamVecField_apply c κ])
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by
        simp [deformedHamVecField_apply c κ]) }
  exact coeff_le_three_timeOrdered_gen _ Xdef (lie_deformedHamVecField c κ)
    (deformedHamDerivSeq c κ) (fun χ m ↦ deformedHamDerivSeq_apply c κ χ m) Vstar n ψ hk
    (Subtype.ext (LinearMap.ext fun _ ↦ by
      simp [deformedHamDerivSeq_apply, deformedHamVecField_apply c κ]))

/-- Operator Dyson = Magnus expansion through order 3 (`\eqref{Sop.sol}`). -/
theorem coeff_le_three_timeOrdered_opAdFlow {R P Ops : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    [Ring Ops] [Algebra R Ops] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R) (Vhat : ℕ → Ops)
    (n : ℕ) (p : PowerSeries Ops) {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (timeOrderedDerivFlow (fun i ↦ opAdDiv Q κ (Vhat i)) n p) =
      PowerSeries.coeff k (opAdFlow Q κ (PowerSeries.X * PowerSeries.C (magnusOne Vhat n) +
        PowerSeries.X ^ 2 * PowerSeries.C (magnusBracTwo (opDivBracket Q κ) Vhat n) +
        PowerSeries.X ^ 3 * PowerSeries.C (magnusBracThree (opDivBracket Q κ) Vhat n)) (by simp) p)
          := by
  rw [opAdFlow_def]
  let Xop : Ops →ₗ[R] TauCeti.derivationLieAlgebra R Ops :=
    { toFun := opAdDiv Q κ
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp [opAdDiv_apply])
      map_smul' := fun r _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by
        simp [opAdDiv_apply, smul_comm r]) }
  exact coeff_le_three_timeOrdered_gen (opDivBracket Q κ) Xop (lie_opAdDiv Q κ)
    (opAdDivSeq Q κ) (fun χ m ↦ opAdDivSeq_apply Q κ χ m) Vhat n p hk
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp [opAdDivSeq_apply, opAdDiv_apply]))

end DysonMagnus

/-! ### 3. The 9-Node Classical Limit Diagram & `LIM3` Dead-End Poles -/

section LimitDiagram

variable {R P Ops : Type*} [CommRing R] [CommRing P] [Algebra R P]
  (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] [Ring Ops] [Algebra R Ops]

/-- Operator eikonal `χ̂ = Q(χ^⋆)` (`\eqref{limitE.a}`). -/
noncomputable def eikonalOp (Q : FormalStarSeries c ≃ₐ[R] Ops)
    (χstar : PowerSeries (FormalStarSeries c)) : PowerSeries Ops :=
  PowerSeries.map (Q : FormalStarSeries c →+* Ops) χstar
/-- Classical eikonal `χ = lim_{ħ→0} χ^⋆` (`\eqref{limitE.b}`). -/
noncomputable def eikonalCl (χstar : PowerSeries (FormalStarSeries c)) : PowerSeries P :=
  PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) χstar
theorem eikonalOp_def (Q : FormalStarSeries c ≃ₐ[R] Ops) (χstar : PowerSeries (FormalStarSeries c))
    :
    eikonalOp c Q χstar = PowerSeries.map (Q : FormalStarSeries c →+* Ops) χstar := by rfl
theorem eikonalCl_def (χstar : PowerSeries (FormalStarSeries c)) : eikonalCl c χstar =
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) χstar := by rfl

theorem constantCoeff_eikonalOp (Q : FormalStarSeries c ≃ₐ[R] Ops)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries.constantCoeff (eikonalOp c Q χstar) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eikonalOp_def, PowerSeries.coeff_map,
    RingHom.coe_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hχ, map_zero]
theorem constantCoeff_eikonalCl {χstar : PowerSeries (FormalStarSeries c)}
    (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries.constantCoeff (eikonalCl c χstar) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eikonalCl_def, PowerSeries.coeff_map,
    RingHom.coe_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hχ, map_zero]

/-- Operator adjoint flow `Ad_{Ŝ} = exp(ad_{χ̂/(iħ)})` (`\eqref{Sop.sol}`). -/
noncomputable def scatteringOpFlow [Algebra ℚ R] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries Ops ≃ₐ[R] PowerSeries Ops :=
  opAdFlow Q κ (eikonalOp c Q χstar) (constantCoeff_eikonalOp c Q hχ)
/-- Fuzzy S-diffeomorphism `S^⋆ = exp(X^⋆_{χ^⋆})` (`\eqref{sS.sol}`). -/
noncomputable def scatteringStarFlow [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0) :
    PowerSeries (FormalStarSeries c) ≃ₐ[R] PowerSeries (FormalStarSeries c) :=
  fuzzyFlow c κ χstar hχ
theorem scatteringStarFlow_def [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0) :
    scatteringStarFlow c κ χstar hχ = fuzzyFlow c κ χstar hχ := by rfl
/-- Classical S-symplectomorphism pullback `S^* = exp(X_χ)` (`\eqref{S.sol}`). -/
noncomputable def scatteringClFlow [Algebra ℚ R] (κ : R) (χstar : PowerSeries (FormalStarSeries c))
    (hχ : PowerSeries.constantCoeff χstar = 0) : PowerSeries P ≃ₐ[R] PowerSeries P :=
  classicalFlow (isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c :=
    c))
    κ) (eikonalCl c χstar) (constantCoeff_eikonalCl c hχ)
/-- Star-exponential `Q⁻¹(Ŝ) = exp^⋆((κ ħ⁻¹) χ^⋆)` (`\eqref{star-exp}`). -/
noncomputable def scatteringStarExp [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) : PowerSeries (FormalLaurentStar c) :=
  PowerSeries.formalExp (scaledEikonal c κ χstar)
theorem scatteringStarExp_def [Algebra ℚ R] (κ : R) (χstar : PowerSeries (FormalStarSeries c)) :
    scatteringStarExp c κ χstar = PowerSeries.formalExp (scaledEikonal c κ χstar) := by rfl

/-- Node `(1,3)` of Fig. `\ref{S-summary}`: `ad_{χ̂/(iħ)}`. -/
noncomputable def opEikonalDeriv (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) : TauCeti.derivationLieAlgebra R (PowerSeries Ops) :=
  seriesDeriv (opAdDivSeq Q κ (eikonalOp c Q χstar))
/-- Node `(2,3)` of Fig. `\ref{S-summary}`: `X^⋆_{χ^⋆}`. -/
noncomputable def starEikonalDeriv (κ : R) (χstar : PowerSeries (FormalStarSeries c)) :
    TauCeti.derivationLieAlgebra R (PowerSeries (FormalStarSeries c)) :=
  seriesDeriv (deformedHamDerivSeq c κ χstar)
/-- Node `(3,3)` of Fig. `\ref{S-summary}`: `X_χ`. -/
noncomputable def clEikonalDeriv (κ : R) (χstar : PowerSeries (FormalStarSeries c)) :
    TauCeti.derivationLieAlgebra R (PowerSeries P) :=
  seriesDeriv (hamDerivSeq (isPoissonBracket_smul
    (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) (eikonalCl c χstar))

/-- Arrow `\eqref{limitE.a}`: `Q⁻¹(χ̂) = χ^⋆`. -/
theorem map_symm_eikonalOp (Q : FormalStarSeries c ≃ₐ[R] Ops)
    (χstar : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q.symm : Ops →+* FormalStarSeries c) (eikonalOp c Q χstar) = χstar := by
  ext n; simp [eikonalOp_def]
/-- Arrow `\eqref{limitS.a}`: `Q ∘ S^⋆ = Ad_{Ŝ} ∘ Q`. -/
theorem map_quantize_scatteringStarFlow [Algebra ℚ R] (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* Ops) (scatteringStarFlow c κ χstar hχ ψ) =
      scatteringOpFlow c Q κ χstar hχ (PowerSeries.map (Q : FormalStarSeries c →+* Ops) ψ) :=
  map_quantize_fuzzyFlow Q κ χstar hχ ψ
/-- Arrow `\eqref{limitS.b}`: `ħ → 0` limit `evalZero c (S^⋆ ψ) = S^* (evalZero c ψ)`. -/
theorem map_evalZero_scatteringStarFlow [Algebra ℚ R] (κ : R)
    (χstar : PowerSeries (FormalStarSeries c)) (hχ : PowerSeries.constantCoeff χstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)
        (scatteringStarFlow c κ χstar hχ ψ) = scatteringClFlow c κ χstar hχ
          (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) ψ) :=
  map_evalZero_fuzzyFlow c κ χstar hχ ψ
/-- Intertwining `(1,3) ↔ (2,3)` in Fig. `\ref{S-summary}`. -/
theorem map_quantize_starEikonalDeriv (Q : FormalStarSeries c ≃ₐ[R] Ops) (κ : R)
    (χstar ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* Ops)
        ((starEikonalDeriv c κ χstar : Module.End R (PowerSeries (FormalStarSeries c))) ψ) =
      (opEikonalDeriv c Q κ χstar : Module.End R (PowerSeries Ops))
        (PowerSeries.map (Q : FormalStarSeries c →+* Ops) ψ) := by
  ext n; simp only [starEikonalDeriv, opEikonalDeriv, coeff_seriesDeriv, eikonalOp_def,
    opAdDivSeq_apply, deformedHamDerivSeq_apply, PowerSeries.coeff_map, RingHom.coe_coe, map_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [opAdDiv_apply_quantize]
/-- Classical limit `(2,3) → (3,3)` in Fig. `\ref{S-summary}`. -/
theorem map_evalZero_starEikonalDeriv (κ : R) (χstar ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)
        ((starEikonalDeriv c κ χstar : Module.End R (PowerSeries (FormalStarSeries c))) ψ) =
      (clEikonalDeriv c κ χstar : Module.End R (PowerSeries P))
        (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) ψ) := by
  ext n; simp only [starEikonalDeriv, clEikonalDeriv, coeff_seriesDeriv, eikonalCl_def,
    deformedHamDerivSeq_apply, hamDerivSeq_apply, PowerSeries.coeff_map, RingHom.coe_coe, map_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by
    rw [deformedHamVecField_apply c κ, FormalStarSeries.evalZero_deformedPoissonBracket κ]; simp
/-- Conjugation `(2,1) ↔ (2,2)` in Fig. `\ref{S-summary}`. -/
theorem scatteringStarExp_conj [Algebra ℚ R] (κ : R) (χstar : PowerSeries (FormalStarSeries c))
    (hχ : PowerSeries.constantCoeff χstar = 0) (ψ : PowerSeries (FormalStarSeries c)) :
    scatteringStarExp c κ χstar * PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+*
        FormalLaurentStar c) ψ * PowerSeries.formalExp (-scaledEikonal c κ χstar) =
      PowerSeries.map (ofRegular (c := c) : FormalStarSeries c →+* FormalLaurentStar c)
        (scatteringStarFlow c κ χstar hχ ψ) := formalExp_scaledEikonal_conj κ χstar hχ ψ

private theorem commute_scaledParam (κ : R) (p : PowerSeries (FormalLaurentStar c)) :
    Commute (PowerSeries.C (algebraMap R (FormalLaurentStar c) κ * invFormalParam)) p := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    (Commute.mul_left (Algebra.commute_algebraMap_left κ _) (commute_invFormalParam _)).eq]

private theorem coeff_pow_eq_zero_of_lt {B : Type*} [Ring B] {u : PowerSeries B}
    (hu : PowerSeries.constantCoeff u = 0) : ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (u ^ k) = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h0 : ij.1 = 0
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hu, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hu (k := k) (n := ij.2) (by omega), mul_zero]

private theorem coeff_pow_self_of_constantCoeff_zero {B : Type*} [Ring B] {f : PowerSeries B}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ n : ℕ, PowerSeries.coeff n (f ^ n) = PowerSeries.coeff 1 f ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 1)]
    · rw [coeff_pow_self_of_constantCoeff_zero hf n, pow_succ]
    · rintro ⟨a, _ | b⟩ hmem hne
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
      · rw [Finset.mem_antidiagonal] at hmem
        by_cases ha : a < n
        · rw [coeff_pow_eq_zero_of_lt hf ha, zero_mul]
        · exact (hne (Prod.ext (by omega) (by omega))).elim
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim

private theorem invFormalParam_pow_mul_formalParam_pow_ofRegular (k n : ℕ) (hk : k ≤ n)
    (f : FormalStarSeries c) : (invFormalParam : FormalLaurentStar c) ^ n *
        ofRegular (FormalStarSeries.formalParam c ^ (n - k) * f) =
      (invFormalParam : FormalLaurentStar c) ^ k * ofRegular f := by
  have hid : (invFormalParam : FormalLaurentStar c) ^ (n - k) *
      ofRegular (FormalStarSeries.formalParam c ^ (n - k)) = 1 := by
    induction (n - k) with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ, map_mul, mul_assoc, ← mul_assoc _ (ofRegular _),
        ih, one_mul, invFormalParam_mul_ofRegular_formalParam]
  rw [show n = k + (n - k) by omega, pow_add, mul_assoc, map_mul,
    show k + (n - k) - k = n - k by omega, ← mul_assoc _ (ofRegular _), hid, one_mul]

/-- Explicit `ħ^{-n}` Laurent numerator for `coeff n (scatteringStarExp c κ χstar)` (`LIM3`). -/
theorem exists_coeff_scatteringStarExp_eq_mk [Algebra ℚ R] (κ : R)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0) (n : ℕ) :
    ∃ F : FormalStarSeries c,
      PowerSeries.coeff n (scatteringStarExp c κ χstar) = FormalLaurentStar.mk (n, F) ∧
        F.coeff 0 =
          algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • (κ • (χstar.coeff 1).coeff 0) ^ n := by
  let u : ℕ → FormalStarSeries c := fun k ↦ algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ •
    (algebraMap R (FormalStarSeries c) κ ^ k * PowerSeries.coeff n (χstar ^ k))
  let F : FormalStarSeries c :=
    ∑ k ∈ Finset.range (n + 1), FormalStarSeries.formalParam c ^ (n - k) * u k
  refine ⟨F, ?_, ?_⟩
  · rw [← invFormalParam_pow_mul_ofRegular n F, scatteringStarExp_def, PowerSeries.coeff_formalExp,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [invFormalParam_pow_mul_formalParam_pow_ofRegular c k n hk (u k), scaledEikonal_def,
      (commute_scaledParam c κ _).mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, RingHom.coe_coe,
      (Algebra.commute_algebraMap_left κ invFormalParam).mul_pow]
    dsimp only [u]
    rw [Algebra.smul_def, map_mul, map_mul, map_pow ofRegular, (ofRegular (c := c)).commutes κ,
      (ofRegular (c := c)).commutes (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹),
      algebraMap_rat_eq_map (B := FormalLaurentStar c) (R := R),
      ← mul_assoc (invFormalParam ^ k),
      ((commute_invFormalParam (algebraMap ℚ (FormalLaurentStar c)
        (Nat.factorial k : ℚ)⁻¹)).pow_left k).eq,
      mul_assoc (algebraMap ℚ (FormalLaurentStar c) _),
      ← mul_assoc (invFormalParam ^ k),
      ((commute_invFormalParam (algebraMap R (FormalLaurentStar c) κ ^ k)).pow_left k).eq]
  · dsimp only [F]; rw [← FormalStarSeries.evalZero_apply, map_sum, Finset.sum_eq_single n]
    · simp only [Nat.sub_self, pow_zero, one_mul, u, map_smul, map_mul, map_pow,
        FormalStarSeries.evalZero_apply, FormalStarSeries.coeff_zero_algebraMap,
        coeff_pow_self_of_constantCoeff_zero hχ n, ← mul_pow, ← Algebra.smul_def]
    · intro k hk hkn; rw [Finset.mem_range] at hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
        (Nat.lt_succ_iff.mp hk) hkn))
      rw [hm, pow_succ', mul_assoc, FormalStarSeries.evalZero_apply,
        FormalStarSeries.coeff_zero_mul, FormalStarSeries.coeff_zero_formalParam, zero_mul]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Dead-end `\Sec{LIM3}` (`\eqref{star-exp}`): `coeff n` has an `ħ^{-n}` pole. -/
theorem not_isRegularAtZero_coeff_scatteringStarExp [Algebra ℚ R] (κ : R)
    {χstar : PowerSeries (FormalStarSeries c)} (hχ : PowerSeries.constantCoeff χstar = 0)
    {n : ℕ} (hn : 1 ≤ n) (hne : (κ • (χstar.coeff 1).coeff 0) ^ n ≠ 0) :
    ¬ IsRegularAtZero (PowerSeries.coeff n (scatteringStarExp c κ χstar)) := by
  obtain ⟨F, hF, hF0⟩ := exists_coeff_scatteringStarExp_eq_mk c κ hχ n
  rw [hF, not_isRegularAtZero_mk_iff]; refine ⟨0, hn, fun hz ↦ hne ?_⟩
  have hcan : (algebraMap ℚ R (Nat.factorial n : ℚ)) • F.coeff 0 = 0 := by rw [hz, smul_zero]
  rwa [hF0, smul_smul, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),
    map_one, one_smul] at hcan

end LimitDiagram
end Papers.arxiv_2512_23100
