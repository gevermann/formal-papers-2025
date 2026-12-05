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

public import PaperLib.Algebra.QuantizationMomentumMap.FormalStar
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Papers.arxiv_2512_23100.Defs

/-!
# Classical Symplectomorphism Pullbacks and Fuzzy Phase-Space Diffeomorphisms

This module formalizes classical Hamiltonian vector fields, symplectomorphism pullbacks, deformed
Hamiltonian vector fields, fuzzy diffeomorphisms on `FormalStarSeries c`, their `ħ → 0`
semiclassical limit, and trace cyclicity / quasiprobability conservation for Joon-Hwi Kim, *Phase
Space Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.23100».hamVecField`, `Papers.«arxiv-2512.23100».liftedPoissonBracket`,
  `Papers.«arxiv-2512.23100».classicalFlow`,
  `Papers.«arxiv-2512.23100».isPoissonAlgHom_classicalFlow`: classical Hamiltonian vector fields,
  coefficientwise lifted Poisson brackets, and Poisson-preserving symplectomorphism pullbacks.
* `Papers.«arxiv-2512.23100».deformedHamVecField`, `Papers.«arxiv-2512.23100».fuzzyFlow`,
  `Papers.«arxiv-2512.23100».map_evalZero_fuzzyFlow`: deformed Hamiltonian vector fields,
  star-preserving fuzzy diffeomorphisms, and their `ħ → 0` classical limit.
* `Papers.«arxiv-2512.23100».liftedTrace`, `Papers.«arxiv-2512.23100».liftedTrace_mul_comm_iff`,
  `Papers.«arxiv-2512.23100».liftedTrace_coeff_fuzzyFlow`,
  `Papers.«arxiv-2512.23100».liftedTrace_coeff_fuzzyFlow_mul`: phase-space trace cyclicity,
  conservation of total quasiprobability, and expectation-value adjoint transfer.

## Source correspondence

From `body.tex`:
* `\Sec{CLAS}`: `\eqref{X}`, `\eqref{ag.diff}`, `\eqref{Xcomm}`, `\eqref{ag.Diff}`,
  `\eqref{U-in-Diff}`.
* `\Sec{IQMAP}` & `\Sec{TFUZ}`: `\eqref{star-pb}`, `\eqref{sX}`, `\eqref{ag.sdiff}`,
  `\eqref{sXcomm}`, `\eqref{ag.sDiff}`, `\eqref{sU-in-Diff}`, `\eqref{trace-swap-def}`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2512_23100

/-! ### 1. Classical Phase Space, Hamiltonian Vector Fields, and Symplectomorphism Pullbacks -/

section ClassicalPhaseSpace

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

private noncomputable def seriesBilin (L₀ : P →ₗ[R] P →ₗ[R] P) :
    PowerSeries P →ₗ[R] PowerSeries P →ₗ[R] PowerSeries P :=
  LinearMap.mk₂ R
    (fun f₁ f₂ ↦ PowerSeries.mk fun n ↦
      ∑ ij ∈ Finset.antidiagonal n, L₀ (PowerSeries.coeff ij.1 f₁) (PowerSeries.coeff ij.2 f₂))
    (fun f₁ f₂ g ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun r f₁ f₂ ↦ by ext n; simp [Finset.smul_sum])
    (fun f₁ f₂ g ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun r f₁ f₂ ↦ by ext n; simp [Finset.smul_sum])

/-- Scalar multiple of an algebraic Poisson bracket remains a Poisson bracket. -/
theorem isPoissonBracket_smul {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (κ : R) :
    (κ • B).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by simp [hB.apply_self], fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_add, hB.jacobi, smul_zero]
  · simp only [LinearMap.smul_apply, hB.leibniz_right, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Classical Hamiltonian vector field `X_f = {f, ·}` associated with `f : P`. -/
def hamVecField {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f : P) :
    Derivation R P P :=
  hB.hamiltonianDerivation f

/-- Definitional unfolding of `hamVecField`. -/
theorem hamVecField_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f : P) :
    hamVecField hB f = hB.hamiltonianDerivation f := by
  rfl

@[simp, grind =]
theorem hamVecField_apply {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g : P) :
    hamVecField hB f g = B f g :=
  hB.hamiltonianDerivation_apply f g

/-- Additivity of a Hamiltonian vector field on classical observables. -/
theorem hamVecField_add_right {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g h : P) :
    hamVecField hB f (g + h) = hamVecField hB f g + hamVecField hB f h :=
  map_add (hamVecField hB f) g h

/-- Pointwise product Leibniz rule for a Hamiltonian vector field. -/
theorem hamVecField_mul_right {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g h : P) :
    hamVecField hB f (g * h) = hamVecField hB f g * h + g * hamVecField hB f h := by
  simp only [hamVecField_apply]
  exact hB.leibniz_right f g h

/-- Poisson-bracket derivation property of a Hamiltonian vector field. -/
theorem hamVecField_poissonBracket {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f g h : P) :
    hamVecField hB f (B g h) = B (hamVecField hB f g) h + B g (hamVecField hB f h) := by
  simp only [hamVecField_apply]
  exact hB.leibniz_bracket f g h

/-- Jacobi commutator closure `[X_f, X_g] = X_{{f, g}}` of Hamiltonian vector fields. -/
theorem lie_hamVecField {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g : P) :
    ⁅hamVecField hB f, hamVecField hB g⁆ = hamVecField hB (B f g) :=
  hB.commutator_hamiltonianDerivation f g

/-- Coefficientwise extension of a bilinear bracket `B` on `P` to `PowerSeries P`. -/
noncomputable def liftedPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) :
    PowerSeries P →ₗ[R] PowerSeries P →ₗ[R] PowerSeries P :=
  seriesBilin B

/-- Definitional unfolding of `liftedPoissonBracket`. -/
theorem liftedPoissonBracket_def (B : P →ₗ[R] P →ₗ[R] P) (f₁ f₂ : PowerSeries P) :
    liftedPoissonBracket B f₁ f₂ =
      PowerSeries.mk fun n ↦
        ∑ ij ∈ Finset.antidiagonal n,
          B (PowerSeries.coeff ij.1 f₁) (PowerSeries.coeff ij.2 f₂) := by
  rfl

@[simp, grind =]
theorem coeff_liftedPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) (f₁ f₂ : PowerSeries P) (n : ℕ) :
    PowerSeries.coeff n (liftedPoissonBracket B f₁ f₂) =
      ∑ ij ∈ Finset.antidiagonal n, B (PowerSeries.coeff ij.1 f₁) (PowerSeries.coeff ij.2 f₂) := by
  rw [liftedPoissonBracket_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem liftedPoissonBracket_C_C (B : P →ₗ[R] P →ₗ[R] P) (f g : P) :
    liftedPoissonBracket B (PowerSeries.C f) (PowerSeries.C g) = PowerSeries.C (B f g) := by
  ext n
  rw [coeff_liftedPoissonBracket]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_C]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases ij with ⟨_ | i, _ | j⟩
    · omega
    · simp [PowerSeries.coeff_succ_C]
    · simp [PowerSeries.coeff_succ_C]
    · simp [PowerSeries.coeff_succ_C]

/-- If `B` is a Poisson bracket on `P`, then `liftedPoissonBracket B` is a Poisson bracket on
`PowerSeries P`. -/
theorem isPoissonBracket_liftedPoissonBracket {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    (liftedPoissonBracket B).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun F ↦ ?_, fun F₁ F₂ F₃ ↦ ?_, fun F₁ F₂ F₃ ↦ ?_⟩
  · ext n
    rw [coeff_liftedPoissonBracket, map_zero]
    let sLt := (Finset.antidiagonal n).filter fun ij ↦ ij.1 < ij.2
    let sEq := (Finset.antidiagonal n).filter fun ij ↦ ij.1 = ij.2
    let sGt := (Finset.antidiagonal n).filter fun ij ↦ ij.2 < ij.1
    have hpart : Finset.antidiagonal n = (sLt ∪ sEq) ∪ sGt := by
      ext ⟨i, j⟩
      simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨fun h ↦ by
        rcases lt_trichotomy i j with hij | hij | hij
        · exact Or.inl (Or.inl ⟨h, hij⟩)
        · exact Or.inl (Or.inr ⟨h, hij⟩)
        · exact Or.inr ⟨h, hij⟩,
        by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    have hdisj1 : Disjoint sLt sEq :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt (Finset.mem_filter.mp h1).2)
        (Finset.mem_filter.mp h2).2
    have hdisj2 : Disjoint (sLt ∪ sEq) sGt :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have hgt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hlt | heq
        · exact lt_asymm (Finset.mem_filter.mp hlt).2 hgt
        · exact (ne_of_gt hgt) (Finset.mem_filter.mp heq).2
    rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hEq0 : ∑ ij ∈ sEq, B (PowerSeries.coeff ij.1 F) (PowerSeries.coeff ij.2 F) = 0 :=
      Finset.sum_eq_zero fun ij hij ↦ by
        rw [(Finset.mem_filter.mp hij).2, hB.apply_self]
    have hGt :
        (∑ ij ∈ sGt, B (PowerSeries.coeff ij.1 F) (PowerSeries.coeff ij.2 F)) =
        ∑ ij ∈ sLt, B (PowerSeries.coeff ij.2 F) (PowerSeries.coeff ij.1 F) :=
      Finset.sum_nbij' Prod.swap Prod.swap
        (fun ⟨i, j⟩ h ↦ by
          simp only [sGt, sLt, Finset.mem_filter, Finset.mem_antidiagonal, Prod.swap] at h ⊢
          exact ⟨by omega, h.2⟩)
        (fun ⟨i, j⟩ h ↦ by
          simp only [sGt, sLt, Finset.mem_filter, Finset.mem_antidiagonal, Prod.swap] at h ⊢
          exact ⟨by omega, h.2⟩)
        (fun _ _ ↦ Prod.swap_swap _)
        (fun _ _ ↦ Prod.swap_swap _)
        (fun _ _ ↦ rfl)
    rw [hEq0, add_zero, hGt, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun ij _ ↦ by rw [hB.skew _ (PowerSeries.coeff ij.1 F), add_neg_cancel]
  · ext n
    simp only [map_add, coeff_liftedPoissonBracket]
    simp only [map_sum, map_zero]
    let T := (Finset.antidiagonal n).sigma fun ab ↦ Finset.antidiagonal ab.2
    have h1 :
        (∑ ij ∈ Finset.antidiagonal n, ∑ kl ∈ Finset.antidiagonal ij.2,
          B (PowerSeries.coeff ij.1 F₁)
            (B (PowerSeries.coeff kl.1 F₂) (PowerSeries.coeff kl.2 F₃))) =
        ∑ t ∈ T, B (PowerSeries.coeff t.1.1 F₁)
          (B (PowerSeries.coeff t.2.1 F₂) (PowerSeries.coeff t.2.2 F₃)) :=
      Finset.sum_sigma' (Finset.antidiagonal n) (fun ab ↦ Finset.antidiagonal ab.2)
        (fun ij kl ↦ B (PowerSeries.coeff ij.1 F₁)
          (B (PowerSeries.coeff kl.1 F₂) (PowerSeries.coeff kl.2 F₃)))
    have h2 :
        (∑ ij ∈ Finset.antidiagonal n, ∑ kl ∈ Finset.antidiagonal ij.2,
          B (PowerSeries.coeff ij.1 F₂)
            (B (PowerSeries.coeff kl.1 F₃) (PowerSeries.coeff kl.2 F₁))) =
        ∑ t ∈ T, B (PowerSeries.coeff t.2.1 F₂)
          (B (PowerSeries.coeff t.2.2 F₃) (PowerSeries.coeff t.1.1 F₁)) := by
      rw [Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨j, _⟩, ⟨k, i⟩⟩ ↦ ⟨(i, j + k), (j, k)⟩)
        (fun ⟨⟨i, _⟩, ⟨j, k⟩⟩ ↦ ⟨(j, k + i), (k, i)⟩)
        (fun ⟨⟨j, s⟩, ⟨k, i⟩⟩ h ↦ by
          simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, s⟩, ⟨j, k⟩⟩ h ↦ by
          simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨j, s⟩, ⟨k, i⟩⟩ h ↦ by
          rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at h
          exact Sigma.ext (Prod.ext rfl (by dsimp only; exact h.2)) (heq_of_eq rfl))
        (fun ⟨⟨i, s⟩, ⟨j, k⟩⟩ h ↦ by
          rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at h
          exact Sigma.ext (Prod.ext rfl (by dsimp only; exact h.2)) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    have h3 :
        (∑ ij ∈ Finset.antidiagonal n, ∑ kl ∈ Finset.antidiagonal ij.2,
          B (PowerSeries.coeff ij.1 F₃)
            (B (PowerSeries.coeff kl.1 F₁) (PowerSeries.coeff kl.2 F₂))) =
        ∑ t ∈ T, B (PowerSeries.coeff t.2.2 F₃)
          (B (PowerSeries.coeff t.1.1 F₁) (PowerSeries.coeff t.2.1 F₂)) := by
      rw [Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨k, _⟩, ⟨i, j⟩⟩ ↦ ⟨(i, j + k), (j, k)⟩)
        (fun ⟨⟨i, _⟩, ⟨j, k⟩⟩ ↦ ⟨(k, i + j), (i, j)⟩)
        (fun ⟨⟨k, s⟩, ⟨i, j⟩⟩ h ↦ by
          simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, s⟩, ⟨j, k⟩⟩ h ↦ by
          simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨k, s⟩, ⟨i, j⟩⟩ h ↦ by
          rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at h
          exact Sigma.ext (Prod.ext rfl (by dsimp only; exact h.2)) (heq_of_eq rfl))
        (fun ⟨⟨i, s⟩, ⟨j, k⟩⟩ h ↦ by
          rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at h
          exact Sigma.ext (Prod.ext rfl (by dsimp only; exact h.2)) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun t _ ↦ hB.jacobi _ _ _
  · ext n
    simp only [map_add, coeff_liftedPoissonBracket, PowerSeries.coeff_mul, map_sum,
      hB.leibniz_right, Finset.sum_add_distrib]
    have hL :
        (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
          B (PowerSeries.coeff ij.1 F₁) (PowerSeries.coeff ab.1 F₂) * PowerSeries.coeff ab.2 F₃) =
        ∑ rs ∈ Finset.antidiagonal n,
          (∑ ia ∈ Finset.antidiagonal rs.1,
            B (PowerSeries.coeff ia.1 F₁) (PowerSeries.coeff ia.2 F₂)) *
            PowerSeries.coeff rs.2 F₃ := by
      simp_rw [Finset.sum_mul, Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(i + a, b), (i, a)⟩)
        (fun ⟨⟨_, b⟩, ⟨i, a⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
          exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    have hR :
        (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
          PowerSeries.coeff ab.1 F₂ * B (PowerSeries.coeff ij.1 F₁) (PowerSeries.coeff ab.2 F₃)) =
        ∑ rs ∈ Finset.antidiagonal n,
          PowerSeries.coeff rs.1 F₂ *
            (∑ ib ∈ Finset.antidiagonal rs.2,
              B (PowerSeries.coeff ib.1 F₁) (PowerSeries.coeff ib.2 F₃)) := by
      simp_rw [Finset.mul_sum, Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(a, i + b), (i, b)⟩)
        (fun ⟨⟨a, _⟩, ⟨i, b⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hL, hR]

/-- Sequence of Hamiltonian derivations `m ↦ X_{G_m}` generated by `G : PowerSeries P`. -/
noncomputable def hamDerivSeq {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (G : PowerSeries P) : ℕ → TauCeti.derivationLieAlgebra R P :=
  fun m ↦ TauCeti.derivationEquivDerivationLieAlgebra (hamVecField hB (PowerSeries.coeff m G))

/-- Definitional unfolding of `hamDerivSeq`. -/
theorem hamDerivSeq_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (G : PowerSeries P) :
    hamDerivSeq hB G =
      fun m ↦ TauCeti.derivationEquivDerivationLieAlgebra
        (hamVecField hB (PowerSeries.coeff m G)) := by
  rfl

@[simp, grind =]
theorem hamDerivSeq_apply {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (G : PowerSeries P)
    (m : ℕ) (f : P) :
    (hamDerivSeq hB G m : Module.End R P) f = B (PowerSeries.coeff m G) f := by
  simp [hamDerivSeq_def]

theorem hamDerivSeq_zero_of_constantCoeff_eq_zero {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {G : PowerSeries P} (hG : PowerSeries.constantCoeff G = 0) :
    hamDerivSeq hB G 0 = 0 := by
  refine TauCeti.derivationLieAlgebra.ext fun f ↦ ?_
  simp [hG]

@[simp]
theorem hamDerivSeq_neg {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (G : PowerSeries P) :
    hamDerivSeq hB (-G) = -hamDerivSeq hB G := by
  ext m f : 2
  simp [hamDerivSeq_def]

/-- Exponentiated classical Hamiltonian flow `exp(X_G) : PowerSeries P ≃ₐ[R] PowerSeries P`
implementing the pullback of a symplectomorphism generated by `G` (`constantCoeff G = 0`). -/
noncomputable def classicalFlow [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (G : PowerSeries P) (hG : PowerSeries.constantCoeff G = 0) :
    PowerSeries P ≃ₐ[R] PowerSeries P :=
  expSeriesDeriv (hamDerivSeq hB G) (hamDerivSeq_zero_of_constantCoeff_eq_zero hB hG)

/-- Definitional unfolding of `classicalFlow`. -/
theorem classicalFlow_def [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (G : PowerSeries P) (hG : PowerSeries.constantCoeff G = 0) :
    classicalFlow hB G hG =
      expSeriesDeriv (hamDerivSeq hB G) (hamDerivSeq_zero_of_constantCoeff_eq_zero hB hG) := by
  rfl

@[simp, grind =]
theorem coeff_classicalFlow [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (G : PowerSeries P) (hG : PowerSeries.constantCoeff G = 0) (F : PowerSeries P) (n : ℕ) :
    PowerSeries.coeff n (classicalFlow hB G hG F) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (k ! : ℚ)⁻¹ •
          PowerSeries.coeff n
            (((seriesDeriv (hamDerivSeq hB G) : Module.End R (PowerSeries P)) ^ k) F) := by
  rw [classicalFlow_def, coeff_expSeriesDeriv]

@[simp]
theorem classicalFlow_symm [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (G : PowerSeries P) (hG : PowerSeries.constantCoeff G = 0) :
    (classicalFlow hB G hG).symm = classicalFlow hB (-G) (by simp [hG]) := by
  refine AlgEquiv.ext fun F ↦ ?_
  simp [classicalFlow_def]

/-- Classical Hamiltonian flows preserve the lifted Poisson bracket (symplectomorphism pullback
identity `U^* {φ, ψ} = {U^* φ, U^* ψ}`). -/
theorem isPoissonAlgHom_classicalFlow [Algebra ℚ R] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (G : PowerSeries P) (hG : PowerSeries.constantCoeff G = 0) :
    LinearMap.IsPoissonAlgHom (liftedPoissonBracket B) (liftedPoissonBracket B)
      (classicalFlow hB G hG).toAlgHom := by
  rw [LinearMap.isPoissonAlgHom_iff]
  intro F₁ F₂
  rw [classicalFlow_def]
  refine expSeriesDeriv_map_bilin (liftedPoissonBracket B)
    (fun n x₁ x₂ y₁ y₂ hx hy ↦ by
      simp only [coeff_liftedPoissonBracket]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [hx ij.1 (by omega), hy ij.2 (by omega)])
    (fun {i j n x' y'} hx' hy' hn ↦ by
      simp only [coeff_liftedPoissonBracket]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : ab.1 < i
      · rw [hx' ab.1 ha, map_zero, LinearMap.zero_apply]
      · rw [hy' ab.2 (by omega), map_zero])
    (hamDerivSeq_zero_of_constantCoeff_eq_zero hB hG)
    (fun x' y' ↦ ?_) F₁ F₂
  ext n
  rw [map_add, coeff_seriesDeriv, coeff_liftedPoissonBracket, coeff_liftedPoissonBracket]
  have hL0 :
      (∑ ij ∈ Finset.antidiagonal n,
        (hamDerivSeq hB G ij.1 : Module.End R P)
          (PowerSeries.coeff ij.2 (liftedPoissonBracket B x' y'))) =
      ∑ ij ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff ij.1 G)
          (∑ ab ∈ Finset.antidiagonal ij.2,
            B (PowerSeries.coeff ab.1 x') (PowerSeries.coeff ab.2 y')) := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hamDerivSeq_apply, coeff_liftedPoissonBracket]
  have hS :
      (∑ ij ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff ij.1 G)
          (∑ ab ∈ Finset.antidiagonal ij.2,
            B (PowerSeries.coeff ab.1 x') (PowerSeries.coeff ab.2 y'))) =
      ∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
        (B (B (PowerSeries.coeff ij.1 G) (PowerSeries.coeff ab.1 x'))
            (PowerSeries.coeff ab.2 y') +
          B (PowerSeries.coeff ab.1 x')
            (B (PowerSeries.coeff ij.1 G) (PowerSeries.coeff ab.2 y'))) := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ hB.leibniz_bracket _ _ _
  have hL1 :
      (∑ ij ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff ij.1
            ((seriesDeriv (hamDerivSeq hB G) : Module.End R (PowerSeries P)) x'))
          (PowerSeries.coeff ij.2 y')) =
      ∑ rs ∈ Finset.antidiagonal n,
        B (∑ ia ∈ Finset.antidiagonal rs.1,
            B (PowerSeries.coeff ia.1 G) (PowerSeries.coeff ia.2 x'))
          (PowerSeries.coeff rs.2 y') := by
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    rw [coeff_seriesDeriv]
    simp only [hamDerivSeq_apply]
  have hR1 :
      (∑ ij ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff ij.1 x')
          (PowerSeries.coeff ij.2
            ((seriesDeriv (hamDerivSeq hB G) : Module.End R (PowerSeries P)) y'))) =
      ∑ rs ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff rs.1 x')
          (∑ ib ∈ Finset.antidiagonal rs.2,
            B (PowerSeries.coeff ib.1 G) (PowerSeries.coeff ib.2 y')) := by
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    rw [coeff_seriesDeriv]
    simp only [hamDerivSeq_apply]
  rw [hL0, hS, hL1, hR1]
  simp_rw [Finset.sum_add_distrib]
  have hL :
      (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
        B (B (PowerSeries.coeff ij.1 G) (PowerSeries.coeff ab.1 x'))
          (PowerSeries.coeff ab.2 y')) =
      ∑ rs ∈ Finset.antidiagonal n,
        B (∑ ia ∈ Finset.antidiagonal rs.1,
            B (PowerSeries.coeff ia.1 G) (PowerSeries.coeff ia.2 x'))
          (PowerSeries.coeff rs.2 y') := by
    simp_rw [map_sum, LinearMap.sum_apply, Finset.sum_sigma']
    exact Finset.sum_nbij'
      (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(i + a, b), (i, a)⟩)
      (fun ⟨⟨_, b⟩, ⟨i, a⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
      (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
      (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
      (fun _ _ ↦ rfl)
  have hR :
      (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
        B (PowerSeries.coeff ab.1 x') (B (PowerSeries.coeff ij.1 G) (PowerSeries.coeff ab.2 y'))) =
      ∑ rs ∈ Finset.antidiagonal n,
        B (PowerSeries.coeff rs.1 x')
          (∑ ib ∈ Finset.antidiagonal rs.2,
            B (PowerSeries.coeff ib.1 G) (PowerSeries.coeff ib.2 y')) := by
    simp_rw [map_sum, Finset.sum_sigma']
    exact Finset.sum_nbij'
      (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(a, i + b), (i, b)⟩)
      (fun ⟨⟨a, _⟩, ⟨i, b⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
      (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
      (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
      (fun _ _ ↦ rfl)
  rw [hL, hR]

end ClassicalPhaseSpace

/-! ### 2. Fuzzy Phase Space, Deformed Poisson Bracket, Fuzzy Flows, and Trace Cyclicity -/

section FuzzyPhaseSpace

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]

/-- Deformed Hamiltonian vector field `X^⋆_f = {f, ·}^⋆` on `FormalStarSeries c`. -/
noncomputable def deformedHamVecField (κ : R) (f : FormalStarSeries c) :
    TauCeti.derivationLieAlgebra R (FormalStarSeries c) :=
  FormalStarSeries.deformedHamDeriv c κ f

/-- Definitional unfolding of `deformedHamVecField`. -/
theorem deformedHamVecField_def (κ : R) (f : FormalStarSeries c) :
    deformedHamVecField c κ f = FormalStarSeries.deformedHamDeriv c κ f := by
  rfl

@[simp, grind =]
theorem deformedHamVecField_apply (κ : R) (f g : FormalStarSeries c) :
    (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g =
      FormalStarSeries.deformedPoissonBracket c κ f g := by
  rw [deformedHamVecField_def, FormalStarSeries.deformedHamDeriv_apply]

/-- Additivity of `deformedHamVecField` on fuzzy phase-space observables. -/
theorem deformedHamVecField_add_right (κ : R) (f g h : FormalStarSeries c) :
    (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) (g + h) =
      (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g +
        (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) h :=
  map_add (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g h

/-- Star-product Leibniz rule `X^⋆_f (g ⋆ h) = (X^⋆_f g) ⋆ h + g ⋆ (X^⋆_f h)`. -/
theorem deformedHamVecField_mul_right (κ : R) (f g h : FormalStarSeries c) :
    (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) (g * h) =
      (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g * h +
        g * (deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) h := by
  simp only [deformedHamVecField_apply]
  exact FormalStarSeries.deformedPoissonBracket_mul_right κ f g h

/-- Jacobi commutator closure `[X^⋆_f, X^⋆_g] = X^⋆_{{f, g}^⋆}` of deformed Hamiltonian vector
fields. -/
theorem lie_deformedHamVecField (κ : R) (f g : FormalStarSeries c) :
    ⁅deformedHamVecField c κ f, deformedHamVecField c κ g⁆ =
      deformedHamVecField c κ (FormalStarSeries.deformedPoissonBracket c κ f g) :=
  FormalStarSeries.lie_deformedHamDeriv κ f g

/-- Sequence of deformed Hamiltonian derivations `m ↦ X^⋆_{G^⋆_m}` generated by `Gstar`. -/
noncomputable def deformedHamDerivSeq (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) :
    ℕ → TauCeti.derivationLieAlgebra R (FormalStarSeries c) :=
  fun m ↦ deformedHamVecField c κ (PowerSeries.coeff m Gstar)

/-- Definitional unfolding of `deformedHamDerivSeq`. -/
theorem deformedHamDerivSeq_def (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) :
    deformedHamDerivSeq c κ Gstar =
      fun m ↦ deformedHamVecField c κ (PowerSeries.coeff m Gstar) := by
  rfl

@[simp, grind =]
theorem deformedHamDerivSeq_apply (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) (m : ℕ) :
    deformedHamDerivSeq c κ Gstar m = deformedHamVecField c κ (PowerSeries.coeff m Gstar) := by
  rfl

theorem deformedHamDerivSeq_zero_of_constantCoeff_eq_zero (κ : R)
    {Gstar : PowerSeries (FormalStarSeries c)} (hG : PowerSeries.constantCoeff Gstar = 0) :
    deformedHamDerivSeq c κ Gstar 0 = 0 := by
  simp [deformedHamDerivSeq_apply, deformedHamVecField_def, hG]

@[simp]
theorem deformedHamDerivSeq_neg (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) :
    deformedHamDerivSeq c κ (-Gstar) = -deformedHamDerivSeq c κ Gstar := by
  ext m g : 2
  simp [deformedHamDerivSeq_apply, deformedHamVecField_def]

/-- Fuzzy diffeomorphism `U^⋆ = exp(X^⋆_{G^⋆})` acting as a star-product-preserving algebra
automorphism of `PowerSeries (FormalStarSeries c)`. -/
noncomputable def fuzzyFlow [Algebra ℚ R] (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) :
    PowerSeries (FormalStarSeries c) ≃ₐ[R] PowerSeries (FormalStarSeries c) :=
  expSeriesDeriv (deformedHamDerivSeq c κ Gstar)
    (deformedHamDerivSeq_zero_of_constantCoeff_eq_zero c κ hG)

/-- Definitional unfolding of `fuzzyFlow`. -/
theorem fuzzyFlow_def [Algebra ℚ R] (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) :
    fuzzyFlow c κ Gstar hG =
      expSeriesDeriv (deformedHamDerivSeq c κ Gstar)
        (deformedHamDerivSeq_zero_of_constantCoeff_eq_zero c κ hG) := by
  rfl

@[simp, grind =]
theorem coeff_fuzzyFlow [Algebra ℚ R] (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) (ψ : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    PowerSeries.coeff n (fuzzyFlow c κ Gstar hG ψ) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (k ! : ℚ)⁻¹ •
          PowerSeries.coeff n
            (((seriesDeriv (deformedHamDerivSeq c κ Gstar) :
              Module.End R (PowerSeries (FormalStarSeries c))) ^ k) ψ) := by
  rw [fuzzyFlow_def, coeff_expSeriesDeriv]

@[simp]
theorem fuzzyFlow_symm [Algebra ℚ R] (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) :
    (fuzzyFlow c κ Gstar hG).symm = fuzzyFlow c κ (-Gstar) (by simp [hG]) := by
  refine AlgEquiv.ext fun ψ ↦ ?_
  simp [fuzzyFlow_def]

/-- Semiclassical `ħ → 0` limit: `FormalStarSeries.evalZero c` intertwines the fuzzy
diffeomorphism `fuzzyFlow` with the classical symplectomorphism pullback `classicalFlow`. -/
theorem map_evalZero_fuzzyFlow [Algebra ℚ R] (κ : R) (Gstar : PowerSeries (FormalStarSeries c))
    (hG : PowerSeries.constantCoeff Gstar = 0) (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)
        (fuzzyFlow c κ Gstar hG ψ) =
      classicalFlow
        (isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) Gstar)
        (by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            RingHom.coe_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_zero])
        (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) ψ) := by
  rw [fuzzyFlow_def, classicalFlow_def]
  refine map_expSeriesDeriv (FormalStarSeries.evalZero c) _ _ (fun m g ↦ ?_) ψ
  rw [deformedHamDerivSeq_apply, deformedHamVecField_apply, hamDerivSeq_apply,
    PowerSeries.coeff_map, RingHom.coe_coe, FormalStarSeries.evalZero_deformedPoissonBracket,
    LinearMap.smul_apply, LinearMap.smul_apply]

/-- Coefficientwise phase-space integral / trace functional `FormalStarSeries c →ₗ[R] PowerSeries R`
induced by a linear functional `τ₀ : P →ₗ[R] R`. -/
noncomputable def liftedTrace (τ₀ : P →ₗ[R] R) : FormalStarSeries c →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ τ₀ (f.coeff n)
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

/-- Definitional unfolding of `liftedTrace`. -/
theorem liftedTrace_def (τ₀ : P →ₗ[R] R) (f : FormalStarSeries c) :
    liftedTrace c τ₀ f = PowerSeries.mk fun n ↦ τ₀ (f.coeff n) := by
  rfl

@[simp, grind =]
theorem coeff_liftedTrace (τ₀ : P →ₗ[R] R) (f : FormalStarSeries c) (n : ℕ) :
    PowerSeries.coeff n (liftedTrace c τ₀ f) = τ₀ (f.coeff n) := by
  rw [liftedTrace_def, PowerSeries.coeff_mk]

private theorem liftedTrace_formalParam_mul (τ₀ : P →ₗ[R] R) (f : FormalStarSeries c) :
    liftedTrace c τ₀ (FormalStarSeries.formalParam c * f) =
      PowerSeries.X * liftedTrace c τ₀ f := by
  ext n
  rcases n with _ | n
  · rw [coeff_liftedTrace, FormalStarSeries.coeff_zero_formalParam_mul, map_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · rw [coeff_liftedTrace, FormalStarSeries.coeff_succ_formalParam_mul,
      PowerSeries.coeff_succ_X_mul, coeff_liftedTrace]

/-- Trace cyclicity equivalence: `liftedTrace c τ₀` is symmetric on star products `f ⋆ g` if and
only if it annihilates all deformed Poisson brackets `{f, g}^⋆`. -/
theorem liftedTrace_mul_comm_iff (τ₀ : P →ₗ[R] R) :
    (∀ f g : FormalStarSeries c, liftedTrace c τ₀ (f * g) = liftedTrace c τ₀ (g * f)) ↔
      (∀ f g : FormalStarSeries c,
        liftedTrace c τ₀ (FormalStarSeries.deformedPoissonBracket c 1 f g) = 0) := by
  refine ⟨fun h f g ↦ PowerSeries.X_mul_injective (R := R) ?_, fun h f g ↦ ?_⟩
  · change PowerSeries.X * liftedTrace c τ₀ (FormalStarSeries.deformedPoissonBracket c 1 f g) =
      PowerSeries.X * 0
    rw [mul_zero, ← liftedTrace_formalParam_mul,
      FormalStarSeries.formalParam_mul_deformedPoissonBracket, one_smul, map_sub, h f g, sub_self]
  · rw [← sub_eq_zero, ← map_sub]
    have hmul := FormalStarSeries.formalParam_mul_deformedPoissonBracket (c := c) 1 f g
    rw [one_smul] at hmul
    rw [← hmul, liftedTrace_formalParam_mul, h f g, mul_zero]

/-- A cyclic `liftedTrace` annihilates every deformed Hamiltonian vector field `X^⋆_f[g]`. -/
theorem liftedTrace_deformedHamVecField_eq_zero {τ₀ : P →ₗ[R] R}
    (hτ : ∀ f g : FormalStarSeries c, liftedTrace c τ₀ (f * g) = liftedTrace c τ₀ (g * f))
    (κ : R) (f g : FormalStarSeries c) :
    liftedTrace c τ₀ ((deformedHamVecField c κ f : Module.End R (FormalStarSeries c)) g) = 0 := by
  have hκ : FormalStarSeries.deformedPoissonBracket c κ f g =
      κ • FormalStarSeries.deformedPoissonBracket c 1 f g := by
    simp [FormalStarSeries.deformedPoissonBracket_def]
  rw [deformedHamVecField_apply, hκ, map_smul, (liftedTrace_mul_comm_iff c τ₀).mp hτ f g,
    smul_zero]

/-- Conservation of total quasiprobability: a cyclic `liftedTrace` is invariant at every
perturbation order under `fuzzyFlow`. -/
theorem liftedTrace_coeff_fuzzyFlow [Algebra ℚ R] {τ₀ : P →ₗ[R] R}
    (hτ : ∀ f g : FormalStarSeries c, liftedTrace c τ₀ (f * g) = liftedTrace c τ₀ (g * f))
    (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) (hG : PowerSeries.constantCoeff Gstar = 0)
    (ψ : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    liftedTrace c τ₀ (PowerSeries.coeff n (fuzzyFlow c κ Gstar hG ψ)) =
      liftedTrace c τ₀ (PowerSeries.coeff n ψ) := by
  rw [coeff_fuzzyFlow, map_sum, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk
    · exact (hk rfl).elim
    · rw [map_smul, pow_succ', mul_apply_eq_comp, coeff_seriesDeriv, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun ij _ ↦ ?_)
      rw [deformedHamDerivSeq_apply]
      exact liftedTrace_deformedHamVecField_eq_zero c hτ κ _ _
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- Expectation-value adjoint transfer under a cyclic `liftedTrace`:
`∫ (U^⋆ ρ) ⋆ f = ∫ ρ ⋆ ((U^⋆)⁻¹ f)` at every perturbation order. -/
theorem liftedTrace_coeff_fuzzyFlow_mul [Algebra ℚ R] {τ₀ : P →ₗ[R] R}
    (hτ : ∀ f g : FormalStarSeries c, liftedTrace c τ₀ (f * g) = liftedTrace c τ₀ (g * f))
    (κ : R) (Gstar : PowerSeries (FormalStarSeries c)) (hG : PowerSeries.constantCoeff Gstar = 0)
    (ρ f : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    liftedTrace c τ₀ (PowerSeries.coeff n (fuzzyFlow c κ Gstar hG ρ * f)) =
      liftedTrace c τ₀ (PowerSeries.coeff n (ρ * (fuzzyFlow c κ Gstar hG).symm f)) := by
  have hmul : fuzzyFlow c κ Gstar hG ρ * f =
      fuzzyFlow c κ Gstar hG (ρ * (fuzzyFlow c κ Gstar hG).symm f) := by
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hmul, liftedTrace_coeff_fuzzyFlow c hτ]

end FuzzyPhaseSpace

end Papers.arxiv_2512_23100
