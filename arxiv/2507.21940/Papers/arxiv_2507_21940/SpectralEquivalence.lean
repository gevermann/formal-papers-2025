module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.EquivDichotomy

import Papers.arxiv_2507_21940.MotivatingExamples


/-!
# Quotient Uniqueness and Weak-Equivalence Spectral Equality

Uniqueness of growth rates admitting both $\mu$-dichotomy and $\mu$-bounded growth on
$\mathcal{G}/\approx$ (including $\lll$-chains, Theorem `\ref{811}`) alongside its failure on
$\mathcal{G}/\sim$, and complete equality of extended dichotomy spectra and canonical resolvent
projectors under weak equivalence $\mu \sim \omega$ (Theorem `\ref{908}`(i)).

## Main declarations

- Quotient uniqueness (Thm. `\ref{811}` & `G/~` counterexamples):
  `DiscreteEquivQuot.HasDichotomy`, `DiscreteEquivQuot.HasGrowth`,
  `DiscreteEquivQuot.HasStrongDichotomy`, `ContEquivQuot.HasDichotomy`,
  `ContEquivQuot.HasGrowth`, `ContEquivQuot.HasStrongDichotomy`,
  `discreteEquivQuot_eq_of_dichotomy_of_growth`, `discreteEquivQuot_eq_of_hasStrongDichotomy`,
  `discrete_unique_strongDichotomy_on_chain`, `contEquivQuot_eq_of_dichotomy_of_growth`,
  `contEquivQuot_eq_of_hasStrongDichotomy`, `cont_unique_strongDichotomy_on_chain`,
  `DiscreteWeakQuot.HasStrongDichotomy`, `ContWeakQuot.HasStrongDichotomy`,
  `discreteWeakQuot_nonunique_strongDichotomy`, `contWeakQuot_nonunique_strongDichotomy`.
- Weak-equivalence spectral invariance (Thm. `\ref{908}`(i)):
  `HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted`, `discreteZResolvent_eq_of_weakEquiv`,
  `discreteZSpectrum_eq_of_weakEquiv`, `discreteZResolventProj_eq_of_weakEquiv`,
  `HasContUniformZMuDichotomyWith.of_weakEquiv_shifted`,
  `contExtendedResolvent_eq_of_weakEquiv`, `contExtendedSpectrum_eq_of_weakEquiv`,
  `contResolventProj_eq_of_weakEquiv`.
- Strong-equivalence endpoint invariance (Thm. `\ref{908}`(ii)(a)) and power-rescaling spectral
  correspondence: `discreteZSpectrum_bot_mem_iff_of_equiv`,
  `discreteZSpectrum_top_mem_iff_of_equiv`, `contExtendedSpectrum_bot_mem_iff_of_equiv`,
  `contExtendedSpectrum_top_mem_iff_of_equiv`, `hasDiscreteZMuDichotomyWith_rpow_iff`,
  `discreteZFiniteResolvent_rpow_iff`, `discreteZResolventProj_rpow`.

## Source correspondence

Corresponds to Theorem `\ref{811}`, its `\mathcal{G}/\sim` discussion, Theorem `\ref{908}`(i),
and Theorem `\ref{908}`(ii)(a) in Section 5 (`manuscript.tex:1207-1270`) of `arXiv:2507.21940`.

## Formalization Notes

- Theorem `\ref{908}`(ii)(b)–(e) (`manuscript.tex:1232-1236`) asserts that strong equivalence
  $\mu \approx \omega$ preserves the number, ordering, invariant projectors, and semiaxis
  containment of all spectral gaps. While endpoint membership $\pm\infty \in \Sigma_{\mu\mathrm{D}}$
  is invariant (item (a), proved below), gap count and projector invariance fail for general
  $\mu \approx \omega$ (see `Errata.lean` for a concrete counterexample where a 3-gap spectrum
  collapses to a 2-gap spectrum) and hold under positive-power rescaling $\omega = \mu^\theta$
  ($\theta > 0$).
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Theorem `\ref{811}` (uniqueness on `𝒢/≈`, failure on `𝒢/~`) -/

section UniquenessTheorem811

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate on `DiscreteEquivQuot` expressing discrete `μ`-dichotomy. -/
def DiscreteEquivQuot.HasDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) : DiscreteEquivQuot → Prop :=
  Quotient.lift (fun μ : DiscreteGrowthRate ↦ HasDiscreteZMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasDiscreteZMuDichotomy_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma discreteEquivQuot_hasDichotomy_mk (Φ : ℤ → ℤ → E →L[ℝ] E)
    (μ : DiscreteGrowthRate) :
    DiscreteEquivQuot.HasDichotomy Φ (DiscreteEquivQuot.mk μ) ↔
      HasDiscreteZMuDichotomy Φ μ := Iff.rfl

/-- Predicate on `DiscreteEquivQuot` expressing discrete `μ`-bounded growth. -/
def DiscreteEquivQuot.HasGrowth (Φ : ℤ → ℤ → E →L[ℝ] E) : DiscreteEquivQuot → Prop :=
  Quotient.lift (fun μ : DiscreteGrowthRate ↦ HasDiscreteZMuGrowth Φ μ)
    fun μ ω h ↦ propext (hasDiscreteZMuGrowth_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma discreteEquivQuot_hasGrowth_mk (Φ : ℤ → ℤ → E →L[ℝ] E)
    (μ : DiscreteGrowthRate) :
    DiscreteEquivQuot.HasGrowth Φ (DiscreteEquivQuot.mk μ) ↔
      HasDiscreteZMuGrowth Φ μ := Iff.rfl

/-- Predicate on `DiscreteEquivQuot` expressing discrete strong `μ`-dichotomy. -/
def DiscreteEquivQuot.HasStrongDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) : DiscreteEquivQuot → Prop :=
  Quotient.lift (fun μ : DiscreteGrowthRate ↦ HasDiscreteZStrongMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasDiscreteZStrongMuDichotomy_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma discreteEquivQuot_hasStrongDichotomy_mk (Φ : ℤ → ℤ → E →L[ℝ] E)
    (μ : DiscreteGrowthRate) :
    DiscreteEquivQuot.HasStrongDichotomy Φ (DiscreteEquivQuot.mk μ) ↔
      HasDiscreteZStrongMuDichotomy Φ μ := Iff.rfl

/-- Predicate on `ContEquivQuot` expressing continuous uniform `μ`-dichotomy. -/
def ContEquivQuot.HasDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) : ContEquivQuot → Prop :=
  Quotient.lift (fun μ : ContGrowthRate ↦ HasContUniformZMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasContUniformZMuDichotomy_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma contEquivQuot_hasDichotomy_mk (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ContGrowthRate) :
    ContEquivQuot.HasDichotomy Φ (ContEquivQuot.mk μ) ↔
      HasContUniformZMuDichotomy Φ μ := Iff.rfl

/-- Predicate on `ContEquivQuot` expressing continuous uniform `μ`-bounded growth. -/
def ContEquivQuot.HasGrowth (Φ : ℝ → ℝ → E →L[ℝ] E) : ContEquivQuot → Prop :=
  Quotient.lift (fun μ : ContGrowthRate ↦ HasContUniformMuGrowth Φ μ)
    fun μ ω h ↦ propext (hasContUniformMuGrowth_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma contEquivQuot_hasGrowth_mk (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ContGrowthRate) :
    ContEquivQuot.HasGrowth Φ (ContEquivQuot.mk μ) ↔
      HasContUniformMuGrowth Φ μ := Iff.rfl

/-- Predicate on `ContEquivQuot` expressing continuous uniform strong `μ`-dichotomy. -/
def ContEquivQuot.HasStrongDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) : ContEquivQuot → Prop :=
  Quotient.lift (fun μ : ContGrowthRate ↦ HasContUniformStrongMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasContUniformStrongMuDichotomy_iff_of_equiv μ.isRate ω.isRate h)

@[simp, grind =] lemma contEquivQuot_hasStrongDichotomy_mk (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ContGrowthRate) :
    ContEquivQuot.HasStrongDichotomy Φ (ContEquivQuot.mk μ) ↔
      HasContUniformStrongMuDichotomy Φ μ := Iff.rfl

/-- Uniqueness in `DiscreteEquivQuot`: at most one class `q : DiscreteEquivQuot` admits both
`μ`-dichotomy and `μ`-bounded growth for an invertible evolution family on a nontrivial space. -/
theorem discreteEquivQuot_eq_of_dichotomy_of_growth [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {q₁ q₂ : DiscreteEquivQuot}
    (h₁ : q₁.HasDichotomy Φ ∧ q₁.HasGrowth Φ)
    (h₂ : q₂.HasDichotomy Φ ∧ q₂.HasGrowth Φ) :
    q₁ = q₂ := by
  induction q₁ using DiscreteEquivQuot.ind with | _ μ =>
  induction q₂ using DiscreteEquivQuot.ind with | _ ω =>
  refine DiscreteEquivQuot.sound (isDiscreteEquiv_of_strongDichotomy hΦ μ.isRate ω.isRate ?_ ?_)
  · exact (hasDiscreteZStrongMuDichotomy_iff_evol hΦ μ.isRate).mpr h₁
  · exact (hasDiscreteZStrongMuDichotomy_iff_evol hΦ ω.isRate).mpr h₂

/-- Uniqueness on `DiscreteEquivQuot` in terms of strong `μ`-dichotomy. -/
theorem discreteEquivQuot_eq_of_hasStrongDichotomy [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {q₁ q₂ : DiscreteEquivQuot}
    (h₁ : q₁.HasStrongDichotomy Φ) (h₂ : q₂.HasStrongDichotomy Φ) :
    q₁ = q₂ := by
  induction q₁ using DiscreteEquivQuot.ind with | _ μ =>
  induction q₂ using DiscreteEquivQuot.ind with | _ ω =>
  exact DiscreteEquivQuot.sound (isDiscreteEquiv_of_strongDichotomy hΦ μ.isRate ω.isRate h₁ h₂)

/-- Theorem `\ref{811}` (discrete time): along any `⋘`-totally ordered chain `C` in
`DiscreteEquivQuot`, at most one class admits both dichotomy and bounded growth. -/
theorem discrete_unique_strongDichotomy_on_chain [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ)
    {C : Set DiscreteEquivQuot} (_ : IsChain (· ≤ ·) C) :
    ∀ q₁ ∈ C, ∀ q₂ ∈ C,
      (q₁.HasDichotomy Φ ∧ q₁.HasGrowth Φ) →
      (q₂.HasDichotomy Φ ∧ q₂.HasGrowth Φ) → q₁ = q₂ :=
  fun _ _ _ _ h₁ h₂ ↦ discreteEquivQuot_eq_of_dichotomy_of_growth hΦ h₁ h₂

/-- Uniqueness in `ContEquivQuot`: at most one class `q : ContEquivQuot` admits both uniform
`μ`-dichotomy and uniform `μ`-bounded growth on a nontrivial space. -/
theorem contEquivQuot_eq_of_dichotomy_of_growth [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {q₁ q₂ : ContEquivQuot}
    (h₁ : q₁.HasDichotomy Φ ∧ q₁.HasGrowth Φ)
    (h₂ : q₂.HasDichotomy Φ ∧ q₂.HasGrowth Φ) :
    q₁ = q₂ := by
  induction q₁ using ContEquivQuot.ind with | _ μ =>
  induction q₂ using ContEquivQuot.ind with | _ ω =>
  refine ContEquivQuot.sound (isContEquiv_of_strongDichotomy hΦ μ.isRate ω.isRate ?_ ?_)
  · exact (hasContUniformStrongMuDichotomy_iff_evol hΦ μ.isRate).mpr h₁
  · exact (hasContUniformStrongMuDichotomy_iff_evol hΦ ω.isRate).mpr h₂

/-- Uniqueness on `ContEquivQuot` in terms of strong `μ`-dichotomy. -/
theorem contEquivQuot_eq_of_hasStrongDichotomy [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {q₁ q₂ : ContEquivQuot}
    (h₁ : q₁.HasStrongDichotomy Φ) (h₂ : q₂.HasStrongDichotomy Φ) :
    q₁ = q₂ := by
  induction q₁ using ContEquivQuot.ind with | _ μ =>
  induction q₂ using ContEquivQuot.ind with | _ ω =>
  exact ContEquivQuot.sound (isContEquiv_of_strongDichotomy hΦ μ.isRate ω.isRate h₁ h₂)

/-- Theorem `\ref{811}` (continuous time): along any `⋘`-totally ordered chain `C` in
`ContEquivQuot`, at most one class admits both dichotomy and bounded growth. -/
theorem cont_unique_strongDichotomy_on_chain [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {C : Set ContEquivQuot} (_ : IsChain (· ≤ ·) C) :
    ∀ q₁ ∈ C, ∀ q₂ ∈ C,
      (q₁.HasDichotomy Φ ∧ q₁.HasGrowth Φ) →
      (q₂.HasDichotomy Φ ∧ q₂.HasGrowth Φ) → q₁ = q₂ :=
  fun _ _ _ _ h₁ h₂ ↦ contEquivQuot_eq_of_dichotomy_of_growth hΦ h₁ h₂

/-- Predicate on `DiscreteWeakQuot` expressing discrete strong `μ`-dichotomy (well-defined since
weak equivalence implies strong equivalence). -/
def DiscreteWeakQuot.HasStrongDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) : DiscreteWeakQuot → Prop :=
  Quotient.lift (fun μ : DiscreteGrowthRate ↦ HasDiscreteZStrongMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasDiscreteZStrongMuDichotomy_iff_of_equiv μ.isRate ω.isRate
      h.isDiscreteEquiv)

@[simp, grind =] lemma discreteWeakQuot_hasStrongDichotomy_mk (Φ : ℤ → ℤ → E →L[ℝ] E)
    (μ : DiscreteGrowthRate) :
    DiscreteWeakQuot.HasStrongDichotomy Φ (DiscreteWeakQuot.mk μ) ↔
      HasDiscreteZStrongMuDichotomy Φ μ := Iff.rfl

/-- Predicate on `ContWeakQuot` expressing continuous uniform strong `μ`-dichotomy. -/
def ContWeakQuot.HasStrongDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) : ContWeakQuot → Prop :=
  Quotient.lift (fun μ : ContGrowthRate ↦ HasContUniformStrongMuDichotomy Φ μ)
    fun μ ω h ↦ propext (hasContUniformStrongMuDichotomy_iff_of_equiv μ.isRate ω.isRate
      h.isContEquiv)

@[simp, grind =] lemma contWeakQuot_hasStrongDichotomy_mk (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ContGrowthRate) :
    ContWeakQuot.HasStrongDichotomy Φ (ContWeakQuot.mk μ) ↔
      HasContUniformStrongMuDichotomy Φ μ := Iff.rfl

/-- Failure of Theorem `\ref{811}` on `DiscreteWeakQuot` (`𝒢/~`): `discreteExpGrowthRate` and
its square lie on a strictly increasing 2-element chain in `DiscreteWeakQuot` and both admit strong
dichotomy for `discreteScalarRateStep discreteExpZRate`. -/
theorem discreteWeakQuot_nonunique_strongDichotomy :
    ∃ (Φ : ℤ → ℤ → ℝ →L[ℝ] ℝ) (q₁ q₂ : DiscreteWeakQuot),
      IsInvertibleDiscreteZEvol Φ ∧ IsChain (· ≤ ·) ({q₁, q₂} : Set DiscreteWeakQuot) ∧
      q₁ < q₂ ∧ q₁.HasStrongDichotomy Φ ∧ q₂.HasStrongDichotomy Φ := by
  let he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  let Φ : ℤ → ℤ → ℝ →L[ℝ] ℝ := fun k n ↦
    (discreteZEvol (discreteScalarRateStep discreteExpZRate he) k n : ℝ →L[ℝ] ℝ)
  let q₁ : DiscreteWeakQuot := DiscreteWeakQuot.mk discreteExpGrowthRate
  let q₂ : DiscreteWeakQuot :=
    DiscreteWeakQuot.mk (discreteExpGrowthRate.rpow (by norm_num : (0 : ℝ) < 2))
  have hle : q₁ ≤ q₂ := isDiscreteWeaklyFaster_rpow he (by norm_num : (1 : ℝ) ≤ 2)
  have hlt : q₁ < q₂ := lt_of_le_not_ge hle fun hge ↦
    not_isDiscreteWeakEquiv_exp_sq ⟨hge, hle⟩
  have hchain : IsChain (· ≤ ·) ({q₁, q₂} : Set DiscreteWeakQuot) := by
    intro a ha b hb hne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl hle
    · exact Or.inr hle
    · exact absurd rfl hne
  have hs₁ : q₁.HasStrongDichotomy Φ := discreteScalarRateStep_hasStrongDichotomy_self he
  have hs₂ : q₂.HasStrongDichotomy Φ :=
    (hasDiscreteZStrongMuDichotomy_iff_of_equiv he (isTwoSidedDiscreteGrowthRate_rpow he
      (by norm_num : (0 : ℝ) < 2)) isDiscreteEquiv_exp_sq.symm).mp hs₁
  exact ⟨Φ, q₁, q₂, isInvertibleDiscreteZEvol_discreteZEvol _, hchain, hlt, hs₁, hs₂⟩

/-- Failure of Theorem `\ref{811}` on `ContWeakQuot` (`𝒢/~`): `Real.exp` and `t ↦ exp(3t)` lie
on a strictly increasing 2-element chain in `ContWeakQuot` and both admit uniform strong dichotomy
for `scalarRateEvol Real.exp`. -/
theorem contWeakQuot_nonunique_strongDichotomy :
    ∃ (Φ : ℝ → ℝ → ℝ →L[ℝ] ℝ) (q₁ q₂ : ContWeakQuot),
      IsInvertibleWholeLineEvol Φ ∧ IsChain (· ≤ ·) ({q₁, q₂} : Set ContWeakQuot) ∧
      q₁ < q₂ ∧ q₁.HasStrongDichotomy Φ ∧ q₂.HasStrongDichotomy Φ := by
  let Φ : ℝ → ℝ → ℝ →L[ℝ] ℝ := scalarRateEvol Real.exp
  let μ₃ : ContGrowthRate := ⟨fun t ↦ Real.exp (3 * t), isContGrowthRate_exp_three_mul⟩
  let q₁ : ContWeakQuot := ContWeakQuot.mk contExpGrowthRate
  let q₂ : ContWeakQuot := ContWeakQuot.mk μ₃
  have h₃_eq : (fun t : ℝ ↦ Real.exp (3 * t)) = (fun t : ℝ ↦ Real.exp t ^ (3 : ℝ)) := by
    funext t; rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
  have hle : q₁ ≤ q₂ := by
    change IsContWeaklySlower Real.exp (fun t ↦ Real.exp (3 * t))
    rw [h₃_eq]
    exact isContWeaklyFaster_rpow isContGrowthRate_exp (by norm_num : (1 : ℝ) ≤ 3)
  have hlt : q₁ < q₂ := lt_of_le_not_ge hle fun hge ↦
    not_isContWeakEquiv_exp_three_mul ⟨hge, hle⟩
  have hchain : IsChain (· ≤ ·) ({q₁, q₂} : Set ContWeakQuot) := by
    intro a ha b hb hne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl hle
    · exact Or.inr hle
    · exact absurd rfl hne
  have hs₁ : q₁.HasStrongDichotomy Φ := scalarRateEvol_hasStrongDichotomy_self isContGrowthRate_exp
  have hs₂ : q₂.HasStrongDichotomy Φ :=
    (hasContUniformStrongMuDichotomy_iff_of_equiv
      isContGrowthRate_exp isContGrowthRate_exp_three_mul isContEquiv_exp_three_mul.symm).mp hs₁
  exact ⟨Φ, q₁, q₂,
    isInvertibleWholeLineEvol_scalarRateEvol isContGrowthRate_exp Real.continuous_exp,
    hchain, hlt, hs₁, hs₂⟩

end UniquenessTheorem811

/-! ### 2. Theorem `\ref{908}`(i): Complete spectral and projector equality under `~` -/

section WeakEquivSpectralEquality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weakEquiv_ratio_bounds {ι : Type*} [LinearOrder ι]
    {μ ω : ι → ℝ} (hμ : ∀ i, 0 < μ i) (hω : ∀ i, 0 < ω i)
    (hm1 : ∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ι, n ≤ k → m * (ω k / ω n) ≤ μ k / μ n)
    (hm2 : ∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ι, n ≤ k → m * (μ k / μ n) ≤ ω k / ω n) :
    ∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ι,
      m ≤ (μ k / μ n) / (ω k / ω n) ∧ (μ k / μ n) / (ω k / ω n) ≤ m⁻¹ := by
  obtain ⟨m₁, ⟨hm₁0, hm₁1⟩, hbd₁⟩ := hm1
  obtain ⟨m₂, ⟨hm₂0, hm₂1⟩, hbd₂⟩ := hm2
  refine ⟨min m₁ m₂, ⟨lt_min hm₁0 hm₂0, lt_of_le_of_lt (min_le_left _ _) hm₁1⟩, fun k n ↦ ?_⟩
  have hmin_pos : 0 < min m₁ m₂ := lt_min hm₁0 hm₂0
  have hinv_le : ∀ a b : ℝ, 0 < a → a ≤ b → b⁻¹ ≤ a⁻¹ := fun a b ha hab ↦
    inv_anti₀ ha hab
  rcases le_total n k with hnk | hkn
  · have h1 := hbd₁ k n hnk
    have h2 := hbd₂ k n hnk
    have hlo : min m₁ m₂ ≤ (μ k / μ n) / (ω k / ω n) := by
      refine (min_le_left m₁ m₂).trans ?_
      exact (le_div_iff₀ (_root_.div_pos (hω k) (hω n))).mpr h1
    have hhi : (μ k / μ n) / (ω k / ω n) ≤ (min m₁ m₂)⁻¹ := by
      refine le_trans ?_ (hinv_le _ _ hmin_pos (min_le_right m₁ m₂))
      rw [div_le_iff₀ (_root_.div_pos (hω k) (hω n))]
      have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm₂0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm₂0.ne', one_mul] at h2'
    exact ⟨hlo, hhi⟩
  · have h1 := hbd₁ n k hkn
    have h2 := hbd₂ n k hkn
    have hμ_inv : μ n / μ k = (μ k / μ n)⁻¹ := (inv_div (μ k) (μ n)).symm
    have hω_inv : ω n / ω k = (ω k / ω n)⁻¹ := (inv_div (ω k) (ω n)).symm
    rw [hμ_inv, hω_inv] at h1 h2
    have hdiv_eq : (μ k / μ n) / (ω k / ω n) = (ω k / ω n)⁻¹ / (μ k / μ n)⁻¹ := by
      field_simp [(hμ k).ne', (hμ n).ne', (hω k).ne', (hω n).ne']
    rw [hdiv_eq]
    have hlo : min m₁ m₂ ≤ (ω k / ω n)⁻¹ / (μ k / μ n)⁻¹ := by
      refine (min_le_right m₁ m₂).trans ?_
      exact (le_div_iff₀ (inv_pos.mpr (_root_.div_pos (hμ k) (hμ n)))).mpr h2
    have hhi : (ω k / ω n)⁻¹ / (μ k / μ n)⁻¹ ≤ (min m₁ m₂)⁻¹ := by
      refine le_trans ?_ (hinv_le _ _ hmin_pos (min_le_left m₁ m₂))
      rw [div_le_iff₀ (inv_pos.mpr (_root_.div_pos (hμ k) (hμ n)))]
      have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm₁0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm₁0.ne', one_mul] at h1'
    exact ⟨hlo, hhi⟩

private lemma rpow_div_le_const_of_bounds {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {m : ℝ} (γ : ℝ) (hm0 : 0 < m)
    (hm_lo : m ≤ r₁ / r₂) (hm_hi : r₁ / r₂ ≤ m⁻¹) :
    (r₂ ^ (-γ) * r₁ ^ γ) ≤ m ^ (-|γ|) := by
  have hpos : 0 < r₁ / r₂ := _root_.div_pos hr₁ hr₂
  have heq : r₂ ^ (-γ) * r₁ ^ γ = (r₁ / r₂) ^ γ := by
    rw [Real.div_rpow hr₁.le hr₂.le, div_eq_mul_inv, ← Real.rpow_neg hr₂.le, mul_comm]
  rw [heq]
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ, Real.rpow_neg hm0.le, ← Real.inv_rpow hm0.le]
    exact Real.rpow_le_rpow hpos.le hm_hi hγ
  · rw [abs_of_nonpos hγ, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos hm0 hm_lo hγ

/-- Theorem `\ref{908}`(i) weighted transfer (discrete time): under `μ ~ ω`, a `μ`-dichotomy
of `Φ_{μ, γ}` yields an `ω`-dichotomy of `Φ_{ω, γ}` with the same projector `P` and
exponents `(α, β)`. -/
theorem HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted {Φ : ℤ → ℤ → E →L[ℝ] E}
    {P : ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ} {γ K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P μ K α β)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteWeakEquiv μ ω) :
    ∃ K' : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ ω γ) P ω K' α β := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨m, ⟨hm0, hm1⟩, hrat⟩ := weakEquiv_ratio_bounds hμ.pos hω.pos
    ((isDiscreteWeaklyFaster_iff_exists_mul_div_le hμ hω).mp heq.2)
    ((isDiscreteWeaklyFaster_iff_exists_mul_div_le hω hμ).mp heq.1)
  obtain ⟨M₁, hM₁, hbd₁⟩ := heq.2 α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isDiscreteWeaklyFaster_iff_pos hμ hω).mp heq.2 β hβ
  set C₀ : ℝ := m ^ (-|γ|)
  have hC₀ : 1 ≤ C₀ := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le
      (neg_nonpos.mpr (abs_nonneg γ))
  set M : ℝ := max M₁ M₂
  refine ⟨C₀ * K * M, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ hK)
    (hM₁.trans (le_max_left _ _)), hα, hβ, hidem, fun k n ↦ ?_, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · have hc := hcomm k n
    simp only [discreteZWeightedEvol_def, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp] at hc ⊢
    have hne : (μ k / μ n) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos k n) _).ne'
    have hc' := smul_right_injective (E →L[ℝ] E) hne hc
    rw [hc']
  · have hrμ := hμ.div_pos k n
    have hrω := hω.div_pos k n
    have hsplit : (discreteZWeightedEvol Φ ω γ k n).comp (P n) =
        ((ω k / ω n) ^ (-γ) * (μ k / μ n) ^ γ) •
          ((discreteZWeightedEvol Φ μ γ k n).comp (P n)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, smul_apply,
        smul_smul]
      congr 2
      rw [mul_assoc, ← Real.rpow_add hrμ, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrω.le _)
      (Real.rpow_nonneg hrμ.le _))]
    have hc_le := rpow_div_le_const_of_bounds hrμ hrω γ hm0 (hrat k n).1 (hrat k n).2
    have hf_le : ‖(discreteZWeightedEvol Φ μ γ k n).comp (P n)‖ ≤ M * (K * (ω k / ω n) ^ α) := by
      calc ‖(discreteZWeightedEvol Φ μ γ k n).comp (P n)‖
          ≤ K * (μ k / μ n) ^ α := hfwd k n hnk
        _ ≤ K * (M₁ * (ω k / ω n) ^ α) := mul_le_mul_of_nonneg_left (hbd₁ k n hnk) (by linarith)
        _ ≤ K * (M * (ω k / ω n) ^ α) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hrω.le _))
            (by linarith)
        _ = M * (K * (ω k / ω n) ^ α) := by ring
    exact (mul_le_mul hc_le hf_le (norm_nonneg _) (by linarith)).trans_eq (by ring)
  · have hrμ := hμ.div_pos k n
    have hrω := hω.div_pos k n
    have hsplit : (discreteZWeightedEvol Φ ω γ k n).comp (ContinuousLinearMap.id ℝ E - P n) =
        ((ω k / ω n) ^ (-γ) * (μ k / μ n) ^ γ) •
          ((discreteZWeightedEvol Φ μ γ k n).comp (ContinuousLinearMap.id ℝ E - P n)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, smul_apply,
        smul_smul]
      congr 2
      rw [mul_assoc, ← Real.rpow_add hrμ, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrω.le _)
      (Real.rpow_nonneg hrμ.le _))]
    have hc_le := rpow_div_le_const_of_bounds hrμ hrω γ hm0 (hrat k n).1 (hrat k n).2
    have hb_le : ‖(discreteZWeightedEvol Φ μ γ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤
        M * (K * (ω k / ω n) ^ β) := by
      calc ‖(discreteZWeightedEvol Φ μ γ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
          ≤ K * (μ k / μ n) ^ β := hbwd k n hkn
        _ ≤ K * (M₂ * (ω k / ω n) ^ β) := mul_le_mul_of_nonneg_left (hbd₂ k n hkn) (by linarith)
        _ ≤ K * (M * (ω k / ω n) ^ β) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrω.le _))
            (by linarith)
        _ = M * (K * (ω k / ω n) ^ β) := by ring
    exact (mul_le_mul hc_le hb_le (norm_nonneg _) (by linarith)).trans_eq (by ring)

/-- Theorem `\ref{908}`(i) resolvent equality (discrete time): `μ ~ ω` implies
`ρ_{μD}(Φ) = ρ_{ωD}(Φ)`. -/
theorem discreteZResolvent_eq_of_weakEquiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteWeakEquiv μ ω) :
    discreteZResolvent Φ μ = discreteZResolvent Φ ω := by
  have hsub : ∀ {μ₁ μ₂ : ℤ → ℝ}, IsTwoSidedDiscreteGrowthRate μ₁ →
      IsTwoSidedDiscreteGrowthRate μ₂ → IsDiscreteWeakEquiv μ₁ μ₂ →
      discreteZResolvent Φ μ₁ ⊆ discreteZResolvent Φ μ₂ := fun h₁ h₂ h₁₂ γ hγ ↦ by
    cases γ with
    | bot =>
      obtain ⟨r, K, α, β, hd⟩ := hasDiscreteZExtendedDichotomy_bot_iff.mp
        (mem_discreteZResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted hd h₁ h₂ h₁₂
      exact mem_discreteZResolvent_iff.mpr
        (hasDiscreteZExtendedDichotomy_bot_iff.mpr ⟨r, K', α, β, hd'⟩)
    | top =>
      obtain ⟨r, K, α, β, hd⟩ := hasDiscreteZExtendedDichotomy_top_iff.mp
        (mem_discreteZResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted hd h₁ h₂ h₁₂
      exact mem_discreteZResolvent_iff.mpr
        (hasDiscreteZExtendedDichotomy_top_iff.mpr ⟨r, K', α, β, hd'⟩)
    | coe r =>
      obtain ⟨P, K, α, β, hd⟩ := hasDiscreteZExtendedDichotomy_coe_iff.mp
        (mem_discreteZResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted hd h₁ h₂ h₁₂
      exact mem_discreteZResolvent_iff.mpr
        (hasDiscreteZExtendedDichotomy_coe_iff.mpr ⟨P, K', α, β, hd'⟩)
  exact le_antisymm (hsub hμ hω heq) (hsub hω hμ heq.symm)

/-- Theorem `\ref{908}`(i) (discrete time): `μ ~ ω` implies `Σ_{μD}(Φ) = Σ_{ωD}(Φ)`. -/
theorem discreteZSpectrum_eq_of_weakEquiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteWeakEquiv μ ω) :
    discreteZSpectrum Φ μ = discreteZSpectrum Φ ω := by
  rw [discreteZSpectrum_def, discreteZSpectrum_def,
    discreteZResolvent_eq_of_weakEquiv hμ hω heq]

/-- Projector equality under `μ ~ ω` (discrete time): for every `γ ∈ ρ_{μD}(Φ)`, the canonical
resolvent projectors coincide: `discreteZResolventProj Φ μ γ = discreteZResolventProj Φ ω γ`. -/
theorem discreteZResolventProj_eq_of_weakEquiv {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteWeakEquiv μ ω) {γ : EReal} (hγ : γ ∈ discreteZResolvent Φ μ) :
    discreteZResolventProj Φ μ γ = discreteZResolventProj Φ ω γ := by
  cases γ with
  | bot => simp
  | top => simp
  | coe r =>
    have hr : r ∈ discreteZFiniteResolvent Φ μ := hγ
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    obtain ⟨K', hd'⟩ := HasDiscreteZMuDichotomyWith.of_weakEquiv_weighted hd hμ hω heq
    exact (discreteZResolventProj_coe_eq_of_dichotomy hΦ hω hd').symm

/-- Theorem `\ref{908}`(i) shifted transfer (continuous time): under `μ ~ ω`, a uniform
`μ`-dichotomy of `shiftedEvol Φ μ γ` gives a uniform `ω`-dichotomy of `shiftedEvol Φ ω γ` with
the same projector `P` and exponents `(α, β)`. -/
theorem HasContUniformZMuDichotomyWith.of_weakEquiv_shifted {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ} {γ K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (heq : IsContWeakEquiv μ ω) :
    ∃ K' : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ ω γ) P ω K' α β := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨m, ⟨hm0, hm1⟩, hrat⟩ := weakEquiv_ratio_bounds hμ.pos hω.pos
    ((isContWeaklyFaster_iff_exists_mul_div_le hμ hω).mp heq.2)
    ((isContWeaklyFaster_iff_exists_mul_div_le hω hμ).mp heq.1)
  obtain ⟨M₁, hM₁, hbd₁⟩ := heq.2 α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isContWeaklyFaster_iff_pos hμ hω).mp heq.2 β hβ
  set C₀ : ℝ := m ^ (-|γ|)
  have hC₀ : 1 ≤ C₀ := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le
      (neg_nonpos.mpr (abs_nonneg γ))
  set M : ℝ := max M₁ M₂
  refine ⟨C₀ * K * M, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ hK)
    (hM₁.trans (le_max_left _ _)), hα, hβ, hidem, fun t s ↦ ?_, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
  · have hc := hcomm t s
    simp only [shiftedEvol_def, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp] at hc ⊢
    have hne : (μ t / μ s) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos t s) _).ne'
    have hc' := smul_right_injective (E →L[ℝ] E) hne hc
    rw [hc']
  · have hrμ := hμ.div_pos t s
    have hrω := hω.div_pos t s
    have hsplit : (shiftedEvol Φ ω γ t s).comp (P s) =
        ((ω t / ω s) ^ (-γ) * (μ t / μ s) ^ γ) • ((shiftedEvol Φ μ γ t s).comp (P s)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, smul_apply, smul_smul]
      congr 2
      rw [mul_assoc, ← Real.rpow_add hrμ, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrω.le _)
      (Real.rpow_nonneg hrμ.le _))]
    have hc_le := rpow_div_le_const_of_bounds hrμ hrω γ hm0 (hrat t s).1 (hrat t s).2
    have hf_le : ‖(shiftedEvol Φ μ γ t s).comp (P s)‖ ≤ M * (K * (ω t / ω s) ^ α) := by
      calc ‖(shiftedEvol Φ μ γ t s).comp (P s)‖
          ≤ K * (μ t / μ s) ^ α := hfwd t s hst
        _ ≤ K * (M₁ * (ω t / ω s) ^ α) := mul_le_mul_of_nonneg_left (hbd₁ t s hst) (by linarith)
        _ ≤ K * (M * (ω t / ω s) ^ α) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hrω.le _))
            (by linarith)
        _ = M * (K * (ω t / ω s) ^ α) := by ring
    exact (mul_le_mul hc_le hf_le (norm_nonneg _) (by linarith)).trans_eq (by ring)
  · have hrμ := hμ.div_pos t s
    have hrω := hω.div_pos t s
    have hsplit : (shiftedEvol Φ ω γ t s).comp (ContinuousLinearMap.id ℝ E - P s) =
        ((ω t / ω s) ^ (-γ) * (μ t / μ s) ^ γ) •
          ((shiftedEvol Φ μ γ t s).comp (ContinuousLinearMap.id ℝ E - P s)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, smul_apply, smul_smul]
      congr 2
      rw [mul_assoc, ← Real.rpow_add hrμ, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hrω.le _)
      (Real.rpow_nonneg hrμ.le _))]
    have hc_le := rpow_div_le_const_of_bounds hrμ hrω γ hm0 (hrat t s).1 (hrat t s).2
    have hb_le : ‖(shiftedEvol Φ μ γ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
        M * (K * (ω t / ω s) ^ β) := by
      calc ‖(shiftedEvol Φ μ γ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
          ≤ K * (μ t / μ s) ^ β := hbwd t s hts
        _ ≤ K * (M₂ * (ω t / ω s) ^ β) := mul_le_mul_of_nonneg_left (hbd₂ t s hts) (by linarith)
        _ ≤ K * (M * (ω t / ω s) ^ β) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrω.le _))
            (by linarith)
        _ = M * (K * (ω t / ω s) ^ β) := by ring
    exact (mul_le_mul hc_le hb_le (norm_nonneg _) (by linarith)).trans_eq (by ring)

/-- Theorem `\ref{908}`(i) resolvent equality (continuous time): `μ ~ ω` implies
`ρ_{μD}(Φ) = ρ_{ωD}(Φ)`. -/
theorem contExtendedResolvent_eq_of_weakEquiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContWeakEquiv μ ω) :
    contExtendedResolvent Φ μ = contExtendedResolvent Φ ω := by
  have hsub : ∀ {μ₁ μ₂ : ℝ → ℝ}, IsContGrowthRate μ₁ → IsContGrowthRate μ₂ →
      IsContWeakEquiv μ₁ μ₂ → contExtendedResolvent Φ μ₁ ⊆ contExtendedResolvent Φ μ₂ :=
      fun h₁ h₂ h₁₂ γ hγ ↦ by
    cases γ with
    | bot =>
      obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_bot_iff.mp
        (mem_contExtendedResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasContUniformZMuDichotomyWith.of_weakEquiv_shifted hd h₁ h₂ h₁₂
      exact mem_contExtendedResolvent_iff.mpr
        (hasContExtendedDichotomy_bot_iff.mpr ⟨r, K', α, β, hd'⟩)
    | top =>
      obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_top_iff.mp
        (mem_contExtendedResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasContUniformZMuDichotomyWith.of_weakEquiv_shifted hd h₁ h₂ h₁₂
      exact mem_contExtendedResolvent_iff.mpr
        (hasContExtendedDichotomy_top_iff.mpr ⟨r, K', α, β, hd'⟩)
    | coe r =>
      obtain ⟨P, K, α, β, hd⟩ := hasContExtendedDichotomy_coe_iff.mp
        (mem_contExtendedResolvent_iff.mp hγ)
      obtain ⟨K', hd'⟩ := HasContUniformZMuDichotomyWith.of_weakEquiv_shifted hd h₁ h₂ h₁₂
      exact mem_contExtendedResolvent_iff.mpr
        (hasContExtendedDichotomy_coe_iff.mpr ⟨P, K', α, β, hd'⟩)
  exact le_antisymm (hsub hμ hω heq) (hsub hω hμ heq.symm)

/-- Theorem `\ref{908}`(i) (continuous time): `μ ~ ω` implies `Σ_{μD}(Φ) = Σ_{ωD}(Φ)`. -/
theorem contExtendedSpectrum_eq_of_weakEquiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContWeakEquiv μ ω) :
    contExtendedSpectrum Φ μ = contExtendedSpectrum Φ ω := by
  ext γ
  simp only [mem_contExtendedSpectrum_iff, ← mem_contExtendedResolvent_iff,
    contExtendedResolvent_eq_of_weakEquiv hμ hω heq]

/-- Projector equality under `μ ~ ω` (continuous time): for every `γ ∈ ρ_{μD}(Φ)`, the canonical
resolvent projectors coincide: `contResolventProj Φ μ γ = contResolventProj Φ ω γ`. -/
theorem contResolventProj_eq_of_weakEquiv {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (heq : IsContWeakEquiv μ ω) {γ : EReal} (hγ : γ ∈ contExtendedResolvent Φ μ) :
    contResolventProj Φ μ γ = contResolventProj Φ ω γ := by
  cases γ with
  | bot => simp
  | top => simp
  | coe r =>
    have hr : r ∈ contFiniteResolvent Φ μ := hγ
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    obtain ⟨K', hd'⟩ := HasContUniformZMuDichotomyWith.of_weakEquiv_shifted hd hμ hω heq
    exact (contResolventProj_coe_eq_of_dichotomy hΦ hω hd').symm

end WeakEquivSpectralEquality

/-! ### 3. Theorem `\ref{908}`(ii)(a) and power-rescaling spectral correspondence -/

section EquivEndpointsAndPowerRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma rpow_pos_le_of_almostSlower_aux {ι : Type*} [Preorder ι] {μ ω : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) (hω : ∀ i, 0 < ω i) {a : ℝ} (ha : 0 < a)
    (hfast : ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ k n : ι, n ≤ k → (ω k / ω n) ^ α ≤ M * (μ k / μ n) ^ α') :
    ∃ M b : ℝ, 1 ≤ M ∧ 0 < b ∧
      (∀ k n : ι, n ≤ k → (μ k / μ n) ^ a ≤ M * (ω k / ω n) ^ b) ∧
      (∀ k n : ι, k ≤ n → (μ k / μ n) ^ (-a) ≤ M * (ω k / ω n) ^ (-b)) := by
  obtain ⟨M, α, hM, hα, hbd⟩ := hfast (-a) (neg_lt_zero.mpr ha)
  refine ⟨M, -α, hM, neg_pos.mpr hα, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · have h0 := hbd k n hnk
    have hm := Real.rpow_pos_of_pos (_root_.div_pos (hμ k) (hμ n)) a
    have hw := Real.rpow_pos_of_pos (_root_.div_pos (hω k) (hω n)) (-α)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 hm.le) hw.le
    have hμ1 : (μ k / μ n) ^ a * (μ k / μ n) ^ (-a) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hμ k) (hμ n)), add_neg_cancel, Real.rpow_zero]
    have hω1 : (ω k / ω n) ^ α * (ω k / ω n) ^ (-α) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hω k) (hω n)), add_neg_cancel, Real.rpow_zero]
    calc (μ k / μ n) ^ a
        = ((μ k / μ n) ^ a * (ω k / ω n) ^ α) * (ω k / ω n) ^ (-α) := by
            rw [mul_assoc, hω1, mul_one]
      _ ≤ ((μ k / μ n) ^ a * (M * (μ k / μ n) ^ (-a))) * (ω k / ω n) ^ (-α) := hmul
      _ = M * ((μ k / μ n) ^ a * (μ k / μ n) ^ (-a)) * (ω k / ω n) ^ (-α) := by ring
      _ = M * (ω k / ω n) ^ (-α) := by rw [hμ1, mul_one]
  · have hrμ_eq : (μ k / μ n) ^ (-a) = (μ n / μ k) ^ a := by
      have h1 : 0 ≤ μ n / μ k := (_root_.div_pos (hμ n) (hμ k)).le
      rw [← inv_div (μ n) (μ k), Real.inv_rpow h1, ← Real.rpow_neg h1, neg_neg]
    have hrω_eq : (ω k / ω n) ^ (-(-α)) = (ω n / ω k) ^ (-α) := by
      have h1 : 0 ≤ ω n / ω k := (_root_.div_pos (hω n) (hω k)).le
      rw [← inv_div (ω n) (ω k), Real.inv_rpow h1, ← Real.rpow_neg h1, neg_neg]
    rw [hrμ_eq, hrω_eq]
    have h0 := hbd n k hkn
    have hm := Real.rpow_pos_of_pos (_root_.div_pos (hμ n) (hμ k)) a
    have hw := Real.rpow_pos_of_pos (_root_.div_pos (hω n) (hω k)) (-α)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 hm.le) hw.le
    have hμ1 : (μ n / μ k) ^ a * (μ n / μ k) ^ (-a) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hμ n) (hμ k)), add_neg_cancel, Real.rpow_zero]
    have hω1 : (ω n / ω k) ^ α * (ω n / ω k) ^ (-α) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hω n) (hω k)), add_neg_cancel, Real.rpow_zero]
    calc (μ n / μ k) ^ a
        = ((μ n / μ k) ^ a * (ω n / ω k) ^ α) * (ω n / ω k) ^ (-α) := by
            rw [mul_assoc, hω1, mul_one]
      _ ≤ ((μ n / μ k) ^ a * (M * (μ n / μ k) ^ (-a))) * (ω n / ω k) ^ (-α) := hmul
      _ = M * ((μ n / μ k) ^ a * (μ n / μ k) ^ (-a)) * (ω n / ω k) ^ (-α) := by ring
      _ = M * (ω n / ω k) ^ (-α) := by rw [hμ1, mul_one]

/-- Theorem `\ref{908}`(ii)(a) at `-∞` (discrete time): `μ ≈ ω` implies
`-∞ ∈ Σ_{μD}(Φ) ↔ -∞ ∈ Σ_{ωD}(Φ)`. -/
theorem discreteZSpectrum_bot_mem_iff_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) :
    (⊥ : EReal) ∈ discreteZSpectrum Φ μ ↔ (⊥ : EReal) ∈ discreteZSpectrum Φ ω := by
  have hres : ∀ {μ₁ μ₂ : ℤ → ℝ}, IsTwoSidedDiscreteGrowthRate μ₁ →
      IsTwoSidedDiscreteGrowthRate μ₂ → IsDiscreteEquiv μ₁ μ₂ →
      (⊥ : EReal) ∈ discreteZResolvent Φ μ₁ → (⊥ : EReal) ∈ discreteZResolvent Φ μ₂ := by
    intro μ₁ μ₂ h₁ h₂ h₁₂ hbot
    obtain ⟨r, K, α, β, hd⟩ := hasDiscreteZExtendedDichotomy_bot_iff.mp
      (mem_discreteZResolvent_iff.mp hbot)
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
    set a : ℝ := max 1 (|r| + β)
    have ha : 0 < a := by positivity
    obtain ⟨M, b, hM, hb, _, hbd_bwd⟩ := rpow_pos_le_of_almostSlower_aux h₁.pos h₂.pos ha
      ((isDiscreteAlmostSlower_iff_almostFaster h₂.pos h₁.pos).mp h₁₂.1)
    refine mem_discreteZResolvent_iff.mpr (hasDiscreteZExtendedDichotomy_bot_iff.mpr
      ⟨-b - 1, K * M, -1, 1, hasDiscreteZMuDichotomyWith_zero h₂
        (one_le_mul_of_one_le_of_one_le hK hM) zero_lt_one fun k n hkn ↦ ?_⟩)
    have hr₁ := h₁.div_pos k n
    have hr₂ := h₂.div_pos k n
    have hbwd' : ‖Φ k n‖ ≤ K * (μ₁ k / μ₁ n) ^ (r + β) := by
      have hb0 := hbwd k n hkn
      rw [Pi.zero_apply, sub_zero, ContinuousLinearMap.comp_id, discreteZWeightedEvol_def,
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₁.le _)] at hb0
      have hpos : 0 < (μ₁ k / μ₁ n) ^ r := Real.rpow_pos_of_pos hr₁ r
      have hmul := mul_le_mul_of_nonneg_left hb0 hpos.le
      rw [← mul_assoc, ← Real.rpow_add hr₁, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [show (μ₁ k / μ₁ n) ^ r * (K * (μ₁ k / μ₁ n) ^ β) =
        K * ((μ₁ k / μ₁ n) ^ r * (μ₁ k / μ₁ n) ^ β) by ring, ← Real.rpow_add hr₁]
    have hexp_le : -a ≤ r + β := by
      have : -(|r| + β) ≤ r + β := by linarith [neg_abs_le r]
      linarith [le_max_right (1 : ℝ) (|r| + β)]
    have hμ_le : (μ₁ k / μ₁ n) ^ (r + β) ≤ (μ₁ k / μ₁ n) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_ge hr₁ (h₁.div_le_one hkn) hexp_le
    rw [discreteZWeightedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₂.le _),
      neg_sub_left, neg_neg, Real.rpow_one]
    calc (μ₂ k / μ₂ n) ^ (1 + b) * ‖Φ k n‖
        ≤ (μ₂ k / μ₂ n) ^ (1 + b) * (K * (M * (μ₂ k / μ₂ n) ^ (-b))) :=
          mul_le_mul_of_nonneg_left (hbwd'.trans
            ((mul_le_mul_of_nonneg_left hμ_le (by linarith)).trans
              (mul_le_mul_of_nonneg_left (hbd_bwd k n hkn) (by linarith))))
            (Real.rpow_nonneg hr₂.le _)
      _ = (K * M) * ((μ₂ k / μ₂ n) ^ (1 + b) * (μ₂ k / μ₂ n) ^ (-b)) := by ring
      _ = (K * M) * (μ₂ k / μ₂ n) := by
          rw [← Real.rpow_add hr₂, show 1 + b + -b = (1 : ℝ) by ring, Real.rpow_one]
  simp only [mem_discreteZSpectrum_iff, ← mem_discreteZResolvent_iff]
  exact not_congr ⟨fun h ↦ hres hμ hω heq h, fun h ↦ hres hω hμ heq.symm h⟩

/-- Theorem `\ref{908}`(ii)(a) at `+∞` (discrete time): `μ ≈ ω` implies
`+∞ ∈ Σ_{μD}(Φ) ↔ +∞ ∈ Σ_{ωD}(Φ)`. -/
theorem discreteZSpectrum_top_mem_iff_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) :
    (⊤ : EReal) ∈ discreteZSpectrum Φ μ ↔ (⊤ : EReal) ∈ discreteZSpectrum Φ ω := by
  have hres : ∀ {μ₁ μ₂ : ℤ → ℝ}, IsTwoSidedDiscreteGrowthRate μ₁ →
      IsTwoSidedDiscreteGrowthRate μ₂ → IsDiscreteEquiv μ₁ μ₂ →
      (⊤ : EReal) ∈ discreteZResolvent Φ μ₁ → (⊤ : EReal) ∈ discreteZResolvent Φ μ₂ := by
    intro μ₁ μ₂ h₁ h₂ h₁₂ htop
    obtain ⟨r, K, α, β, hd⟩ := hasDiscreteZExtendedDichotomy_top_iff.mp
      (mem_discreteZResolvent_iff.mp htop)
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
    set a : ℝ := max 1 (|r| + |α|)
    have ha : 0 < a := by positivity
    obtain ⟨M, b, hM, hb, hbd_fwd, _⟩ := rpow_pos_le_of_almostSlower_aux h₁.pos h₂.pos ha
      ((isDiscreteAlmostSlower_iff_almostFaster h₂.pos h₁.pos).mp h₁₂.1)
    refine mem_discreteZResolvent_iff.mpr (hasDiscreteZExtendedDichotomy_top_iff.mpr
      ⟨b + 1, K * M, -1, 1, hasDiscreteZMuDichotomyWith_id h₂
        (one_le_mul_of_one_le_of_one_le hK hM) (by norm_num) fun k n hnk ↦ ?_⟩)
    have hr₁ := h₁.div_pos k n
    have hr₂ := h₂.div_pos k n
    have hfwd' : ‖Φ k n‖ ≤ K * (μ₁ k / μ₁ n) ^ (r + α) := by
      have hf0 := hfwd k n hnk
      rw [ContinuousLinearMap.comp_id, discreteZWeightedEvol_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hr₁.le _)] at hf0
      have hpos : 0 < (μ₁ k / μ₁ n) ^ r := Real.rpow_pos_of_pos hr₁ r
      have hmul := mul_le_mul_of_nonneg_left hf0 hpos.le
      rw [← mul_assoc, ← Real.rpow_add hr₁, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [show (μ₁ k / μ₁ n) ^ r * (K * (μ₁ k / μ₁ n) ^ α) =
        K * ((μ₁ k / μ₁ n) ^ r * (μ₁ k / μ₁ n) ^ α) by ring, ← Real.rpow_add hr₁]
    have hexp_le : r + α ≤ a := by
      have : r + α ≤ |r| + |α| := add_le_add (le_abs_self r) (le_abs_self α)
      exact this.trans (le_max_right 1 _)
    have hμ_le : (μ₁ k / μ₁ n) ^ (r + α) ≤ (μ₁ k / μ₁ n) ^ a :=
      Real.rpow_le_rpow_of_exponent_le (h₁.one_le_div hnk) hexp_le
    rw [discreteZWeightedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₂.le _)]
    calc (μ₂ k / μ₂ n) ^ (-(b + 1)) * ‖Φ k n‖
        ≤ (μ₂ k / μ₂ n) ^ (-(b + 1)) * (K * (M * (μ₂ k / μ₂ n) ^ b)) :=
          mul_le_mul_of_nonneg_left (hfwd'.trans
            ((mul_le_mul_of_nonneg_left hμ_le (by linarith)).trans
              (mul_le_mul_of_nonneg_left (hbd_fwd k n hnk) (by linarith))))
            (Real.rpow_nonneg hr₂.le _)
      _ = (K * M) * ((μ₂ k / μ₂ n) ^ (-(b + 1)) * (μ₂ k / μ₂ n) ^ b) := by ring
      _ = (K * M) * (μ₂ k / μ₂ n) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hr₂]; congr 2; ring
  simp only [mem_discreteZSpectrum_iff, ← mem_discreteZResolvent_iff]
  exact not_congr ⟨fun h ↦ hres hμ hω heq h, fun h ↦ hres hω hμ heq.symm h⟩

/-- Theorem `\ref{908}`(ii)(a) at `-∞` (continuous time): `μ ≈ ω` implies
`-∞ ∈ Σ_{μD}(Φ) ↔ -∞ ∈ Σ_{ωD}(Φ)`. -/
theorem contExtendedSpectrum_bot_mem_iff_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContEquiv μ ω) :
    (⊥ : EReal) ∈ contExtendedSpectrum Φ μ ↔ (⊥ : EReal) ∈ contExtendedSpectrum Φ ω := by
  have hres : ∀ {μ₁ μ₂ : ℝ → ℝ}, IsContGrowthRate μ₁ → IsContGrowthRate μ₂ →
      IsContEquiv μ₁ μ₂ →
      (⊥ : EReal) ∈ contExtendedResolvent Φ μ₁ → (⊥ : EReal) ∈ contExtendedResolvent Φ μ₂ := by
    intro μ₁ μ₂ h₁ h₂ h₁₂ hbot
    obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_bot_iff.mp
      (mem_contExtendedResolvent_iff.mp hbot)
    rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
    set a : ℝ := max 1 (|r| + β)
    have ha : 0 < a := by positivity
    obtain ⟨M, b, hM, hb, _, hbd_bwd⟩ := rpow_pos_le_of_almostSlower_aux h₁.pos h₂.pos ha
      ((isContAlmostSlower_iff_almostFaster h₂.pos h₁.pos).mp h₁₂.1)
    refine mem_contExtendedResolvent_iff.mpr (hasContExtendedDichotomy_bot_iff.mpr
      ⟨-b - 1, K * M, -1, 1, hasContUniformZMuDichotomyWith_zero h₂
        (one_le_mul_of_one_le_of_one_le hK hM) zero_lt_one fun t s hts ↦ ?_⟩)
    have hr₁ := h₁.div_pos t s
    have hr₂ := h₂.div_pos t s
    have hbwd' : ‖Φ t s‖ ≤ K * (μ₁ t / μ₁ s) ^ (r + β) := by
      have hb0 := hbwd t s hts
      rw [Pi.zero_apply, sub_zero, ContinuousLinearMap.comp_id, shiftedEvol_def,
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₁.le _)] at hb0
      have hpos : 0 < (μ₁ t / μ₁ s) ^ r := Real.rpow_pos_of_pos hr₁ r
      have hmul := mul_le_mul_of_nonneg_left hb0 hpos.le
      rw [← mul_assoc, ← Real.rpow_add hr₁, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [show (μ₁ t / μ₁ s) ^ r * (K * (μ₁ t / μ₁ s) ^ β) =
        K * ((μ₁ t / μ₁ s) ^ r * (μ₁ t / μ₁ s) ^ β) by ring, ← Real.rpow_add hr₁]
    have hexp_le : -a ≤ r + β := by
      have : -(|r| + β) ≤ r + β := by linarith [neg_abs_le r]
      linarith [le_max_right (1 : ℝ) (|r| + β)]
    have hμ_le : (μ₁ t / μ₁ s) ^ (r + β) ≤ (μ₁ t / μ₁ s) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_ge hr₁ (h₁.div_le_one hts) hexp_le
    rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₂.le _),
      neg_sub_left, neg_neg, Real.rpow_one]
    calc (μ₂ t / μ₂ s) ^ (1 + b) * ‖Φ t s‖
        ≤ (μ₂ t / μ₂ s) ^ (1 + b) * (K * (M * (μ₂ t / μ₂ s) ^ (-b))) :=
          mul_le_mul_of_nonneg_left (hbwd'.trans
            ((mul_le_mul_of_nonneg_left hμ_le (by linarith)).trans
              (mul_le_mul_of_nonneg_left (hbd_bwd t s hts) (by linarith))))
            (Real.rpow_nonneg hr₂.le _)
      _ = (K * M) * ((μ₂ t / μ₂ s) ^ (1 + b) * (μ₂ t / μ₂ s) ^ (-b)) := by ring
      _ = (K * M) * (μ₂ t / μ₂ s) := by
          rw [← Real.rpow_add hr₂, show 1 + b + -b = (1 : ℝ) by ring, Real.rpow_one]
  simp only [mem_contExtendedSpectrum_iff, ← mem_contExtendedResolvent_iff]
  exact not_congr ⟨fun h ↦ hres hμ hω heq h, fun h ↦ hres hω hμ heq.symm h⟩

/-- Theorem `\ref{908}`(ii)(a) at `+∞` (continuous time): `μ ≈ ω` implies
`+∞ ∈ Σ_{μD}(Φ) ↔ +∞ ∈ Σ_{ωD}(Φ)`. -/
theorem contExtendedSpectrum_top_mem_iff_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContEquiv μ ω) :
    (⊤ : EReal) ∈ contExtendedSpectrum Φ μ ↔ (⊤ : EReal) ∈ contExtendedSpectrum Φ ω := by
  have hres : ∀ {μ₁ μ₂ : ℝ → ℝ}, IsContGrowthRate μ₁ → IsContGrowthRate μ₂ →
      IsContEquiv μ₁ μ₂ →
      (⊤ : EReal) ∈ contExtendedResolvent Φ μ₁ → (⊤ : EReal) ∈ contExtendedResolvent Φ μ₂ := by
    intro μ₁ μ₂ h₁ h₂ h₁₂ htop
    obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_top_iff.mp
      (mem_contExtendedResolvent_iff.mp htop)
    rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
    set a : ℝ := max 1 (|r| + |α|)
    have ha : 0 < a := by positivity
    obtain ⟨M, b, hM, hb, hbd_fwd, _⟩ := rpow_pos_le_of_almostSlower_aux h₁.pos h₂.pos ha
      ((isContAlmostSlower_iff_almostFaster h₂.pos h₁.pos).mp h₁₂.1)
    refine mem_contExtendedResolvent_iff.mpr (hasContExtendedDichotomy_top_iff.mpr
      ⟨b + 1, K * M, -1, 1, hasContUniformZMuDichotomyWith_id h₂
        (one_le_mul_of_one_le_of_one_le hK hM) (by norm_num) fun t s hst ↦ ?_⟩)
    have hr₁ := h₁.div_pos t s
    have hr₂ := h₂.div_pos t s
    have hfwd' : ‖Φ t s‖ ≤ K * (μ₁ t / μ₁ s) ^ (r + α) := by
      have hf0 := hfwd t s hst
      rw [ContinuousLinearMap.comp_id, shiftedEvol_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hr₁.le _)] at hf0
      have hpos : 0 < (μ₁ t / μ₁ s) ^ r := Real.rpow_pos_of_pos hr₁ r
      have hmul := mul_le_mul_of_nonneg_left hf0 hpos.le
      rw [← mul_assoc, ← Real.rpow_add hr₁, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [show (μ₁ t / μ₁ s) ^ r * (K * (μ₁ t / μ₁ s) ^ α) =
        K * ((μ₁ t / μ₁ s) ^ r * (μ₁ t / μ₁ s) ^ α) by ring, ← Real.rpow_add hr₁]
    have hexp_le : r + α ≤ a := by
      have : r + α ≤ |r| + |α| := add_le_add (le_abs_self r) (le_abs_self α)
      exact this.trans (le_max_right 1 _)
    have hμ_le : (μ₁ t / μ₁ s) ^ (r + α) ≤ (μ₁ t / μ₁ s) ^ a :=
      Real.rpow_le_rpow_of_exponent_le (h₁.one_le_div hst) hexp_le
    rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₂.le _)]
    calc (μ₂ t / μ₂ s) ^ (-(b + 1)) * ‖Φ t s‖
        ≤ (μ₂ t / μ₂ s) ^ (-(b + 1)) * (K * (M * (μ₂ t / μ₂ s) ^ b)) :=
          mul_le_mul_of_nonneg_left (hfwd'.trans
            ((mul_le_mul_of_nonneg_left hμ_le (by linarith)).trans
              (mul_le_mul_of_nonneg_left (hbd_fwd t s hst) (by linarith))))
            (Real.rpow_nonneg hr₂.le _)
      _ = (K * M) * ((μ₂ t / μ₂ s) ^ (-(b + 1)) * (μ₂ t / μ₂ s) ^ b) := by ring
      _ = (K * M) * (μ₂ t / μ₂ s) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hr₂]; congr 2; ring
  simp only [mem_contExtendedSpectrum_iff, ← mem_contExtendedResolvent_iff]
  exact not_congr ⟨fun h ↦ hres hμ hω heq h, fun h ↦ hres hω hμ heq.symm h⟩

/-- Positive-power rescaling of discrete weighted dichotomy: for `ω k = (μ k) ^ θ` (`θ > 0`),
`Φ_{ω, γ}` admits `ω`-dichotomy with parameters `(P; α, β)` iff `Φ_{μ, θ * γ}` admits
`μ`-dichotomy with parameters `(P; θ * α, θ * β)`. -/
theorem hasDiscreteZMuDichotomyWith_rpow_iff {Φ : ℤ → ℤ → E →L[ℝ] E}
    {P : ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {θ γ K α β : ℝ} (hθ : 0 < θ) :
    HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ (fun k ↦ μ k ^ θ) γ) P
      (fun k ↦ μ k ^ θ) K α β ↔
    HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ (θ * γ)) P μ K (θ * α) (θ * β) := by
  have hdiv : ∀ k n : ℤ, (μ k ^ θ) / (μ n ^ θ) = (μ k / μ n) ^ θ := fun k n ↦
    (Real.div_rpow (hμ.pos k).le (hμ.pos n).le θ).symm
  have hw_eq : discreteZWeightedEvol Φ (fun k ↦ μ k ^ θ) γ =
      discreteZWeightedEvol Φ μ (θ * γ) := by
    ext k n v
    simp only [discreteZWeightedEvol_apply, hdiv, ← Real.rpow_mul (hμ.div_pos k n).le]
    congr 3; ring
  simp only [hasDiscreteZMuDichotomyWith_iff, hw_eq, hdiv, ← Real.rpow_mul (hμ.div_pos _ _).le]
  refine ⟨fun ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩ ↦
    ⟨hK, mul_neg_of_pos_of_neg hθ hα, mul_pos hθ hβ, hidem, hcomm, hfwd, hbwd⟩,
    fun ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩ ↦ ?_⟩
  rcases mul_neg_iff.mp hα with ⟨_, hα'⟩ | ⟨hθ', _⟩
  · exact ⟨hK, hα', pos_of_mul_pos_right hβ hθ.le, hidem, hcomm, hfwd, hbwd⟩
  · exact absurd hθ (not_lt.mpr hθ'.le)

/-- Positive-power rescaling of the finite discrete resolvent set: `γ ∈ ρ_{(μ^θ)D}(Φ)` iff
`θ * γ ∈ ρ_{μD}(Φ)` for `θ > 0`. -/
theorem discreteZFiniteResolvent_rpow_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {θ γ : ℝ} (hθ : 0 < θ) :
    γ ∈ discreteZFiniteResolvent Φ (fun k ↦ μ k ^ θ) ↔
      θ * γ ∈ discreteZFiniteResolvent Φ μ := by
  simp only [mem_discreteZFiniteResolvent_iff, hasDiscreteZMuDichotomy_iff]
  constructor
  · rintro ⟨P, K, α, β, hd⟩
    exact ⟨P, K, θ * α, θ * β, (hasDiscreteZMuDichotomyWith_rpow_iff hμ hθ).mp hd⟩
  · rintro ⟨P, K, α, β, hd⟩
    have h1 : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ (θ * γ)) P μ K
        (θ * (α / θ)) (θ * (β / θ)) := by
      simpa [mul_div_cancel₀ _ hθ.ne'] using hd
    exact ⟨P, K, α / θ, β / θ, (hasDiscreteZMuDichotomyWith_rpow_iff hμ hθ).mpr h1⟩

/-- Positive-power rescaling preserves the canonical discrete resolvent projector:
`discreteZResolventProj Φ (μ ^ θ) γ = discreteZResolventProj Φ μ (θ * γ)` for `θ > 0` and
`γ ∈ ρ_{(μ^θ)D}(Φ)`. -/
theorem discreteZResolventProj_rpow {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {θ γ : ℝ} (hθ : 0 < θ)
    (hγ : γ ∈ discreteZFiniteResolvent Φ (fun k ↦ μ k ^ θ)) :
    discreteZResolventProj Φ (fun k ↦ μ k ^ θ) (γ : EReal) =
      discreteZResolventProj Φ μ ((θ * γ : ℝ) : EReal) := by
  obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hγ
  have hd' := (hasDiscreteZMuDichotomyWith_rpow_iff hμ hθ).mp hd
  exact (discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ hd').symm

end EquivEndpointsAndPowerRescaling

end Papers.arxiv_2507_21940
