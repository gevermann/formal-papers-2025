module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20631.Wavelets
public import Papers.arxiv_2511_20631.SerreTheorem

/-!
# Annular Shell Integrals and Spectral Congruence (`Theorem \ref{SerreInvariant}`)

Core proof of Section 4.1 (`Theorem \ref{SerreInvariant}`, `SerreNumber.tex` lines 483–515) of
Bradley and Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`), under standard Lean axioms.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

/-! ### 1. Annulus Integral Congruence and Theorem 4.2 -/

section SerreInvariantTheorem

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The real eigenvalue $\lambda_\psi$ associated with a Kozyrev wavelet supported on an atlas
ball `B` containing `x` (`Proposition \ref{Spectrum}`, line 431). -/
@[expose]
noncomputable def waveletEigenvalue {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (x : X) (B : Set X) : ℝ :=
  μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
    (∫ y in largestBall K 𝒜 x \ B,
      (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
    (μω.measure.real B) ^ (1 - s)

theorem waveletEigenvalue_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (x : X) (B : Set X) :
    waveletEigenvalue K 𝒜 s x B =
      μω.measure.real (Set.univ \ largestBall K 𝒜 x) +
        (∫ y in largestBall K 𝒜 x \ B,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) +
        (μω.measure.real B) ^ (1 - s) :=
  rfl

/-- Restates Proposition 3.2 in terms of `waveletEigenvalue` (deriving the nested annulus
decomposition from `hψ` and `hU`). -/
theorem vladimirovZunigaOp_apply_eq_waveletEigenvalue {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    vladimirovZunigaOp K 𝒜 s ψ x = (waveletEigenvalue K 𝒜 s x B : ℂ) * ψ x :=
  vladimirovZunigaOp_apply_of_isKozyrevWavelet K 𝒜 s hψ hU

/-- Exact value of the annular integrand on a single spherical shell `hdecomp.shell k`:
$$\int_{S_k(x)} \mu_\omega(x \wedge y)^{-s}\,d\mu_\omega(y) =
  (q^{-c - nk})^{-s} \cdot \bigl(q^{-c - n(k+1)}(q^n - 1)\bigr).$$ -/
theorem annulusShellIntegral_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℝ)
    {k : ℤ} (hk : k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth) :
    (∫ y in hdecomp.shell k, (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) =
      ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s) *
        ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * (k + 1)) *
          ((Nat.card 𝓀[K] : ℝ) ^ n - 1)) := by
  have hcongr : EqOn (fun y : X ↦ (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s))
      (fun _ ↦ ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s))
      (hdecomp.shell k) := by
    intro y hy
    dsimp only
    rw [hdecomp.measureReal_pointJoin_of_mem_shell k hk y hy]
  rw [setIntegral_congr_fun (hdecomp.measurableSet_shell k hk) hcongr,
    setIntegral_const, smul_eq_mul, mul_comm, hdecomp.measureReal_shell_eq k hk]

/-- For an integer exponent `s : ℤ`, the shell integral on `hdecomp.shell k` is a $q$-adic
rational (`Theorem \ref{SerreInvariant}`, line 504). -/
theorem isQAdicRat_annulusShellIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℤ)
    {k : ℤ} (hk : k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth) :
    IsQAdicRat K
      (∫ y in hdecomp.shell k, (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) := by
  rw [annulusShellIntegral_eq K hdecomp (s : ℝ) hk]
  have hexp_eq : ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-(s : ℝ)) *
      ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * (k + 1)) *
        ((Nat.card 𝓀[K] : ℝ) ^ n - 1)) =
      (Nat.card 𝓀[K] : ℝ) ^
        (hdecomp.densityExp * (s - 1) + (n : ℤ) * (k * s - k - 1)) *
        ((Nat.card 𝓀[K] : ℝ) ^ n - 1) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_intCast, ← mul_assoc,
      ← Real.rpow_add (Nat.cast_pos.mpr Nat.card_pos)]
    congr 2
    push_cast
    ring
  rw [hexp_eq]
  exact isQAdicRat_mul K (isQAdicRat_zpow K _)
    ((isQAdicRat_def K _).mpr ⟨(Nat.card 𝓀[K] : ℤ) ^ n - 1, 0, by simp⟩)

/-- For an integer exponent `s : ℤ`, the shell integral on `hdecomp.shell k` vanishes modulo
`q - 1` (`Lemma \ref{Sphere}` & `Theorem \ref{SerreInvariant}`, lines 504–507). -/
theorem qRatMod_annulusShellIntegral_eq_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℤ)
    {k : ℤ} (hk : k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth) :
    qRatMod K (isQAdicRat_annulusShellIntegral K hdecomp s hk) = 0 := by
  have heq : (∫ y in hdecomp.shell k,
      (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) =
      (Nat.card 𝓀[K] : ℝ) ^
        (hdecomp.densityExp * (s - 1) + (n : ℤ) * (k * s - k - 1)) *
        ((Nat.card 𝓀[K] : ℝ) ^ n - 1) := by
    rw [annulusShellIntegral_eq K hdecomp (s : ℝ) hk]
    rw [← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_intCast, ← mul_assoc,
      ← Real.rpow_add (Nat.cast_pos.mpr Nat.card_pos)]
    congr 2
    push_cast
    ring
  have hfac : IsQAdicRat K ((Nat.card 𝓀[K] : ℝ) ^ n - 1) :=
    (isQAdicRat_def K _).mpr ⟨(Nat.card 𝓀[K] : ℤ) ^ n - 1, 0, by simp⟩
  have hmod_fac : qRatMod K hfac = 0 := by
    rw [qRatMod_eq_of_eq K hfac ((Nat.card 𝓀[K] : ℤ) ^ n - 1) 0 (by simp)]
    simp [natCard_residueField_cast_zmod]
  have hprod : IsQAdicRat K
      ((Nat.card 𝓀[K] : ℝ) ^
        (hdecomp.densityExp * (s - 1) + (n : ℤ) * (k * s - k - 1)) *
        ((Nat.card 𝓀[K] : ℝ) ^ n - 1)) :=
    isQAdicRat_mul K (isQAdicRat_zpow K _) hfac
  have hmod_prod : qRatMod K hprod = 0 := by
    rw [qRatMod_mul K (isQAdicRat_zpow K _) hfac, hmod_fac, mul_zero]
  obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp hprod
  rw [qRatMod_eq_of_eq K _ a b (heq.trans hab), ← qRatMod_eq_of_eq K hprod a b hab, hmod_prod]

/-- Decomposition of the annular integral over `largestBall K 𝒜 x \ B` into the finite sum over
shells `k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth`. -/
theorem annulusIntegral_eq_sum {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℝ) :
    (∫ y in largestBall K 𝒜 x \ B,
      (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure) =
    ∑ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      ∫ y in hdecomp.shell k, (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) ∂μω.measure := by
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hint : ∀ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
      IntegrableOn (fun y : X ↦ (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s))
        (hdecomp.shell k) μω.measure := by
    intro k hk
    have hcongr : EqOn (fun y : X ↦ (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s))
        (fun _ ↦ ((Nat.card 𝓀[K] : ℝ) ^ (-hdecomp.densityExp - (n : ℤ) * k)) ^ (-s))
        (hdecomp.shell k) := by
      intro y hy
      dsimp only
      rw [hdecomp.measureReal_pointJoin_of_mem_shell k hk y hy]
    exact (integrableOn_const (hs := measure_ne_top μω.measure _)).congr_fun hcongr.symm
      (hdecomp.measurableSet_shell k hk)
  rw [hdecomp.annulus_eq_biUnion,
    integral_biUnion_finset (Finset.Ico hdecomp.outerDepth hdecomp.innerDepth)
      hdecomp.measurableSet_shell hdecomp.pairwiseDisjoint_shell hint]

/-- For an integer exponent `s : ℤ`, the full annular integral over `U(x) \ B` is a $q$-adic
rational. -/
theorem isQAdicRat_annulusIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℤ) :
    IsQAdicRat K
      (∫ y in largestBall K 𝒜 x \ B,
        (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) := by
  rw [annulusIntegral_eq_sum K hdecomp (s : ℝ)]
  refine Finset.sum_induction _ (fun r ↦ IsQAdicRat K r)
    (fun _ _ h₁ h₂ ↦ isQAdicRat_add K h₁ h₂) (isQAdicRat_zero K) fun k hk ↦ ?_
  exact isQAdicRat_annulusShellIntegral K hdecomp s hk

/-- For an integer exponent `s : ℤ`, the full annular integral over `U(x) \ B` vanishes modulo
`q - 1` (`Theorem \ref{SerreInvariant}`, line 507). -/
theorem qRatMod_annulusIntegral_eq_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) (s : ℤ) :
    qRatMod K (isQAdicRat_annulusIntegral K hdecomp s) = 0 := by
  have hsum_q : IsQAdicRat K
      (∑ k ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth,
        ∫ y in hdecomp.shell k,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) := by
    rw [← annulusIntegral_eq_sum K hdecomp (s : ℝ)]
    exact isQAdicRat_annulusIntegral K hdecomp s
  have hsum_zero : ∀ (S : Finset ℤ)
      (_hsub : S ⊆ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth)
      (hq : IsQAdicRat K
        (∑ k ∈ S, ∫ y in hdecomp.shell k,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure)),
      qRatMod K hq = 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _ h0
      simp
    · intro a S' ha ih hsub hS
      have ha_mem : a ∈ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth :=
        hsub (Finset.mem_insert_self a S')
      have hS'_sub : S' ⊆ Finset.Ico hdecomp.outerDepth hdecomp.innerDepth :=
        fun k hk ↦ hsub (Finset.mem_insert_of_mem hk)
      have ha_q : IsQAdicRat K (∫ y in hdecomp.shell a,
          (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) :=
        isQAdicRat_annulusShellIntegral K hdecomp s ha_mem
      have hS'_q : IsQAdicRat K (∑ k ∈ S',
          ∫ y in hdecomp.shell k,
            (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) := by
        refine Finset.sum_induction _ (fun r ↦ IsQAdicRat K r)
          (fun _ _ h₁ h₂ ↦ isQAdicRat_add K h₁ h₂) (isQAdicRat_zero K) fun k hk ↦ ?_
        exact isQAdicRat_annulusShellIntegral K hdecomp s (hS'_sub hk)
      have hsplit : (∑ k ∈ insert a S', ∫ y in hdecomp.shell k,
            (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) =
          (∫ y in hdecomp.shell a,
            (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) +
          ∑ k ∈ S', ∫ y in hdecomp.shell k,
            (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure :=
        Finset.sum_insert ha
      have hadd_q := isQAdicRat_add K ha_q hS'_q
      obtain ⟨num, den, hnd⟩ := (isQAdicRat_def K _).mp hadd_q
      rw [qRatMod_eq_of_eq K hS num den (hsplit.trans hnd),
        ← qRatMod_eq_of_eq K hadd_q num den hnd,
        qRatMod_add K ha_q hS'_q, qRatMod_annulusShellIntegral_eq_zero K hdecomp s ha_mem,
        ih hS'_sub hS'_q, add_zero]
  obtain ⟨num, den, hnd⟩ := (isQAdicRat_def K _).mp hsum_q
  have heq := annulusIntegral_eq_sum K hdecomp (s : ℝ)
  rw [qRatMod_eq_of_eq K _ num den (heq.trans hnd),
    ← qRatMod_eq_of_eq K hsum_q num den hnd, hsum_zero _ Subset.rfl hsum_q]

private theorem isQAdicRat_waveletEigenvalue_of_decomp {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ) {x : X} {B : Set X}
    (hdecomp : HasNestedAnnulusDecomposition K 𝒜 x B) :
    IsQAdicRat K (waveletEigenvalue K 𝒜 (s : ℝ) x B) := by
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  obtain ⟨_, _, huniv_rat, -, -, -⟩ := serre_theorem_2_2_part2 K μω
  have hU_meas : MeasurableSet (largestBall K 𝒜 x) :=
    hdecomp.isAtlasBall_largestBall.measurableSet K
  have hcompl_eq : μω.measure.real (Set.univ \ largestBall K 𝒜 x) =
      μω.measure.real Set.univ - μω.measure.real (largestBall K 𝒜 x) := by
    rw [Measure.real, Measure.real, Measure.real,
      measure_sdiff (subset_univ _) hU_meas.nullMeasurableSet (measure_ne_top μω.measure _),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top μω.measure _)]
  have hB_pow_eq : (μω.measure.real B) ^ (1 - (s : ℝ)) =
      (Nat.card 𝓀[K] : ℝ) ^ ((-hdecomp.densityExp - (n : ℤ) * hdecomp.innerDepth) * (1 - s)) := by
    rw [hdecomp.measureReal_ball_eq, ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  unfold waveletEigenvalue
  rw [hcompl_eq, hB_pow_eq]
  exact isQAdicRat_add K
    (isQAdicRat_add K
      (isQAdicRat_sub K huniv_rat
        (hdecomp.isAtlasBall_largestBall.isQAdicRat_measureReal K))
      (isQAdicRat_annulusIntegral K hdecomp s))
    (isQAdicRat_zpow K _)

/-- For an integer exponent `s : ℤ`, the wavelet eigenvalue `waveletEigenvalue K 𝒜 (s : ℝ) x B`
is a $q$-adic rational (deriving `HasNestedAnnulusDecomposition` from `hψ` and `hU`). -/
theorem isQAdicRat_waveletEigenvalue {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    IsQAdicRat K (waveletEigenvalue K 𝒜 (s : ℝ) x B) :=
  isQAdicRat_waveletEigenvalue_of_decomp K 𝒜 s (hψ.nestedAnnulusDecomposition K hU)

/-- Proof irrelevance of `serreInvariant` in the rationality witness `huniv`. -/
theorem serreInvariant_congr {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (h₁ h₂ : IsQAdicRat K (μω.measure.real Set.univ)) :
    serreInvariant K μω h₁ = serreInvariant K μω h₂ :=
  rfl

/-- **Theorem 4.2 (`\label{SerreInvariant}`, lines 483–515):**
For a compact $p$-adic analytic manifold $X$, a Kozyrev wavelet $\psi$ supported in $B \ni x$, and
any integer exponent $s \in \mathbb{Z}$, the eigenvalue $\lambda_\psi$ of $\Delta_0^s$ is
congruent to the canonical Serre invariant $i(X)$ modulo $q - 1$:
$$\lambda_\psi \equiv i(X) \pmod{q - 1}.$$ -/
theorem waveletEigenvalue_modEq_serreInvariant {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    vladimirovZunigaOp K 𝒜 (s : ℝ) ψ x =
        (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ x ∧
      qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) =
        manifoldSerreInvariant K n X := by
  refine ⟨vladimirovZunigaOp_apply_eq_waveletEigenvalue K 𝒜 (s : ℝ) hψ hU, ?_⟩
  let hdecomp := hψ.nestedAnnulusDecomposition K hU
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hU_meas : MeasurableSet (largestBall K 𝒜 x) :=
    hdecomp.isAtlasBall_largestBall.measurableSet K
  have hcompl_eq : μω.measure.real (Set.univ \ largestBall K 𝒜 x) =
      μω.measure.real Set.univ - μω.measure.real (largestBall K 𝒜 x) := by
    rw [Measure.real, Measure.real, Measure.real,
      measure_sdiff (subset_univ _) hU_meas.nullMeasurableSet (measure_ne_top μω.measure _),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top μω.measure _)]
  have hB_pow_eq : (μω.measure.real B) ^ (1 - (s : ℝ)) =
      (Nat.card 𝓀[K] : ℝ) ^ ((-hdecomp.densityExp - (n : ℤ) * hdecomp.innerDepth) * (1 - s)) := by
    rw [hdecomp.measureReal_ball_eq, ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  obtain ⟨_, _, huniv_rat, -, -, hserre_eq⟩ := serre_theorem_2_2_part2 K μω
  have h1 : IsQAdicRat K (μω.measure.real (Set.univ \ largestBall K 𝒜 x)) := by
    rw [hcompl_eq]
    exact isQAdicRat_sub K huniv_rat
      (hdecomp.isAtlasBall_largestBall.isQAdicRat_measureReal K)
  have h2 : IsQAdicRat K (∫ y in largestBall K 𝒜 x \ B,
      (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-(s : ℝ)) ∂μω.measure) :=
    isQAdicRat_annulusIntegral K hdecomp s
  have h3 : IsQAdicRat K ((μω.measure.real B) ^ (1 - (s : ℝ))) := by
    rw [hB_pow_eq]
    exact isQAdicRat_zpow K _
  have hmod1 : qRatMod K h1 = serreInvariant K μω huniv_rat - 1 := by
    have h1' := isQAdicRat_sub K huniv_rat
      (hdecomp.isAtlasBall_largestBall.isQAdicRat_measureReal K)
    obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp h1'
    rw [qRatMod_eq_of_eq K h1 a b (hcompl_eq.trans hab),
      ← qRatMod_eq_of_eq K h1' a b hab,
      qRatMod_sub K huniv_rat (hdecomp.isAtlasBall_largestBall.isQAdicRat_measureReal K),
      hdecomp.isAtlasBall_largestBall.qRatMod_measureReal_eq_one K, serreInvariant_def]
  have hmod2 : qRatMod K h2 = 0 := qRatMod_annulusIntegral_eq_zero K hdecomp s
  have hmod3 : qRatMod K h3 = 1 := by
    have h3' := isQAdicRat_zpow K ((-hdecomp.densityExp - (n : ℤ) * hdecomp.innerDepth) * (1 - s))
    obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp h3'
    rw [qRatMod_eq_of_eq K h3 a b (hB_pow_eq.trans hab),
      ← qRatMod_eq_of_eq K h3' a b hab, qRatMod_zpow]
  have hsum' := isQAdicRat_add K (isQAdicRat_add K h1 h2) h3
  obtain ⟨num, den, hnd⟩ := (isQAdicRat_def K _).mp hsum'
  have hval : waveletEigenvalue K 𝒜 (s : ℝ) x B = (num : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ den := hnd
  rw [qRatMod_eq_of_eq K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) num den hval,
    ← qRatMod_eq_of_eq K hsum' num den hnd,
    qRatMod_add K (isQAdicRat_add K h1 h2) h3, qRatMod_add K h1 h2, hmod1, hmod2, hmod3,
    ← hserre_eq]
  ring

/-- Equality between the modular wavelet eigenvalue `qRatMod` and the volume-based
`serreInvariant K μω huniv`. -/
theorem qRatMod_waveletEigenvalue_eq_serreInvariant {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ)) :
    qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) = serreInvariant K μω huniv := by
  rw [(waveletEigenvalue_modEq_serreInvariant K 𝒜 s hψ hU).2,
    serreInvariant_eq_manifoldSerreInvariant K μω huniv]

/-- **Global Theorem 4.2 (`\label{SerreInvariant}`, lines 483–515):**
When `largestBall K 𝒜 x` lies inside a chart `i₀` containing every atlas ball meeting `B`,
$\Delta_0^s \psi(z) = \lambda_\psi \psi(z)$ holds for all $z \in X$ and
$\lambda_\psi \equiv i(X) \pmod{q - 1}$. -/
theorem waveletEigenvalue_forall_modEq_serreInvariant {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ) {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ} {i₀ : 𝒜.Index} {a₀ : Fin n → K}
    (hr_eq : 𝒜.equalising_depth ≤ r_outer)
    (hsub₀ : coordBall K n a₀ r_outer ⊆ (𝒜.chart i₀).target)
    (hU_eq : largestBall K 𝒜 x = (𝒜.chart i₀).symm '' coordBall K n a₀ r_outer)
    (hcont : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart i₀).source) :
    (∀ z : X, vladimirovZunigaOp K 𝒜 (s : ℝ) ψ z =
        (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ z) ∧
      qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ ⟨hr_eq, i₀, a₀, hsub₀, hU_eq⟩) =
        manifoldSerreInvariant K n X :=
  ⟨vladimirovZunigaOp_forall_eq_of_isKozyrevWavelet K 𝒜 (s : ℝ) hψ hr_eq hsub₀ hU_eq hcont,
    (waveletEigenvalue_modEq_serreInvariant K 𝒜 s hψ ⟨hr_eq, i₀, a₀, hsub₀, hU_eq⟩).2⟩

/-- **Global Theorem 4.2 (`\label{SerreInvariant}`, lines 483–515) for pairwise-disjoint chart
domains:** $\Delta_0^s \psi(z) = \lambda_\psi \psi(z)$ for all $z \in X$ and
$\lambda_\psi \equiv i(X) \pmod{q - 1}$. -/
theorem waveletEigenvalue_forall_modEq_of_pairwiseDisjoint {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℤ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i : 𝒜.Index ↦ (𝒜.chart i).source))
    {ψ : LocallyConstant X ℂ} {x : X} {B : Set X}
    (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer) :
    (∀ z : X, vladimirovZunigaOp K 𝒜 (s : ℝ) ψ z =
        (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ z) ∧
      qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) =
        manifoldSerreInvariant K n X :=
  ⟨vladimirovZunigaOp_forall_eq_of_pairwiseDisjoint K 𝒜 (s : ℝ) hdisj hψ hU,
    (waveletEigenvalue_modEq_serreInvariant K 𝒜 s hψ hU).2⟩

end SerreInvariantTheorem

end Papers.arxiv_2511_20631
