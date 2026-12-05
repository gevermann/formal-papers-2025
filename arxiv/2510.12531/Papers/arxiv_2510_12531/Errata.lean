module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.BirthDeathSecondMoments
public import Papers.arxiv_2510_12531.DeathMigrationLimits
public import Papers.arxiv_2510_12531.GeneralizedSkellam
public import Papers.arxiv_2510_12531.InteractingSkellamCombinations
public import Papers.arxiv_2510_12531.InteractingSkellamProperties
public import Papers.arxiv_2510_12531.PureMigration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Skellam.Basic

/-!
# Formalization Notes Counterexamples and Refutations (`arXiv:2510.12531v1`)

Machine-checked counterexamples and non-vacuity theorems on canonical carriers refuting the ten
mathematical errata in `CinqueOrsingher_InteractingPointProcesses_03.tex` (`arXiv:2510.12531v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2, lines 244–247**: omits
   initial factor $u^{n_1}$ (`erratum1_marginal_fst_pgf_missing_init`).
2. **Section 2, Remark 2.3, lines 311–316**: omits initial shifts $(n_1, n_2)$, sums over
   $\mathbb{N}^2$ instead of $\mathbb{Z}^2$, prints $/2$ exponents instead of $/4$, and omits the
   parity filter (`erratum2_remark23_missing_init_shift`, `erratum2_remark23_nat_sum_too_small`,
   `erratum2_remark23_exponent_and_parity`).
3. **Section 2, Proposition 2.1, lines 337–357**: omits
   the $(n_1, n_2)$ initial shift (`erratum3_prop21_compound_poisson_missing_init`).
4. **Section 2.1.2, Theorem 2.2, lines 423–435**: omits $(n_1, n_2)$ initial shifts
   (`erratum4_thm22_generalized_skellam_missing_init`).
5. **Section 3, line 457 & Remark 3.4, line 756**: prose asserts independent increments for
   birth-death-migration and pure migration processes with linear rates
   (`erratum5_death_bdm_no_indep_increments`, `erratum5_pure_migration_no_indep_increments`).
6. **Section 3, line 519**: zero-migration specialization omits $n_1$
   (`erratum6_prop31_zero_migration_missing_n1`).
7. **Section 3, Remark 3.1, lines 561–562 & 570**: reversed signs in $A, B$
   (`erratum7_remark31_coeffs_reversed_signs`) and misplaced $+2\lambda_1[\cdots]$ parenthesis in
   $\sigma_1(t)$ (`erratum7_remark31_sigma1_parenthesis`).
8. **Section 3.1, Remark 3.2, lines 675 & 694**: extinction limit as $t \to 0$ claimed to be $1$
   (`erratum8_extinction_limit_zero_not_one`) and $u = 1$ first-passage PGF specialization claimed
   to equal $1 - P\{N_1(t)=0, N_2(t)=0\}$ (`erratum8_firstPassage_eval_one`).
9. **Section 3.1, Remark 3.3, lines 706 & 714**: exponent $n_1$ instead of $n_2$
   (`erratum9_symm_death_wrong_exponent`) and stray factor $t$ in
   $\exp(-2\int_0^t \eta(s)\,ds\,t)$ (`erratum9_symm_death_mig_stray_t`).
10. **Section 3.1, Remark 3.4, lines 725, 759 & 766**: $\bar{B}_2 = 1 - \bar{A}_1$ typo
    (`erratum10_pureMig_B2_mismatch`), $(n_1 + n_2 - k)$ coefficient typo
    (`erratum10_pureMig_prob_ode_wrong_coeff`), and wrong signs in the marginal PGF PDE
    (`erratum10_pureMig_pgf_pde_wrong_signs`).

Sharp repaired versions of all ten items are proved in the corresponding content modules.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

private lemma exists_unit_interactingSkellam (n₁ n₂ : ℤ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
  exists_isInteractingSkellamProcess n₁ n₂
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const

/-! ### Erratum 1: Marginal PGF missing `u^{n₁}` (Section 2, lines 244–247) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:244–247`: omitting the
initial prefactor $u^{n_1}$
fails for $(n_1, n_2) = (1, 0)$ with unit rates at $t = 0, u = 2$.
Repaired by `interactingSkellam_marginal_fst_laurentPGF`. -/
theorem erratum1_marginal_fst_pgf_missing_init :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      IsInteractingSkellamProcess P N₁ N₂ 1 0 u1 u1 u1 u1 u1 u1 u1 u1 ∧
      laurentPGF (N₁ 0) P 2 = 2 ∧
      Real.exp (-(cumulativeRate (interactingSkellamMarginalRate₁Pos u1 u1 u1 u1 u1) 0 0 *
          (1 - 2) +
        cumulativeRate (interactingSkellamMarginalRate₁Neg u1 u1 u1 u1 u1) 0 0 * (1 - 2⁻¹))) =
          1 ∧
      laurentPGF (N₁ 0) P 2 ≠
        Real.exp (-(cumulativeRate (interactingSkellamMarginalRate₁Pos u1 u1 u1 u1 u1) 0 0 *
            (1 - 2) +
          cumulativeRate (interactingSkellamMarginalRate₁Neg u1 u1 u1 u1 u1) 0 0 *
            (1 - 2⁻¹))) := by
  let u1 : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨Ω, _, P, N₁, N₂, hproc⟩ := exists_unit_interactingSkellam 1 0
  have hpgf := interactingSkellam_marginal_fst_laurentPGF hproc
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const (t := 0) le_rfl (u := 2) (by norm_num)
  simp only [cumulativeRate_self, zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one,
    zpow_one] at hpgf
  refine ⟨Ω, inferInstance, P, N₁, N₂, hproc, hpgf, ?_, ?_⟩
  · simp [cumulativeRate_self]
  · simp [hpgf, cumulativeRate_self]

/-! ### Erratum 2: Remark 2.3 joint PMF (Section 2, lines 311–316) -/

private lemma interactingSkellam_unit_zero_event_bounds :
    (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (N₁ N₂ : ℝ → Ω₀ → ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      IsInteractingSkellamProcess P₀ N₁ N₂ 0 0 u1 u1 u1 u1 u1 u1 u1 u1 ∧
      2 / 3 ≤ P₀.real {ω | N₁ (1 / 30) ω = 0 ∧ N₂ (1 / 30) ω = 0}) ∧
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (M₁ M₂ : ℝ → Ω₁ → ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      IsInteractingSkellamProcess P₁ M₁ M₂ 1 0 u1 u1 u1 u1 u1 u1 u1 u1 ∧
      P₁.real {ω | M₁ (1 / 30) ω = 0 ∧ M₂ (1 / 30) ω = 0} ≤ 1 / 3) := by
  let u1 : ℝ → ℝ := fun _ ↦ 1
  have hbar : 0 < interactingSkellamTotalRate u1 u1 u1 u1 u1 u1 u1 u1 0 := by
    rw [interactingSkellamTotalRate_eq]; norm_num
  have hbar_eq : interactingSkellamTotalRate u1 u1 u1 u1 u1 u1 u1 u1 0 = 10 := by
    rw [interactingSkellamTotalRate_eq]; norm_num
  obtain ⟨Ω', _, P', N, Z, hN, hZ_ind, hZ_law, hNZ⟩ :=
    exists_compoundPoisson_interactingSkellam_witness (lam₁ := 1) (lam₂ := 1) (mu₁ := 1)
      (mu₂ := 1) (delta₁ := 1) (delta₂ := 1) (eta₁₂ := 1) (eta₂₁ := 1) zero_le_one zero_le_one
      zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one hbar
  have : IsProbabilityMeasure P' := hN.isProbabilityMeasure
  let t : ℝ := 1 / 30
  have ht : 0 ≤ t := by norm_num
  let S : Ω' → ℤ × ℤ := fun ω' ↦ ∑ k ∈ Finset.range (N t ω'), Z k ω'
  have hN_law : HasLaw (N t) (poissonMeasure (1 / 3 : ℝ≥0)) P' := by
    have hcr : cumulativeRate (fun _ ↦ interactingSkellamTotalRate u1 u1 u1 u1 u1 u1 u1 u1 0) 0 t =
        (1 / 3 : ℝ) := by
      rw [cumulativeRate_def, setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero,
        smul_eq_mul, hbar_eq]; norm_num
    have hraw := hN.hasLaw_eval ht
    have hnn : ((1 / 3 : ℝ)).toNNReal = (1 / 3 : ℝ≥0) := by ext; norm_num
    rw [hcr, hnn] at hraw
    exact hraw
  have hN0 : P'.real {ω' | N t ω' = 0} = Real.exp (-1 / 3) := by
    rw [show {ω' | N t ω' = 0} = N t ⁻¹' {0} by rfl, measureReal_def, ← Measure.map_apply
      (hN.measurable_eval ht) (measurableSet_singleton 0), hN_law.map_eq, ← measureReal_def,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
    push_cast; ring_nf
  have hexp_ge : 2 / 3 ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω₀, _, P₀, N₁, N₂, hproc₀⟩ := exists_unit_interactingSkellam 0 0
    have : IsProbabilityMeasure P₀ := ((isInteractingSkellamProcess_iff ..).mp hproc₀).1
    have hm0 := ((isInteractingSkellamProcess_iff ..).mp hproc₀).2.1 ht
    have hid := (interactingSkellam_identDistrib_compoundPoissonSum zero_le_one zero_le_one
      zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one hbar hproc₀ hN
      hZ_ind hZ_law ht (hNZ ht)).2 rfl rfl
    have hprob_eq : P₀.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} = P'.real {ω' | S ω' = (0, 0)} := by
      rw [show {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} = (fun ω ↦ (N₁ t ω, N₂ t ω)) ⁻¹' {(0, 0)} by
          ext ω; simp [Prod.ext_iff],
        show {ω' | S ω' = (0, 0)} = S ⁻¹' {(0, 0)} by rfl,
        measureReal_def, measureReal_def,
        ← Measure.map_apply (hm0.1.prodMk hm0.2) (measurableSet_singleton _), hid.map_eq,
        Measure.map_apply_of_aemeasurable hid.aemeasurable_snd (measurableSet_singleton _)]
    have hsub : {ω' | N t ω' = 0} ⊆ {ω' | S ω' = (0, 0)} := fun ω' (hω' : N t ω' = 0) ↦ by
      simp [S, hω', Prod.zero_eq_mk]
    have hle : P'.real {ω' | N t ω' = 0} ≤ P'.real {ω' | S ω' = (0, 0)} :=
      measureReal_mono hsub
    exact ⟨Ω₀, inferInstance, P₀, N₁, N₂, hproc₀, by linarith⟩
  · obtain ⟨Ω₁, _, P₁, M₁, M₂, hproc₁⟩ := exists_unit_interactingSkellam 1 0
    have : IsProbabilityMeasure P₁ := ((isInteractingSkellamProcess_iff ..).mp hproc₁).1
    have hm1 := ((isInteractingSkellamProcess_iff ..).mp hproc₁).2.1 ht
    have hid := (interactingSkellam_identDistrib_compoundPoissonSum zero_le_one zero_le_one
      zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one hbar hproc₁ hN
      hZ_ind hZ_law ht (hNZ ht)).1
    have hprob_eq : P₁.real {ω | M₁ t ω = 0 ∧ M₂ t ω = 0} = P'.real {ω' | S ω' = (-1, 0)} := by
      rw [show {ω | M₁ t ω = 0 ∧ M₂ t ω = 0} =
          (fun ω ↦ (M₁ t ω - 1, M₂ t ω - 0)) ⁻¹' {(-1, 0)} by
          ext ω; simp [Prod.ext_iff],
        show {ω' | S ω' = (-1, 0)} = S ⁻¹' {(-1, 0)} by rfl,
        measureReal_def, measureReal_def,
        ← Measure.map_apply
          (show Measurable (fun ω ↦ (M₁ t ω - 1, M₂ t ω - 0)) from
            (hm1.1.sub measurable_const).prodMk (hm1.2.sub measurable_const))
          (measurableSet_singleton _),
        hid.map_eq,
        Measure.map_apply_of_aemeasurable hid.aemeasurable_snd (measurableSet_singleton _)]
    have hsub : {ω' | S ω' = (-1, 0)} ⊆ {ω' | N t ω' = 0}ᶜ := by
      intro ω' (hS : S ω' = (-1, 0)) hN0'
      change N t ω' = 0 at hN0'
      simp [S, hN0', Prod.zero_eq_mk] at hS
    have hcompl : P'.real {ω' | N t ω' = 0}ᶜ = 1 - P'.real {ω' | N t ω' = 0} := by
      rw [show {ω' | N t ω' = 0} = N t ⁻¹' {0} by rfl,
        measureReal_compl (hN.measurable_eval ht (measurableSet_singleton 0)), probReal_univ]
    have hle : P'.real {ω' | S ω' = (-1, 0)} ≤ P'.real {ω' | N t ω' = 0}ᶜ :=
      measureReal_mono hsub
    exact ⟨Ω₁, inferInstance, P₁, M₁, M₂, hproc₁, by linarith⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:311–316` (Remark 2.3):
any $(n_1, n_2)$-independent PMF expression $F(m, n, t)$ fails to match both $(n_1, n_2) = (0, 0)$
and $(n_1, n_2) = (1, 0)$ at $m = 0, n = 0, t = 1/30$ under unit rates.
Repaired by `interactingSkellam_pmf_hasSum_skellamMeasure` and
`interactingSkellam_pmf_hasSum_besselI`. -/
theorem erratum2_remark23_missing_init_shift (F : ℤ → ℤ → ℝ → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ) (n₁ n₂ : ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ u1 u1 u1 u1 u1 u1 u1 u1 ∧
      P.real {ω | N₁ (1 / 30) ω = 0 ∧ N₂ (1 / 30) ω = 0} ≠ F 0 0 (1 / 30) := by
  obtain ⟨⟨Ω₀, _, P₀, N₁, N₂, hproc₀, hge⟩, ⟨Ω₁, _, P₁, M₁, M₂, hproc₁, hle⟩⟩ :=
    interactingSkellam_unit_zero_event_bounds
  by_cases hF : F 0 0 (1 / 30) < 1 / 2
  · exact ⟨Ω₀, inferInstance, P₀, N₁, N₂, 0, 0, hproc₀, by linarith⟩
  · exact ⟨Ω₁, inferInstance, P₁, M₁, M₂, 1, 0, hproc₁, by linarith⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:312` (Remark 2.3):
even when $(n_1, n_2) = (0, 0)$ and the summand has the repaired exponents and parity filter,
restricting the sum to $(h, k) \in \mathbb{N} \times \mathbb{N}$ drops strictly positive
probability mass at $(m, n) = (-1, 0)$, $t = 1$ (both in Skellam and Bessel-I forms). -/
theorem erratum2_remark23_nat_sum_too_small :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      let skellamTerm : ℤ × ℤ → ℝ := fun p ↦
        if Even ((-1 - p.1) + (-p.2)) then
          (TauCeti.Probability.skellamMeasure 1 1).real {p.1} *
            (TauCeti.Probability.skellamMeasure 1 1).real {p.2} *
            (TauCeti.Probability.skellamMeasure 1 1).real {((-1 - p.1) + (-p.2)) / 2} *
            (TauCeti.Probability.skellamMeasure 2 2).real {((-1 - p.1) - (-p.2)) / 2}
        else 0
      let besselTerm : ℤ × ℤ → ℝ := fun p ↦
        if Even ((-1 - p.1) + (-p.2)) then
          Real.exp (-10) *
            Real.besselI (p.1 : ℝ) 2 * Real.besselI (p.2 : ℝ) 2 *
            Real.besselI ((((-1 - p.1) + (-p.2)) / 2 : ℤ) : ℝ) 2 *
            Real.besselI ((((-1 - p.1) - (-p.2)) / 2 : ℤ) : ℝ) 4
        else 0
      IsInteractingSkellamProcess P N₁ N₂ 0 0 u1 u1 u1 u1 u1 u1 u1 u1 ∧
      HasSum skellamTerm (P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0}) ∧
      HasSum besselTerm (P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0}) ∧
      (∑' q : ℕ × ℕ, skellamTerm (q.1, q.2)) < P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0} ∧
      (∑' q : ℕ × ℕ, besselTerm (q.1, q.2)) < P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0} := by
  let u1 : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨Ω, _, P, N₁, N₂, hproc⟩ := exists_unit_interactingSkellam 0 0
  have hc1 : cumulativeRate (fun _ : ℝ ↦ (1 : ℝ)) 0 1 = 1 := by
    rw [cumulativeRate_def, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; norm_num
  have hc2 : cumulativeRate (fun _ : ℝ ↦ (2 : ℝ)) 0 1 = 2 := by
    rw [cumulativeRate_def, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; norm_num
  have hcr1 : cumulativeRate (fun r ↦ u1 r * u1 r) 0 1 = 1 := by
    dsimp [u1]; simp only [mul_one]; exact hc1
  have hcr2 : cumulativeRate (fun r ↦ u1 r * u1 r + u1 r) 0 1 = 2 := by
    dsimp [u1]; simp only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num]; exact hc2
  have hsum_sk := interactingSkellam_pmf_hasSum_skellamMeasure hproc
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) zero_le_one (-1) 0
  have hsum_be := interactingSkellam_pmf_hasSum_besselI hproc
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) zero_le_one
    (by rw [hcr1]; exact zero_lt_one) (by rw [hcr1]; exact zero_lt_one)
    (by rw [hcr1]; exact zero_lt_one) (by rw [hcr1]; exact zero_lt_one)
    (by rw [hcr1]; exact zero_lt_one) (by rw [hcr1]; exact zero_lt_one)
    (by rw [hcr2]; exact zero_lt_two) (by rw [hcr2]; exact zero_lt_two) (-1) 0
  have hsk_congr : HasSum (fun p : ℤ × ℤ ↦
      if Even ((-1 - p.1) + (-p.2)) then
        (TauCeti.Probability.skellamMeasure 1 1).real {p.1} *
          (TauCeti.Probability.skellamMeasure 1 1).real {p.2} *
          (TauCeti.Probability.skellamMeasure 1 1).real {((-1 - p.1) + (-p.2)) / 2} *
          (TauCeti.Probability.skellamMeasure 2 2).real {((-1 - p.1) - (-p.2)) / 2}
      else 0) (P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0}) := by
    refine hsum_sk.congr_fun fun p ↦ ?_
    simp only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, hc1, hc2,
      show Real.toNNReal 1 = 1 by ext; simp, show Real.toNNReal 2 = 2 by ext; simp,
      sub_zero, zero_sub]
  have hbe_congr : HasSum (fun p : ℤ × ℤ ↦
      if Even ((-1 - p.1) + (-p.2)) then
        Real.exp (-10) * Real.besselI (p.1 : ℝ) 2 * Real.besselI (p.2 : ℝ) 2 *
          Real.besselI ((((-1 - p.1) + (-p.2)) / 2 : ℤ) : ℝ) 2 *
          Real.besselI ((((-1 - p.1) - (-p.2)) / 2 : ℤ) : ℝ) 4
      else 0) (P.real {ω | N₁ 1 ω = -1 ∧ N₂ 1 ω = 0}) := by
    refine hsum_be.congr_fun fun p ↦ ?_
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simp only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, hc1, hc2, sub_zero, zero_sub]
    norm_num [Real.sqrt_sq zero_le_two, hsq4]
  have hsk_pos : ∀ {r : ℝ≥0} (hr : 0 < r) (z : ℤ),
      0 < (TauCeti.Probability.skellamMeasure r r).real {z} := fun {r} hr z ↦ by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (TauCeti.Probability.skellamMeasure_singleton_pos hr hr z).ne' (measure_ne_top _ _)
  have hsk_nn : ∀ p : ℤ × ℤ, 0 ≤ if Even ((-1 - p.1) + (-p.2)) then
      (TauCeti.Probability.skellamMeasure 1 1).real {p.1} *
        (TauCeti.Probability.skellamMeasure 1 1).real {p.2} *
        (TauCeti.Probability.skellamMeasure 1 1).real {((-1 - p.1) + (-p.2)) / 2} *
        (TauCeti.Probability.skellamMeasure 2 2).real {((-1 - p.1) - (-p.2)) / 2}
      else 0 := fun p ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (measureReal_nonneg) (measureReal_nonneg))
        (measureReal_nonneg)) (measureReal_nonneg)
    · exact le_rfl
  have hbes_pos : ∀ (z : ℤ) {x : ℝ}, 0 < x → 0 < Real.besselI (z : ℝ) x := fun z x hx ↦ by
    rcases le_or_gt 0 z with hz | hz
    · exact Real.besselI_pos (by linarith [show (0 : ℝ) ≤ z by exact_mod_cast hz]) hx
    · rw [← Real.besselI_neg_int z x]
      exact Real.besselI_pos (by linarith [show (1 : ℝ) ≤ -z by exact_mod_cast (by omega : 1 ≤ -z)])
        hx
  have hbe_nn : ∀ p : ℤ × ℤ, 0 ≤ if Even ((-1 - p.1) + (-p.2)) then
      Real.exp (-10) * Real.besselI (p.1 : ℝ) 2 * Real.besselI (p.2 : ℝ) 2 *
        Real.besselI ((((-1 - p.1) + (-p.2)) / 2 : ℤ) : ℝ) 2 *
        Real.besselI ((((-1 - p.1) - (-p.2)) / 2 : ℤ) : ℝ) 4
      else 0 := fun p ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (hbes_pos p.1 zero_lt_two).le) (hbes_pos p.2 zero_lt_two).le)
        (hbes_pos _ zero_lt_two).le) (hbes_pos _ (by norm_num)).le
    · exact le_rfl
  let emb : ℕ × ℕ → ℤ × ℤ := fun q ↦ (q.1, q.2)
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)
  let S : Set (ℤ × ℤ) := Set.range emb
  have hnot : ((-1 : ℤ), (0 : ℤ)) ∉ S := fun ⟨q, hq⟩ ↦ by
    dsimp [emb] at hq
    have := (Prod.ext_iff.mp hq).1
    omega
  have hstrict : ∀ {f : ℤ × ℤ → ℝ} {L : ℝ}, HasSum f L → (∀ p, 0 ≤ f p) → 0 < f (-1, 0) →
      (∑' q : ℕ × ℕ, f (q.1, q.2)) < L := fun {f L} hf hnn hpos ↦ by
    let g : ℤ × ℤ → ℝ := S.indicator f
    have heq : (∑' q : ℕ × ℕ, f (q.1, q.2)) = ∑' p : ℤ × ℤ, g p := by
      have h1 : (∑' q : ℕ × ℕ, f (q.1, q.2)) = ∑' q : ℕ × ℕ, g (emb q) := by
        refine tsum_congr fun q ↦ ?_
        dsimp only [g, S]
        change f (emb q) = (Set.range emb).indicator f (emb q)
        exact (Set.indicator_of_mem (Set.mem_range_self q) f).symm
      exact h1.trans (hemb_inj.tsum_eq Set.support_indicator_subset)
    rw [heq, ← hf.tsum_eq]
    exact (hf.summable.indicator S).tsum_lt_tsum (i := (-1, 0))
      (fun p ↦ by by_cases hp : p ∈ S <;> simp [g, hp, hnn p])
      (by simp [g, Set.indicator_of_notMem hnot, hpos]) hf.summable
  exact ⟨Ω, inferInstance, P, N₁, N₂, hproc, hsk_congr, hbe_congr,
    hstrict hsk_congr hsk_nn (by
      simp only [show Even ((-1 - (-1 : ℤ)) + -(0 : ℤ)) by simp, ↓reduceIte]
      exact mul_pos (mul_pos (mul_pos (hsk_pos zero_lt_one (-1)) (hsk_pos zero_lt_one 0))
        (hsk_pos zero_lt_one _)) (hsk_pos zero_lt_two _)),
    hstrict hbe_congr hbe_nn (by
      simp only [show Even ((-1 - (-1 : ℤ)) + -(0 : ℤ)) by simp, ↓reduceIte]
      exact mul_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (hbes_pos (-1) zero_lt_two))
        (hbes_pos 0 zero_lt_two)) (hbes_pos _ zero_lt_two)) (hbes_pos _ (by norm_num)))⟩

/-- Remark 2.3 (`CinqueOrsingher_InteractingPointProcesses_03.tex:313–315`): omitting the parity
filter introduces strictly positive half-integer Bessel terms `I_{-1/2}`, and the printed `/ 2`
ratio exponent differs from the true `/ 4` exponent when rates are asymmetric (`lam₁ = 2, mu₁ = 1`).
-/
theorem erratum2_remark23_exponent_and_parity :
    ¬ Even (((0 : ℤ) - 1 - 0) + ((0 : ℤ) - 0 - 0)) ∧
    0 < Real.besselI (-1 / 2 : ℝ) (2 * Real.sqrt 2) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 2) ≠ (2 : ℝ) ^ ((2 : ℝ) / 4) := by
  refine ⟨by decide, Real.besselI_pos (by norm_num) (by positivity), ?_⟩
  have h1 : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by norm_num
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 4) = Real.sqrt 2 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [h1, h2]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-! ### Erratum 3: Proposition 2.1 missing `-(n₁, n₂)` (Section 2, lines 337–357) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:337–357` (Proposition
2.1): omitting the initial shift `-(n₁, n₂)` fails at `t = 0`
whenever `(n₁, n₂) ≠ (0, 0)` (here `(n₁, n₂) = (1, 0)`).
Repaired by `interactingSkellam_identDistrib_compoundPoissonSum`. -/
theorem erratum3_prop21_compound_poisson_missing_init :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (P' : Measure Ω') (N₁ N₂ : ℝ → Ω → ℤ) (N : ℝ → Ω' → ℕ)
      (Z : ℕ → Ω' → ℤ × ℤ),
      let u1 : ℝ → ℝ := fun _ ↦ 1
      IsInteractingSkellamProcess P N₁ N₂ 1 0 u1 u1 u1 u1 u1 u1 u1 u1 ∧
      IsNonhomogeneousPoissonProcess P' N (fun _ ↦
        interactingSkellamTotalRate u1 u1 u1 u1 u1 u1 u1 u1 0) ∧
      iIndepFun Z P' ∧
      (∀ k, HasLaw (Z k) (interactingSkellamJumpLaw 1 1 1 1 1 1 1 1) P') ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → IndepFun (N t) (fun ω' k ↦ Z k ω') P') ∧
      ¬ IdentDistrib (fun ω ↦ (N₁ 0 ω, N₂ 0 ω)) (fun ω' ↦ ∑ k ∈ Finset.range (N 0 ω'), Z k ω')
        P P' := by
  let u1 : ℝ → ℝ := fun _ ↦ 1
  have hbar : 0 < interactingSkellamTotalRate u1 u1 u1 u1 u1 u1 u1 u1 0 := by
    rw [interactingSkellamTotalRate_eq]; norm_num
  obtain ⟨Ω, _, P, N₁, N₂, hproc⟩ := exists_unit_interactingSkellam 1 0
  obtain ⟨Ω', _, P', N, Z, hN, hZ_ind, hZ_law, hNZ⟩ :=
    exists_compoundPoisson_interactingSkellam_witness (lam₁ := 1) (lam₂ := 1) (mu₁ := 1)
      (mu₂ := 1) (delta₁ := 1) (delta₂ := 1) (eta₁₂ := 1) (eta₂₁ := 1) zero_le_one zero_le_one
      zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one hbar
  refine ⟨Ω, Ω', inferInstance, inferInstance, P, P', N₁, N₂, N, Z, hproc, hN, hZ_ind, hZ_law,
    hNZ, fun hid ↦ ?_⟩
  have : IsProbabilityMeasure P := ((isInteractingSkellamProcess_iff ..).mp hproc).1
  have : IsProbabilityMeasure P' := hN.isProbabilityMeasure
  have hae1 : ∀ᵐ ω ∂P, (N₁ 0 ω, N₂ 0 ω) = (1, 0) :=
    ((isInteractingSkellamProcess_iff ..).mp hproc).2.2.1.mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2
  have hae2 : ∀ᵐ ω' ∂P', (∑ k ∈ Finset.range (N 0 ω'), Z k ω') = (0, 0) :=
    hN.ae_zero.mono fun ω' h0 ↦ by simp [h0, Prod.zero_eq_mk]
  have hmap1 : P.map (fun ω ↦ (N₁ 0 ω, N₂ 0 ω)) = Measure.dirac (1, 0) := by
    rw [Measure.map_congr hae1, Measure.map_const, measure_univ, one_smul]
  have hmap2 : P'.map (fun ω' ↦ ∑ k ∈ Finset.range (N 0 ω'), Z k ω') = Measure.dirac (0, 0) := by
    rw [Measure.map_congr hae2, Measure.map_const, measure_univ, one_smul]
  have hdir := (hmap1.symm.trans hid.map_eq).trans hmap2
  have h00 := congrArg (fun μ : Measure (ℤ × ℤ) ↦ μ {(0, 0)}) hdir
  simp at h00

/-! ### Erratum 4: Theorem 2.2 missing `(n₁, n₂)` shift (Section 2.1.2, lines 423–435) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:423–435` (Theorem 2.2):
omitting the initial state `(n₁, n₂)` in the
Poisson-sum decomposition fails at `t = 0` for `(n₁, n₂) = (1, 0)` against any independent-Poisson
realization. Repaired by `IsBidimGeneralizedSkellamProcess.identDistrib_eval`. -/
theorem erratum4_thm22_generalized_skellam_missing_init :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₁ X₂ : ℝ → Ω → ℤ),
      let I₁ : Finset ℤ := {1}
      let I₂ : Finset ℤ := {1}
      let N₁ : Finset ℕ := {1}
      let N₂ : Finset ℕ := {1}
      let u1 : ℝ → ℝ := fun _ ↦ 1
      let u1Z : ℤ → ℝ → ℝ := fun _ _ ↦ 1
      let u1N : ℕ → ℝ → ℝ := fun _ _ ↦ 1
      IsBidimGeneralizedSkellamProcess P X₁ X₂ 1 0 I₁ I₂ N₁ N₂ u1Z u1Z u1 u1 u1N u1N ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
        (N₁I : I₁ → ℝ → Ω' → ℕ) (N₂I : I₂ → ℝ → Ω' → ℕ) (NI : I₁ → I₂ → ℝ → Ω' → ℕ)
        (N₁N : N₁ → ℝ → Ω' → ℕ) (N₂N : N₂ → ℝ → Ω' → ℕ),
        (∀ h : I₁, IsNonhomogeneousPoissonProcess Q (N₁I h) (fun r ↦ u1Z h.1 r * u1 r)) →
        (∀ k : I₂, IsNonhomogeneousPoissonProcess Q (N₂I k) (fun r ↦ u1 r * u1Z k.1 r)) →
        (∀ h : I₁, ∀ k : I₂,
          IsNonhomogeneousPoissonProcess Q (NI h k) (fun r ↦ u1Z h.1 r * u1Z k.1 r)) →
        (∀ h : N₁, IsNonhomogeneousPoissonProcess Q (N₁N h) (u1N h.1)) →
        (∀ k : N₂, IsNonhomogeneousPoissonProcess Q (N₂N k) (u1N k.1)) →
        ¬ IdentDistrib (fun ω ↦ (X₁ 0 ω, X₂ 0 ω))
          (fun ω' ↦
            (bidimGeneralizedSkellamSum₁ 0 I₁ I₂ N₁ N₂ (N₁I · 0 ω') (NI · · 0 ω')
                (N₁N · 0 ω') (N₂N · 0 ω'),
              bidimGeneralizedSkellamSum₂ 0 I₁ I₂ N₁ N₂ (N₂I · 0 ω') (NI · · 0 ω')
                (N₁N · 0 ω') (N₂N · 0 ω'))) P Q := by
  let I₁ : Finset ℤ := {1}
  let I₂ : Finset ℤ := {1}
  let N₁ : Finset ℕ := {1}
  let N₂ : Finset ℕ := {1}
  let u1 : ℝ → ℝ := fun _ ↦ 1
  let u1Z : ℤ → ℝ → ℝ := fun _ _ ↦ 1
  let u1N : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  obtain ⟨Ω, _, P, X₁, X₂, hproc⟩ := exists_isBidimGeneralizedSkellamProcess 1 0 I₁ I₂ N₁ N₂
    (by simp [I₁]) (by simp [I₂]) (by simp [N₁]) (by simp [N₂])
    (fun _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const) continuousOn_const
    continuousOn_const (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const)
  refine ⟨Ω, inferInstance, P, X₁, X₂, hproc,
    fun Ω' _ Q _ N₁I N₂I NI N₁N N₂N h1I h2I hI h1N h2N hid ↦ ?_⟩
  rcases (isBidimGeneralizedSkellamProcess_iff ..).mp hproc with ⟨hP_prob, _, hae0, _, _, _⟩
  have : IsProbabilityMeasure P := hP_prob
  have haeP : ∀ᵐ ω ∂P, (X₁ 0 ω, X₂ 0 ω) = (1, 0) :=
    hae0.mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2
  have haeQ : ∀ᵐ ω' ∂Q,
      (bidimGeneralizedSkellamSum₁ 0 I₁ I₂ N₁ N₂ (N₁I · 0 ω') (NI · · 0 ω')
          (N₁N · 0 ω') (N₂N · 0 ω'),
        bidimGeneralizedSkellamSum₂ 0 I₁ I₂ N₁ N₂ (N₂I · 0 ω') (NI · · 0 ω')
          (N₁N · 0 ω') (N₂N · 0 ω')) = (0, 0) := by
    have a1 : ∀ᵐ ω' ∂Q, ∀ h : I₁, N₁I h 0 ω' = 0 := ae_all_iff.mpr fun h ↦ (h1I h).ae_zero
    have a2 : ∀ᵐ ω' ∂Q, ∀ k : I₂, N₂I k 0 ω' = 0 := ae_all_iff.mpr fun k ↦ (h2I k).ae_zero
    have a3 : ∀ᵐ ω' ∂Q, ∀ p : I₁ × I₂, NI p.1 p.2 0 ω' = 0 :=
      ae_all_iff.mpr fun p ↦ (hI p.1 p.2).ae_zero
    have a4 : ∀ᵐ ω' ∂Q, ∀ h : N₁, N₁N h 0 ω' = 0 := ae_all_iff.mpr fun h ↦ (h1N h).ae_zero
    have a5 : ∀ᵐ ω' ∂Q, ∀ k : N₂, N₂N k 0 ω' = 0 := ae_all_iff.mpr fun k ↦ (h2N k).ae_zero
    filter_upwards [a1, a2, a3, a4, a5] with ω' z1 z2 z3 z4 z5
    have hNI : ∀ h k, NI h k 0 ω' = 0 := fun h k ↦ z3 (h, k)
    ext <;> simp [bidimGeneralizedSkellamSum₁_def, bidimGeneralizedSkellamSum₂_def,
      z1, z2, hNI, z4, z5]
  have hmapP : P.map (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) = Measure.dirac (1, 0) := by
    rw [Measure.map_congr haeP, Measure.map_const, measure_univ, one_smul]
  have hmapQ : Q.map (fun ω' ↦
      (bidimGeneralizedSkellamSum₁ 0 I₁ I₂ N₁ N₂ (N₁I · 0 ω') (NI · · 0 ω')
          (N₁N · 0 ω') (N₂N · 0 ω'),
        bidimGeneralizedSkellamSum₂ 0 I₁ I₂ N₁ N₂ (N₂I · 0 ω') (NI · · 0 ω')
          (N₁N · 0 ω') (N₂N · 0 ω'))) = Measure.dirac (0, 0) := by
    rw [Measure.map_congr haeQ, Measure.map_const, measure_univ, one_smul]
  have hdir := (hmapP.symm.trans hid.map_eq).trans hmapQ
  have h00 := congrArg (fun μ : Measure (ℤ × ℤ) ↦ μ {(0, 0)}) hdir
  simp at h00

/-! ### Erratum 5: BDM / pure migration lack independent increments (lines 457, 756) -/

private lemma not_hasIndepIncrements_of_linear_decay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ}
    {mu₁ eta₁ : ℝ} (hP : IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ 0))
    (hm₁ : 0 ≤ mu₁) (he₁ : 0 ≤ eta₁) (hpos : 0 < mu₁ + eta₁) :
    ¬ HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ (t : ℝ) ω : ℤ)) P ∧
      ¬ HasIndepIncrements
          (fun t : ℝ≥0 ↦ fun ω ↦ ((N₁ (t : ℝ) ω : ℤ), (N₂ (t : ℝ) ω : ℤ))) P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hle : ∀ t : ℝ, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω ≤ 1 := fun t ht ↦
    (hP.ae_add_le_of_zero_birth (fun _ _ ↦ hm₁) (fun _ _ ↦ le_rfl) ht).mono
      fun _ h ↦ by omega
  have hdmA : ∀ t : ℝ, dmA₁ mu₁ 0 eta₁ 0 t = Real.exp (-(mu₁ + eta₁) * t) := fun t ↦ by
    have hR : dmR mu₁ 0 eta₁ 0 = mu₁ + eta₁ := by
      rw [dmR_def, dmM_def]
      rw [show (mu₁ - 0 + eta₁ - 0) ^ 2 + 4 * eta₁ * 0 = (mu₁ + eta₁) ^ 2 by ring,
        Real.sqrt_sq hpos.le]
    rw [dmA₁_def]; dsimp
    simp only [hR, hpos.ne', ↓reduceIte, dmL_def, dmM_def]
    rw [show mu₁ + 0 + eta₁ + 0 = mu₁ + eta₁ by ring,
      show mu₁ - 0 + eta₁ - 0 = mu₁ + eta₁ by ring]
    field_simp [hpos.ne']
    rw [show -((mu₁ + eta₁) * t) = -((mu₁ + eta₁) * t / 2) + -((mu₁ + eta₁) * t / 2) by ring,
      Real.exp_add]
    ring
  have hpgf : ∀ t : ℝ, 0 ≤ t → P.real {ω | N₁ t ω = 0} = 1 - Real.exp (-(mu₁ + eta₁) * t) :=
    fun t ht ↦ by
      have hm := hP.measurable_eval ht
      have hm0 : MeasurableSet {ω | N₁ t ω = 0} := hm.1 (measurableSet_singleton 0)
      have hind : (fun ω ↦ (0 : ℝ) ^ N₁ t ω * (1 : ℝ) ^ N₂ t ω) =
          ({ω | N₁ t ω = 0} : Set Ω).indicator fun _ ↦ (1 : ℝ) := by
        ext ω; cases h : N₁ t ω <;> simp [h]
      have hg := hP.bdmPGF_deathMigration hm₁ le_rfl he₁ le_rfl ht 0 1
      rw [bdmPGF_def, hind, integral_indicator_const 1 hm0,
        smul_eq_mul, mul_one, pow_zero, mul_one, pow_one, hdmA, sub_zero, mul_one, sub_self,
        mul_zero, sub_zero] at hg
      exact hg
  have hint_eq : ∀ t : ℝ, 0 ≤ t →
      (∫ ω, (N₁ t ω : ℝ) ∂P) = Real.exp (-(mu₁ + eta₁) * t) := fun t ht ↦ by
    have hm := hP.measurable_eval ht
    have hm0 : MeasurableSet {ω | N₁ t ω = 0} := hm.1 (measurableSet_singleton 0)
    have hm1 : MeasurableSet {ω | N₁ t ω = 1} := hm.1 (measurableSet_singleton 1)
    have hae : (fun ω ↦ (N₁ t ω : ℝ)) =ᵐ[P]
        ({ω | N₁ t ω = 1} : Set Ω).indicator fun _ ↦ (1 : ℝ) := by
      filter_upwards [hle t ht] with ω hω
      interval_cases h : N₁ t ω <;> simp [h]
    rw [integral_congr_ae hae, integral_indicator_const 1 hm1, smul_eq_mul, mul_one]
    have hae_compl : ({ω | N₁ t ω = 1} : Set Ω) =ᵐ[P] ({ω | N₁ t ω = 0}ᶜ : Set Ω) := by
      filter_upwards [hle t ht] with ω hω
      simp only [mem_compl_iff, mem_ofPred_eq]; omega
    rw [measureReal_congr hae_compl, measureReal_compl hm0, probReal_univ, hpgf t ht]
    ring
  have not_indep : ¬ HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ (t : ℝ) ω : ℤ)) P := by
    intro hindep
    have h12 := hindep.indepFun_sub_sub (r := (0 : ℝ≥0)) (s := 1) (t := 2) zero_le_one one_le_two
    let Δ₁ : Ω → ℤ := fun ω ↦ (N₁ 1 ω : ℤ) - (N₁ 0 ω : ℤ)
    let Δ₂ : Ω → ℤ := fun ω ↦ (N₁ 2 ω : ℤ) - (N₁ 1 ω : ℤ)
    have hmul : P.real (Δ₁ ⁻¹' {-1} ∩ Δ₂ ⁻¹' {-1}) =
        P.real (Δ₁ ⁻¹' {-1}) * P.real (Δ₂ ⁻¹' {-1}) := by
      have hm := h12.measure_inter_preimage_eq_mul ({-1} : Set ℤ) ({-1} : Set ℤ)
        (measurableSet_singleton (-1)) (measurableSet_singleton (-1))
      simpa only [Δ₁, Δ₂, Pi.sub_def, NNReal.coe_zero, NNReal.coe_one, NNReal.coe_ofNat,
        measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hm
    have hinter_zero : P.real (Δ₁ ⁻¹' {-1} ∩ Δ₂ ⁻¹' {-1}) = 0 := by
      have hae_empty : (Δ₁ ⁻¹' {-1} ∩ Δ₂ ⁻¹' {-1} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hP.ae_zero] with ω h0
        simp only [Δ₁, Δ₂, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro hd1 hd2
        have hn0 : (N₁ 0 ω : ℤ) = 1 := by exact_mod_cast h0.1
        omega
      rw [measureReal_congr hae_empty, measureReal_empty]
    have hpos1 : 0 < P.real (Δ₁ ⁻¹' {-1}) := by
      have hae1 : (Δ₁ ⁻¹' {-1} : Set Ω) =ᵐ[P] {ω | N₁ 1 ω = 0} := by
        filter_upwards [hP.ae_zero] with ω h0
        simp only [Δ₁, mem_preimage, mem_singleton_iff]
        have hn0 : (N₁ 0 ω : ℤ) = 1 := by exact_mod_cast h0.1
        omega
      rw [measureReal_congr hae1, hpgf 1 zero_le_one, mul_one, sub_pos]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hpos2 : 0 < P.real (Δ₂ ⁻¹' {-1}) := by
      refine lt_of_le_of_ne measureReal_nonneg (fun hzero ↦ ?_)
      have hmΔ₂ : MeasurableSet (Δ₂ ⁻¹' {-1}) :=
        ((Measurable.of_discrete.comp (hP.measurable_eval (by norm_num : (0 : ℝ) ≤ 2)).1).sub
          (Measurable.of_discrete.comp (hP.measurable_eval zero_le_one).1))
          (measurableSet_singleton (-1))
      have hae_ne : ∀ᵐ ω ∂P, Δ₂ ω ≠ -1 := mem_ae_iff.mpr (by
        rw [show {x | (fun ω ↦ Δ₂ ω ≠ -1) x}ᶜ = Δ₂ ⁻¹' {-1} by ext; simp]
        exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hzero.symm)
      have hae_le : ∀ᵐ ω ∂P, (N₁ 1 ω : ℝ) ≤ (N₁ 2 ω : ℝ) := by
        filter_upwards [hle 1 zero_le_one, hle 2 (by norm_num), hae_ne] with ω h1 h2 hne
        have : N₁ 1 ω ≤ N₁ 2 ω := by dsimp [Δ₂] at hne; omega
        exact_mod_cast this
      have hi1 : Integrable (fun ω ↦ (N₁ 1 ω : ℝ)) P :=
        Integrable.of_bound
          (Measurable.of_discrete.comp (hP.measurable_eval zero_le_one).1).aestronglyMeasurable
          1 (by
            filter_upwards [hle 1 zero_le_one] with ω hω
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hω)
      have hi2 : Integrable (fun ω ↦ (N₁ 2 ω : ℝ)) P :=
        Integrable.of_bound
          (Measurable.of_discrete.comp
            (hP.measurable_eval (by norm_num : (0 : ℝ) ≤ 2)).1).aestronglyMeasurable
          1 (by
            filter_upwards [hle 2 (by norm_num)] with ω hω
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hω)
      have hmono := integral_mono_ae hi1 hi2 hae_le
      rw [hint_eq 1 zero_le_one, hint_eq 2 (by norm_num)] at hmono
      linarith [Real.exp_lt_exp.mpr (by linarith : -(mu₁ + eta₁) * 2 < -(mu₁ + eta₁) * 1)]
    linarith [mul_pos hpos1 hpos2]
  refine ⟨not_indep, fun hpair ↦ ?_⟩
  let fstHom : ℤ × ℤ →+ ℤ :=
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact not_indep (hpair.map' (f := fstHom) Measurable.of_discrete)

/-- Refutation of `CinqueOrsingher_InteractingPointProcesses_03.tex:457` (Section 3): any
birth-death-migration process with linear pure death ($\mu_1 = 1$, $n_1 = 1, n_2 = 0$) fails to
have independent increments (both coordinate-wise and as a pair), and such a process exists. -/
theorem erratum5_death_bdm_no_indep_increments :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ},
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) →
      ¬ HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ (t : ℝ) ω : ℤ)) P ∧
      ¬ HasIndepIncrements
          (fun t : ℝ≥0 ↦ fun ω ↦ ((N₁ (t : ℝ) ω : ℤ), (N₂ (t : ℝ) ω : ℤ))) P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) := by
  refine ⟨fun hP ↦ not_hasIndepIncrements_of_linear_decay hP zero_le_one le_rfl (by norm_num), ?_⟩
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 1 0 zero_le_one le_rfl le_rfl le_rfl
  exact ⟨Ω, inferInstance, P, N₁, N₂, hP⟩

/-- Refutation of `CinqueOrsingher_InteractingPointProcesses_03.tex:756` (Remark 3.4): any
pure-migration process ($\eta_1 = 1, \eta_2 = 0$, $n_1 = 1, n_2 = 0$) fails to have independent
increments (both coordinate-wise and as a pair), and such a process exists. -/
theorem erratum5_pure_migration_no_indep_increments :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ},
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) →
      ¬ HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ (t : ℝ) ω : ℤ)) P ∧
      ¬ HasIndepIncrements
          (fun t : ℝ≥0 ↦ fun ω ↦ ((N₁ (t : ℝ) ω : ℤ), (N₂ (t : ℝ) ω : ℤ))) P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)) := by
  refine ⟨fun hP ↦ not_hasIndepIncrements_of_linear_decay hP le_rfl zero_le_one (by norm_num), ?_⟩
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 1 0 le_rfl le_rfl zero_le_one le_rfl
  exact ⟨Ω, inferInstance, P, N₁, N₂, hP⟩

/-! ### Erratum 6: Zero-migration mean missing `n₁` (Section 3, line 519) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:519` (Section 3): the
zero-migration specialization of Proposition 3.1 omits the initial factor $n_1$ (failing for
$n_1 = 2$ and $n_1 = 0$ on a genuine `IsBirthDeathMigrationProcess` witness).
Repaired by `bdmMean₁_zero_migration`. -/
theorem erratum6_prop31_zero_migration_missing_n1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 2 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∫ ω, (N₁ 0 ω : ℝ) ∂P) = 2 ∧
      (∫ ω, (N₁ 0 ω : ℝ) ∂P) ≠ Real.exp ((0 - 1) * 0) ∧
      bdmMean₁ 0 0 0 0 1 0 0 0 0 ≠ Real.exp ((0 - 1) * 0) := by
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 2 0 zero_le_one le_rfl le_rfl le_rfl
  have hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ 2 := fun t ht ↦
    hP.ae_add_le_of_zero_birth (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) ht
  have hexp := (hP.expectation_eq_bdmMean_of_ae_add_le (by positivity) hM le_rfl).1
  rw [bdmMean₁_zero_migration] at hexp
  simp only [Nat.cast_ofNat, mul_zero, Real.exp_zero, mul_one] at hexp
  refine ⟨Ω, inferInstance, P, N₁, N₂, hP, hexp, by simp [hexp], ?_⟩
  rw [bdmMean₁_zero_migration]
  simp

/-! ### Erratum 7: Remark 3.1 `A, B` reversed signs and `σ₁` parenthesis (lines 561–562, 570) -/

/-- Printed coefficient $A_{\mathrm{err}}$ from
`CinqueOrsingher_InteractingPointProcesses_03.tex:561`, with reversed sign on
$(n_1(n_1 - 1) + n_2(n_2 - 1))/4$. -/
def bdmSigmaCoeffAPrinted (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) : ℝ :=
  (n₁ : ℝ) * (n₂ : ℝ) / 2 -
    ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 +
    bdmCoeffA n₁ n₂ lam₁ lam₂ / (4 * alpha) +
    bdmCoeffB n₁ n₂ lam₁ lam₂ / (4 * (alpha + 2 * eta))

/-- Printed coefficient $B_{\mathrm{err}}$ from
`CinqueOrsingher_InteractingPointProcesses_03.tex:562`, with reversed sign on
$(n_1(n_1 - 1) + n_2(n_2 - 1))/4$. -/
def bdmSigmaCoeffBPrinted (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) : ℝ :=
  (n₁ : ℝ) * (n₂ : ℝ) / 2 +
    ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 -
    bdmCoeffA n₁ n₂ lam₁ lam₂ / (4 * (alpha - 4 * eta)) -
    bdmCoeffB n₁ n₂ lam₁ lam₂ / (4 * (alpha - 2 * eta))

/-- Printed crossed second moment $\sigma_{\mathrm{err}}(t)$ using `bdmSigmaCoeffAPrinted` and
`bdmSigmaCoeffBPrinted` (`CinqueOrsingher_InteractingPointProcesses_03.tex:559–562`). -/
def bdmSigmaPrinted (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) : ℝ :=
  bdmSigmaCoeffAPrinted n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * t) +
    bdmSigmaCoeffBPrinted n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * t) +
    bdmSigmaParticular n₁ n₂ lam₁ lam₂ alpha eta t

/-- Printed second factorial moment $\sigma_{1,\mathrm{err}}(t)$ from
`CinqueOrsingher_InteractingPointProcesses_03.tex:570`, placing $+2\lambda_1[n_1(\alpha-\eta) +
n_2\eta]$ inside the $2\eta^2/(\alpha(\alpha-2\eta))(\cdots)$ parenthesis (parameterized over
`(A B : ℝ)` to cover both printed and repaired `A, B`). -/
def bdmSigma₁Printed (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta A B t : ℝ) : ℝ :=
  -(2 * bdmCoeffA n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha * (alpha - 4 * eta)) +
      lam₁ * ((n₁ : ℝ) + (n₂ : ℝ))) / (alpha - 2 * eta) * Real.exp (alpha * t) +
    A * Real.exp (2 * alpha * t) -
    (2 * bdmCoeffB n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha ^ 2 - 4 * eta ^ 2) +
      lam₁ * ((n₁ : ℝ) - (n₂ : ℝ))) / alpha * Real.exp ((alpha - 2 * eta) * t) -
    B * Real.exp (2 * (alpha - 2 * eta) * t) +
    (-A + B +
        2 * eta ^ 2 / (alpha * (alpha - 2 * eta)) *
          (bdmCoeffA n₁ n₂ lam₁ lam₂ / (alpha - 4 * eta) +
            bdmCoeffB n₁ n₂ lam₁ lam₂ / (alpha + 2 * eta) +
            2 * lam₁ * ((n₁ : ℝ) * (alpha - eta) + (n₂ : ℝ) * eta)) +
        (n₁ : ℝ) * ((n₁ : ℝ) - 1)) *
      Real.exp (2 * (alpha - eta) * t)

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:561–562` (Remark 3.1):
the reversed signs in
`A` and `B` fail on a genuine reduced-regime `IsBirthDeathMigrationProcess` (`n₁ = 2, n₂ = 0,
μ₁ = μ₂ = 3, α = -3, η = 1` at `t = 1`, and `deriv` at `0`) as well as for positive-birth
parameters (`n₁ = 2, n₂ = 0, λ₁ = λ₂ = 3, α = 3, η = 1, t = 1`).
Repaired by `bdmSigmaCoeffA`, `bdmSigmaCoeffB`, `bdmSigma`, and `eq_bdmSigma_of_hasDerivWithinAt`.
-/
theorem erratum7_remark31_coeffs_reversed_signs :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 2 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 3) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      bdmSigmaPrinted 2 0 0 0 (-3) 1 1 ≠ ∫ ω, (N₁ 1 ω : ℝ) * (N₂ 1 ω : ℝ) ∂P ∧
      deriv (bdmSigmaPrinted 2 0 0 0 (-3) 1) 0 ≠ deriv (bdmSigma 2 0 0 0 (-3) 1) 0) ∧
    bdmSigmaPrinted 2 0 3 3 3 1 1 ≠ bdmSigma 2 0 3 3 3 1 1 := by
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 2 0
      (mu₁ := 3) (mu₂ := 3) (eta₁ := 1) (eta₂ := 1)
      (by norm_num) (by norm_num) zero_le_one zero_le_one
  have hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ 2 := fun t ht ↦
    hP.ae_add_le_of_zero_birth (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) ht
  have hmom := (hP.secondMoments_eq_bdmSigma_of_ae_add_le (alpha := -3) (eta := 1)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hM zero_le_one).1
  have hdiff_gen : ∀ n₁ n₂ lam₁ lam₂ alpha eta t,
      bdmSigmaPrinted n₁ n₂ lam₁ lam₂ alpha eta t - bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t =
        (((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 2) *
          (Real.exp (2 * (alpha - 2 * eta) * t) - Real.exp (2 * alpha * t)) :=
    fun n₁ n₂ lam₁ lam₂ alpha eta t ↦ by
      rw [bdmSigmaPrinted, bdmSigma_def, bdmSigmaCoeffAPrinted, bdmSigmaCoeffBPrinted,
        bdmSigmaCoeffA_def, bdmSigmaCoeffB_def]
      ring
  have hne1 : bdmSigmaPrinted 2 0 0 0 (-3) 1 1 ≠ ∫ ω, (N₁ 1 ω : ℝ) * (N₂ 1 ω : ℝ) ∂P := by
    rw [hmom]
    intro heq
    have h0 := sub_eq_zero.mpr heq
    rw [hdiff_gen] at h0
    norm_num at h0
    have hlt : Real.exp (-10 : ℝ) < Real.exp (-6 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hderiv :
      deriv (bdmSigmaPrinted 2 0 0 0 (-3) 1) 0 ≠ deriv (bdmSigma 2 0 0 0 (-3) 1) 0 := by
    have hd_sub : HasDerivAt (fun t ↦
        bdmSigmaPrinted 2 0 0 0 (-3) 1 t - bdmSigma 2 0 0 0 (-3) 1 t) (-4 : ℝ) 0 := by
      have hfun : (fun t ↦ bdmSigmaPrinted 2 0 0 0 (-3) 1 t - bdmSigma 2 0 0 0 (-3) 1 t) =
          fun t ↦ Real.exp (-10 * t) - Real.exp (-6 * t) := by
        ext t; rw [hdiff_gen]; norm_num
      rw [hfun]
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (-10 : ℝ)).exp
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)).exp
      exact (h1.fun_sub h2).congr_deriv (by norm_num)
    have hd2 := hasDerivAt_bdmSigma (n₁ := 2) (n₂ := 0) (lam₁ := 0) (lam₂ := 0)
      (alpha := -3) (eta := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    have hd1 : HasDerivAt (bdmSigmaPrinted 2 0 0 0 (-3) 1)
        (-4 + (2 * (-3 - 1) * bdmSigma 2 0 0 0 (-3) 1 0 +
          1 * (bdmSigma₁ 2 0 0 0 (-3) 1 0 + bdmSigma₂ 2 0 0 0 (-3) 1 0))) 0 := by
      have hsum : bdmSigmaPrinted 2 0 0 0 (-3) 1 =
          fun t ↦ (bdmSigmaPrinted 2 0 0 0 (-3) 1 t - bdmSigma 2 0 0 0 (-3) 1 t) +
            bdmSigma 2 0 0 0 (-3) 1 t := by
        ext t; ring
      rw [hsum]
      exact hd_sub.fun_add hd2
    rw [hd1.deriv, hd2.deriv]
    intro heq
    linarith
  have hne2 : bdmSigmaPrinted 2 0 3 3 3 1 1 ≠ bdmSigma 2 0 3 3 3 1 1 := by
    intro heq
    have h0 := sub_eq_zero.mpr heq
    rw [hdiff_gen] at h0
    norm_num at h0
    have hlt : Real.exp (2 : ℝ) < Real.exp (6 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨⟨Ω, inferInstance, P, N₁, N₂, hP, hne1, hderiv⟩, hne2⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:570` (Remark 3.1): placing
$+2\lambda_1[n_1(\alpha-\eta)+n_2\eta]$ inside the $2\eta^2/(\alpha(\alpha-2\eta))(\cdots)$
parenthesis violates the initial condition $\sigma_1(0) = n_1(n_1 - 1)$ for
$(n_1, n_2, \lambda_1, \lambda_2, \alpha, \eta) = (1, 1, 3, 3, 3, 1)$ regardless of whether the
printed or repaired $(A, B)$ are substituted. Repaired by `bdmSigma₁` (`bdmSigma₁_zero`). -/
theorem erratum7_remark31_sigma1_parenthesis (A B : ℝ) :
    bdmSigma₁Printed 1 1 3 3 3 1 A B 0 = 6 ∧
    bdmSigma₁ 1 1 3 3 3 1 0 = 0 ∧
    bdmSigma₁Printed 1 1 3 3 3 1 A B 0 ≠ (1 : ℝ) * ((1 : ℝ) - 1) := by
  have hpr : bdmSigma₁Printed 1 1 3 3 3 1 A B 0 = 6 := by
    rw [bdmSigma₁Printed, bdmCoeffA_def, bdmCoeffB_def]
    norm_num; ring
  have hrep : bdmSigma₁ 1 1 3 3 3 1 0 = 0 := by
    simpa using bdmSigma₁_zero (n₁ := 1) (n₂ := 1) (lam₁ := 3) (lam₂ := 3) (alpha := 3) (eta := 1)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpr, hrep, by rw [hpr]; norm_num⟩

/-! ### Erratum 8: Remark 3.2 extinction limit at `0` and `u = 1` specialization (lines 675, 694) -/

/-- Refutation of `CinqueOrsingher_InteractingPointProcesses_03.tex:675` (Remark 3.2): for any
death-migration process with positive initial population $n_1 + n_2 > 0$, the extinction
probability $P\{N_1(t) = 0, N_2(t) = 0\}$ converges to $0$ (not $1$) as $t \to 0^+$, while
converging to $1$ as $t \to \infty$ when $\mu_1, \mu_2 > 0$. -/
theorem erratum8_extinction_limit_zero_not_one :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
      {mu₁ mu₂ eta₁ eta₂ : ℝ},
      0 < n₁ + n₂ → 0 ≤ mu₁ → 0 ≤ mu₂ → 0 ≤ eta₁ → 0 ≤ eta₂ →
      IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) →
      Tendsto (fun t ↦ P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) (𝓝[≥] 0) (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) (𝓝[≥] 0) (𝓝 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      Tendsto (fun t ↦ P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) atTop (𝓝 1)) := by
  refine ⟨fun {Ω} _ {P} {N₁ N₂} {n₁ n₂ mu₁ mu₂ eta₁ eta₂} hpos hm₁ hm₂ he₁ he₂ hP ↦ ?_, ?_⟩
  · have hlim := hP.tendsto_prob_extinction_deathMigration_zero hm₁ hm₂ he₁ he₂
    have hnot : ¬ (n₁ = 0 ∧ n₂ = 0) := by omega
    simp only [hnot, ↓reduceIte] at hlim
    refine ⟨hlim, fun h1 ↦ ?_⟩
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim h1
    norm_num at h01
  · obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
      exists_isBirthDeathMigrationProcess_deathMigration 1 0 zero_le_one zero_le_one
        zero_le_one zero_le_one
    exact ⟨Ω, inferInstance, P, N₁, N₂, hP, hP.tendsto_prob_extinction_deathMigration_atTop
      zero_lt_one zero_lt_one zero_le_one zero_le_one⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:694` (Remark 3.2):
evaluating `(3.29)` (`sum_firstPassage_deathMigration_pgf`) at $u = 1$ makes the denominator $1 - u$
vanish, and neither the $u = 1$ left-hand side nor the $u \to 1$ limit equals
$1 - P\{N_1(t) = 0, N_2(t) = 0\}$ (witnessed at $n_1 = 2, n_2 = 0, \mu_1 = \mu_2 = 1,
\eta_1 = \eta_2 = 0, t = 1$, where both equal $2 e^{-1}$ while $1 - P\{N_1(1) = 0, N_2(1) = 0\} =
2 e^{-1} - e^{-2}$). The true specialization giving $1 - P\{N_1(t) = 0, N_2(t) = 0\}$ is $u = 0$
(`sum_firstPassage_deathMigration_zero`). -/
theorem erratum8_firstPassage_eval_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 2 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (1 : ℝ) - 1 = 0 ∧
      Tendsto (fun u : ℝ ↦ (1 - bdmPGF P N₁ N₂ 1 u u) / (1 - u)) (𝓝[≠] 1)
        (𝓝 (2 * Real.exp (-1))) ∧
      (∑ k ∈ Finset.range (2 + 0 + 1),
        (1 : ℝ) ^ k * P.real {ω | (1 : EReal) < dmHittingTime N₁ N₂ k ω}) =
          2 * Real.exp (-1) ∧
      1 - P.real {ω | N₁ 1 ω = 0 ∧ N₂ 1 ω = 0} = 2 * Real.exp (-1) - Real.exp (-2) ∧
      (∑ k ∈ Finset.range (2 + 0 + 1),
        (1 : ℝ) ^ k * P.real {ω | (1 : EReal) < dmHittingTime N₁ N₂ k ω}) ≠
        1 - P.real {ω | N₁ 1 ω = 0 ∧ N₂ 1 ω = 0} := by
  obtain ⟨Ω, _, P, N₁, N₂, hP, hanti, hrc⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 2 0 zero_le_one zero_le_one le_rfl le_rfl
  have hdmA : dmA₁ 1 1 0 0 1 = Real.exp (-1) := by
    have hR : dmR 1 1 0 0 = 0 := by rw [dmR_def, dmM_def]; norm_num
    rw [dmA₁_def]; dsimp
    simp only [hR, ↓reduceIte, dmL_def]
    ring_nf
  have hdmB : dmB₁ 1 1 0 0 1 = 0 := by
    have hR : dmR 1 1 0 0 = 0 := by rw [dmR_def, dmM_def]; norm_num
    rw [dmB₁_def]; dsimp
    simp only [hR, ↓reduceIte]; ring
  have hpgf : ∀ u : ℝ, bdmPGF P N₁ N₂ 1 u u = (1 - Real.exp (-1) * (1 - u)) ^ 2 := fun u ↦ by
    rw [hP.bdmPGF_deathMigration zero_le_one zero_le_one le_rfl le_rfl zero_le_one u u,
      hdmA, hdmB]
    ring
  have hlim_rhs : Tendsto (fun u : ℝ ↦ (1 - bdmPGF P N₁ N₂ 1 u u) / (1 - u)) (𝓝[≠] 1)
      (𝓝 (2 * Real.exp (-1))) := by
    have hpoly : Tendsto (fun u : ℝ ↦ 2 * Real.exp (-1) - Real.exp (-1) ^ 2 * (1 - u)) (𝓝[≠] 1)
        (𝓝 (2 * Real.exp (-1))) := by
      have hc : Continuous (fun u : ℝ ↦ 2 * Real.exp (-1) - Real.exp (-1) ^ 2 * (1 - u)) := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hpoly.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 1)
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    rw [hpgf u]
    field_simp [h1u]; ring
  have hlim_thm := hP.tendsto_firstPassage_deathMigration_one zero_le_one zero_le_one
    (Eventually.of_forall hanti) zero_le_one (Eventually.of_forall fun ω ↦ hrc ω 1 zero_le_one)
  have hlhs : (∑ k ∈ Finset.range (2 + 0 + 1),
      (1 : ℝ) ^ k * P.real {ω | (1 : EReal) < dmHittingTime N₁ N₂ k ω}) =
      2 * Real.exp (-1) := by
    simpa only [one_pow, one_mul, EReal.coe_one] using tendsto_nhds_unique hlim_thm hlim_rhs
  have hext : 1 - P.real {ω | N₁ 1 ω = 0 ∧ N₂ 1 ω = 0} = 2 * Real.exp (-1) - Real.exp (-2) := by
    rw [hP.prob_extinction_deathMigration zero_le_one zero_le_one le_rfl le_rfl zero_le_one,
      hdmA, hdmB]
    have hexp2 : Real.exp (-1 : ℝ) ^ 2 = Real.exp (-2 : ℝ) := by
      rw [sq, ← Real.exp_add]; ring_nf
    simp only [sub_zero, pow_zero, mul_one]
    linarith [show (1 - Real.exp (-1)) ^ 2 = 1 - 2 * Real.exp (-1) + Real.exp (-1) ^ 2 by ring,
      hexp2]
  refine ⟨Ω, inferInstance, P, N₁, N₂, hP, sub_self 1, hlim_rhs, hlhs, hext, ?_⟩
  rw [hlhs, hext]
  linarith [Real.exp_pos (-2 : ℝ)]

/-! ### Erratum 9: Remark 3.3 symmetric PGF exponent `n₁` and stray `t` (lines 706, 714) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:706` (Remark 3.3):
printing exponent $n_1$ instead
of $n_2$ on the second factor fails at $(n_1, n_2) = (0, 1)$, $t = 0, u = 1, v = 2$.
Repaired by `IsBirthDeathMigrationProcess.bdmPGF_deathMigration_symm_death`. -/
theorem erratum9_symm_death_wrong_exponent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 0 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      bdmPGF P N₁ N₂ 0 1 2 = 2 ∧
      (1 - Real.exp (-(1 * 0)) / (1 + 1) *
          ((1 - 1) * (1 + 1 * Real.exp (-((1 + 1) * 0))) +
            (1 - 2) * 1 * (1 - Real.exp (-((1 + 1) * 0))))) ^ 0 *
        (1 - Real.exp (-(1 * 0)) / (1 + 1) *
          ((1 - 1) * 1 * (1 - Real.exp (-((1 + 1) * 0))) +
            (1 - 2) * (1 + 1 * Real.exp (-((1 + 1) * 0))))) ^ 0 = 1 ∧
      bdmPGF P N₁ N₂ 0 1 2 ≠
        (1 - Real.exp (-(1 * 0)) / (1 + 1) *
            ((1 - 1) * (1 + 1 * Real.exp (-((1 + 1) * 0))) +
              (1 - 2) * 1 * (1 - Real.exp (-((1 + 1) * 0))))) ^ 0 *
          (1 - Real.exp (-(1 * 0)) / (1 + 1) *
            ((1 - 1) * 1 * (1 - Real.exp (-((1 + 1) * 0))) +
              (1 - 2) * (1 + 1 * Real.exp (-((1 + 1) * 0))))) ^ 0 := by
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 0 1 zero_le_one zero_le_one
      zero_le_one zero_le_one
  have hg := hP.bdmPGF_deathMigration_symm_death zero_le_one zero_le_one zero_le_one
    (by norm_num) le_rfl 1 2
  norm_num at hg
  refine ⟨Ω, inferInstance, P, N₁, N₂, hP, hg, by norm_num, by rw [hg]; norm_num⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:714` (Remark 3.3):
printing a stray factor $t$ in
$\exp(-2\int_0^t \eta(s)\,ds\,t)$ in the first $(1 - u)$ coefficient fails at $(n_1, n_2) = (1, 0)$,
$\mu \equiv 0$, $\eta \equiv 1$, $t = 2$, $u = 0$, $v = 1$.
Repaired by `IsBirthDeathMigrationProcess.bdmPGF_sym_deathMigration`. -/
theorem erratum9_symm_death_mig_stray_t :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      let mu : ℝ → ℝ := fun _ ↦ 0
      let eta : ℝ → ℝ := fun _ ↦ 1
      let printedPGF : ℝ → ℝ → ℝ → ℝ := fun t u v ↦
        (1 - Real.exp (-cumulativeRate mu 0 t) *
            (1 + Real.exp (-2 * cumulativeRate eta 0 t * t)) / 2 * (1 - u) -
          symDeathMigB mu eta t * (1 - v)) ^ 1 *
          (1 - symDeathMigB mu eta t * (1 - u) - symDeathMigA mu eta t * (1 - v)) ^ 0
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) mu mu eta eta ∧
      bdmPGF P N₁ N₂ 2 0 1 = (1 - Real.exp (-4)) / 2 ∧
      printedPGF 2 0 1 = (1 - Real.exp (-8)) / 2 ∧
      bdmPGF P N₁ N₂ 2 0 1 ≠ printedPGF 2 0 1 := by
  let mu : ℝ → ℝ := fun _ ↦ 0
  let eta : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 1 0 le_rfl le_rfl zero_le_one zero_le_one
  have hcm : cumulativeRate mu 0 2 = 0 := by simp [mu, cumulativeRate_def]
  have hce : cumulativeRate eta 0 2 = 2 := by
    rw [cumulativeRate_def, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have htrue := hP.bdmPGF_sym_deathMigration continuousOn_const continuousOn_const
    (fun _ _ ↦ le_rfl) (by norm_num : (0 : ℝ) ≤ 2) 0 1
  rw [symDeathMigA_def, hcm, hce] at htrue
  have htrue' : bdmPGF P N₁ N₂ 2 0 1 = (1 - Real.exp (-4)) / 2 := by
    rw [htrue]; norm_num; ring
  have hpr : (1 - Real.exp (-cumulativeRate mu 0 2) *
        (1 + Real.exp (-2 * cumulativeRate eta 0 2 * 2)) / 2 * (1 - 0) -
      symDeathMigB mu eta 2 * (1 - 1)) ^ 1 *
      (1 - symDeathMigB mu eta 2 * (1 - 0) - symDeathMigA mu eta 2 * (1 - 1)) ^ 0 =
      (1 - Real.exp (-8)) / 2 := by
    rw [hcm, hce]; norm_num; ring
  refine ⟨Ω, inferInstance, P, N₁, N₂, hP, htrue', hpr, ?_⟩
  dsimp only
  rw [htrue', hpr]
  have hlt : Real.exp (-8 : ℝ) < Real.exp (-4 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### Erratum 10: Remark 3.4 pure migration typos (lines 725, 759, 766) -/

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:725` (Remark 3.4): line
725 prints $\bar{B}_2(t) =
1 - \bar{A}_1(t)$ alongside $\bar{B}_2(t) = 1 - \bar{A}_2(t)$, which already disagree at
$t = 0, \eta_1 = \eta_2 = 1$. Repaired by `pureMigB₁_eq_one_sub` and `pureMigB₂_eq_one_sub`. -/
theorem erratum10_pureMig_B2_mismatch :
    1 - pureMigA₁ 1 1 0 = 0 ∧ pureMigB₂ 1 1 0 = 1 ∧ 1 - pureMigA₁ 1 1 0 ≠ pureMigB₂ 1 1 0 := by
  obtain ⟨Ω₁, _, P₁, N₁, N₂, hP₁, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 1 0 le_rfl le_rfl zero_le_one zero_le_one
  have hg₁ := (hP₁.pureMig_bdmPGF_eval zero_le_one zero_le_one le_rfl 0).1.2
  rw [hP₁.bdmPGF_zero 0 1] at hg₁
  norm_num at hg₁
  obtain ⟨Ω₂, _, P₂, M₁, M₂, hP₂, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 0 1 le_rfl le_rfl zero_le_one zero_le_one
  have hg₂ := (hP₂.pureMig_bdmPGF_eval zero_le_one zero_le_one le_rfl 0).1.2
  rw [hP₂.bdmPGF_zero 0 1] at hg₂
  norm_num at hg₂
  have hB₂ : pureMigB₂ 1 1 0 = 1 := by
    rw [pureMigB₂_eq_one_sub, ← hg₂]
  exact ⟨hg₁.symm, hB₂, by rw [← hg₁, hB₂]; norm_num⟩

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:759` (Remark 3.4): printing
$\eta_2(n_1 + n_2 - k)p_{k-1}(t)$ instead of $\eta_2(n_1 + n_2 - (k - 1))p_{k-1}(t)$ fails at
$(n_1, n_2) = (0, 1), \eta_1 = 0, \eta_2 = 1, k = 1, t = 0$.
Repaired by `IsBirthDeathMigrationProcess.hasDerivWithinAt_pureMig_fst_prob`. -/
theorem erratum10_pureMig_prob_ode_wrong_coeff :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 0 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = 1}) 1 (Ici 0) 0 ∧
      ¬ HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = 1})
        (-(0 * (1 : ℝ) + 1 * ((0 + 1 - 1 : ℕ) : ℝ)) * P.real {ω | N₁ 0 ω = 1} +
          0 * ((1 + 1 : ℕ) : ℝ) * P.real {ω | N₁ 0 ω = 2} +
          1 * ((0 + 1 - 1 : ℕ) : ℝ) * P.real {ω | N₁ 0 ω = 0}) (Ici 0) 0 := by
  obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
    exists_isBirthDeathMigrationProcess_deathMigration 0 1 le_rfl le_rfl le_rfl zero_le_one
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hd := hP.hasDerivWithinAt_pureMig_fst_prob (k := 1) le_rfl le_rfl
  have hp0 : P.real {ω | N₁ 0 ω = 0} = 1 := by
    have hae : ({ω | N₁ 0 ω = 0} : Set Ω) =ᵐ[P] univ :=
      hP.ae_zero.mono fun _ ⟨h1, _⟩ ↦ by simp [h1]
    rw [measureReal_congr hae, probReal_univ]
  have hp1 : P.real {ω | N₁ 0 ω = 1} = 0 := by
    have hae : ({ω | N₁ 0 ω = 1} : Set Ω) =ᵐ[P] ∅ :=
      hP.ae_zero.mono fun _ ⟨h1, _⟩ ↦ by simp [h1]
    rw [measureReal_congr hae, measureReal_empty]
  have hp2 : P.real {ω | N₁ 0 ω = 2} = 0 := by
    have hae : ({ω | N₁ 0 ω = 2} : Set Ω) =ᵐ[P] ∅ :=
      hP.ae_zero.mono fun _ ⟨h1, _⟩ ↦ by simp [h1]
    rw [measureReal_congr hae, measureReal_empty]
  rw [hp0, hp1, hp2] at hd
  norm_num at hd
  refine ⟨Ω, inferInstance, P, N₁, N₂, hP, hd, fun hd_bad ↦ ?_⟩
  rw [hp0, hp1, hp2] at hd_bad
  norm_num at hd_bad
  exact one_ne_zero ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd hd_bad)

/-- Counterexample to `CinqueOrsingher_InteractingPointProcesses_03.tex:766` (Remark 3.4):
both sign errors — $-\eta_2(n_1 + n_2)(u - 1)\bar{G}$ (refuted at $n_1 = 0, n_2 = 1, \eta_1 = 0,
\eta_2 = 1, t = 0, u = 0$) and $+u(\eta_1 + \eta_2)$ (independently refuted at $n_1 = 1, n_2 = 0,
\eta_1 = 0, \eta_2 = 1, t = 0, u = 1$ even with the repaired first term, and at $u = 2$) — fail
against `IsBirthDeathMigrationProcess.hasDerivWithinAt_pureMig_fst_pgf`. -/
theorem erratum10_pureMig_pgf_pde_wrong_signs :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 0 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 0 1) (-1) (Ici 0) 0 ∧
      ¬ HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 0 1)
        (-1 * ((0 + 1 : ℕ) : ℝ) * (0 - 1) * bdmPGF P N₁ N₂ 0 0 1 -
          (1 * (0 : ℝ) ^ 2 + 0 * (0 + 1) - 0) * deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 0)
        (Ici 0) 0) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 1 1) 0 (Ici 0) 0 ∧
      ¬ HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 1 1)
        (1 * ((1 + 0 : ℕ) : ℝ) * (1 - 1) * bdmPGF P N₁ N₂ 0 1 1 -
          (1 * (1 : ℝ) ^ 2 + 1 * (0 + 1) - 0) * deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 1)
        (Ici 0) 0 ∧
      HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 2 1) 0 (Ici 0) 0 ∧
      ¬ HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ 2 1)
        (-1 * ((1 + 0 : ℕ) : ℝ) * (2 - 1) * bdmPGF P N₁ N₂ 0 2 1 -
          (1 * (2 : ℝ) ^ 2 + 2 * (0 + 1) - 0) * deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 2)
        (Ici 0) 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
      exists_isBirthDeathMigrationProcess_deathMigration 0 1 le_rfl le_rfl le_rfl zero_le_one
    have hd := hP.hasDerivWithinAt_pureMig_fst_pgf le_rfl 0
    have hfn : (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [hP.bdmPGF_zero x 1]
    have hg0 : bdmPGF P N₁ N₂ 0 0 1 = 1 := by simp [hP.bdmPGF_zero 0 1]
    have hderiv0 : deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 0 = 0 := by rw [hfn]; simp
    rw [hg0, hderiv0] at hd
    norm_num at hd
    refine ⟨Ω, inferInstance, P, N₁, N₂, hP, hd, fun hbad ↦ ?_⟩
    rw [hg0, hderiv0] at hbad
    norm_num at hbad
    have hEq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd hbad
    norm_num at hEq
  · obtain ⟨Ω, _, P, N₁, N₂, hP, _⟩ :=
      exists_isBirthDeathMigrationProcess_deathMigration 1 0 le_rfl le_rfl le_rfl zero_le_one
    have hfn : (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) = id := by
      ext x; simp [hP.bdmPGF_zero x 1]
    have hd1 := hP.hasDerivWithinAt_pureMig_fst_pgf le_rfl 1
    have hd2 := hP.hasDerivWithinAt_pureMig_fst_pgf le_rfl 2
    have hg1 : bdmPGF P N₁ N₂ 0 1 1 = 1 := by simp [hP.bdmPGF_zero 1 1]
    have hg2 : bdmPGF P N₁ N₂ 0 2 1 = 2 := by simp [hP.bdmPGF_zero 2 1]
    have hderiv1 : deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 1 = 1 := by rw [hfn]; simp
    have hderiv2 : deriv (fun x ↦ bdmPGF P N₁ N₂ 0 x 1) 2 = 1 := by rw [hfn]; simp
    rw [hg1, hderiv1] at hd1; norm_num at hd1
    rw [hg2, hderiv2] at hd2; norm_num at hd2
    refine ⟨Ω, inferInstance, P, N₁, N₂, hP, hd1, fun hbad1 ↦ ?_, hd2, fun hbad2 ↦ ?_⟩
    · rw [hg1, hderiv1] at hbad1; norm_num at hbad1
      have hEq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd1 hbad1
      norm_num at hEq
    · rw [hg2, hderiv2] at hbad2; norm_num at hbad2
      have hEq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd2 hbad2
      norm_num at hEq

end Papers.arxiv_2510_12531
