module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.IsingModel
public import Papers.arxiv_2504_15750.MainResults

/-!
# Power-Law 1D Ising Model Applications and Joint Non-Vacuity

Applies `MainResults` (`thm_bern2_of_ruelle`, `thm_bern2_of_pair`,
`thm_unique_invariant_gibbs_half_over_n_of_pair`) to the 1D long-range Ising model on
$\{-1, 1\}^{\mathbb{Z}}$ (`IsingModel`) in the regimes $\alpha > 2$ and $\alpha = 2$, and records
an intended-domain joint non-vacuity witness at $\alpha = 2$, $\beta = 1/4$.

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `ising_unique_bernoulli_of_gt_two`: for $\alpha > 2$, $\beta > 0$, and $|J(n)| \le n^{-\alpha}$,
  the 1D Ising potential has a unique shift-invariant Bernoulli Gibbs state (conditional on
  `HulseGChainBernoulliHypothesis`).
- `ising_unique_bernoulli_at_two`: for $\alpha = 2$, $0 < \beta < 1/2$, and
  $|J(n)| \le n^{-2}$, the 1D Ising potential has a unique shift-invariant Bernoulli Gibbs state
  (conditional on `HulseGChainBernoulliHypothesis`).
- `ising_joint_nonvacuity_at_quarter`: joint intended-domain non-vacuity witness for
  `isingPotential (1 / 4) (powerLawJ 2)` on $\mathrm{Bool}^{\mathbb{Z}}$, simultaneously showing
  divergence of Ruelle's and Coelho–Quas's sums, divergence of Berbee's series, and joint
  satisfaction of all hypotheses of `thm_bern2_of_pair` and
  `thm_unique_invariant_gibbs_half_over_n_of_pair`.

## Source correspondence

In `main.tex` (Section 5, lines 1279–1330):
- Lines 1320–1321 ($\alpha > 2$): `ising_unique_bernoulli_of_gt_two`.
- Lines 1323–1328 ($\alpha = 2$, $\beta < 1/2$): `ising_unique_bernoulli_at_two`,
  `ising_joint_nonvacuity_at_quarter`.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology

private lemma finsetDiam_eq_potDiam (Λ : Finset ℤ) : finsetDiam Λ = potDiam Λ := by
  rw [finsetDiam_def, potDiam_def]

/-- Any coupling satisfying $|J(n)| \le n^{-\alpha}$ for $\alpha > 1$ yields a summable 1D Ising
interaction potential. -/
theorem isingPotential_summable_of_rpow_bound (β : ℝ) {α : ℝ} (hα : 1 < α)
    {J : ℕ → ℝ} (hJ : ∀ n : ℕ, 1 ≤ n → |J n| ≤ (n : ℝ) ^ (-α)) :
    (isingPotential β J).IsSummablePotential := by
  refine isingPotential_isSummablePotential β J ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ hJ (n + 1) (Nat.succ_pos n)) ?_
  exact (powerLawJ_summable hα).congr fun n ↦ by
    rw [powerLawJ_succ, abs_of_nonneg (by positivity)]

private lemma isingPotential_potNorm_le_powerLaw {β α : ℝ} (hβ : 0 < β)
    {J : ℕ → ℝ} (hJ : ∀ n : ℕ, 1 ≤ n → |J n| ≤ (n : ℝ) ^ (-α)) (Λ : Finset ℤ) :
    (isingPotential β J).potNorm Λ ≤ (isingPotential β (powerLawJ α)).potNorm Λ := by
  by_cases hcard : Λ.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [isingPotential_potNorm_pair β J hij, isingPotential_potNorm_pair β (powerLawJ α) hij,
      abs_mul, abs_mul, abs_of_pos (half_pos hβ)]
    have hpos : 1 ≤ (i - j).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (by omega))
    have hpow : |powerLawJ α (i - j).natAbs| = ((i - j).natAbs : ℝ) ^ (-α) := by
      rw [abs_of_nonneg (powerLawJ_nonneg α _), powerLawJ_def,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (hJ (i - j).natAbs hpos) (half_pos hβ).le
  · rw [isingPotential_potNorm_of_card_ne_two β J hcard,
      isingPotential_potNorm_of_card_ne_two β (powerLawJ α) hcard]

/-- For $\alpha > 2$, $\beta > 0$, and any coupling $|J(n)| \le n^{-\alpha}$, the 1D Ising
potential satisfies Ruelle's condition and therefore has a unique shift-invariant Bernoulli Gibbs
state (conditional on `HulseGChainBernoulliHypothesis`). -/
theorem ising_unique_bernoulli_of_gt_two (hHulse : HulseGChainBernoulliHypothesis.{0})
    {β α : ℝ} (hβ : 0 < β) (hα : 2 < α) {J : ℕ → ℝ}
    (hJ : ∀ n : ℕ, 1 ≤ n → |J n| ≤ (n : ℝ) ^ (-α)) :
    let hsum := isingPotential_summable_of_rpow_bound β (by linarith) hJ
    ∃ (μ : Measure (ℤ → Bool)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential (isingPotential β J) hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential (isingPotential β J) hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  intro hsum
  have hruelle_pow : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (potDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ α)).potNorm Λ.1 := by
    simpa only [finsetDiam_eq_potDiam] using (ising_ruelle_coelhoQuas_summable_of_gt_two hβ hα).1
  have hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (potDiam Λ.1 : ℝ) * (isingPotential β J).potNorm Λ.1 :=
    Summable.of_nonneg_of_le
      (fun Λ ↦ mul_nonneg (Nat.cast_nonneg _) ((isingPotential β J).potNorm_nonneg Λ.1))
      (fun Λ ↦ mul_le_mul_of_nonneg_left
        (isingPotential_potNorm_le_powerLaw hβ hJ Λ.1) (Nat.cast_nonneg _))
      hruelle_pow
  exact thm_bern2_of_ruelle hHulse (isingPotential β J) hsum
    (isingPotential_isShiftInvariant β J) hruelle

/-- For the borderline exponent $\alpha = 2$, $0 < \beta < 1/2$, and any coupling
$|J(n)| \le n^{-2}$, the 1D Ising potential has a unique shift-invariant Bernoulli Gibbs state
(conditional on `HulseGChainBernoulliHypothesis`). -/
theorem ising_unique_bernoulli_at_two (hHulse : HulseGChainBernoulliHypothesis.{0})
    {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) {J : ℕ → ℝ}
    (hJ : ∀ n : ℕ, 1 ≤ n → |J n| ≤ (n : ℝ) ^ (-2 : ℝ)) :
    let hsum := isingPotential_summable_of_rpow_bound β (by norm_num) hJ
    ∃ (μ : Measure (ℤ → Bool)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential (isingPotential β J) hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential (isingPotential β J) hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  intro hsum
  obtain ⟨hbd, hsum_a, _⟩ := ising_hyp3_holds_at_two hβ0 hJ
  exact thm_bern2_of_pair hHulse (isingPotential β J) hsum
    (isingPotential_isShiftInvariant β J)
    (fun _ h ↦ funext fun x ↦ isingPotential_val_of_card_ne_two β J h x)
    hβ (fun _ ↦ by positivity) hsum_a hbd

/-- Joint intended-domain non-vacuity witness on the infinite-range $1/r^2$ Ising model at
$\beta = 1/4$: Ruelle's and Coelho–Quas's sums diverge, Berbee's series diverges, and the potential
simultaneously satisfies all hypotheses of both `thm_bern2_of_pair` and
`thm_unique_invariant_gibbs_half_over_n_of_pair`. -/
theorem ising_joint_nonvacuity_at_quarter :
    let Φ := isingPotential (1 / 4 : ℝ) (powerLawJ 2)
    let hsum := isingPotential_isSummablePotential (1 / 4 : ℝ) (powerLawJ 2)
      (powerLawJ_summable (by norm_num : (1 : ℝ) < 2))
    Φ.IsShiftInvariant ∧ Φ.IsReflectionInvariant ∧
    (∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0) ∧
    (¬ Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (finsetDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) ∧
    (¬ Summable fun Λ : {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} ↦
      (finsetDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) ∧
    (¬ Summable fun n : ℕ ↦ ∏ k ∈ Finset.range (n + 1),
      ratioInf (isingΛ k : Set ℤ)
        ((isingSpecSeq (1 / 4 : ℝ) 2 (by norm_num) (by norm_num)).f 0)) ∧
    (∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ 1 / (2 * (n : ℝ))) ∧
    (HulseGChainBernoulliHypothesis.{0} →
      ∃ (μ : Measure (ℤ → Bool)) (_ : IsProbabilityMeasure μ),
        (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
        (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
        MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ) ∧
    (BergerConacheJohanssonObergHypothesis.{0} →
      ∃ μ : Measure (ℤ → Bool),
        (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
        MeasurePreserving (shift (1 : ℤ)) μ μ ∧
        ∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν →
          MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ) := by
  intro Φ hsum
  have hJ : ∀ n : ℕ, 1 ≤ n → |powerLawJ 2 n| ≤ (n : ℝ) ^ (-2 : ℝ) := fun n hn ↦ by
    rw [abs_of_nonneg (powerLawJ_nonneg 2 n), powerLawJ_def,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hhalf : ∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ 1 / (2 * (n : ℝ)) := fun n hn ↦ by
    have hbd := (ising_hyp3_holds_at_two (by norm_num : (0 : ℝ) < 1 / 4) hJ).1 n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : (1 / 4 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 / 4 : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    calc Φ.rightTailVar (n : ℤ)
        ≤ (1 / 4 : ℝ) / (n : ℝ) + (1 / 4 : ℝ) / ((n : ℝ) ^ 2) := hbd
      _ ≤ (1 / 4 : ℝ) / (n : ℝ) + (1 / 4 : ℝ) / (n : ℝ) := add_le_add le_rfl hsq
      _ = 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have hrc := ising_ruelle_coelhoQuas_not_summable_at_two (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨isingPotential_isShiftInvariant _ _, isingPotential_isReflectionInvariant _ _,
    fun _ h ↦ funext fun x ↦ isingPotential_val_of_card_ne_two _ _ h x, hrc.1, hrc.2,
    ising_berbee_diverges_at_two (by norm_num) le_rfl, hhalf, ?_, ?_⟩
  · intro hHulse
    exact ising_unique_bernoulli_at_two hHulse (by norm_num) (by norm_num) hJ
  · intro hBCJO
    exact thm_unique_invariant_gibbs_half_over_n_of_pair hBCJO Φ hsum
      (isingPotential_isShiftInvariant _ _)
      (fun _ h ↦ funext fun x ↦ isingPotential_val_of_card_ne_two _ _ h x) hhalf

end Papers.arxiv_2504_15750
