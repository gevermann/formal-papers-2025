module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import PaperLib.Analysis.Complex.HardySpace.TakenakaMalmquist

/-!
# Generalized Bernoulli Schemes

Formalizes Section 3 ("Generalized Bernoulli schemes") of Dózsa, Voigt, Szabó, Bokor, and Kovács,
*Generalized rational Prony and Bernoulli methods* (`arXiv:2510.03510`), on `TauCeti.HardySpace`,
`TauCeti.takenakaMalmquistSeq`, `TauCeti.takenakaMalmquistFin`, `TauCeti.periodicSeq`,
`TauCeti.modelSpace`, and `Complex.finiteBlaschkeProd`.

To match Mathlib's `⟪·, ·⟫_ℂ` (`ℂ`-linear in the second slot), `Papers.arxiv_2510_03510.tmCoeff`
places `H` in the second slot (`⟪Φ_n^a, H⟫_ℂ`), yielding `∑ k, c_k * star (Φ_n^a (λ_k))`.

## Main declarations

- **$\gamma$-dominance & TM-Fourier coefficients**: `Papers.arxiv_2510_03510.IsGammaDominant`
  (`IsGammaDominant.ne_of_ne`, `IsGammaDominant.unique`), `Papers.arxiv_2510_03510.IsDominant`,
  `Papers.arxiv_2510_03510.gamma_apply_ne_zero_of_two_le`,
  `Papers.arxiv_2510_03510.bernIndex`,
  `Papers.arxiv_2510_03510.takenakaMalmquistSeq_zero_eq_hardyBasis`,
  `Papers.arxiv_2510_03510.periodicTM_not_summable_one_sub_norm`,
  `Papers.arxiv_2510_03510.periodicTM_topologicalClosure_span_eq_top`,
  `Papers.arxiv_2510_03510.tmCoeff`, `Papers.arxiv_2510_03510.tmCoeff_reproducingKernel`,
  `Papers.arxiv_2510_03510.tmCoeff_sum_reproducingKernel`, `Papers.arxiv_2510_03510.bernRatio`.
- **Generalized Bernoulli theorem & sharp rate**: `Papers.arxiv_2510_03510.bernRate`,
  `Papers.arxiv_2510_03510.bernRate_nonneg`,
  `Papers.arxiv_2510_03510.norm_div_le_bernRate`,
  `Papers.arxiv_2510_03510.bernRate_lt_one_of_two_le`,
  `Papers.arxiv_2510_03510.bernRate_eq_sup'`,
  `Papers.arxiv_2510_03510.bernRate_zero_eq`,
  `Papers.arxiv_2510_03510.tmCoeff_periodic_add_mul`,
  `Papers.arxiv_2510_03510.diskFunction_takenakaMalmquist_periodic_ne_zero`,
  `Papers.arxiv_2510_03510.gbern_single_pole_eq`,
  `Papers.arxiv_2510_03510.gbern_single_pole_eq_one`,
  `Papers.arxiv_2510_03510.gbern_rate`, `Papers.arxiv_2510_03510.gbern_tendsto`,
  `Papers.arxiv_2510_03510.gbern_tendsto_of_two_le`,
  `Papers.arxiv_2510_03510.classical_bernoulli_rate`,
  `Papers.arxiv_2510_03510.classical_bernoulli_tendsto`.
- **Remarks, pole recovery, & deflation**: `Papers.arxiv_2510_03510.bernMobiusInv`,
  `Papers.arxiv_2510_03510.gbern_recover_dominant_pole`,
  `Papers.arxiv_2510_03510.gbern_recover_dominant_pole_of_two_le`,
  `Papers.arxiv_2510_03510.gbern_laguerre`,
  `Papers.arxiv_2510_03510.isGammaDominant_singleton_of_ne`,
  `Papers.arxiv_2510_03510.exists_one_pole_dominant_of_two_distinct`,
  `Papers.arxiv_2510_03510.exists_blaschke_dominant_of_injective`,
  `Papers.arxiv_2510_03510.finiteBlaschkeProd_snoc_apply`,
  `Papers.arxiv_2510_03510.not_isGammaDominant_snoc`,
  `Papers.arxiv_2510_03510.deflatedSignal_mem_modelSpace_erase`,
  `Papers.arxiv_2510_03510.residue_recovery_via_tm`.
- **Witnesses**: `Papers.arxiv_2510_03510.gbern_two_pole_witness`,
  `Papers.arxiv_2510_03510.gbern_rate_counterexample`.

## Source correspondence

- `arxiv_version.tex` (Section 1, `\label{eq:dpole}` and
  `\label{eq:BernOrig}`, lines 94–109; Section 3, lines 387–494):
  `\label{eq:gdpole}`, `\label{eq:dpole}` (`IsGammaDominant`, `IsDominant`,
  `gamma_apply_ne_zero_of_two_le`); `\label{eq:MT}`, line 449
  (`takenakaMalmquistSeq_zero_eq_hardyBasis`,
  `periodicTM_not_summable_one_sub_norm`, `periodicTM_topologicalClosure_span_eq_top`, `tmCoeff`,
  `tmCoeff_reproducingKernel`, `tmCoeff_sum_reproducingKernel`, `tmCoeff_periodic_add_mul`,
  `diskFunction_takenakaMalmquist_periodic_ne_zero`); `\label{eq:index}` (`bernIndex`, `bernRatio`);
  `\label{eq:BernOrig}`, `\label{eq:genbern}` (`bernRate`, `bernRate_nonneg`,
  `norm_div_le_bernRate`, `bernRate_lt_one_of_two_le`, `bernRate_eq_sup'`, `bernRate_zero_eq`,
  `classical_bernoulli_rate`, `classical_bernoulli_tendsto`, `gbern_single_pole_eq`,
  `gbern_single_pole_eq_one`, `gbern_rate`, `gbern_tendsto`, `gbern_tendsto_of_two_le`);
  Remarks (a), (b), (d) (`bernMobiusInv`,
  `gbern_recover_dominant_pole`, `gbern_recover_dominant_pole_of_two_le`, `gbern_laguerre`,
  `isGammaDominant_singleton_of_ne`, `exists_one_pole_dominant_of_two_distinct`,
  `exists_blaschke_dominant_of_injective`); deflation & projection (lines 490–492:
  `finiteBlaschkeProd_snoc_apply`, `not_isGammaDominant_snoc`,
  `deflatedSignal_mem_modelSpace_erase`, `residue_recovery_via_tm`); witnesses
  (`gbern_two_pole_witness`, `gbern_rate_counterexample`).

## Formalization Notes

- In `arXiv:2510.03510` (`\label{thm:gbern}`, line 460), the rate of Eq. `\eqref{eq:genbern}`
  is stated as `\mathcal{O}(\beta^k)` with `\beta := \max_{k=2,\ldots,M} |\lambda_k|/|\lambda_1|`.
  For `a \neq 0`, the periodic TM-Fourier terms decay at `|B_a(\lambda_k)|/|B_a(\lambda_1)|`
  rather than `|\lambda_k|/|\lambda_1|`: `\beta` can satisfy `1 \le \beta` while `bernRate < 1`
  (`Papers.arxiv_2510_03510.gbern_two_pole_witness`), and even when `|\lambda_k| < |\lambda_1|`
  the error can decay strictly slower than `\mathcal{O}(\beta^k)`
  (`Papers.arxiv_2510_03510.gbern_rate_counterexample`). The sharp rate
  `Papers.arxiv_2510_03510.bernRate` (`\beta_\gamma < 1`) is proved in
  `Papers.arxiv_2510_03510.gbern_rate`.
- In `arXiv:2510.03510` (`\label{eq:index}`, line 446), `0 < n < p` admits no integer `n`
  when `p = 1`, whereas line 449 and Remark (b) (line 478) apply `\ref{thm:gbern}` to the `p = 1`
  Laguerre case (`n = 0`). `Papers.arxiv_2510_03510.bernIndex` and our theorems hold for all
  `n : ℕ` (`0 \le n < p`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_03510

open ComplexConjugate Filter Metric Set Topology
open scoped InnerProductSpace NNReal

private lemma exists_ne_of_two_le {M : ℕ} (hM : 2 ≤ M) (i₀ : Fin M) : ∃ k : Fin M, k ≠ i₀ := by
  by_cases h : i₀.1 = 0
  · exact ⟨⟨1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; simp_all⟩
  · exact ⟨⟨0, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; simp_all⟩

/-! ### 1. Gamma-Dominance and TM-Fourier Coefficients -/

section DominanceAndCoeffs

/-- A parameter `lam i₀` is `γ`-dominant in `lam : Fin M → ℂ` if `‖γ (lam k)‖ < ‖γ (lam i₀)‖`
for every `k ≠ i₀`. -/
def IsGammaDominant (γ : ℂ → ℂ) {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) : Prop :=
  ∀ k : Fin M, k ≠ i₀ → ‖γ (lam k)‖ < ‖γ (lam i₀)‖

theorem isGammaDominant_def (γ : ℂ → ℂ) {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) :
    IsGammaDominant γ lam i₀ = (∀ k : Fin M, k ≠ i₀ → ‖γ (lam k)‖ < ‖γ (lam i₀)‖) := rfl

@[simp, grind =] theorem isGammaDominant_iff (γ : ℂ → ℂ) {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) :
    IsGammaDominant γ lam i₀ ↔ ∀ k : Fin M, k ≠ i₀ → ‖γ (lam k)‖ < ‖γ (lam i₀)‖ := Iff.rfl

/-- Classical dominance (`γ = id`): `‖lam k‖ < ‖lam i₀‖` for all `k ≠ i₀`. -/
def IsDominant {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) : Prop := IsGammaDominant id lam i₀

theorem isDominant_def {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) :
    IsDominant lam i₀ = IsGammaDominant id lam i₀ := rfl

@[simp, grind =] theorem isDominant_iff {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) :
    IsDominant lam i₀ ↔ ∀ k : Fin M, k ≠ i₀ → ‖lam k‖ < ‖lam i₀‖ := Iff.rfl

/-- A `γ`-dominant pole differs from every other entry of `lam`. -/
theorem IsGammaDominant.ne_of_ne {γ : ℂ → ℂ} {M : ℕ} {lam : Fin M → ℂ} {i₀ k : Fin M}
    (hdom : IsGammaDominant γ lam i₀) (hk : k ≠ i₀) : lam k ≠ lam i₀ := by
  intro heq; have hlt := hdom k hk; rw [heq] at hlt; exact lt_irrefl _ hlt

/-- At most one index in `Fin M` can be `γ`-dominant. -/
theorem IsGammaDominant.unique {γ : ℂ → ℂ} {M : ℕ} {lam : Fin M → ℂ} {i₀ i₁ : Fin M}
    (h0 : IsGammaDominant γ lam i₀) (h1 : IsGammaDominant γ lam i₁) : i₀ = i₁ := by
  by_contra hne; exact lt_irrefl _ ((h0 i₁ (Ne.symm hne)).trans (h1 i₀ hne))

/-- Whenever `2 ≤ M`, any `γ`-dominant entry satisfies `γ (lam i₀) ≠ 0`. -/
theorem gamma_apply_ne_zero_of_two_le {γ : ℂ → ℂ} {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℂ}
    {i₀ : Fin M} (hdom : IsGammaDominant γ lam i₀) : γ (lam i₀) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_ne_of_two_le hM i₀
  exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hdom k hk))

/-- Generalized Bernoulli index `ν_k^{n, p} = n + p * k` (valid for all `n : ℕ`). -/
def bernIndex (n p k : ℕ) : ℕ := n + p * k

theorem bernIndex_def (n p k : ℕ) : bernIndex n p k = n + p * k := rfl
theorem bernIndex_eq_add_mul_comm (n p k : ℕ) : bernIndex n p k = n + k * p :=
  by rw [bernIndex_def, mul_comm]

/-- For the constant-zero pole sequence, the Takenaka–Malmquist system coincides with the
standard trigonometric Hardy basis `TauCeti.hardyBasis`. -/
theorem takenakaMalmquistSeq_zero_eq_hardyBasis
    (ha : ∀ _ : ℕ, (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    TauCeti.takenakaMalmquistSeq (fun _ ↦ 0) ha n = TauCeti.hardyBasis n :=
  TauCeti.takenakaMalmquistSeq_const_zero n

/-- Every `p`-periodic pole sequence in `Metric.ball (0 : ℂ) 1` satisfies Szász's divergence
condition `∑ (1 - ‖a_n‖) = ∞`. -/
theorem periodicTM_not_summable_one_sub_norm {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1) :
    ¬ Summable (fun n ↦ 1 - ‖TauCeti.periodicSeq hp a n‖) :=
  TauCeti.not_summable_one_sub_norm_periodic hp ha

/-- Every `p`-periodic Takenaka–Malmquist system has dense linear span in `TauCeti.HardySpace`. -/
theorem periodicTM_topologicalClosure_span_eq_top {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1) :
    (Submodule.span ℂ (Set.range (TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
      (TauCeti.periodicSeq_mem_ball hp ha)))).topologicalClosure = ⊤ :=
  TauCeti.topologicalClosure_span_takenakaMalmquistSeq_eq_top _ _
    (periodicTM_not_summable_one_sub_norm hp a ha)

section TMCoeffs

variable (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)

/-- The `n`-th Takenaka–Malmquist Fourier coefficient `⟪Φ_n^a, H⟫_ℂ` of `H : TauCeti.HardySpace`. -/
def tmCoeff (H : TauCeti.HardySpace) (n : ℕ) : ℂ := ⟪TauCeti.takenakaMalmquistSeq a ha n, H⟫_ℂ

theorem tmCoeff_def (H : TauCeti.HardySpace) (n : ℕ) :
    tmCoeff a ha H n = ⟪TauCeti.takenakaMalmquistSeq a ha n, H⟫_ℂ := rfl

@[simp] theorem tmCoeff_add (H₁ H₂ : TauCeti.HardySpace) (n : ℕ) :
    tmCoeff a ha (H₁ + H₂) n = tmCoeff a ha H₁ n + tmCoeff a ha H₂ n := by
  simp [tmCoeff_def, inner_add_right]
@[simp] theorem tmCoeff_smul (c : ℂ) (H : TauCeti.HardySpace) (n : ℕ) :
    tmCoeff a ha (c • H) n = c * tmCoeff a ha H n := by simp [tmCoeff_def, inner_smul_right]
@[simp] theorem tmCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → TauCeti.HardySpace) (n : ℕ) :
    tmCoeff a ha (∑ i ∈ s, f i) n = ∑ i ∈ s, tmCoeff a ha (f i) n := by
  simp [tmCoeff_def, inner_sum]

/-- Cauchy reproducing evaluation of a TM-Fourier coefficient on a Szegő kernel. -/
@[simp] theorem tmCoeff_reproducingKernel (w : Metric.ball (0 : ℂ) 1) (n : ℕ) :
    tmCoeff a ha (TauCeti.HardySpace.reproducingKernel w) n =
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq a ha n).diskFunction w) :=
  TauCeti.inner_takenakaMalmquistSeq_reproducingKernel a ha n w

/-- Expansion of TM-Fourier coefficients for a finite linear combination of Szegő kernels. -/
theorem tmCoeff_sum_reproducingKernel {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) (n : ℕ) :
    tmCoeff a ha H n =
      ∑ k : Fin M,
        c k * starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq a ha n).diskFunction (lam k)) := by
  subst hH; simp

/-- Generalized Bernoulli ratio of consecutive `p`-strided TM-Fourier coefficients. -/
def bernRatio (H : TauCeti.HardySpace) (n p k : ℕ) : ℂ :=
  tmCoeff a ha H (n + k * p + 1) / tmCoeff a ha H (n + k * p)

theorem bernRatio_def (H : TauCeti.HardySpace) (n p k : ℕ) :
    bernRatio a ha H n p k = tmCoeff a ha H (n + k * p + 1) / tmCoeff a ha H (n + k * p) := rfl
@[simp] theorem bernRatio_eq_bernIndex (H : TauCeti.HardySpace) (n p k : ℕ) :
    bernRatio a ha H n p k =
      tmCoeff a ha H (bernIndex n p k + 1) / tmCoeff a ha H (bernIndex n p k) := by
  rw [bernRatio_def, bernIndex_eq_add_mul_comm]

end TMCoeffs

end DominanceAndCoeffs

/-! ### 2. Generalized Bernoulli Theorem and Sharp Rate -/

section GeneralizedBernoulliTheorem

private lemma periodicSeq_ne_of_finiteBlaschkeProd_ne_zero {p : ℕ} (hp : 0 < p)
    {a : Fin p → ℂ} {z : ℂ} (hγ : Complex.finiteBlaschkeProd a z ≠ 0) (m : ℕ) :
    TauCeti.periodicSeq hp a m ≠ z := by
  rw [Complex.finiteBlaschkeProd_apply, Finset.prod_ne_zero_iff] at hγ
  have hj := hγ ⟨m % p, Nat.mod_lt m hp⟩ (Finset.mem_univ _)
  intro heq; apply hj; rw [TauCeti.periodicSeq_def] at heq; rw [heq, Complex.blaschkeFactor_self]

/-- The sharp geometric convergence rate `β_γ = sup_{k ≠ i₀} ‖B_a(lam k)‖ / ‖B_a(lam i₀)‖`. -/
def bernRate {p M : ℕ} (a : Fin p → ℂ) (lam : Fin M → ℂ) (i₀ : Fin M) : ℝ :=
  (((Finset.univ.erase i₀).sup fun k ↦
    ‖Complex.finiteBlaschkeProd a (lam k)‖₊ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊ : ℝ≥0) : ℝ)

theorem bernRate_def {p M : ℕ} (a : Fin p → ℂ) (lam : Fin M → ℂ) (i₀ : Fin M) :
    bernRate a lam i₀ = (((Finset.univ.erase i₀).sup fun k ↦
      ‖Complex.finiteBlaschkeProd a (lam k)‖₊ /
        ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊ : ℝ≥0) : ℝ) := rfl

/-- `Papers.arxiv_2510_03510.bernRate` is always nonnegative. -/
theorem bernRate_nonneg {p M : ℕ} (a : Fin p → ℂ) (lam : Fin M → ℂ) (i₀ : Fin M) :
    0 ≤ bernRate a lam i₀ := by rw [bernRate_def]; exact NNReal.coe_nonneg _

/-- Each off-dominant modulus ratio is bounded above by `Papers.arxiv_2510_03510.bernRate`. -/
theorem norm_div_le_bernRate {p M : ℕ} (a : Fin p → ℂ) (lam : Fin M → ℂ) {i₀ k : Fin M}
    (hk : k ≠ i₀) :
    ‖Complex.finiteBlaschkeProd a (lam k)‖ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖ ≤
      bernRate a lam i₀ := by
  rw [bernRate_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin M ↦
      ‖Complex.finiteBlaschkeProd a (lam j)‖₊ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊)
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- Under `IsGammaDominant` with `2 ≤ M`, `Papers.arxiv_2510_03510.bernRate` is strictly less than
`1`. -/
theorem bernRate_lt_one_of_two_le {p M : ℕ} (hM : 2 ≤ M) (a : Fin p → ℂ) {lam : Fin M → ℂ}
    {i₀ : Fin M} (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀) :
    bernRate a lam i₀ < 1 := by
  have hpos : (0 : ℝ≥0) < ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊ :=
    nnNorm_pos.mpr (gamma_apply_ne_zero_of_two_le hM hdom)
  rw [bernRate_def, ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
  intro k hk; rw [div_lt_one hpos]; exact_mod_cast hdom k (Finset.mem_erase.mp hk).1

/-- For `2 ≤ M`, `Papers.arxiv_2510_03510.bernRate` equals the real `Finset.sup'` over
`Finset.univ.erase i₀`. -/
theorem bernRate_eq_sup' {p M : ℕ} (hM : 2 ≤ M) (a : Fin p → ℂ) (lam : Fin M → ℂ) (i₀ : Fin M) :
    bernRate a lam i₀ = (Finset.univ.erase i₀).sup'
        (by obtain ⟨k, hk⟩ := exists_ne_of_two_le hM i₀
            exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)
        (fun k ↦ ‖Complex.finiteBlaschkeProd a (lam k)‖ /
          ‖Complex.finiteBlaschkeProd a (lam i₀)‖) := by
  obtain ⟨k₀, hk₀⟩ := exists_ne_of_two_le hM i₀
  have hne : (Finset.univ.erase i₀).Nonempty := ⟨k₀, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩⟩
  rw [bernRate_def, ← Finset.sup'_eq_sup hne]
  obtain ⟨k₁, hk₁, heq₁⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin M ↦
    ‖Complex.finiteBlaschkeProd a (lam k)‖₊ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊)
  obtain ⟨k₂, hk₂, heq₂⟩ := Finset.exists_mem_eq_sup' _ (fun k : Fin M ↦
    ‖Complex.finiteBlaschkeProd a (lam k)‖ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖)
  refine le_antisymm ?_ ?_
  · rw [heq₁]; exact_mod_cast Finset.le_sup' (fun k : Fin M ↦
      ‖Complex.finiteBlaschkeProd a (lam k)‖ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖) hk₁
  · rw [heq₂]; exact_mod_cast Finset.le_sup' (fun k : Fin M ↦
      ‖Complex.finiteBlaschkeProd a (lam k)‖₊ / ‖Complex.finiteBlaschkeProd a (lam i₀)‖₊) hk₂

/-- For `p = 1` and `a = ![0]`, `Papers.arxiv_2510_03510.bernRate` reduces to the classical
Bernoulli ratio `sup_{k ≠ i₀} ‖lam k‖ / ‖lam i₀‖`. -/
theorem bernRate_zero_eq {M : ℕ} (lam : Fin M → ℂ) (i₀ : Fin M) :
    bernRate ![0] lam i₀ =
      (((Finset.univ.erase i₀).sup fun k ↦ ‖lam k‖₊ / ‖lam i₀‖₊ : ℝ≥0) : ℝ) := by
  have h0 : ∀ z : ℂ, Complex.finiteBlaschkeProd ![0] z = z := fun z ↦ by
    rw [Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.blaschkeFactor_def, map_zero, zero_mul, sub_zero, sub_zero, div_one]
  simp only [bernRate_def, h0]

private lemma norm_sum_erase_mul_pow_le {M : ℕ} (s : Finset (Fin M)) (w r : Fin M → ℂ)
    {β : ℝ} (hr : ∀ j ∈ s, ‖r j‖ ≤ β) (k : ℕ) :
    ‖∑ j ∈ s, w j * r j ^ k‖ ≤ (∑ j ∈ s, ‖w j‖) * β ^ k := by
  calc ‖∑ j ∈ s, w j * r j ^ k‖ ≤ ∑ j ∈ s, ‖w j * r j ^ k‖ := norm_sum_le _ _
    _ = ∑ j ∈ s, ‖w j‖ * ‖r j‖ ^ k := by simp_rw [norm_mul, norm_pow]
    _ ≤ ∑ j ∈ s, ‖w j‖ * β ^ k := Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr j hj) k) (norm_nonneg _)
    _ = (∑ j ∈ s, ‖w j‖) * β ^ k := by rw [← Finset.sum_mul]

section PeriodicBernoulli

variable {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1)

/-- Periodic shift expansion of TM-Fourier coefficients for a `p`-periodic TM system. -/
theorem tmCoeff_periodic_add_mul {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) (n k : ℕ) :
    tmCoeff (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H (n + k * p) =
      ∑ j : Fin M, c j * starRingEnd ℂ (Complex.finiteBlaschkeProd a (lam j)) ^ k *
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
          (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam j)) := by
  rw [tmCoeff_sum_reproducingKernel _ _ lam hlam c hH (n + k * p)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.diskFunction_takenakaMalmquistSeq_periodic_add_mul hp a ha n k (hlam j),
    map_mul, map_pow]; ring

/-- Nonvanishing of a periodic TM disk function at `z ∈ ball 0 1` when `B_a(z) ≠ 0`. -/
theorem diskFunction_takenakaMalmquist_periodic_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hγ : Complex.finiteBlaschkeProd a z ≠ 0) (n : ℕ) :
    (TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
      (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction z ≠ 0 :=
  TauCeti.diskFunction_takenakaMalmquistSeq_ne_zero_of_forall_ne _ _ n hz fun j ↦
    periodicSeq_ne_of_finiteBlaschkeProd_ne_zero hp hγ j.1

/-- Exactness of the generalized Bernoulli ratio when only a single pole `i₀` is active
(`∀ k ≠ i₀, c k = 0`, in particular when `M = 1`). -/
theorem gbern_single_pole_eq {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) {c : Fin M → ℂ} {i₀ : Fin M}
    (hc0 : c i₀ ≠ 0) (hc_other : ∀ k : Fin M, k ≠ i₀ → c k = 0) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hγ0 : Complex.finiteBlaschkeProd a (lam i₀) ≠ 0) (n k : ℕ) :
    bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p k =
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction (lam i₀)) /
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam i₀)) := by
  let aPer := TauCeti.periodicSeq hp a; let haPer := TauCeti.periodicSeq_mem_ball hp ha
  have hterm : ∀ m : ℕ, tmCoeff aPer haPer H (m + k * p) =
      c i₀ * starRingEnd ℂ (Complex.finiteBlaschkeProd a (lam i₀)) ^ k *
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer m).diskFunction (lam i₀)) :=
    fun m ↦ (tmCoeff_periodic_add_mul hp a ha lam hlam c hH m k).trans <|
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hc_other j hj, zero_mul, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
  rw [bernRatio_def, show n + k * p + 1 = (n + 1) + k * p by omega, hterm (n + 1), hterm n]
  exact mul_div_mul_left _ _
    (mul_ne_zero hc0 (pow_ne_zero k ((map_ne_zero (starRingEnd ℂ)).mpr hγ0)))

/-- Single-pole specialization (`M = 1`) of `Papers.arxiv_2510_03510.gbern_single_pole_eq`. -/
theorem gbern_single_pole_eq_one {lam : Fin 1 → ℂ} (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1)
    {c : Fin 1 → ℂ} (hc0 : c 0 ≠ 0) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin 1, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hγ0 : Complex.finiteBlaschkeProd a (lam 0) ≠ 0) (n k : ℕ) :
    bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p k =
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction (lam 0)) /
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam 0)) :=
  gbern_single_pole_eq hp a ha hlam hc0 (fun k hk ↦ absurd (Subsingleton.elim k 0) hk) hH hγ0 n k

/-- **Generalized Bernoulli theorem (sharp geometric rate).** For `2 ≤ M` and a `B_a`-dominant
pole `lam i₀` with `c i₀ ≠ 0`, `0 ≤ bernRate a lam i₀ < 1`, the denominator TM-Fourier
coefficients are eventually nonzero, and the generalized Bernoulli ratios converge to
`conj (Φ_{n+1}^a (lam i₀)) / conj (Φ_n^a (lam i₀))` at rate `O((bernRate a lam i₀) ^ k)`. -/
theorem gbern_rate {M : ℕ} (hM : 2 ≤ M) (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀) (n : ℕ) :
    (0 ≤ bernRate a lam i₀ ∧ bernRate a lam i₀ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        tmCoeff (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H (n + k * p) ≠ 0 ∧
        ‖bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p k -
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
            (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction (lam i₀)) /
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
            (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam i₀))‖ ≤
          C * (bernRate a lam i₀) ^ k := by
  have hβ0 := bernRate_nonneg a lam i₀; have hβ1 := bernRate_lt_one_of_two_le hM a hdom
  refine ⟨⟨hβ0, hβ1⟩, ?_⟩
  let aPer := TauCeti.periodicSeq hp a; let haPer := TauCeti.periodicSeq_mem_ball hp ha
  let γ := Complex.finiteBlaschkeProd a; have hγ0 := gamma_apply_ne_zero_of_two_le hM hdom
  let γ₀ := starRingEnd ℂ (γ (lam i₀)); have hγ₀_ne : γ₀ ≠ 0 := (map_ne_zero _).mpr hγ0
  let Φ : ℕ → Fin M → ℂ := fun m j ↦
    starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer m).diskFunction (lam j))
  have hΦn0 : Φ n i₀ ≠ 0 := (map_ne_zero _).mpr
    (diskFunction_takenakaMalmquist_periodic_ne_zero hp a ha (hlam i₀) hγ0 n)
  let A := c i₀ * Φ n i₀; let B := c i₀ * Φ (n + 1) i₀
  have hA0 : A ≠ 0 := mul_ne_zero hc0 hΦn0
  let r : Fin M → ℂ := fun j ↦ starRingEnd ℂ (γ (lam j)) / γ₀
  let E : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.univ.erase i₀, (c j * Φ n j) * r j ^ k
  let F : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.univ.erase i₀, (c j * Φ (n + 1) j) * r j ^ k
  have htm_fac : ∀ (m k : ℕ) (S : ℕ → ℂ),
      (∀ s, S s = ∑ j ∈ Finset.univ.erase i₀, (c j * Φ m j) * r j ^ s) →
      tmCoeff aPer haPer H (m + k * p) = γ₀ ^ k * (c i₀ * Φ m i₀ + S k) := fun m k S hS ↦ by
    rw [tmCoeff_periodic_add_mul hp a ha lam hlam c hH m k,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hS k, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by dsimp only [γ₀, γ, Φ]; ring) (Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [r]; rw [mul_left_comm (γ₀ ^ k), ← mul_pow, mul_div_cancel₀ _ hγ₀_ne]
      dsimp only [Φ, γ]; ring)
  let C₀ := max (∑ j ∈ Finset.univ.erase i₀, ‖c j * Φ n j‖)
    (∑ j ∈ Finset.univ.erase i₀, ‖c j * Φ (n + 1) j‖)
  have hEF_le : ∀ (m : ℕ) (S : ℕ → ℂ),
      (∀ k, S k = ∑ j ∈ Finset.univ.erase i₀, (c j * Φ m j) * r j ^ k) →
      (∑ j ∈ Finset.univ.erase i₀, ‖c j * Φ m j‖ ≤ C₀) →
      ∀ k, ‖S k‖ ≤ C₀ * bernRate a lam i₀ ^ k := fun m S hS hm k ↦ by
    rw [hS k]
    refine (norm_sum_erase_mul_pow_le _ _ r (fun j hj ↦ by
      dsimp only [r]; rw [norm_div, Complex.norm_conj, Complex.norm_conj]
      exact norm_div_le_bernRate a lam (Finset.mem_erase.mp hj).1) k).trans
      (mul_le_mul_of_nonneg_right hm (pow_nonneg hβ0 k))
  have hE_le := hEF_le n E (fun _ ↦ rfl) (le_max_left _ _)
  have hF_le := hEF_le (n + 1) F (fun _ ↦ rfl) (le_max_right _ _)
  have htend : Tendsto (fun k : ℕ ↦ C₀ * bernRate a lam i₀ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul C₀
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (htend.eventually_le_const (half_pos (norm_pos_iff.mpr hA0)))
  refine ⟨2 * (‖A‖ + ‖B‖) * C₀ / ‖A‖ ^ 2, div_nonneg (mul_nonneg (by positivity)
    (le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (le_max_left _ _))) (by positivity),
    K₀, fun k hk ↦ ?_⟩
  have hAE_lb : ‖A‖ / 2 ≤ ‖A + E k‖ := by
    have htri := norm_sub_norm_le A (-E k); rw [norm_neg, sub_neg_eq_add] at htri
    linarith [(hE_le k).trans (hK₀ k hk)]
  have hAE_ne : A + E k ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hA0)) hAE_lb)
  have htm_n : tmCoeff aPer haPer H (n + k * p) = γ₀ ^ k * (A + E k) := htm_fac n k E (fun _ ↦ rfl)
  have htm_n1 : tmCoeff aPer haPer H (n + k * p + 1) = γ₀ ^ k * (B + F k) := by
    rw [show n + k * p + 1 = (n + 1) + k * p by omega]; exact htm_fac (n + 1) k F (fun _ ↦ rfl)
  refine ⟨htm_n ▸ mul_ne_zero (pow_ne_zero k hγ₀_ne) hAE_ne, ?_⟩
  have hrat_eq : bernRatio aPer haPer H n p k - Φ (n + 1) i₀ / Φ n i₀ =
      (A * F k - B * E k) / ((A + E k) * A) := by
    rw [bernRatio_def, htm_n1, htm_n, mul_div_mul_left _ _ (pow_ne_zero k hγ₀_ne),
      show Φ (n + 1) i₀ / Φ n i₀ = B / A from (mul_div_mul_left _ _ hc0).symm,
      div_sub_div _ _ hAE_ne hA0]; congr 1; ring
  change ‖bernRatio aPer haPer H n p k - Φ (n + 1) i₀ / Φ n i₀‖ ≤
    2 * (‖A‖ + ‖B‖) * C₀ / ‖A‖ ^ 2 * bernRate a lam i₀ ^ k
  rw [hrat_eq, norm_div, norm_mul]
  have hnum_le : ‖A * F k - B * E k‖ ≤ (‖A‖ + ‖B‖) * (C₀ * bernRate a lam i₀ ^ k) :=
    (norm_sub_le _ _).trans <| by
      simp only [norm_mul]; nlinarith [hE_le k, hF_le k, norm_nonneg A, norm_nonneg B]
  have hden_lb : ‖A‖ ^ 2 / 2 ≤ ‖A + E k‖ * ‖A‖ := by nlinarith [norm_nonneg A]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb).trans_eq (by ring)

/-- **Generalized Bernoulli convergence (all `M ≥ 1`).** Under `IsGammaDominant` with
`c i₀ ≠ 0` and `B_a(lam i₀) ≠ 0`, `bernRatio aPer haPer H n p` converges to
`conj (Φ_{n+1}^a (lam i₀)) / conj (Φ_n^a (lam i₀))`. -/
theorem gbern_tendsto {M : ℕ} (lam : Fin M → ℂ) (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1)
    (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (lam i₀) ≠ 0) (n : ℕ) :
    Tendsto (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p)
      atTop
      (𝓝 (starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction (lam i₀)) /
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam i₀)))) := by
  rcases le_or_gt 2 M with hM2 | _
  · obtain ⟨⟨hβ0, hβ1⟩, C, _, K₀, hK₀⟩ := gbern_rate hp a ha hM2 lam hlam c i₀ hc0 hH hdom n
    have htend : Tendsto (fun k : ℕ ↦ C * bernRate a lam i₀ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul C
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hK₀ k hk).2⟩) htend
  · have hM_eq : M = 1 := by have := i₀.isLt; omega
    subst hM_eq
    rw [show bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p =
        fun _ ↦ _ from funext fun k ↦ gbern_single_pole_eq hp a ha hlam hc0
          (fun j hj ↦ absurd (Subsingleton.elim j i₀) hj) hH hγ0 n k]
    exact tendsto_const_nhds

/-- Standalone `2 ≤ M` generalized Bernoulli convergence theorem without a `B_a(lam i₀) ≠ 0`
binder. -/
theorem gbern_tendsto_of_two_le {M : ℕ} (hM : 2 ≤ M) (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀) (n : ℕ) :
    Tendsto (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p)
      atTop
      (𝓝 (starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction (lam i₀)) /
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
        (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction (lam i₀)))) :=
  gbern_tendsto hp a ha lam hlam c i₀ hc0 hH hdom (gamma_apply_ne_zero_of_two_le hM hdom) n

end PeriodicBernoulli

/-- **Classical Bernoulli rate theorem**: specializing `gbern_rate` to
`p = 1`, `a = ![0]`, `n = 0` yields `0 ≤ β < 1` for `β = bernRate ![0] lam i₀` and
`‖⟪hardyBasis (k + 1), H⟫_ℂ / ⟪hardyBasis k, H⟫_ℂ - conj (lam i₀)‖ ≤ C * β ^ k` eventually. -/
theorem classical_bernoulli_rate {M : ℕ} (hM : 2 ≤ M) (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsDominant lam i₀) :
    let β := bernRate ![0] lam i₀
    (0 ≤ β ∧ β < 1) ∧ ∃ C ≥ 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ⟪TauCeti.hardyBasis k, H⟫_ℂ ≠ 0 ∧
      ‖⟪TauCeti.hardyBasis (k + 1), H⟫_ℂ / ⟪TauCeti.hardyBasis k, H⟫_ℂ -
        starRingEnd ℂ (lam i₀)‖ ≤ C * β ^ k := by
  intro β
  have ha0 : ∀ j : Fin 1, (![(0 : ℂ)] j) ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ by fin_cases j; exact mem_ball_self zero_lt_one
  have hdom' : IsGammaDominant (Complex.finiteBlaschkeProd ![0]) lam i₀ := by
    intro k hk
    rw [Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.blaschkeFactor_def, map_zero, zero_mul, sub_zero, sub_zero, div_one,
      Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.blaschkeFactor_def, map_zero, zero_mul, sub_zero, sub_zero, div_one]
    exact hdom k hk
  obtain ⟨hβ, C, hC, K₀, hK₀⟩ := gbern_rate Nat.one_pos ![0] ha0 hM lam hlam c i₀ hc0 hH hdom' 0
  let aPer := TauCeti.periodicSeq Nat.one_pos ![0]
  let haPer := TauCeti.periodicSeq_mem_ball Nat.one_pos ha0
  have haPer_eq : aPer = fun _ : ℕ ↦ (0 : ℂ) := by
    ext m; dsimp only [aPer]; rw [TauCeti.periodicSeq_def]; simp
  have htm_eq : ∀ m : ℕ, TauCeti.takenakaMalmquistSeq aPer haPer m = TauCeti.hardyBasis m := fun m ↦
    (TauCeti.takenakaMalmquistSeq_congr haPer (fun _ ↦ mem_ball_self zero_lt_one)
      fun j _ ↦ congrFun haPer_eq j).trans (TauCeti.takenakaMalmquistSeq_const_zero m)
  have hcoeff : ∀ m : ℕ, tmCoeff aPer haPer H (0 + m * 1) = ⟪TauCeti.hardyBasis m, H⟫_ℂ :=
    fun m ↦ by
    rw [zero_add, mul_one, tmCoeff_def, htm_eq m]
  have hrat : ∀ m : ℕ, bernRatio aPer haPer H 0 1 m =
      ⟪TauCeti.hardyBasis (m + 1), H⟫_ℂ / ⟪TauCeti.hardyBasis m, H⟫_ℂ := fun m ↦ by
    rw [bernRatio_def, show 0 + m * 1 + 1 = 0 + (m + 1) * 1 by omega, hcoeff (m + 1), hcoeff m]
  have hlim : starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam i₀)) /
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀)) =
      starRingEnd ℂ (lam i₀) := by
    have h0 : (TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀) = 1 := by
      rw [TauCeti.diskFunction_takenakaMalmquistSeq _ _ 0 (mem_ball_zero_iff.mp (hlam i₀)),
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_zero, one_mul,
        congrFun haPer_eq 0, norm_zero, sq, zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one,
        map_zero, zero_mul, sub_zero, div_one]
    have h1 : (TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam i₀) = lam i₀ := by
      rw [TauCeti.diskFunction_takenakaMalmquistSeq _ _ 1 (mem_ball_zero_iff.mp (hlam i₀)),
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one]
      simp [haPer_eq, Complex.blaschkeFactor_def]
    rw [h0, h1, map_one, div_one]
  refine ⟨hβ, C, hC, K₀, fun k hk ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hK₀ k hk
  rw [hcoeff k] at hne
  rw [hrat k, hlim] at hle
  exact ⟨hne, hle⟩

/-- **Classical Bernoulli convergence theorem** (`\label{eq:BernOrig}`, all `M ≥ 1`):
specializing `gbern_tendsto` to `p = 1`, `a = ![0]`, `n = 0` yields convergence of
`⟪hardyBasis (k + 1), H⟫_ℂ / ⟪hardyBasis k, H⟫_ℂ` to `conj (lam i₀)` whenever `lam i₀ ≠ 0`. -/
theorem classical_bernoulli_tendsto {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsDominant lam i₀) (hlam0 : lam i₀ ≠ 0) :
    Tendsto (fun k : ℕ ↦ ⟪TauCeti.hardyBasis (k + 1), H⟫_ℂ / ⟪TauCeti.hardyBasis k, H⟫_ℂ)
      atTop (𝓝 (starRingEnd ℂ (lam i₀))) := by
  have ha0 : ∀ j : Fin 1, (![(0 : ℂ)] j) ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ by fin_cases j; exact mem_ball_self zero_lt_one
  have hB0 : ∀ z : ℂ, Complex.finiteBlaschkeProd ![0] z = z := fun z ↦ by
    rw [Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.blaschkeFactor_def, map_zero, zero_mul, sub_zero, sub_zero, div_one]
  have hdom' : IsGammaDominant (Complex.finiteBlaschkeProd ![0]) lam i₀ := by
    intro k hk; rw [hB0 (lam k), hB0 (lam i₀)]; exact hdom k hk
  have hγ0 : Complex.finiteBlaschkeProd ![0] (lam i₀) ≠ 0 := by rw [hB0]; exact hlam0
  have htend := gbern_tendsto Nat.one_pos ![0] ha0 lam hlam c i₀ hc0 hH hdom' hγ0 0
  let aPer := TauCeti.periodicSeq Nat.one_pos ![0]
  let haPer := TauCeti.periodicSeq_mem_ball Nat.one_pos ha0
  have haPer_eq : aPer = fun _ : ℕ ↦ (0 : ℂ) := by
    ext m; dsimp only [aPer]; rw [TauCeti.periodicSeq_def]; simp
  have htm_eq : ∀ m : ℕ, TauCeti.takenakaMalmquistSeq aPer haPer m = TauCeti.hardyBasis m :=
    fun m ↦
      (TauCeti.takenakaMalmquistSeq_congr haPer (fun _ ↦ mem_ball_self zero_lt_one)
        fun j _ ↦ congrFun haPer_eq j).trans (TauCeti.takenakaMalmquistSeq_const_zero m)
  have hcoeff : ∀ m : ℕ, tmCoeff aPer haPer H (0 + m * 1) = ⟪TauCeti.hardyBasis m, H⟫_ℂ :=
    fun m ↦ by rw [zero_add, mul_one, tmCoeff_def, htm_eq m]
  have hrat : bernRatio aPer haPer H 0 1 =
      fun m : ℕ ↦ ⟪TauCeti.hardyBasis (m + 1), H⟫_ℂ / ⟪TauCeti.hardyBasis m, H⟫_ℂ := by
    ext m
    rw [bernRatio_def, show 0 + m * 1 + 1 = 0 + (m + 1) * 1 by omega, hcoeff (m + 1), hcoeff m]
  have hlim : starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer (0 + 1)).diskFunction
        (lam i₀)) /
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀)) =
      starRingEnd ℂ (lam i₀) := by
    have h0 : (TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀) = 1 := by
      rw [TauCeti.diskFunction_takenakaMalmquistSeq _ _ 0 (mem_ball_zero_iff.mp (hlam i₀)),
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_zero, one_mul,
        congrFun haPer_eq 0, norm_zero, sq, zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one,
        map_zero, zero_mul, sub_zero, div_one]
    have h1 : (TauCeti.takenakaMalmquistSeq aPer haPer (0 + 1)).diskFunction (lam i₀) =
        lam i₀ := by
      rw [zero_add, TauCeti.diskFunction_takenakaMalmquistSeq _ _ 1
          (mem_ball_zero_iff.mp (hlam i₀)),
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one]
      simp [haPer_eq, Complex.blaschkeFactor_def]
    rw [h0, h1, map_one, div_one]
  change Tendsto (bernRatio aPer haPer H 0 1) atTop
    (𝓝 (starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer (0 + 1)).diskFunction (lam i₀)) /
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀))))
    at htend
  rwa [hrat, hlim] at htend

end GeneralizedBernoulliTheorem

/-! ### 3. Remarks (a)-(f), Pole Recovery, and Iterative Deflation -/

section RemarksAndDeflation

/-- Möbius inverse recovering a pole from the asymptotic TM-Fourier ratio `q` at index `n`. -/
def bernMobiusInv (a : ℕ → ℂ) (n : ℕ) (q : ℂ) : ℂ :=
  let κ : ℝ := Real.sqrt ((1 - ‖a (n + 1)‖ ^ 2) / (1 - ‖a n‖ ^ 2))
  starRingEnd ℂ ((q / (κ : ℂ) + starRingEnd ℂ (a n)) / (1 + a (n + 1) * (q / (κ : ℂ))))

theorem bernMobiusInv_def (a : ℕ → ℂ) (n : ℕ) (q : ℂ) :
    bernMobiusInv a n q =
      let κ : ℝ := Real.sqrt ((1 - ‖a (n + 1)‖ ^ 2) / (1 - ‖a n‖ ^ 2))
      starRingEnd ℂ ((q / (κ : ℂ) + starRingEnd ℂ (a n)) / (1 + a (n + 1) * (q / (κ : ℂ)))) := rfl

section PeriodicRecovery

variable {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1)

/-- Applying `Papers.arxiv_2510_03510.bernMobiusInv` to the generalized Bernoulli ratios converges
directly to the
`B_a`-dominant pole `lam i₀`. -/
theorem gbern_recover_dominant_pole {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (lam i₀) ≠ 0) (n : ℕ) :
    Tendsto (fun k ↦ bernMobiusInv (TauCeti.periodicSeq hp a) n
        (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p k))
      atTop (𝓝 (lam i₀)) := by
  let aPer := TauCeti.periodicSeq hp a; let haPer := TauCeti.periodicSeq_mem_ball hp ha
  obtain ⟨hden, hinv⟩ := TauCeti.mobius_inverse_inner_takenakaMalmquistSeq_ratio aPer haPer n
    ⟨lam i₀, hlam i₀⟩ fun j ↦ periodicSeq_ne_of_finiteBlaschkeProd_ne_zero hp hγ0 j.1
  simp only [TauCeti.inner_takenakaMalmquistSeq_reproducingKernel] at hden hinv
  let κ := Real.sqrt ((1 - ‖aPer (n + 1)‖ ^ 2) / (1 - ‖aPer n‖ ^ 2))
  let L := starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer (n + 1)).diskFunction (lam i₀)) /
    starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer n).diskFunction (lam i₀))
  have hcont : ContinuousAt (bernMobiusInv aPer n) L := Complex.continuous_conj.continuousAt.comp
    (((continuousAt_id.div_const (κ : ℂ)).add continuousAt_const).div
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.div_const (κ : ℂ)))) hden)
  simpa only [show bernMobiusInv aPer n L = lam i₀ from hinv, Function.comp_def] using
    hcont.tendsto.comp (gbern_tendsto hp a ha lam hlam c i₀ hc0 hH hdom hγ0 n)

/-- Standalone `2 ≤ M` dominant-pole recovery without a separate `B_a(lam i₀) ≠ 0` binder. -/
theorem gbern_recover_dominant_pole_of_two_le {M : ℕ} (hM : 2 ≤ M) (lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M) (hc0 : c i₀ ≠ 0)
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀) (n : ℕ) :
    Tendsto (fun k ↦ bernMobiusInv (TauCeti.periodicSeq hp a) n
        (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha) H n p k))
      atTop (𝓝 (lam i₀)) :=
  gbern_recover_dominant_pole hp a ha lam hlam c i₀ hc0 hH hdom
    (gamma_apply_ne_zero_of_two_le hM hdom) n

end PeriodicRecovery

/-- Discrete Laguerre specialization (`p = 1, n = 0`), where the periodic Bernoulli ratio
converges to `conj (b_{a 0} (lam i₀))`. -/
theorem gbern_laguerre (a : Fin 1 → ℂ) (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1) {M : ℕ}
    (lam : Fin M → ℂ) (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (i₀ : Fin M)
    (hc0 : c i₀ ≠ 0) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (lam i₀) ≠ 0) :
    Tendsto (bernRatio (TauCeti.periodicSeq Nat.one_pos a)
        (TauCeti.periodicSeq_mem_ball Nat.one_pos ha) H 0 1)
      atTop (𝓝 (starRingEnd ℂ (Complex.blaschkeFactor (a 0) (lam i₀)))) := by
  have hlim := gbern_tendsto Nat.one_pos a ha lam hlam c i₀ hc0 hH hdom hγ0 0
  let aPer := TauCeti.periodicSeq Nat.one_pos a
  let haPer := TauCeti.periodicSeq_mem_ball Nat.one_pos ha
  have ha0 : aPer 0 = a 0 := TauCeti.periodicSeq_apply_lt Nat.one_pos a Nat.one_pos
  have ha1 : aPer (0 + 1) = a 0 := by
    simpa using (TauCeti.periodicSeq_apply_add_mul Nat.one_pos a 0 1).trans ha0
  have hratio : (TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam i₀) /
        (TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀) =
      Complex.blaschkeFactor (a 0) (lam i₀) := by
    rw [TauCeti.diskFunction_takenakaMalmquistSeq_succ_div aPer haPer 0 (hlam i₀)
      (fun j ↦ Fin.elim0 j), ha0, ha1,
      div_self (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha 0))).ne',
      Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.blaschkeFactor_def]
  have hconj : starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam i₀)) /
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam i₀)) =
      starRingEnd ℂ (Complex.blaschkeFactor (a 0) (lam i₀)) := by rw [← map_div₀, hratio]
  rwa [← hconj]

/-- Two-pole constructive dominance witness: choosing `a := ![lam₁]` makes `lam₀` strictly
`B_a`-dominant for any two distinct points `lam₀ ≠ lam₁` in `ball 0 1`. -/
theorem isGammaDominant_singleton_of_ne {lam₀ lam₁ : ℂ} (h0 : lam₀ ∈ Metric.ball (0 : ℂ) 1)
    (h1 : lam₁ ∈ Metric.ball (0 : ℂ) 1) (hne : lam₀ ≠ lam₁) :
    IsGammaDominant (Complex.finiteBlaschkeProd ![lam₁]) ![lam₀, lam₁] 0 := by
  intro k hk; have hk1 : k = 1 := by fin_cases k <;> simp_all
  subst hk1
  have hzero : Complex.finiteBlaschkeProd ![lam₁] lam₁ = 0 := by
    rw [Complex.finiteBlaschkeProd_apply]; simp
  have hne0 : Complex.finiteBlaschkeProd ![lam₁] lam₀ ≠ 0 := by
    rw [Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.blaschkeFactor_def, div_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr hne, TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball h0 h1⟩
  simpa [hzero] using norm_pos_iff.mpr hne0

/-- Existence form of `Papers.arxiv_2510_03510.isGammaDominant_singleton_of_ne`: for distinct
`lam₀ ≠ lam₁` in
`ball 0 1`, there exists `a : Fin 1 → ℂ` making `lam₀` strictly `B_a`-dominant. -/
theorem exists_one_pole_dominant_of_two_distinct {lam₀ lam₁ : ℂ}
    (h0 : lam₀ ∈ Metric.ball (0 : ℂ) 1) (h1 : lam₁ ∈ Metric.ball (0 : ℂ) 1) (hne : lam₀ ≠ lam₁) :
    ∃ a : Fin 1 → ℂ, (∀ j, a j ∈ Metric.ball (0 : ℂ) 1) ∧
      IsGammaDominant (Complex.finiteBlaschkeProd a) ![lam₀, lam₁] 0 :=
  ⟨![lam₁], fun j ↦ by fin_cases j; exact h1, isGammaDominant_singleton_of_ne h0 h1 hne⟩

/-- General `M`-pole `γ`-dominance existence: for `M = m + 2` distinct poles `lam` in `ball 0 1`
and any target index `i₀`, choosing `a : Fin (m + 1) → ℂ := fun j ↦ lam (i₀.succAbove j)`
annihilates `B_a(lam k)` for every `k ≠ i₀` while keeping `B_a(lam i₀) ≠ 0`, making `lam i₀`
strictly `B_a`-dominant. -/
theorem exists_blaschke_dominant_of_injective {m : ℕ} (lam : Fin (m + 2) → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective lam)
    (i₀ : Fin (m + 2)) :
    let a : Fin (m + 1) → ℂ := fun j ↦ lam (i₀.succAbove j)
    (∀ j, a j ∈ Metric.ball (0 : ℂ) 1) ∧
      IsGammaDominant (Complex.finiteBlaschkeProd a) lam i₀ := by
  intro a
  refine ⟨fun j ↦ hlam (i₀.succAbove j), fun k hk ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hk
  have hzero : Complex.finiteBlaschkeProd a (lam k) = 0 := by
    rw [Complex.finiteBlaschkeProd_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [a, hj₀]
  have hne0 : Complex.finiteBlaschkeProd a (lam i₀) ≠ 0 := by
    rw [Complex.finiteBlaschkeProd_apply, Finset.prod_ne_zero_iff]
    intro j _
    rw [Complex.blaschkeFactor_def, div_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr (hinj.ne (Fin.succAbove_ne i₀ j).symm),
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hlam i₀) (hlam (i₀.succAbove j))⟩
  rw [hzero, norm_zero]
  exact norm_pos_iff.mpr hne0

/-- Appending `w` to `a : Fin p → ℂ` multiplies `Complex.finiteBlaschkeProd a` by `b_w`. -/
theorem finiteBlaschkeProd_snoc_apply {p : ℕ} (a : Fin p → ℂ) (w z : ℂ) :
    Complex.finiteBlaschkeProd (Fin.snoc a w) z =
      Complex.finiteBlaschkeProd a z * Complex.blaschkeFactor w z := by
  rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Pole deflation by Blaschke appending**: appending `lam i₀` to `a` forces
`B_{snoc a (lam i₀)} (lam i₀) = 0`, so `lam i₀` cannot be `B_b`-dominant when `2 ≤ M`. -/
theorem not_isGammaDominant_snoc {p M : ℕ} (hM : 2 ≤ M) (a : Fin p → ℂ) (lam : Fin M → ℂ)
    (i₀ : Fin M) :
    Complex.finiteBlaschkeProd (Fin.snoc a (lam i₀)) (lam i₀) = 0 ∧
      ¬ IsGammaDominant (Complex.finiteBlaschkeProd (Fin.snoc a (lam i₀))) lam i₀ := by
  have hzero : Complex.finiteBlaschkeProd (Fin.snoc a (lam i₀)) (lam i₀) = 0 := by
    rw [finiteBlaschkeProd_snoc_apply, Complex.blaschkeFactor_self, mul_zero]
  exact ⟨hzero, fun hdom ↦ by obtain ⟨k, hk⟩ := exists_ne_of_two_le hM i₀
                              have hlt := hdom k hk; rw [hzero, norm_zero] at hlt
                              exact (norm_nonneg _).not_gt hlt⟩

/-- **Deflation into the reduced model space**: removing the `i₀`-th kernel term places
`H - c i₀ • r_{lam i₀}` inside `TauCeti.modelSpace (fun j ↦ lam (i₀.succAbove j)) _`. -/
theorem deflatedSignal_mem_modelSpace_erase {m : ℕ} (lam : Fin (m + 1) → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (c : Fin (m + 1) → ℂ) (i₀ : Fin (m + 1))
    {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin (m + 1), c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) :
    H - c i₀ • TauCeti.HardySpace.reproducingKernel ⟨lam i₀, hlam i₀⟩ ∈
      TauCeti.modelSpace (fun j : Fin m ↦ lam (i₀.succAbove j)) (fun _ ↦ hlam _) := by
  rw [hH, Fin.sum_univ_succAbove
    (fun k : Fin (m + 1) ↦ c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) i₀,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (TauCeti.reproducingKernel_mem_modelSpace (fun j : Fin m ↦ lam (i₀.succAbove j)) _ j)

/-- **Residue recovery via Takenaka–Malmquist projection**: when `lam` is injective, the last TM
vector `ψ := takenakaMalmquistFin (Fin.snoc lam' (lam i₀)) _ (Fin.last m)` vanishes at every
remaining pole `lam' j`, does not vanish at `lam i₀`, and recovers `c i₀` from `⟪ψ, H⟫_ℂ`. -/
theorem residue_recovery_via_tm {m : ℕ} (lam : Fin (m + 1) → ℂ)
    (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    (c : Fin (m + 1) → ℂ) (i₀ : Fin (m + 1)) {H : TauCeti.HardySpace}
    (hH : H = ∑ k : Fin (m + 1), c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) :
    let lam' : Fin m → ℂ := fun j ↦ lam (i₀.succAbove j)
    let σ : Fin (m + 1) → ℂ := Fin.snoc lam' (lam i₀)
    let hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1 :=
      Fin.lastCases (by simpa [σ] using hlam i₀)
        (fun j ↦ by simpa [σ, lam'] using hlam (i₀.succAbove j))
    let ψ : TauCeti.HardySpace := TauCeti.takenakaMalmquistFin σ hσ (Fin.last m)
    ψ.diskFunction (lam i₀) ≠ 0 ∧ (∀ j : Fin m, ψ.diskFunction (lam' j) = 0) ∧
      ⟪ψ, H⟫_ℂ / starRingEnd ℂ (ψ.diskFunction (lam i₀)) = c i₀ := by
  intro lam' σ hσ ψ
  have hne_i₀ : ψ.diskFunction (lam i₀) ≠ 0 := by
    have hlast : σ (Fin.last m) = lam i₀ := by simp [σ]
    rw [← hlast]; refine TauCeti.takenakaMalmquistFin_diskFunction_ne_zero σ hσ fun j hj ↦ ?_
    rw [hlast, show j = Fin.castSucc ⟨j.1, hj⟩ from Fin.ext rfl]
    dsimp only [σ]; rw [Fin.snoc_castSucc]
    exact fun heq ↦ Fin.succAbove_ne i₀ ⟨j.1, hj⟩ (hlam_inj heq)
  have hvan : ∀ j : Fin m, ψ.diskFunction (lam' j) = 0 := fun j ↦ by
    rw [show lam' j = σ j.castSucc by simp [σ]]
    exact TauCeti.takenakaMalmquistFin_diskFunction_eq_zero_of_lt σ hσ (Fin.castSucc_lt_last j)
  have hinner : ⟪ψ, H⟫_ℂ = c i₀ * starRingEnd ℂ (ψ.diskFunction (lam i₀)) := by
    have hterm : ∀ (w : Metric.ball (0 : ℂ) 1) (α : ℂ),
        ⟪ψ, α • TauCeti.HardySpace.reproducingKernel w⟫_ℂ = α * starRingEnd ℂ (ψ.diskFunction w) :=
      fun w α ↦ by rw [show ⟪ψ, α • TauCeti.HardySpace.reproducingKernel w⟫_ℂ = α * ⟪ψ,
        TauCeti.HardySpace.reproducingKernel w⟫_ℂ by simp [inner_smul_right], ← inner_conj_symm,
        TauCeti.HardySpace.inner_reproducingKernel]
    rw [hH, Fin.sum_univ_succAbove
      (fun k : Fin (m + 1) ↦ c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) i₀,
      inner_add_right, inner_sum, hterm, Finset.sum_eq_zero fun j _ ↦ by
        rw [hterm]; change c (i₀.succAbove j) * starRingEnd ℂ (ψ.diskFunction (lam' j)) = 0
        rw [hvan j, map_zero, mul_zero], add_zero]
  refine ⟨hne_i₀, hvan, ?_⟩
  rw [hinner, mul_div_cancel_right₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hne_i₀)]

end RemarksAndDeflation

/-! ### 4. Joint Non-Vacuity Witness and Rate Discrepancy Counterexample -/

section Witnesses

private lemma twoPole_real_setup {q w₀ w₁ : ℝ} (hq : |q| < 1) (h0 : |w₀| < 1) (h1 : |w₁| < 1)
    (hne : w₀ ≠ w₁) (hgap : |(w₁ - q) / (1 - q * w₁)| < |(w₀ - q) / (1 - q * w₀)|) :
    let a : Fin 1 → ℂ := ![(q : ℂ)]; let lam : Fin 2 → ℂ := ![(w₀ : ℂ), (w₁ : ℂ)]
    (∀ j, a j ∈ Metric.ball (0 : ℂ) 1) ∧ (∀ k, lam k ∈ Metric.ball (0 : ℂ) 1) ∧
    Function.Injective lam ∧ IsGammaDominant (Complex.finiteBlaschkeProd a) lam 0 ∧
    bernRate a lam 0 = |(w₁ - q) / (1 - q * w₁)| / |(w₀ - q) / (1 - q * w₀)| ∧
    Complex.finiteBlaschkeProd a (lam 0) = (((w₀ - q) / (1 - q * w₀) : ℝ) : ℂ) ∧
    Complex.finiteBlaschkeProd a (lam 1) = (((w₁ - q) / (1 - q * w₁) : ℝ) : ℂ) := by
  intro a lam
  have hγ : ∀ w : ℝ, Complex.finiteBlaschkeProd a (w : ℂ) = (((w - q) / (1 - q * w) : ℝ) : ℂ) :=
    fun w ↦ by rw [Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one]; simp only [a,
      Matrix.cons_val_zero, Complex.blaschkeFactor_def, Complex.conj_ofReal]; push_cast; ring
  have hγ0 := hγ w₀; have hγ1 := hγ w₁
  have hn0 : ‖Complex.finiteBlaschkeProd a (lam 0)‖ = |(w₀ - q) / (1 - q * w₀)| := by
    rw [show lam 0 = (w₀ : ℂ) by rfl, hγ0, Complex.norm_real, Real.norm_eq_abs]
  have hn1 : ‖Complex.finiteBlaschkeProd a (lam 1)‖ = |(w₁ - q) / (1 - q * w₁)| := by
    rw [show lam 1 = (w₁ : ℂ) by rfl, hγ1, Complex.norm_real, Real.norm_eq_abs]
  have hinj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [lam] using hij) hne
    · exact absurd (by simpa [lam] using hij.symm) hne
    · rfl
  exact ⟨fun j ↦ by fin_cases j; simpa [a, Metric.mem_ball, dist_zero_right,
      Complex.norm_real] using hq,
    fun k ↦ by fin_cases k
               · simpa [lam, Metric.mem_ball, dist_zero_right, Complex.norm_real] using h0
               · simpa [lam, Metric.mem_ball, dist_zero_right, Complex.norm_real] using h1,
    hinj, fun k hk ↦ by have hk1 : k = 1 := by fin_cases k <;> simp_all
                        subst hk1; rwa [hn1, hn0],
    by rw [bernRate_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sup_singleton]
       push_cast; rw [hn1, hn0],
    hγ0, hγ1⟩

/-- Joint non-vacuity witness for `Papers.arxiv_2510_03510.gbern_rate` and
`Papers.arxiv_2510_03510.gbern_recover_dominant_pole`: with `p = 1`, `a = ![2/5]`, `lam = ![1/10,
1/2]`, `c = ![1, 1]`, `lam 0 = 1/10` is not classically
dominant yet is `B_a`-dominant with sharp rate `bernRate a lam 0 = 2/5 < 1`. -/
theorem gbern_two_pole_witness :
    let a : Fin 1 → ℂ := ![(2 / 5 : ℂ)]
    let lam : Fin 2 → ℂ := ![(1 / 10 : ℂ), (1 / 2 : ℂ)]
    let c : Fin 2 → ℂ := ![(1 : ℂ), (1 : ℂ)]
    ∃ (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1) (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1),
      Function.Injective lam ∧ c 0 ≠ 0 ∧ c 1 ≠ 0 ∧
      IsGammaDominant (Complex.finiteBlaschkeProd a) lam 0 ∧ ¬ IsDominant lam 0 ∧
      bernRate a lam 0 = 2 / 5 ∧ bernRate a lam 0 < 1 ∧
      let H := ∑ k : Fin 2, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩
      Tendsto (fun k ↦ bernMobiusInv (TauCeti.periodicSeq Nat.one_pos a) 0
          (bernRatio (TauCeti.periodicSeq Nat.one_pos a)
            (TauCeti.periodicSeq_mem_ball Nat.one_pos ha) H 0 1 k))
        atTop (𝓝 (1 / 10 : ℂ)) := by
  intro a lam c
  obtain ⟨ha, hlam, hinj, hdom, hrate, _, _⟩ := twoPole_real_setup
    (q := 2 / 5) (w₀ := 1 / 10) (w₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show ![((2 / 5 : ℝ) : ℂ)] = a by ext j; fin_cases j; norm_num [a]] at ha hdom hrate
  rw [show ![((1 / 10 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] = lam by
    ext k; fin_cases k <;> norm_num [lam]] at hlam hinj hdom hrate
  have hrate' : bernRate a lam 0 = 2 / 5 := by rw [hrate]; norm_num
  refine ⟨ha, hlam, hinj, by simp [c], by simp [c], hdom,
    fun hd ↦ by have hlt := hd 1 (by decide); simp [lam] at hlt; norm_num at hlt, hrate',
    by rw [hrate']; norm_num, gbern_recover_dominant_pole_of_two_le Nat.one_pos a ha (le_refl 2)
      lam hlam c 0 (by simp [c]) rfl hdom 0⟩

/-- Counterexample showing that the geometric decay rate in `gbern_rate` is `bernRate a lam i₀`
rather than `max_{k ≠ i₀} ‖lam k‖ / ‖lam i₀‖`: with `p = 1`, `a = ![-1/2]`,
`lam = ![1/2, 1/10]`, `c = ![1, 1]`, all generalized Bernoulli hypotheses hold, yet the error is
bounded below by `(20 / 161) * (5 / 7)^k`, so it is not `O((1/5)^k)`. -/
theorem gbern_rate_counterexample :
    let a : Fin 1 → ℂ := ![(-1 / 2 : ℂ)]
    let lam : Fin 2 → ℂ := ![(1 / 2 : ℂ), (1 / 10 : ℂ)]
    let c : Fin 2 → ℂ := ![(1 : ℂ), (1 : ℂ)]
    ∃ (ha : ∀ j, a j ∈ Metric.ball (0 : ℂ) 1) (hlam : ∀ k, lam k ∈ Metric.ball (0 : ℂ) 1),
      Function.Injective lam ∧ c 0 ≠ 0 ∧ c 1 ≠ 0 ∧
      IsGammaDominant (Complex.finiteBlaschkeProd a) lam 0 ∧
      bernRate a lam 0 = 5 / 7 ∧ ‖lam 1‖ / ‖lam 0‖ = 1 / 5 ∧
      let aPer := TauCeti.periodicSeq Nat.one_pos a
      let haPer := TauCeti.periodicSeq_mem_ball Nat.one_pos ha
      let H := ∑ k : Fin 2, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩
      ¬ ∃ C : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀,
        ‖bernRatio aPer haPer H 0 1 k -
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam 0)) /
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam 0))‖ ≤
          C * (‖lam 1‖ / ‖lam 0‖) ^ k := by
  intro a lam c
  obtain ⟨ha, hlam, hinj, hdom, hrate, hγ0, hγ1⟩ := twoPole_real_setup
    (q := -1 / 2) (w₀ := 1 / 2) (w₁ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have ha_eq : ![((-1 / 2 : ℝ) : ℂ)] = a := by ext j; fin_cases j; norm_num [a]
  have hlam_eq : ![((1 / 2 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)] = lam := by
    ext k; fin_cases k <;> norm_num [lam]
  rw [ha_eq] at ha hdom hrate hγ0 hγ1; rw [hlam_eq] at hlam hinj hdom hrate hγ0 hγ1
  have hrate' : bernRate a lam 0 = 5 / 7 := by rw [hrate]; norm_num
  have hγ0' : Complex.finiteBlaschkeProd a (lam 0) = ((4 / 5 : ℝ) : ℂ) := by rw [hγ0]; norm_num
  have hγ1' : Complex.finiteBlaschkeProd a (lam 1) = ((4 / 7 : ℝ) : ℂ) := by rw [hγ1]; norm_num
  have hbeta : ‖lam 1‖ / ‖lam 0‖ = 1 / 5 := by simp [lam]; norm_num
  refine ⟨ha, hlam, hinj, by simp [c], by simp [c], hdom, hrate', hbeta, ?_⟩
  intro aPer haPer H ⟨C, K₀, hCK⟩
  have haPer0 : aPer 0 = ((-1 / 2 : ℝ) : ℂ) := by
    dsimp only [aPer]; rw [TauCeti.periodicSeq_apply_lt Nat.one_pos a Nat.one_pos, ← ha_eq]; rfl
  have haPer1 : aPer (0 + 1) = ((-1 / 2 : ℝ) : ℂ) := by
    have h1 := TauCeti.periodicSeq_apply_add_mul Nat.one_pos a 0 1
    rw [one_mul] at h1; exact h1.trans haPer0
  let r₀ := Real.sqrt (1 - (-1 / 2 : ℝ) ^ 2)
  have hΦ0 : ∀ w : ℝ, |w| < 1 →
      starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (w : ℂ)) =
        ((r₀ / (1 + w / 2) : ℝ) : ℂ) := fun w hw ↦ by
    rw [TauCeti.diskFunction_takenakaMalmquistSeq _ _ 0 (by simpa [Complex.norm_real] using hw),
      Complex.finiteBlaschkeProd_apply, Fin.prod_univ_zero, one_mul, haPer0, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.conj_ofReal,
      show (1 : ℂ) - ((-1 / 2 : ℝ) : ℂ) * (w : ℂ) = ((1 + w / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div, Complex.conj_ofReal]
  have hlim_eq : starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 1).diskFunction (lam 0)) /
        starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq aPer haPer 0).diskFunction (lam 0)) =
      ((4 / 5 : ℝ) : ℂ) := by
    rw [← map_div₀, TauCeti.diskFunction_takenakaMalmquistSeq_succ_div aPer haPer 0 (hlam 0)
      (fun j ↦ Fin.elim0 j), haPer0, haPer1, div_self (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (by rw [Complex.norm_real]; norm_num)).ne',
      Real.sqrt_one, Complex.ofReal_one, one_mul, ← hlam_eq, Matrix.cons_val_zero,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.conj_ofReal]; norm_num
  have herr_lb : ∀ k : ℕ, (20 / 161 : ℝ) * (5 / 7 : ℝ) ^ k ≤
      ‖bernRatio aPer haPer H 0 1 k - ((4 / 5 : ℝ) : ℂ)‖ := fun k ↦ by
    have htm_r : ∀ m : ℕ, tmCoeff aPer haPer H m =
        ((((4 / 5 : ℝ) * (4 / 5 : ℝ) ^ m + (20 / 21 : ℝ) * (4 / 7 : ℝ) ^ m) * r₀ : ℝ) : ℂ) :=
      fun m ↦ by
        have hm := tmCoeff_periodic_add_mul Nat.one_pos a ha lam hlam c rfl 0 m
        simp only [zero_add, mul_one] at hm; change tmCoeff aPer haPer H m = _
        rw [hm, Fin.sum_univ_two, hγ0', hγ1', Complex.conj_ofReal, Complex.conj_ofReal,
          show lam 0 = ((1 / 2 : ℝ) : ℂ) by rw [← hlam_eq]; rfl,
          show lam 1 = ((1 / 10 : ℝ) : ℂ) by rw [← hlam_eq]; rfl,
          hΦ0 (1 / 2) (by norm_num), hΦ0 (1 / 10) (by norm_num)]
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; push_cast; ring
    let D := (4 / 5 : ℝ) * (4 / 5) ^ k + (20 / 21) * (4 / 7) ^ k
    let N := (4 / 5 : ℝ) * (4 / 5) ^ (k + 1) + (20 / 21) * (4 / 7) ^ (k + 1)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hrat_r : bernRatio aPer haPer H 0 1 k - ((4 / 5 : ℝ) : ℂ) =
        (((N / D - 4 / 5 : ℝ)) : ℂ) := by
      rw [bernRatio_def, zero_add, mul_one, htm_r (k + 1), htm_r k]
      change (((N * r₀ : ℝ) : ℂ) / ((D * r₀ : ℝ) : ℂ)) - ((4 / 5 : ℝ) : ℂ) = _
      rw [← Complex.ofReal_div, ← Complex.ofReal_sub,
        mul_div_mul_right _ _ (Real.sqrt_pos.mpr (by norm_num) : 0 < r₀).ne']
    rw [hrat_r, Complex.norm_real, Real.norm_eq_abs, show N / D - 4 / 5 =
        -((32 / 147 : ℝ) * (4 / 7 : ℝ) ^ k) / D by dsimp only [N, D]; field_simp [hD_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hD_pos, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) hD_pos (by
      dsimp only [D]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 7)
        (by norm_num : (4 / 7 : ℝ) ≤ 4 / 5) k] : D ≤ (184 / 105 : ℝ) * (4 / 5 : ℝ) ^ k)).trans_eq'
      (by rw [show (5 / 7 : ℝ) ^ k = (4 / 7 : ℝ) ^ k / (4 / 5 : ℝ) ^ k by rw [← div_pow]; norm_num]
          ring)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 25 / 7)).eventually_gt_atTop ((161 / 20 : ℝ) * C))
  let k := max K₀ K₁; have h1 := hbeta ▸ (herr_lb k).trans (hlim_eq ▸ hCK k (le_max_left _ _))
  have hmul := mul_lt_mul_of_pos_right (hK₁ k (le_max_right _ _))
    (by positivity : (0 : ℝ) < (1 / 5) ^ k)
  rw [← mul_pow, show (25 / 7 : ℝ) * (1 / 5 : ℝ) = 5 / 7 by norm_num] at hmul; linarith

end Witnesses

end Papers.arxiv_2510_03510
