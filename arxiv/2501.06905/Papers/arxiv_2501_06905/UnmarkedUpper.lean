module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_06905.Model
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Upper Bound for Unmarked Left-to-Right Maxima

Non-asymptotic and asymptotic upper bounds on the expected number of unmarked left-to-right maxima
$\mathbb{E}[\lambda_u(X)]$ and worst-case expectation $\max_{\bar X} \mathbb{E}[\lambda_u(X)]$
for the marked random permutation model (`arXiv:2501.06905v1`, Section 2).

## Main declarations

- `Papers.arxiv_2501_06905.card_perm_avoiding_div_factorial_le_exp`: uniform permutation avoiding
  bound showing that the proportion of permutations mapping `S₁` outside `S₂` is at most
  $\exp(-|S_1| |S_2| / |\beta|)$.
- `Papers.arxiv_2501_06905.expectedUnmarkedRecords_le`: explicit non-asymptotic upper bound
  $\mathbb{E}[\lambda_u(X)] \le 53 (1 - p) \sqrt{n / p}$ valid for all `1 ≤ n`, `0 < (p : ℝ)`,
  and `xbar : Equiv.Perm (Fin n)`.
- `Papers.arxiv_2501_06905.maxExpectedUnmarkedRecords_le`: uniform worst-case bound
  $\max_{\bar X} \mathbb{E}[\lambda_u(X)] \le 53 (1 - p) \sqrt{n / p}$.
- `Papers.arxiv_2501_06905.maxExpectedUnmarkedRecords_isBigO_of_eventually_ge`: asymptotic bound
  $O((1 - p_n) \sqrt{n / p_n})$ whenever $n p_n \ge c > 0$ eventually.
- `Papers.arxiv_2501_06905.theorem1_maxExpectedUnmarkedRecords_isBigO`: asymptotic upper bound
  $O((1 - p_n) \sqrt{n / p_n})$ under $n p_n \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2501.06905v1`), Section 2:
  - Theorem `\label{thm1}` (lines 90–93):
    `Papers.arxiv_2501_06905.expectedUnmarkedRecords_le`,
    `Papers.arxiv_2501_06905.maxExpectedUnmarkedRecords_le`,
    `Papers.arxiv_2501_06905.maxExpectedUnmarkedRecords_isBigO_of_eventually_ge`,
    `Papers.arxiv_2501_06905.theorem1_maxExpectedUnmarkedRecords_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open Asymptotics MeasureTheory ProbabilityTheory
open scoped Finset

section UniformAvoiding

private def avoidExtend {β : Type*} [DecidableEq β] (S₁ S₂ : Finset β)
    (f : {j : β // j ∈ S₁} ↪ {y : β // y ∉ S₂}) : β → β :=
  fun x ↦ if hx : x ∈ S₁ then (f ⟨x, hx⟩).1 else x

private lemma avoidExtend_injOn {β : Type*} [DecidableEq β] (S₁ S₂ : Finset β)
    (f : {j : β // j ∈ S₁} ↪ {y : β // y ∉ S₂}) :
    Set.InjOn (avoidExtend S₁ S₂ f) (S₁ : Set β) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hx₁' : x₁ ∈ S₁ := Finset.mem_coe.mp hx₁
  have hx₂' : x₂ ∈ S₁ := Finset.mem_coe.mp hx₂
  simp only [avoidExtend, hx₁', ↓reduceDIte, hx₂'] at heq
  exact congrArg Subtype.val (f.injective (Subtype.ext heq))

private lemma card_perm_avoiding {β : Type*} [Fintype β] [DecidableEq β] (S₁ S₂ : Finset β) :
    #(Finset.univ.filter fun τ : Equiv.Perm β ↦ ∀ j ∈ S₁, τ j ∉ S₂) =
      (Fintype.card β - #S₂).descFactorial #S₁ * (Fintype.card β - #S₁).factorial := by
  let Emb := {j : β // j ∈ S₁} ↪ {y : β // y ∉ S₂}
  let fiber : Emb → Finset (Equiv.Perm β) :=
    fun f ↦ Finset.univ.filter (fun τ ↦ ∀ j ∈ S₁, τ j = avoidExtend S₁ S₂ f j)
  have hbi :
      Finset.univ.filter (fun τ : Equiv.Perm β ↦ ∀ j ∈ S₁, τ j ∉ S₂) =
        Finset.univ.biUnion fiber := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    refine ⟨fun hτ ↦ ?_, fun ⟨f, hf⟩ j hj ↦ ?_⟩
    · refine ⟨⟨fun j ↦ ⟨τ j.1, hτ j.1 j.2⟩, fun j₁ j₂ heq ↦
        Subtype.ext (τ.injective (congrArg Subtype.val heq))⟩, fun j hj ↦ ?_⟩
      simp only [avoidExtend, hj, ↓reduceDIte]
      rfl
    · rw [hf j hj]
      simp only [avoidExtend, hj, ↓reduceDIte]
      exact (f ⟨j, hj⟩).2
  have hdisj : ((Finset.univ : Finset Emb) : Set Emb).PairwiseDisjoint fiber := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro τ h₁ h₂
    apply hne
    ext j
    have heq₁ := (Finset.mem_filter.mp h₁).2 j.1 j.2
    have heq₂ := (Finset.mem_filter.mp h₂).2 j.1 j.2
    simp only [avoidExtend, j.2, ↓reduceDIte] at heq₁ heq₂
    exact heq₁.symm.trans heq₂
  rw [hbi, Finset.card_biUnion (fun f₁ hf₁ f₂ hf₂ hne ↦ hdisj hf₁ hf₂ hne)]
  have hfib (f : Emb) : #(fiber f) = (Fintype.card β - #S₁).factorial := by
    simpa [fiber] using
      Equiv.Perm.card_filter_eqOn_finset S₁ (avoidExtend S₁ S₂ f) (avoidExtend_injOn S₁ S₂ f)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Fintype.card_embedding_eq]
  have hcard₁ : Fintype.card {j : β // j ∈ S₁} = #S₁ := by
    simp
  have hcard₂ : Fintype.card {y : β // y ∉ S₂} = Fintype.card β - #S₂ := by
    rw [Fintype.card_of_subtype S₂ᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl]
  rw [hcard₁, hcard₂]

/-- Uniform permutation avoiding bound: for any finite type `β` and subsets `S₁, S₂ : Finset β`,
the proportion of permutations `τ : Equiv.Perm β` mapping every `j ∈ S₁` outside `S₂` is at most
`Real.exp (-((#S₁ : ℝ) * (#S₂ : ℝ)) / (Fintype.card β : ℝ))`. -/
theorem card_perm_avoiding_div_factorial_le_exp {β : Type*} [Fintype β] [DecidableEq β]
    (S₁ S₂ : Finset β) :
    (#(Finset.univ.filter fun τ : Equiv.Perm β ↦ ∀ j ∈ S₁, τ j ∉ S₂) : ℝ) /
        ((Fintype.card β).factorial : ℝ) ≤
      Real.exp (-((#S₁ : ℝ) * (#S₂ : ℝ)) / (Fintype.card β : ℝ)) := by
  rw [card_perm_avoiding, Nat.cast_mul]
  set N := Fintype.card β
  have h₂le : #S₂ ≤ N := Finset.card_le_univ S₂
  by_cases hlt : N - #S₂ < #S₁
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_div]
    exact (Real.exp_pos _).le
  · have hle : #S₁ + #S₂ ≤ N := by omega
    have h₁le : #S₁ ≤ N := by omega
    have hfac : ((N - #S₁).factorial : ℝ) * (N.descFactorial #S₁ : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial h₁le
    have hfac_ne : ((N - #S₁).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hfac, mul_comm ((N - #S₂).descFactorial #S₁ : ℝ), mul_div_mul_left _ _ hfac_ne,
      Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    have hprod_le :
        (∏ i ∈ Finset.range #S₁, ((N - #S₂ - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) ≤
          ∏ _i ∈ Finset.range #S₁, Real.exp (-(#S₂ : ℝ) / (N : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
      have hi_lt : i < #S₁ := Finset.mem_range.mp hi
      have hNi_pos : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNi_le : ((N - i : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N i)
      have hsub : ((N - #S₂ - i : ℕ) : ℝ) = ((N - i : ℕ) : ℝ) - (#S₂ : ℝ) := by
        have hle_sub : #S₂ ≤ N - i := by omega
        have hle_N : i ≤ N := by omega
        rw [Nat.sub_right_comm, Nat.cast_sub hle_sub, Nat.cast_sub hle_N]
      rw [hsub, sub_div, div_self hNi_pos.ne']
      have hdiv_le : (#S₂ : ℝ) / (N : ℝ) ≤ (#S₂ : ℝ) / ((N - i : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNi_pos hNi_le
      calc
        1 - (#S₂ : ℝ) / ((N - i : ℕ) : ℝ) ≤ 1 - (#S₂ : ℝ) / (N : ℝ) := by linarith
        _ = -(#S₂ : ℝ) / (N : ℝ) + 1 := by ring
        _ ≤ Real.exp (-(#S₂ : ℝ) / (N : ℝ)) := Real.add_one_le_exp _
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    congr 1
    ring

private lemma uniformMeasure_real_avoiding_le_exp {β : Type*} [Fintype β] (S₁ S₂ : Finset β) :
    (@Equiv.Perm.uniformMeasure β ⊤).real {τ : Equiv.Perm β | ∀ j ∈ S₁, τ j ∉ S₂} ≤
      Real.exp (-((#S₁ : ℝ) * (#S₂ : ℝ)) / (Fintype.card β : ℝ)) := by
  classical
  let mPerm : MeasurableSpace (Equiv.Perm β) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm β) := ⟨fun _ ↦ trivial⟩
  rw [Equiv.Perm.uniformMeasure_real_setOf]
  exact card_perm_avoiding_div_factorial_le_exp S₁ S₂

end UniformAvoiding

section ElementaryAnalytic

private lemma one_sub_exp_neg_ge {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α / 2 ≤ 1 - Real.exp (-α) := by
  have hexp : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h1a : 0 < 1 + α := by linarith
  have hinv : Real.exp (-α) ≤ (1 + α)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1a hexp
  have hrat : (1 + α)⁻¹ ≤ 1 - α / 2 := by
    rw [inv_le_iff_one_le_mul₀ h1a]
    nlinarith
  linarith

private lemma sum_exp_neg_mul_le {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (n : ℕ) :
    ∑ k : Fin n, Real.exp (-α * (k : ℕ)) ≤ 2 / α := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.exp (-α * (j : ℝ))) n]
  have hpow : ∀ j : ℕ, Real.exp (-α * (j : ℝ)) = (Real.exp (-α)) ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul, mul_comm]
  simp_rw [hpow]
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0)
  rw [geom_sum_eq hr_lt.ne]
  have hnum : 1 - (Real.exp (-α)) ^ n ≤ 1 := by
    have hp_nn : 0 ≤ (Real.exp (-α)) ^ n := pow_nonneg (Real.exp_pos _).le n
    linarith
  have hden : α / 2 ≤ 1 - Real.exp (-α) := one_sub_exp_neg_ge h0.le h1
  have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
  calc
    ((Real.exp (-α)) ^ n - 1) / (Real.exp (-α) - 1) =
        (1 - (Real.exp (-α)) ^ n) / (1 - Real.exp (-α)) := by
      rw [← neg_div_neg_eq]; ring_nf
    _ ≤ 1 / (α / 2) := div_le_div₀ zero_le_one hnum (by positivity) hden
    _ = 2 / α := by ring

private lemma inv_le_sqrt_div {n : ℕ} {p : ℝ} (hp : 0 < p) (hnp : 1 ≤ (n : ℝ) * p) :
    1 / p ≤ Real.sqrt ((n : ℝ) / p) := by
  have hsq : (1 / p) ^ 2 ≤ (n : ℝ) / p := by
    rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hp 2) hp]
    nlinarith
  calc
    1 / p = Real.sqrt ((1 / p) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((n : ℝ) / p) := Real.sqrt_le_sqrt hsq

private lemma le_sqrt_div_of_mul_le {n : ℕ} {p : ℝ} (hp : 0 < p) (hnp : (n : ℝ) * p ≤ 1) :
    (n : ℝ) ≤ Real.sqrt ((n : ℝ) / p) := by
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) / p := by
    rw [le_div_iff₀ hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt ((n : ℝ) / p) := Real.sqrt_le_sqrt hsq

private lemma one_le_sqrt_div {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    1 ≤ Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  have hnp_ge : 1 ≤ (n : ℝ) / (p : ℝ) := by
    rw [one_le_div hp]
    exact le_trans p.2.2 (Nat.one_le_cast.mpr hn)
  simpa using Real.sqrt_le_sqrt hnp_ge

private lemma ceil_sqrt_div_le_two_mul {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    (Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ))) : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  have hR_ge := one_le_sqrt_div hn hp
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.sqrt ((n : ℝ) / (p : ℝ)))
  linarith

private lemma sum_exp_neg_div_eight_le {n : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    (1 - (p : ℝ)) * ∑ k : Fin n, Real.exp (-((p : ℝ) / 8) * (k : ℕ)) ≤
      16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hα0 : 0 < (p : ℝ) / 8 := by linarith
  have hα1 : (p : ℝ) / 8 ≤ 1 := by linarith [p.2.2]
  calc
    (1 - (p : ℝ)) * ∑ k : Fin n, Real.exp (-((p : ℝ) / 8) * (k : ℕ))
      ≤ (1 - (p : ℝ)) * (2 / ((p : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le hα0 hα1 n) h1p
    _ = (16 * (1 - (p : ℝ))) * (1 / (p : ℝ)) := by ring
    _ ≤ (16 * (1 - (p : ℝ))) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_le_sqrt_div hp hnp) (by linarith)
    _ = 16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by ring

end ElementaryAnalytic

section NonAsymptoticTheorem1

private lemma probReal_card_marked_gt_two_mul_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    (n : ℝ) * (markedPermMeasure n p).real
        {ω : MarkedPerm n | 2 * (p : ℝ) * n < (#ω.marked : ℝ)} ≤
      (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  let μ := markedPermMeasure n p
  let X : MarkedPerm n → ℝ := fun ω ↦ (#ω.marked : ℝ)
  have hlaw_nat : HasLaw (fun ω : MarkedPerm n ↦ #ω.marked) Bin(n, p) μ := by
    simpa [Finset.univ_inter, Fintype.card_fin] using
      hasLaw_card_inter_markedPermMeasure n p Finset.univ
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw : HasLaw X Bin(ℝ, n, p) μ := hcast.comp hlaw_nat
  have hmean : μ[X] = (p : ℝ) * n := integral_of_hasLaw_binomial hlaw
  have hvar : Var[X; μ] = (p : ℝ) * (1 - (p : ℝ)) * n :=
    TauCeti.Probability.variance_of_hasLaw_binomial hlaw
  have hmemLp : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 .of_finite
  have hc_pos : 0 < (p : ℝ) * n := by positivity
  have hsub :
      {ω : MarkedPerm n | 2 * (p : ℝ) * n < X ω} ⊆
        {ω : MarkedPerm n | (p : ℝ) * n ≤ |X ω - μ[X]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmean]
    have hgt : (p : ℝ) * n < X ω - (p : ℝ) * n := by linarith
    exact hgt.le.trans (le_abs_self _)
  have hcheb : μ {ω : MarkedPerm n | (p : ℝ) * n ≤ |X ω - μ[X]|} ≤
      ENNReal.ofReal (Var[X; μ] / ((p : ℝ) * n) ^ 2) :=
    meas_ge_le_variance_div_sq hmemLp hc_pos
  have hprob : μ.real {ω : MarkedPerm n | 2 * (p : ℝ) * n < X ω} ≤
      (1 - (p : ℝ)) / ((p : ℝ) * n) := by
    calc
      μ.real {ω : MarkedPerm n | 2 * (p : ℝ) * n < X ω}
        ≤ μ.real {ω : MarkedPerm n | (p : ℝ) * n ≤ |X ω - μ[X]|} := measureReal_mono hsub
      _ = (μ {ω : MarkedPerm n | (p : ℝ) * n ≤ |X ω - μ[X]|}).toReal := measureReal_def _ _
      _ ≤ (ENNReal.ofReal (Var[X; μ] / ((p : ℝ) * n) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = Var[X; μ] / ((p : ℝ) * n) ^ 2 := by
          rw [ENNReal.toReal_ofReal]
          exact div_nonneg (variance_nonneg _ _) (sq_nonneg _)
      _ = (1 - (p : ℝ)) / ((p : ℝ) * n) := by
          rw [hvar]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
          field_simp [hn_ne, hp_ne]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc
    (n : ℝ) * μ.real {ω : MarkedPerm n | 2 * (p : ℝ) * n < X ω}
      ≤ (n : ℝ) * ((1 - (p : ℝ)) / ((p : ℝ) * n)) :=
        mul_le_mul_of_nonneg_left hprob hn_pos.le
    _ = (1 - (p : ℝ)) * (1 / (p : ℝ)) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hn_ne]
    _ ≤ (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_le_sqrt_div hp hnp) (sub_nonneg.mpr p.2.2)

private lemma probReal_notMem_and_card_inter_le_half_exp {n : ℕ} (p : unitInterval) (k : Fin n)
    {T : Finset (Fin n)} (hkT : k ∉ T) :
    (markedPermMeasure n p).real
        {ω : MarkedPerm n | k ∉ ω.marked ∧
          (#(T ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (#T : ℕ)} ≤
      (1 - (p : ℝ)) * Real.exp (-(p : ℝ) * (#T : ℕ) / 8) := by
  let P : Finset (Fin n) → Prop :=
    fun M ↦ (#(T ∩ M) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (#T : ℕ)
  have hP : ∀ M : Finset (Fin n), P (M.erase k) ↔ P M := fun M ↦ by
    have hinter : T ∩ M.erase k = T ∩ M := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hiT, _, hiM⟩ ↦ ⟨hiT, hiM⟩,
        fun ⟨hiT, hiM⟩ ↦ ⟨hiT, fun heq ↦ hkT (heq ▸ hiT), hiM⟩⟩
    simp only [P, hinter]
  rw [probReal_notMem_and_of_dependsOn_erase p k P hP]
  have hlaw := hasLaw_card_inter_markedPermMeasure n p T
  have heq_set :
      {ω : MarkedPerm n | P ω.marked} =
        {ω : MarkedPerm n | (#(T ∩ ω.marked) : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (#T : ℕ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P]
    ring_nf
  have hmeas :
      MeasurableSet {m : ℕ | (m : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (#T : ℕ))} :=
    .of_discrete
  rw [heq_set, hlaw.measureReal_eq hmeas]
  have hchernoff := binomial_real_le_one_sub_mul_le_exp #T p (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_eq :
      Real.exp (-((p : ℝ) * (#T : ℕ)) * (1 / 2 : ℝ) ^ 2 / 2) =
        Real.exp (-(p : ℝ) * (#T : ℕ) / 8) := by
    congr 1; ring
  rw [hexp_eq] at hchernoff
  exact mul_le_mul_of_nonneg_left hchernoff (sub_nonneg.mpr p.2.2)

private lemma upperSet_card {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k : Fin n) :
    #(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u)) = n - 1 - (xbar k : ℕ) := by
  have himg :
      (Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u)).image xbar =
        Finset.Ioi (xbar k) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨xbar.symm v, by simpa using hv, by simp⟩⟩
  rw [← Finset.card_image_of_injective _ xbar.injective, himg, Fin.card_Ioi]

private lemma probReal_goodUnmarkedRecord_le {n : ℕ} (hn : 1 ≤ n)
    (xbar : Equiv.Perm (Fin n)) (p : unitInterval) (hp : 0 < (p : ℝ)) (k : Fin n)
    (hkL : Real.sqrt ((n : ℝ) / (p : ℝ)) ≤ (k : ℝ))
    (hukL : Real.sqrt ((n : ℝ) / (p : ℝ)) ≤ ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)) :
    (markedPermMeasure n p).real
        (unmarkedRecordEvent xbar k ∩
          {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
            (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
            (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) <
              (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ)}) ≤
      (1 - (p : ℝ)) * Real.exp (-(k : ℝ) / (8 * Real.sqrt ((n : ℝ) / (p : ℝ)))) := by
  let U : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u)
  let G : Set (MarkedPerm n) :=
    unmarkedRecordEvent xbar k ∩
      {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
        (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
        (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) < (#(U ∩ ω.marked) : ℝ)}
  let C : ℝ := Real.exp (-(k : ℝ) / (8 * Real.sqrt ((n : ℝ) / (p : ℝ))))
  have hC_nn : 0 ≤ C := (Real.exp_pos _).le
  have hfiber (M : Finset (Fin n)) :
      (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} ≤
        if k ∉ M then C else 0 := by
    split_ifs with hkM
    · have hempty : {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} = ∅ := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, G, Set.mem_inter_iff]
        rintro ⟨hrec, _⟩
        exact ((mem_unmarkedRecordEvent_iff_quad xbar k ⟨M, τ⟩).mp hrec).1 hkM
      rw [hempty, measureReal_empty]
    · by_cases hM_cond :
          (#M : ℝ) ≤ 2 * (p : ℝ) * n ∧
            (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ M) : ℝ) ∧
            (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) < (#(U ∩ M) : ℝ)
      · let S₁ : Finset {i : Fin n // i ∈ M} := Finset.univ.filter (fun j ↦ j.1 < k)
        let S₂ : Finset {i : Fin n // i ∈ M} := Finset.univ.filter (fun u ↦ xbar k < xbar u.1)
        have hS₁_card : #S₁ = #(Finset.Iio k ∩ M) := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_inter.mpr ⟨Finset.mem_Iio.mpr hj, j.2⟩
          · intro j₁ _ j₂ _ heq
            exact Subtype.ext heq
          · intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
            exact ⟨⟨i, hi2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mp hi1⟩, rfl⟩
        have hS₂_card : #S₂ = #(U ∩ M) := by
          refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
          · intro u hu
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, u.2⟩
          · intro u₁ _ u₂ _ heq
            exact Subtype.ext heq
          · intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
            exact ⟨⟨i, hi2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi1).2⟩, rfl⟩
        have hsub :
            {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} ⊆
              {τ : Equiv.Perm {i : Fin n // i ∈ M} | ∀ j ∈ S₁, τ j ∉ S₂} := by
          intro τ hτ j hj hmem
          obtain ⟨hrec, _⟩ := hτ
          have hperm := ((mem_unmarkedRecordEvent_iff_quad xbar k ⟨M, τ⟩).mp hrec).2.2
          have hj_lt : j.1 < k := (Finset.mem_filter.mp hj).2
          have hnot := hperm j.1 j.2 hj_lt
          have hx : xbar k < xbar (τ j).1 := (Finset.mem_filter.mp hmem).2
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        let mPerm : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ M}) := ⊤
        have hmono :
            (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
                {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} ≤
              (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
                {τ : Equiv.Perm {i : Fin n // i ∈ M} | ∀ j ∈ S₁, τ j ∉ S₂} :=
          measureReal_mono hsub
        refine hmono.trans ((uniformMeasure_real_avoiding_le_exp S₁ S₂).trans ?_)
        refine Real.exp_le_exp.mpr ?_
        rw [hS₁_card, hS₂_card, Fintype.card_coe]
        let R : ℝ := Real.sqrt ((n : ℝ) / (p : ℝ))
        have hR_ge : 1 ≤ R := one_le_sqrt_div hn hp
        have hR_pos : 0 < R := by linarith
        have hn_eq : (n : ℝ) = (p : ℝ) * R ^ 2 := by
          have hsq : R ^ 2 = (n : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
          rw [hsq]
          field_simp [hp.ne']
        have hM_pos : 0 < (#M : ℝ) := by
          have hS₁_le : #(Finset.Iio k ∩ M) ≤ #M := Finset.card_le_card Finset.inter_subset_right
          have hS₁_pos : 0 < (#(Finset.Iio k ∩ M) : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hR_pos hkL
            linarith [hM_cond.2.1, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hp) hk_pos]
          exact lt_of_lt_of_le hS₁_pos (Nat.cast_le.mpr hS₁_le)
        have hS₁_lb : (1 / 2 : ℝ) * (p : ℝ) * (k : ℝ) ≤ (#(Finset.Iio k ∩ M) : ℝ) :=
          hM_cond.2.1.le
        have hS₂_lb : (1 / 2 : ℝ) * (p : ℝ) * R ≤ (#(U ∩ M) : ℝ) := by
          have h1 : (1 / 2 : ℝ) * (p : ℝ) * R ≤
              (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hukL (by positivity)
          exact h1.trans hM_cond.2.2.le
        have hM_ub : (#M : ℝ) ≤ 2 * (p : ℝ) ^ 2 * R ^ 2 := by
          calc
            (#M : ℝ) ≤ 2 * (p : ℝ) * n := hM_cond.1
            _ = 2 * (p : ℝ) * ((p : ℝ) * R ^ 2) := by rw [hn_eq]
            _ = 2 * (p : ℝ) ^ 2 * R ^ 2 := by ring
        have hprod_lb :
            (1 / 4 : ℝ) * (p : ℝ) ^ 2 * (k : ℝ) * R ≤
              (#(Finset.Iio k ∩ M) : ℝ) * (#(U ∩ M) : ℝ) := by
          calc
            (1 / 4 : ℝ) * (p : ℝ) ^ 2 * (k : ℝ) * R
              = ((1 / 2 : ℝ) * (p : ℝ) * (k : ℝ)) * ((1 / 2 : ℝ) * (p : ℝ) * R) := by ring
            _ ≤ (#(Finset.Iio k ∩ M) : ℝ) * (#(U ∩ M) : ℝ) :=
                mul_le_mul hS₁_lb hS₂_lb
                  (mul_nonneg (mul_nonneg (by norm_num) p.2.1) hR_pos.le) (Nat.cast_nonneg _)
        have hdiv_ge :
            (k : ℝ) / (8 * R) ≤
              (#(Finset.Iio k ∩ M) : ℝ) * (#(U ∩ M) : ℝ) / (#M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hM_pos]
          calc
            (k : ℝ) * (#M : ℝ) ≤ (k : ℝ) * (2 * (p : ℝ) ^ 2 * R ^ 2) :=
              mul_le_mul_of_nonneg_left hM_ub (Nat.cast_nonneg _)
            _ = ((1 / 4 : ℝ) * (p : ℝ) ^ 2 * (k : ℝ) * R) * (8 * R) := by ring
            _ ≤ (#(Finset.Iio k ∩ M) : ℝ) * (#(U ∩ M) : ℝ) * (8 * R) :=
              mul_le_mul_of_nonneg_right hprod_lb (by positivity)
        rw [neg_div, neg_div]
        exact neg_le_neg hdiv_ge
      · have hempty : {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} = ∅ := by
          ext τ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, G, Set.mem_inter_iff]
          rintro ⟨_, hcond⟩
          exact hM_cond hcond
        rw [hempty, measureReal_empty]
        exact hC_nn
  calc
    (markedPermMeasure n p).real G
      = ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} | (⟨M, τ⟩ : MarkedPerm n) ∈ G} :=
        probReal_markedPermMeasure_eq_sum_uniformMeasure n p G
    _ ≤ ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (if k ∉ M then C else 0) := by
        refine Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left (hfiber M) ?_
        exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    _ = C * ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ {ω : MarkedPerm n | k ∉ ω.marked}} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        let mPerm : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ M}) := ⊤
        let mSing : MeasurableSingletonClass (Equiv.Perm {i : Fin n // i ∈ M}) :=
          ⟨fun _ ↦ trivial⟩
        split_ifs with hkM
        · have hempty :
              {τ : Equiv.Perm {i : Fin n // i ∈ M} |
                (⟨M, τ⟩ : MarkedPerm n) ∈ {ω : MarkedPerm n | k ∉ ω.marked}} = ∅ := by
            ext τ; simp [hkM]
          rw [hempty, measureReal_empty]
          ring
        · have huniv :
              {τ : Equiv.Perm {i : Fin n // i ∈ M} |
                (⟨M, τ⟩ : MarkedPerm n) ∈ {ω : MarkedPerm n | k ∉ ω.marked}} = Set.univ := by
            ext τ; simp [hkM]
          rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
          ring
    _ = C * (markedPermMeasure n p).real {ω : MarkedPerm n | k ∉ ω.marked} := by
        rw [← probReal_markedPermMeasure_eq_sum_uniformMeasure]
    _ = (1 - (p : ℝ)) * C := by
        rw [probReal_notMem_markedPermMeasure, mul_comm]

private lemma sum_smallPos_unmarkedRecord_le {n : ℕ} (hn : 1 ≤ n)
    (xbar : Equiv.Perm (Fin n)) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E_big : Set (MarkedPerm n)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ)))),
        (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤
      2 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  let R := Real.sqrt ((n : ℝ) / (p : ℝ))
  let L := Nat.ceil R
  let S_b := Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < L)
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hL_le : (L : ℝ) ≤ 2 * R := ceil_sqrt_div_le_two_mul hn hp
  have hcard_b : #S_b ≤ L := by
    have himg : S_b.image (Fin.val : Fin n → ℕ) ⊆ Finset.range L := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    calc
      #S_b = #(S_b.image (Fin.val : Fin n → ℕ)) :=
        (Finset.card_image_of_injective S_b Fin.val_injective).symm
      _ ≤ #(Finset.range L) := Finset.card_le_card himg
      _ = L := Finset.card_range L
  have hk_le (k : Fin n) :
      (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤ 1 - (p : ℝ) := by
    have hsub : unmarkedRecordEvent xbar k ∩ E_bigᶜ ⊆ {ω : MarkedPerm n | k ∉ ω.marked} :=
      fun ω hω ↦ ((mem_unmarkedRecordEvent_iff xbar k ω).mp hω.1).1
    exact (measureReal_mono hsub).trans (by rw [probReal_notMem_markedPermMeasure])
  calc
    ∑ k ∈ S_b, (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)
      ≤ ∑ _k ∈ S_b, (1 - (p : ℝ)) := Finset.sum_le_sum fun k _ ↦ hk_le k
    _ = (#S_b : ℝ) * (1 - (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (1 - (p : ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_b) h1p
    _ ≤ (2 * R) * (1 - (p : ℝ)) := mul_le_mul_of_nonneg_right hL_le h1p
    _ = 2 * (1 - (p : ℝ)) * R := by ring

private lemma sum_smallVal_unmarkedRecord_le {n : ℕ} (hn : 1 ≤ n)
    (xbar : Equiv.Perm (Fin n)) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E_big : Set (MarkedPerm n)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
          Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ))) ≤ (k : ℕ) ∧
            n - 1 - (xbar k : ℕ) < Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ)))),
        (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤
      2 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  let R := Real.sqrt ((n : ℝ) / (p : ℝ))
  let L := Nat.ceil R
  let S_c := Finset.univ.filter (fun k : Fin n ↦ L ≤ (k : ℕ) ∧ n - 1 - (xbar k : ℕ) < L)
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hL_le : (L : ℝ) ≤ 2 * R := ceil_sqrt_div_le_two_mul hn hp
  have hcard_c : #S_c ≤ L := by
    let revMap : Fin n → ℕ := fun k ↦ (Fin.rev (xbar k) : ℕ)
    have hinj : Function.Injective revMap :=
      Fin.val_injective.comp (Fin.rev_injective.comp xbar.injective)
    have himg : S_c.image revMap ⊆ Finset.range L := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      have hlt := (Finset.mem_filter.mp hk).2.2
      simp only [revMap, Fin.val_rev, Finset.mem_range]
      omega
    calc
      #S_c = #(S_c.image revMap) := (Finset.card_image_of_injective S_c hinj).symm
      _ ≤ #(Finset.range L) := Finset.card_le_card himg
      _ = L := Finset.card_range L
  have hk_le (k : Fin n) :
      (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤ 1 - (p : ℝ) := by
    have hsub : unmarkedRecordEvent xbar k ∩ E_bigᶜ ⊆ {ω : MarkedPerm n | k ∉ ω.marked} :=
      fun ω hω ↦ ((mem_unmarkedRecordEvent_iff xbar k ω).mp hω.1).1
    exact (measureReal_mono hsub).trans (by rw [probReal_notMem_markedPermMeasure])
  calc
    ∑ k ∈ S_c, (markedPermMeasure n p).real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)
      ≤ ∑ _k ∈ S_c, (1 - (p : ℝ)) := Finset.sum_le_sum fun k _ ↦ hk_le k
    _ = (#S_c : ℝ) * (1 - (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (1 - (p : ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_c) h1p
    _ ≤ (2 * R) * (1 - (p : ℝ)) := mul_le_mul_of_nonneg_right hL_le h1p
    _ = 2 * (1 - (p : ℝ)) * R := by ring

private lemma sum_lowerTail_left_le {n : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    ∑ k : Fin n, (markedPermMeasure n p).real
        {ω : MarkedPerm n | k ∉ ω.marked ∧
          (#(Finset.Iio k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ)} ≤
      16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  have hterm (k : Fin n) :
      (markedPermMeasure n p).real
          {ω : MarkedPerm n | k ∉ ω.marked ∧
            (#(Finset.Iio k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ)} ≤
        (1 - (p : ℝ)) * Real.exp (-((p : ℝ) / 8) * (k : ℕ)) := by
    have hkIio : k ∉ Finset.Iio k := by simp
    have h := probReal_notMem_and_card_inter_le_half_exp p k hkIio
    rw [Fin.card_Iio] at h
    refine h.trans_eq ?_
    congr 2
    ring
  calc
    ∑ k : Fin n, (markedPermMeasure n p).real
        {ω : MarkedPerm n | k ∉ ω.marked ∧
          (#(Finset.Iio k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ)}
      ≤ ∑ k : Fin n, (1 - (p : ℝ)) * Real.exp (-((p : ℝ) / 8) * (k : ℕ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 - (p : ℝ)) * ∑ k : Fin n, Real.exp (-((p : ℝ) / 8) * (k : ℕ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
        sum_exp_neg_div_eight_le hp hnp

private lemma sum_lowerTail_right_le {n : ℕ} (xbar : Equiv.Perm (Fin n)) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    ∑ k : Fin n, (markedPermMeasure n p).real
        {ω : MarkedPerm n | k ∉ ω.marked ∧
          (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ) ≤
            (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)} ≤
      16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  have hterm (k : Fin n) :
      (markedPermMeasure n p).real
          {ω : MarkedPerm n | k ∉ ω.marked ∧
            (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ) ≤
              (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)} ≤
        (1 - (p : ℝ)) * Real.exp (-((p : ℝ) / 8) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)) := by
    have hkU : k ∉ Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) := by simp
    have h := probReal_notMem_and_card_inter_le_half_exp p k hkU
    rw [upperSet_card xbar k] at h
    refine h.trans_eq ?_
    congr 2
    ring
  let bij : Fin n ≃ Fin n := xbar.trans Fin.revPerm
  have hbij :
      ∑ k : Fin n, Real.exp (-((p : ℝ) / 8) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)) =
        ∑ v : Fin n, Real.exp (-((p : ℝ) / 8) * (v : ℕ)) :=
    Fintype.sum_equiv bij _ _ fun k ↦ by
      simp only [bij, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
      congr 3
      omega
  calc
    ∑ k : Fin n, (markedPermMeasure n p).real
        {ω : MarkedPerm n | k ∉ ω.marked ∧
          (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ) ≤
            (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)}
      ≤ ∑ k : Fin n,
          (1 - (p : ℝ)) * Real.exp (-((p : ℝ) / 8) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 - (p : ℝ)) * ∑ v : Fin n, Real.exp (-((p : ℝ) / 8) * (v : ℕ)) := by
        rw [← Finset.mul_sum, hbij]
    _ ≤ 16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
        sum_exp_neg_div_eight_le hp hnp

private lemma sum_goodUnmarkedRecord_le {n : ℕ} (hn : 1 ≤ n) (xbar : Equiv.Perm (Fin n))
    {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
          Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ))) ≤ (k : ℕ) ∧
            Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ))) ≤ n - 1 - (xbar k : ℕ)),
        (markedPermMeasure n p).real
          (unmarkedRecordEvent xbar k ∩
            {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
              (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
              (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) <
                (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ)}) ≤
      16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  let R := Real.sqrt ((n : ℝ) / (p : ℝ))
  let S_rest := Finset.univ.filter (fun k : Fin n ↦
    Nat.ceil R ≤ (k : ℕ) ∧ Nat.ceil R ≤ n - 1 - (xbar k : ℕ))
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hR_ge : 1 ≤ R := one_le_sqrt_div hn hp
  have hβ0 : 0 < 1 / (8 * R) := by positivity
  have hβ1 : 1 / (8 * R) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hterm (k : Fin n) (hk : k ∈ S_rest) :
      (markedPermMeasure n p).real
          (unmarkedRecordEvent xbar k ∩
            {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
              (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
              (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) <
                (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ)}) ≤
        (1 - (p : ℝ)) * Real.exp (-(1 / (8 * R)) * (k : ℕ)) := by
    obtain ⟨hkL', hukL'⟩ := (Finset.mem_filter.mp hk).2
    have hkL : R ≤ (k : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr hkL')
    have hukL : R ≤ ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) :=
      (Nat.le_ceil R).trans (Nat.cast_le.mpr hukL')
    refine (probReal_goodUnmarkedRecord_le hn xbar p hp k hkL hukL).trans_eq ?_
    congr 2; ring
  calc
    ∑ k ∈ S_rest, (markedPermMeasure n p).real
        (unmarkedRecordEvent xbar k ∩
          {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
            (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
            (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) <
              (#(Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u) ∩ ω.marked) : ℝ)})
      ≤ ∑ k ∈ S_rest, (1 - (p : ℝ)) * Real.exp (-(1 / (8 * R)) * (k : ℕ)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k : Fin n, (1 - (p : ℝ)) * Real.exp (-(1 / (8 * R)) * (k : ℕ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg h1p (Real.exp_pos _).le
    _ = (1 - (p : ℝ)) * ∑ k : Fin n, Real.exp (-(1 / (8 * R)) * (k : ℕ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 - (p : ℝ)) * (2 / (1 / (8 * R))) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le hβ0 hβ1 n) h1p
    _ = 16 * (1 - (p : ℝ)) * R := by
        rw [div_div_eq_mul_div, div_one]
        ring

private lemma expectedUnmarkedRecords_le_of_one_le_mul {n : ℕ} (hn : 1 ≤ n)
    (xbar : Equiv.Perm (Fin n)) {p : unitInterval} (hp : 0 < (p : ℝ))
    (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    expectedUnmarkedRecords xbar p ≤ 53 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  let μ := markedPermMeasure n p
  let L : ℕ := Nat.ceil (Real.sqrt ((n : ℝ) / (p : ℝ)))
  let E_big : Set (MarkedPerm n) := {ω : MarkedPerm n | 2 * (p : ℝ) * n < (#ω.marked : ℝ)}
  have hsum_split :
      expectedUnmarkedRecords xbar p ≤
        (n : ℝ) * μ.real E_big +
          ∑ k : Fin n, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) := by
    rw [expectedUnmarkedRecords_eq_sum]
    have hk_split (k : Fin n) :
        μ.real (unmarkedRecordEvent xbar k) ≤
          μ.real E_big + μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) := by
      have hsub : unmarkedRecordEvent xbar k ⊆ E_big ∪ (unmarkedRecordEvent xbar k ∩ E_bigᶜ) := by
        intro ω hω
        by_cases hbig : ω ∈ E_big
        · exact Or.inl hbig
        · exact Or.inr ⟨hω, hbig⟩
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    calc
      ∑ k : Fin n, μ.real (unmarkedRecordEvent xbar k)
        ≤ ∑ k : Fin n, (μ.real E_big + μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)) :=
          Finset.sum_le_sum fun k _ ↦ hk_split k
      _ = (n : ℝ) * μ.real E_big +
            ∑ k : Fin n, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let S_b := Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < L)
  let S_c := Finset.univ.filter (fun k : Fin n ↦ L ≤ (k : ℕ) ∧ n - 1 - (xbar k : ℕ) < L)
  let S_rest := Finset.univ.filter (fun k : Fin n ↦ L ≤ (k : ℕ) ∧ L ≤ n - 1 - (xbar k : ℕ))
  have hsum_k_split :
      ∑ k : Fin n, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤
        (∑ k ∈ S_b, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)) +
          (∑ k ∈ S_c, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)) +
          (∑ k ∈ S_rest, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)) := by
    have hcov : (Finset.univ : Finset (Fin n)) = S_b ∪ (S_c ∪ S_rest) := by
      ext k
      simp only [S_b, S_c, S_rest, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hdj1 : Disjoint S_b (S_c ∪ S_rest) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_b, S_c, S_rest, Finset.mem_filter, Finset.mem_union] at hk1 hk2
      omega
    have hdj2 : Disjoint S_c S_rest := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_c, S_rest, Finset.mem_filter] at hk1 hk2
      omega
    rw [hcov, Finset.sum_union hdj1, Finset.sum_union hdj2, add_assoc]
  let U : Fin n → Finset (Fin n) := fun k ↦ Finset.univ.filter (fun u : Fin n ↦ xbar k < xbar u)
  let Ed : Fin n → Set (MarkedPerm n) := fun k ↦
    {ω : MarkedPerm n | k ∉ ω.marked ∧
      (#(Finset.Iio k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ)}
  let Ee : Fin n → Set (MarkedPerm n) := fun k ↦
    {ω : MarkedPerm n | k ∉ ω.marked ∧
      (#(U k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)}
  let Eg : Fin n → Set (MarkedPerm n) := fun k ↦
    unmarkedRecordEvent xbar k ∩
      {ω : MarkedPerm n | (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n ∧
        (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ) < (#(Finset.Iio k ∩ ω.marked) : ℝ) ∧
        (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ) < (#(U k ∩ ω.marked) : ℝ)}
  have hrest_pt (k : Fin n) :
      μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤
        μ.real (Ed k) + μ.real (Ee k) + μ.real (Eg k) := by
    have hsub : unmarkedRecordEvent xbar k ∩ E_bigᶜ ⊆ Ed k ∪ Ee k ∪ Eg k := by
      intro ω ⟨hrec, hnotbig⟩
      have hkM : k ∉ ω.marked := ((mem_unmarkedRecordEvent_iff xbar k ω).mp hrec).1
      have hle_big : (#ω.marked : ℝ) ≤ 2 * (p : ℝ) * n := by
        simpa [E_big] using hnotbig
      by_cases hd : (#(Finset.Iio k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * (k : ℕ)
      · exact Or.inl (Or.inl ⟨hkM, hd⟩)
      · by_cases he :
            (#(U k ∩ ω.marked) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) * ((n - 1 - (xbar k : ℕ) : ℕ) : ℝ)
        · exact Or.inl (Or.inr ⟨hkM, he⟩)
        · exact Or.inr ⟨hrec, hle_big, lt_of_not_ge hd, lt_of_not_ge he⟩
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hSrest_le :
      ∑ k ∈ S_rest, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ) ≤
        48 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
    calc
      ∑ k ∈ S_rest, μ.real (unmarkedRecordEvent xbar k ∩ E_bigᶜ)
        ≤ ∑ k ∈ S_rest, (μ.real (Ed k) + μ.real (Ee k) + μ.real (Eg k)) :=
          Finset.sum_le_sum fun k _ ↦ hrest_pt k
      _ = (∑ k ∈ S_rest, μ.real (Ed k)) + (∑ k ∈ S_rest, μ.real (Ee k)) +
            (∑ k ∈ S_rest, μ.real (Eg k)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (∑ k : Fin n, μ.real (Ed k)) + (∑ k : Fin n, μ.real (Ee k)) +
            (∑ k ∈ S_rest, μ.real (Eg k)) := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
          · exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      _ ≤ 16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) +
            16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) +
            16 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
          add_le_add
            (add_le_add (sum_lowerTail_left_le hp hnp) (sum_lowerTail_right_le xbar hp hnp))
            (sum_goodUnmarkedRecord_le hn xbar hp)
      _ = 48 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by ring
  have hEa := probReal_card_marked_gt_two_mul_le hn hp hnp
  have hEb := sum_smallPos_unmarkedRecord_le hn xbar p hp E_big
  have hEc := sum_smallVal_unmarkedRecord_le hn xbar p hp E_big
  linarith

/-- Non-asymptotic upper bound on expected unmarked left-to-right maxima: for every `n ≥ 1`,
`p ∈ (0, 1]`, and `xbar : Equiv.Perm (Fin n)`,
`expectedUnmarkedRecords xbar p ≤ 53 * (1 - p) * Real.sqrt (n / p)`. -/
theorem expectedUnmarkedRecords_le {n : ℕ} (hn : 1 ≤ n) (xbar : Equiv.Perm (Fin n))
    {p : unitInterval} (hp : 0 < (p : ℝ)) :
    expectedUnmarkedRecords xbar p ≤ 53 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
  by_cases hnp : 1 ≤ (n : ℝ) * (p : ℝ)
  · exact expectedUnmarkedRecords_le_of_one_le_mul hn xbar hp hnp
  · have hnp_le : (n : ℝ) * (p : ℝ) ≤ 1 := le_of_not_ge hnp
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hsum_le : expectedUnmarkedRecords xbar p ≤ (n : ℝ) * (1 - (p : ℝ)) := by
      rw [expectedUnmarkedRecords_eq_sum]
      calc
        ∑ k : Fin n, (markedPermMeasure n p).real (unmarkedRecordEvent xbar k)
          ≤ ∑ k : Fin n, (markedPermMeasure n p).real {ω : MarkedPerm n | k ∉ ω.marked} := by
            refine Finset.sum_le_sum fun k _ ↦ measureReal_mono fun ω hω ↦ ?_
            exact ((mem_unmarkedRecordEvent_iff xbar k ω).mp hω).1
        _ = (n : ℝ) * (1 - (p : ℝ)) := by
            simp [probReal_notMem_markedPermMeasure]
            ring
    have hsqrt_ge := le_sqrt_div_of_mul_le hp hnp_le
    have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) / (p : ℝ)) := Real.sqrt_nonneg _
    calc
      expectedUnmarkedRecords xbar p
        ≤ (n : ℝ) * (1 - (p : ℝ)) := hsum_le
      _ ≤ Real.sqrt ((n : ℝ) / (p : ℝ)) * (1 - (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_ge h1p
      _ = 1 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by ring
      _ ≤ 53 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) := by
          have h153 : (1 : ℝ) ≤ 53 := by norm_num
          nlinarith [mul_nonneg h1p hsqrt_nn]

/-- Non-asymptotic upper bound on worst-case expected unmarked left-to-right maxima: for every
`n ≥ 1` and `p ∈ (0, 1]`, `maxExpectedUnmarkedRecords n p ≤ 53 * (1 - p) * Real.sqrt (n / p)`. -/
theorem maxExpectedUnmarkedRecords_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    maxExpectedUnmarkedRecords n p ≤ 53 * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) :=
  maxExpectedUnmarkedRecords_le_of_forall fun xbar ↦ expectedUnmarkedRecords_le hn xbar hp

end NonAsymptoticTheorem1

section AsymptoticTheorem1

/-- Asymptotic upper bound on worst-case expected unmarked left-to-right maxima under
`c ≤ n * p n` eventually for some `c > 0`:
`maxExpectedUnmarkedRecords n (p n) =O[atTop] (fun n ↦ (1 - p n) * Real.sqrt (n / p n))`. -/
theorem maxExpectedUnmarkedRecords_isBigO_of_eventually_ge (p : ℕ → unitInterval)
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ n : ℕ in Filter.atTop, c ≤ (n : ℝ) * (p n : ℝ)) :
    (fun n ↦ maxExpectedUnmarkedRecords n (p n)) =O[Filter.atTop]
      (fun n ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) := by
  refine IsBigO.of_bound 53 ?_
  filter_upwards [hp, Filter.eventually_ge_atTop 1] with n hnp hn
  have hprod_pos : 0 < (n : ℝ) * (p n : ℝ) := lt_of_lt_of_le hc hnp
  have hp_pos : 0 < (p n : ℝ) := by
    rcases (p n).2.1.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    · exact hpos
  have hmax_nn : 0 ≤ maxExpectedUnmarkedRecords n (p n) := maxExpectedUnmarkedRecords_nonneg n (p n)
  have hrhs_nn : 0 ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr (p n).2.2) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hmax_nn, Real.norm_of_nonneg hrhs_nn, ← mul_assoc]
  exact maxExpectedUnmarkedRecords_le hn hp_pos

/-- Asymptotic upper bound on worst-case expected unmarked left-to-right maxima whenever
`n * p n → ∞`:
`maxExpectedUnmarkedRecords n (p n) =O[atTop] (fun n ↦ (1 - p n) * Real.sqrt (n / p n))`. -/
theorem theorem1_maxExpectedUnmarkedRecords_isBigO (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop) :
    (fun n ↦ maxExpectedUnmarkedRecords n (p n)) =O[Filter.atTop]
      (fun n ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
  maxExpectedUnmarkedRecords_isBigO_of_eventually_ge p zero_lt_one (hp.eventually_ge_atTop 1)

end AsymptoticTheorem1

end Papers.arxiv_2501_06905
