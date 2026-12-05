module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import «Papers».arxiv_2508_02432.InverseBijection
public import «Papers».arxiv_2508_02432.BackgroundStats
public import «Papers».arxiv_2508_02432.CyclicMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Normality on Cyclic Signed Permutations

This module formalizes Section 5 (`\label{sec:normal}`, `main.tex:1103-1136`) and Theorem 1.4
(`\label{thm:CLT}`, `main.tex:120-122`) of Kevin Liu, *Descent sets of cyclic permutations in types
B and D* (`arXiv:2508.02432`), under standard Lean axioms:

1. **Statistic difference bounds under $\Phi$**: For every $\pi \in \mathfrak{C}_{B, n + 1}$,
   $\mathrm{des}(\Phi(\pi)) \le \mathrm{des}(\pi) \le \mathrm{des}(\Phi(\pi)) + 1$ and
   $\mathrm{fmaj}(\Phi(\pi)) \le \mathrm{fmaj}(\pi) \le \mathrm{fmaj}(\Phi(\pi)) + 2n + 1$.
2. **Uniform pushforward along $\Phi$**: For $n \ge 1$, the pushforward along `Phi n` of the uniform
   probability measure on each of $\mathfrak{C}_{D, n + 1}$, $\overline{\mathfrak{C}_{D, n + 1}}$,
   and $\mathfrak{C}_{B, n + 1}$ coincides with the uniform probability measure on $B_n$.
3. **Theorem 5.1 (`\label{thm:CLTdes}`)**: Standardized asymptotic normality of `desStat` on
   $(\mathfrak{C}_{B, n})_{n \ge 1}$, $(\mathfrak{C}_{D, n})_{n \ge 1}$, and
   $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$ via Slutsky's theorem (`\eqref{eq:Xn_sum}`,
   `\eqref{eq:Xn_sum2}`).
4. **Theorem 5.2 (`\label{thm:CLTfmaj}`)**: Standardized asymptotic normality of `fmajStat` on
   $(\mathfrak{C}_{B, n})_{n \ge 1}$, $(\mathfrak{C}_{D, n})_{n \ge 1}$, and
   $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$ via Slutsky's theorem using the exact expectation
   $\mu_n = n^2 / 2$ on $B_n$.
5. **Theorem 1.4 (`\label{thm:CLT}`)**: Combined asymptotic normality theorem bundling all six
   standardized central limit theorems.

## Main declarations

- `Papers.«arxiv-2508.02432».desStat_Phi_le`,
  `Papers.«arxiv-2508.02432».desStat_le_desStat_Phi_add_one`,
  `Papers.«arxiv-2508.02432».fmajStat_Phi_le`,
  `Papers.«arxiv-2508.02432».fmajStat_le_fmajStat_Phi_add`: statistic comparison bounds under `Phi`.
- `Papers.«arxiv-2508.02432».map_uniformFinsetMeasure_cyclicTypeDPerms_Phi`,
  `Papers.«arxiv-2508.02432».map_uniformFinsetMeasure_cyclicTypeDComplPerms_Phi`,
  `Papers.«arxiv-2508.02432».map_uniformFinsetMeasure_cyclicSignedPerms_Phi`: uniform pushforward
  identities along `Phi n` ($n \ge 1$).
- `Papers.«arxiv-2508.02432».tendstoInDistribution_desStat_cyclicSignedPerms`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_desStat_cyclicTypeDPerms`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_desStat_cyclicTypeDComplPerms`,
  `Papers.«arxiv-2508.02432».thm_CLTdes`: Theorem 5.1 (`\label{thm:CLTdes}`).
- `Papers.«arxiv-2508.02432».tendstoInDistribution_fmajStat_cyclicSignedPerms`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_fmajStat_cyclicTypeDPerms`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_fmajStat_cyclicTypeDComplPerms`,
  `Papers.«arxiv-2508.02432».thm_CLTfmaj`: Theorem 5.2 (`\label{thm:CLTfmaj}`).
- `Papers.«arxiv-2508.02432».thm_CLT`: Theorem 1.4 (`\label{thm:CLT}`).

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 1, lines 120–122: Theorem 1.4 (`\label{thm:CLT}`).
  - Section 5 (`\label{sec:normal}`), lines 1103–1136: Theorem 5.1 (`\label{thm:CLTdes}`),
    equations `\eqref{eq:Xn_sum}` and `\eqref{eq:Xn_sum2}`, and Theorem 5.2 (`\label{thm:CLTfmaj}`).
  - See `README.md#formalization-notes` for formalization notes on Theorem 5.2.
-/

public section

namespace Papers.arxiv_2508_02432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Scoped Probability Measure Instances on Cyclic Families (`n : ℕ+`) -/

/-- For every $n \ge 1$, the uniform measure on $\mathfrak{C}_{B, n}$ is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformCyclicSignedPerms (n : ℕ+) :
    IsProbabilityMeasure (uniformFinsetMeasure (cyclicSignedPerms n)) :=
  isProbabilityMeasure_uniformFinsetMeasure (cyclicSignedPerms_nonempty n.pos)

/-- For every $n \ge 1$, the uniform measure on $\mathfrak{C}_{D, n}$ is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformCyclicTypeDPerms (n : ℕ+) :
    IsProbabilityMeasure (uniformFinsetMeasure (cyclicTypeDPerms n)) :=
  isProbabilityMeasure_uniformFinsetMeasure (cyclicTypeDPerms_nonempty n.pos)

/-- For every $n \ge 1$, the uniform measure on $\overline{\mathfrak{C}_{D, n}}$ is a probability
measure. -/
scoped instance instIsProbabilityMeasureUniformCyclicTypeDComplPerms (n : ℕ+) :
    IsProbabilityMeasure (uniformFinsetMeasure (cyclicTypeDComplPerms n)) :=
  isProbabilityMeasure_uniformFinsetMeasure (cyclicTypeDComplPerms_nonempty n.pos)

/-! ### Difference Bounds for `desStat` and `fmajStat` under `Phi` -/

section DifferenceBounds

private lemma descentSet_eq_insert_or_eq_Phi {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    (n ∈ descentSet τ ∧ descentSet τ = insert n (descentSet (Phi n τ)) ∧
        n ∉ descentSet (Phi n τ)) ∨
      (n ∉ descentSet τ ∧ descentSet τ = descentSet (Phi n τ)) := by
  have hnot : n ∉ descentSet (Phi n τ) :=
    fun h ↦ lt_irrefl n ((mem_descentSet_iff (Phi n τ) n).mp h).1
  by_cases hn : n ∈ descentSet τ
  · refine Or.inl ⟨hn, ?_, hnot⟩
    ext i
    rw [Finset.mem_insert, ← descentSet_Phi hτ, Finset.mem_inter, Finset.mem_range]
    constructor
    · intro hi
      have hlt : i < n + 1 := ((mem_descentSet_iff τ i).mp hi).1
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact Or.inl rfl
      · exact Or.inr ⟨hi, hlt'⟩
    · rintro (rfl | ⟨hi, _⟩)
      · exact hn
      · exact hi
  · refine Or.inr ⟨hn, ?_⟩
    ext i
    rw [← descentSet_Phi hτ, Finset.mem_inter, Finset.mem_range]
    refine ⟨fun hi ↦ ⟨hi, ?_⟩, fun h ↦ h.1⟩
    have hlt : i < n + 1 := ((mem_descentSet_iff τ i).mp hi).1
    have hne : i ≠ n := fun h ↦ hn (h ▸ hi)
    omega

/-- For $\pi \in \mathfrak{C}_{B, n + 1}$, `desStat (Phi n τ) ≤ desStat τ`. -/
theorem desStat_Phi_le {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    desStat (Phi n τ) ≤ desStat τ := by
  rcases descentSet_eq_insert_or_eq_Phi hτ with ⟨_, hdes, hnot⟩ | ⟨_, hdes⟩
  · rw [desStat_def τ, hdes, Finset.card_insert_of_notMem hnot, ← desStat_def]
    exact Nat.le_succ _
  · rw [desStat_def τ, hdes, ← desStat_def]

/-- For $\pi \in \mathfrak{C}_{B, n + 1}$, `desStat τ ≤ desStat (Phi n τ) + 1`. -/
theorem desStat_le_desStat_Phi_add_one {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    desStat τ ≤ desStat (Phi n τ) + 1 := by
  rcases descentSet_eq_insert_or_eq_Phi hτ with ⟨_, hdes, hnot⟩ | ⟨_, hdes⟩
  · rw [desStat_def τ, hdes, Finset.card_insert_of_notMem hnot, ← desStat_def]
  · rw [desStat_def τ, hdes, ← desStat_def]
    exact Nat.le_succ _

private lemma majStat_Phi_bounds {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    majStat (Phi n τ) ≤ majStat τ ∧ majStat τ ≤ majStat (Phi n τ) + n := by
  rcases descentSet_eq_insert_or_eq_Phi hτ with ⟨_, hdes, hnot⟩ | ⟨_, hdes⟩
  · rw [majStat_def τ, hdes, Finset.sum_insert hnot, ← majStat_def]
    omega
  · rw [majStat_def τ, hdes, ← majStat_def]
    omega

/-- For $\pi \in \mathfrak{C}_{B, n + 1}$, `fmajStat (Phi n τ) ≤ fmajStat τ`. -/
theorem fmajStat_Phi_le {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    fmajStat (Phi n τ) ≤ fmajStat τ := by
  have hmaj := (majStat_Phi_bounds hτ).1
  have hneg := negStat_Phi_sub_le hτ
  rw [fmajStat_def, fmajStat_def]
  omega

/-- For $\pi \in \mathfrak{C}_{B, n + 1}$, `fmajStat τ ≤ fmajStat (Phi n τ) + (2 * n + 1)`. -/
theorem fmajStat_le_fmajStat_Phi_add {n : ℕ} {τ : SignedPerm (n + 1)}
    (hτ : τ ∈ cyclicSignedPerms (n + 1)) :
    fmajStat τ ≤ fmajStat (Phi n τ) + (2 * n + 1) := by
  have hmaj := (majStat_Phi_bounds hτ).2
  have hneg := negStat_Phi_sub_le hτ
  rw [fmajStat_def, fmajStat_def]
  omega

end DifferenceBounds

/-! ### Uniform Measure Pushforward Identities along `Phi` -/

section UniformPushforward

/-- For $n \ge 1$, `Phi n` pushes the uniform probability measure on $\mathfrak{C}_{D, n + 1}$
forward to the uniform probability measure on $B_n$. -/
theorem map_uniformFinsetMeasure_cyclicTypeDPerms_Phi {n : ℕ} (hn : 1 ≤ n) :
    (uniformFinsetMeasure (cyclicTypeDPerms (n + 1))).map (Phi n) =
      uniformTypeMeasure (SignedPerm n) := by
  classical
  apply measure_eq_of_forall_real_singleton
  intro σ
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete,
    uniformTypeMeasure_real_singleton, card_cyclicTypeDPerms_succ, SignedPerm.card_eq]
  have hfilt : (cyclicTypeDPerms (n + 1)).filter (fun τ ↦ τ ∈ Phi n ⁻¹' {σ}) = {PsiD n σ} := by
    ext τ
    simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hτ, hEq⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨PsiD_mem_cyclicTypeDPerms hn σ, Phi_PsiD_eq hn σ⟩⟩
    rw [← PsiD_Phi_eq hn hτ, hEq]
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- For $n \ge 1$, `Phi n` pushes the uniform probability measure on
$\overline{\mathfrak{C}_{D, n + 1}}$ forward to the uniform probability measure on $B_n$. -/
theorem map_uniformFinsetMeasure_cyclicTypeDComplPerms_Phi {n : ℕ} (hn : 1 ≤ n) :
    (uniformFinsetMeasure (cyclicTypeDComplPerms (n + 1))).map (Phi n) =
      uniformTypeMeasure (SignedPerm n) := by
  classical
  apply measure_eq_of_forall_real_singleton
  intro σ
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete,
    uniformTypeMeasure_real_singleton, card_cyclicTypeDComplPerms_succ, SignedPerm.card_eq]
  have hfilt : (cyclicTypeDComplPerms (n + 1)).filter (fun τ ↦ τ ∈ Phi n ⁻¹' {σ}) =
      {PsiDCompl n σ} := by
    ext τ
    simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hτ, hEq⟩ ↦ ?_,
      fun hEq ↦ hEq ▸ ⟨PsiDCompl_mem_cyclicTypeDComplPerms hn σ, Phi_PsiDCompl_eq hn σ⟩⟩
    rw [← PsiDCompl_Phi_eq hn hτ, hEq]
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- For $n \ge 1$, `Phi n` is 2-to-1 from $\mathfrak{C}_{B, n + 1}$ onto $B_n$ and pushes the
uniform probability measure on $\mathfrak{C}_{B, n + 1}$ forward to the uniform probability measure
on $B_n$. -/
theorem map_uniformFinsetMeasure_cyclicSignedPerms_Phi {n : ℕ} (hn : 1 ≤ n) :
    (uniformFinsetMeasure (cyclicSignedPerms (n + 1))).map (Phi n) =
      uniformTypeMeasure (SignedPerm n) := by
  classical
  apply measure_eq_of_forall_real_singleton
  intro σ
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete,
    uniformTypeMeasure_real_singleton, card_cyclicSignedPerms_succ, SignedPerm.card_eq]
  have hne : PsiD n σ ≠ PsiDCompl n σ := fun hEq ↦ by
    have hD := (mem_cyclicTypeDPerms_iff _).mp (PsiD_mem_cyclicTypeDPerms hn σ)
    have hDc := (mem_cyclicTypeDComplPerms_iff _).mp (PsiDCompl_mem_cyclicTypeDComplPerms hn σ)
    exact hDc.2 (hEq ▸ hD.2)
  have hfilt : (cyclicSignedPerms (n + 1)).filter (fun τ ↦ τ ∈ Phi n ⁻¹' {σ}) =
      {PsiD n σ, PsiDCompl n σ} := by
    ext τ
    simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hτ, hEq⟩
      have hcyc := (mem_cyclicSignedPerms_iff τ).mp hτ
      by_cases hD : τ ∈ SignedPerm.typeDSubgroup (n + 1)
      · left
        have hτD : τ ∈ cyclicTypeDPerms (n + 1) := (mem_cyclicTypeDPerms_iff τ).mpr ⟨hcyc, hD⟩
        rw [← PsiD_Phi_eq hn hτD, hEq]
      · right
        have hτDc : τ ∈ cyclicTypeDComplPerms (n + 1) :=
          (mem_cyclicTypeDComplPerms_iff τ).mpr ⟨hcyc, hD⟩
        rw [← PsiDCompl_Phi_eq hn hτDc, hEq]
    · rintro (rfl | rfl)
      · exact ⟨(mem_cyclicSignedPerms_iff _).mpr
          ((mem_cyclicTypeDPerms_iff _).mp (PsiD_mem_cyclicTypeDPerms hn σ)).1, Phi_PsiD_eq hn σ⟩
      · exact ⟨(mem_cyclicSignedPerms_iff _).mpr
          ((mem_cyclicTypeDComplPerms_iff _).mp (PsiDCompl_mem_cyclicTypeDComplPerms hn σ)).1,
          Phi_PsiDCompl_eq hn σ⟩
  rw [hfilt, Finset.card_pair hne, pow_succ', mul_assoc, Nat.cast_mul, Nat.cast_ofNat,
    div_mul_eq_div_div, div_self (by norm_num)]

end UniformPushforward

/-! ### Slutsky Transfer Helpers and Deterministic Asymptotic Limits -/

section SlutskyHelpers

/-- Convergence in probability to `0` on `uniformFinsetMeasure (S n)` from an eventual uniform
bound on `S n`. -/
private lemma tendstoInProb_zero_of_eventually_mem_abs_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    (S : (n : ℕ) → Finset (Ω n)) {Y : (n : ℕ) → Ω n → ℝ} {b : ℕ → ℝ}
    (hb_le : ∀ᶠ n in atTop, ∀ ω ∈ S n, |Y n ω| ≤ b n) (hb_zero : Tendsto b atTop (𝓝 0)) :
    TendstoInProb (fun n ↦ uniformFinsetMeasure (S n)) Y (fun _ _ ↦ 0) := by
  rw [tendstoInProb_iff]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb_le, hb_zero.eventually (gt_mem_nhds hε)] with n hle hlt
  classical
  rw [uniformFinsetMeasure_real_apply (S n) MeasurableSet.of_discrete]
  have hempty : (S n).filter (fun ω ↦ ω ∈ {ω | ε < |Y n ω - 0|}) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ω hω
    obtain ⟨hωS, hωgt⟩ := Finset.mem_filter.mp hω
    simp only [Set.mem_ofPred_eq, sub_zero] at hωgt
    exact not_lt_of_ge ((hle ω hωS).trans hlt.le) hωgt
  rw [hempty]
  simp

/-- Transport `TendstoInDistribution` along `Phi n` when `uniformFinsetMeasure (S (n + 1))`
pushes forward to `uniformTypeMeasure (SignedPerm n)` for all `n ≥ 1`. -/
private lemma tendstoInDistribution_comp_Phi
    {S : (n : ℕ) → Finset (SignedPerm n)}
    (hS_nonempty : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hS_map : ∀ n, 1 ≤ n →
      (uniformFinsetMeasure (S (n + 1))).map (Phi n) = uniformTypeMeasure (SignedPerm n))
    {f : (n : ℕ) → SignedPerm n → ℝ}
    (hf : TendstoInDistribution f atTop (id : ℝ → ℝ)
      (fun n ↦ uniformTypeMeasure (SignedPerm n)) (gaussianReal 0 1)) :
    have : ∀ n : ℕ, IsProbabilityMeasure (uniformFinsetMeasure (S (n + 1))) :=
      fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS_nonempty (n + 1) (Nat.succ_pos n))
    TendstoInDistribution (fun n τ ↦ f n (Phi n τ)) atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (S (n + 1))) (gaussianReal 0 1) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (uniformFinsetMeasure (S (n + 1))) :=
    fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS_nonempty (n + 1) (Nat.succ_pos n))
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hf.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  rw [← hS_map n hn, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Bridge a `TendstoInDistribution` statement indexed by `n ↦ n + 1` over `ℕ` to the same sequence
indexed directly by `n : ℕ+`. -/
private lemma tendstoInDistribution_pnat_of_succ
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n : ℕ, IsProbabilityMeasure (P (n + 1))]
    [∀ n : ℕ+, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun n : ℕ ↦ X (n + 1)) atTop Z
      (fun n : ℕ ↦ P (n + 1)) P') :
    TendstoInDistribution (fun n : ℕ+ ↦ X n) atTop Z (fun n : ℕ+ ↦ P n) P' := by
  refine ⟨fun n ↦ ?_, h.aemeasurable_limit, ?_⟩
  · rcases n with ⟨_ | m, hm⟩
    · exact absurd hm (lt_irrefl 0)
    · exact h.forall_aemeasurable m
  · have hpred : Tendsto (fun n : ℕ+ ↦ (n : ℕ) - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
          change b + 1 ≤ (n : ℕ) at hn
          omega⟩
    refine (h.tendsto.comp hpred).congr fun n ↦ ?_
    rcases n with ⟨_ | m, hm⟩
    · exact absurd hm (lt_irrefl 0)
    · rfl

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 0 ^ 2, fun x hx ↦
    (le_max_left M 0).trans (by
      rw [← Real.sqrt_sq (le_max_right M 0)]
      exact Real.sqrt_le_sqrt hx)⟩

private lemma tendsto_inv_sqrt_des_std :
    Tendsto (fun n : ℕ ↦ 1 / √((((n + 1 : ℕ) : ℝ) + 1) / 12)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) / 12) atTop atTop := by
    have hadd : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / 12) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    exact hadd.congr fun n ↦ by push_cast; ring
  exact (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hlin)).congr fun n ↦ by
    simp [Function.comp_apply, one_div]

private lemma tendsto_des_std_ratio :
    Tendsto (fun n : ℕ ↦ √(((n : ℝ) + 1) / 12) / √((((n + 1 : ℕ) : ℝ) + 1) / 12))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr
      fun n ↦ by simp [Function.comp_apply, one_div]
  have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hsqrt : Tendsto (fun n : ℕ ↦ √(1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hsub
    rw [Real.sqrt_one] at h
    exact h
  refine hsqrt.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  push_cast
  have hden : (n : ℝ) + 1 + 1 ≠ 0 := by linarith
  have hden2 : (n : ℝ) + 2 ≠ 0 := by linarith
  field_simp [hden, hden2]
  ring

private noncomputable def fmajVar (n : ℕ) : ℝ :=
  (4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - (n : ℝ)) / 36

private lemma fmajVar_ge_cube {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 / 9 ≤ fmajVar n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  dsimp only [fmajVar]
  nlinarith

private lemma fmajVar_pos {n : ℕ} (hn : 1 ≤ n) : 0 < fmajVar n :=
  lt_of_lt_of_le (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity) (fmajVar_ge_cube hn)

private lemma tendsto_fmaj_err_bound :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / √(fmajVar (n + 1))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ 9 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
      tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h := (tendsto_inv_atTop_zero.comp hsqrt).const_mul (9 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by simp [Function.comp_apply, div_eq_mul_inv]
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (by positivity) (Real.sqrt_nonneg _))
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_) hdom
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlo : ((n + 1 : ℕ) : ℝ) ^ 3 / 9 ≤ fmajVar (n + 1) := fmajVar_ge_cube (Nat.succ_pos n)
  have hsqrt_lo : ((n : ℝ) + 1) * √((n : ℝ) + 1) / 3 ≤ √(fmajVar (n + 1)) := by
    have hcube : (((n : ℝ) + 1) * √((n : ℝ) + 1) / 3) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 3 / 9 := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
      push_cast; ring
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * √((n : ℝ) + 1) / 3), hcube]
    exact Real.sqrt_le_sqrt hlo
  have hnum : 2 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * √((n : ℝ) + 1) / 3 := by positivity
  calc (2 * (n : ℝ) + 1) / √(fmajVar (n + 1))
      ≤ (3 * ((n : ℝ) + 1)) / (((n : ℝ) + 1) * √((n : ℝ) + 1) / 3) :=
        div_le_div₀ (by positivity) hnum hden_pos hsqrt_lo
    _ = 9 / √((n : ℝ) + 1) := by
        have hs : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
        field_simp [h1.ne', hs]
        ring

private lemma tendsto_fmaj_std_ratio :
    Tendsto (fun n : ℕ ↦ √(fmajVar n) / √(fmajVar (n + 1))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hinv3 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using hinv.pow 3
  have hnum_lim : Tendsto (fun n : ℕ ↦ (4 + 6 * (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2) / 36)
      atTop (𝓝 (4 / 36 : ℝ)) := by
    have h1 := (((tendsto_const_nhds (x := (4 : ℝ))).add (hinv.const_mul 6)).sub hinv2).div_const
      (36 : ℝ)
    simpa using h1
  have hden_lim : Tendsto
      (fun n : ℕ ↦ (4 + 18 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 + 9 * ((n : ℝ)⁻¹) ^ 3) / 36)
      atTop (𝓝 (4 / 36 : ℝ)) := by
    have h1 := (((((tendsto_const_nhds (x := (4 : ℝ))).add (hinv.const_mul 18)).add
      (hinv2.const_mul 23)).add (hinv3.const_mul 9))).div_const (36 : ℝ)
    simpa using h1
  have hratio : Tendsto
      (fun n : ℕ ↦ ((4 + 6 * (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2) / 36) /
        ((4 + 18 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 + 9 * ((n : ℝ)⁻¹) ^ 3) / 36))
      atTop (𝓝 1) := by
    have h := hnum_lim.div hden_lim (by norm_num)
    rw [div_self (by norm_num : (4 / 36 : ℝ) ≠ 0)] at h
    exact h
  have hsqrt : Tendsto
      (fun n : ℕ ↦ √(((4 + 6 * (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2) / 36) /
        ((4 + 18 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 + 9 * ((n : ℝ)⁻¹) ^ 3) / 36)))
      atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at h
    exact h
  refine hsqrt.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvn_nn : 0 ≤ fmajVar n := (fmajVar_pos hn).le
  rw [← Real.sqrt_div hvn_nn]
  congr 1
  dsimp only [fmajVar]
  push_cast
  have hden_pos : (0 : ℝ) < 4 * ((n : ℝ) + 1) ^ 3 + 6 * ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) := by
    have hpos := fmajVar_pos (Nat.succ_pos n)
    dsimp only [fmajVar] at hpos
    push_cast at hpos
    linarith
  have hden2_pos :
      (0 : ℝ) < 4 + 18 * (n : ℝ)⁻¹ + 23 * ((n : ℝ)⁻¹) ^ 2 + 9 * ((n : ℝ)⁻¹) ^ 3 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hn_pos.ne']
  ring

end SlutskyHelpers

/-! ### Theorem 5.1 (`\label{thm:CLTdes}`): Asymptotic Normality of `desStat` -/

section TheoremCLTdes

/-- Unified Section 5 Slutsky proof for `desStat` on any sequence of cyclic families
`S : (n : ℕ) → Finset (SignedPerm n)` sharing the pushforward law and $n \ge 5$ moments of $B_n$. -/
private lemma tendstoInDistribution_desStat_cyclic_family
    {S : (n : ℕ) → Finset (SignedPerm n)}
    (hS_nonempty : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hS_sub : ∀ n, 1 ≤ n → S (n + 1) ⊆ cyclicSignedPerms (n + 1))
    (hS_map : ∀ n, 1 ≤ n →
      (uniformFinsetMeasure (S (n + 1))).map (Phi n) = uniformTypeMeasure (SignedPerm n))
    (hS_moments : ∀ n, 5 ≤ n →
      ∫ τ, (desStat τ : ℝ) ∂(uniformFinsetMeasure (S n)) =
          ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
        variance (fun τ ↦ (desStat τ : ℝ)) (uniformFinsetMeasure (S n)) =
          variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)))
    [∀ n : ℕ+, IsProbabilityMeasure (uniformFinsetMeasure (S n))] :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((desStat τ : ℝ) - ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (S n))) /
          √(variance (fun ρ ↦ (desStat ρ : ℝ)) (uniformFinsetMeasure (S n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (S n)) (gaussianReal 0 1) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (uniformFinsetMeasure (S (n + 1))) :=
    fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS_nonempty (n + 1) (Nat.succ_pos n))
  refine tendstoInDistribution_pnat_of_succ
    (P := fun n ↦ uniformFinsetMeasure (S n))
    (X := fun n τ ↦ ((desStat τ : ℝ) - ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (S n))) /
      √(variance (fun ρ ↦ (desStat ρ : ℝ)) (uniformFinsetMeasure (S n)))) ?_
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  let σ : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) / 12)
  let A : (n : ℕ) → SignedPerm (n + 1) → ℝ := fun n τ ↦
    ((desStat τ : ℝ) - (desStat (Phi n τ) : ℝ)) / σ (n + 1)
  let B : (n : ℕ) → SignedPerm (n + 1) → ℝ := fun n τ ↦
    ((desStat (Phi n τ) : ℝ) - μ n) / σ n
  let s : ℕ → ℝ := fun n ↦ σ n / σ (n + 1)
  let c : ℕ → ℝ := fun n ↦ (μ n - μ (n + 1)) / σ (n + 1)
  have hW_eq : ∀ᶠ n in atTop, ∀ τ : SignedPerm (n + 1),
      ((desStat τ : ℝ) - ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (S (n + 1)))) /
          √(variance (fun ρ ↦ (desStat ρ : ℝ)) (uniformFinsetMeasure (S (n + 1)))) =
        A n τ + B n τ * s n + c n := by
    filter_upwards [eventually_ge_atTop 4] with n hn τ
    obtain ⟨hmean, hvar⟩ := hS_moments (n + 1) (by omega)
    rw [hmean, hvar, mean_desStat_signedPerm (by omega), variance_desStat_signedPerm (by omega)]
    dsimp only [A, B, s, c, μ, σ]
    have hσn : √(((n : ℝ) + 1) / 12) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hσn1 : √((((n + 1 : ℕ) : ℝ) + 1) / 12) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hσn, hσn1]
    ring
  have hA : TendstoInProb (fun n ↦ uniformFinsetMeasure (S (n + 1))) A (fun _ _ ↦ 0) := by
    refine tendstoInProb_zero_of_eventually_mem_abs_le (fun n ↦ S (n + 1))
      (b := fun n ↦ 1 / σ (n + 1)) ?_ tendsto_inv_sqrt_des_std
    filter_upwards [eventually_ge_atTop 1] with n hn τ hτ
    have hcyc : τ ∈ cyclicSignedPerms (n + 1) := hS_sub n hn hτ
    have hlo : (desStat (Phi n τ) : ℝ) ≤ (desStat τ : ℝ) :=
      Nat.cast_le.mpr (desStat_Phi_le hcyc)
    have hhi : (desStat τ : ℝ) ≤ (desStat (Phi n τ) : ℝ) + 1 := by
      exact_mod_cast desStat_le_desStat_Phi_add_one hcyc
    have hσ_pos : 0 < σ (n + 1) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [A]
    rw [abs_div, abs_of_pos hσ_pos, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact div_le_div_of_nonneg_right (by linarith) hσ_pos.le
  have hB : TendstoInDistribution B atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (S (n + 1))) (gaussianReal 0 1) :=
    tendstoInDistribution_comp_Phi hS_nonempty hS_map tendstoInDistribution_desStat_signedPerm
  have hc : Tendsto c atTop (𝓝 0) := by
    have hlim := tendsto_inv_sqrt_des_std.const_mul (-1 / 2 : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [c, μ, σ]
    push_cast
    ring
  exact tendstoInDistribution_of_eventually_affine_slutsky
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hW_eq hA hB tendsto_des_std_ratio hc

/-- **Theorem 5.1 (`\label{thm:CLTdes}`)** on $(\mathfrak{C}_{B, n})_{n \ge 1}$: the standardized
descent statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_desStat_cyclicSignedPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((desStat τ : ℝ) -
          ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
          √(variance (fun ρ ↦ (desStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicSignedPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_desStat_cyclic_family
    (fun _ hn ↦ cyclicSignedPerms_nonempty hn)
    (fun _ _ ↦ Finset.Subset.refl _)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicSignedPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_desStat_cyclicSignedPerms hn)

/-- **Theorem 5.1 (`\label{thm:CLTdes}`)** on $(\mathfrak{C}_{D, n})_{n \ge 1}$: the standardized
descent statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_desStat_cyclicTypeDPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((desStat τ : ℝ) -
          ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
          √(variance (fun ρ ↦ (desStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicTypeDPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_desStat_cyclic_family
    (fun _ hn ↦ cyclicTypeDPerms_nonempty hn)
    (fun _ _ τ hτ ↦ (mem_cyclicSignedPerms_iff τ).mpr ((mem_cyclicTypeDPerms_iff τ).mp hτ).1)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicTypeDPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_desStat_cyclicTypeDPerms hn)

/-- **Theorem 5.1 (`\label{thm:CLTdes}`)** on $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$: the
standardized descent statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_desStat_cyclicTypeDComplPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((desStat τ : ℝ) -
          ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
          √(variance (fun ρ ↦ (desStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_desStat_cyclic_family
    (fun _ hn ↦ cyclicTypeDComplPerms_nonempty hn)
    (fun _ _ τ hτ ↦ (mem_cyclicSignedPerms_iff τ).mpr ((mem_cyclicTypeDComplPerms_iff τ).mp hτ).1)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicTypeDComplPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_desStat_cyclicTypeDComplPerms hn)

/-- **Theorem 5.1 (`\label{thm:CLTdes}`)** (`main.tex:1108-1124`): the standardized descent
statistic on each of $(\mathfrak{C}_{B, n})_{n \ge 1}$, $(\mathfrak{C}_{D, n})_{n \ge 1}$, and
$(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$ converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem thm_CLTdes :
    TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicSignedPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
        (gaussianReal 0 1) :=
  ⟨tendstoInDistribution_desStat_cyclicSignedPerms,
    tendstoInDistribution_desStat_cyclicTypeDPerms,
    tendstoInDistribution_desStat_cyclicTypeDComplPerms⟩

end TheoremCLTdes

/-! ### Theorem 5.2 (`\label{thm:CLTfmaj}`): Asymptotic Normality of `fmajStat` -/

section TheoremCLTfmaj

/-- Unified Section 5 Slutsky proof for `fmajStat` on any sequence of cyclic families
`S : (n : ℕ) → Finset (SignedPerm n)` sharing the pushforward law and $n \ge 5$ moments of $B_n$. -/
private lemma tendstoInDistribution_fmajStat_cyclic_family
    {S : (n : ℕ) → Finset (SignedPerm n)}
    (hS_nonempty : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hS_sub : ∀ n, 1 ≤ n → S (n + 1) ⊆ cyclicSignedPerms (n + 1))
    (hS_map : ∀ n, 1 ≤ n →
      (uniformFinsetMeasure (S (n + 1))).map (Phi n) = uniformTypeMeasure (SignedPerm n))
    (hS_moments : ∀ n, 5 ≤ n →
      ∫ τ, (fmajStat τ : ℝ) ∂(uniformFinsetMeasure (S n)) =
          ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
        variance (fun τ ↦ (fmajStat τ : ℝ)) (uniformFinsetMeasure (S n)) =
          variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)))
    [∀ n : ℕ+, IsProbabilityMeasure (uniformFinsetMeasure (S n))] :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((fmajStat τ : ℝ) - ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (S n))) /
          √(variance (fun ρ ↦ (fmajStat ρ : ℝ)) (uniformFinsetMeasure (S n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (S n)) (gaussianReal 0 1) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (uniformFinsetMeasure (S (n + 1))) :=
    fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS_nonempty (n + 1) (Nat.succ_pos n))
  refine tendstoInDistribution_pnat_of_succ
    (P := fun n ↦ uniformFinsetMeasure (S n))
    (X := fun n τ ↦ ((fmajStat τ : ℝ) - ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (S n))) /
      √(variance (fun ρ ↦ (fmajStat ρ : ℝ)) (uniformFinsetMeasure (S n)))) ?_
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 / 2
  let σ : ℕ → ℝ := fun n ↦ √(fmajVar n)
  let A : (n : ℕ) → SignedPerm (n + 1) → ℝ := fun n τ ↦
    ((fmajStat τ : ℝ) - (fmajStat (Phi n τ) : ℝ)) / σ (n + 1)
  let B : (n : ℕ) → SignedPerm (n + 1) → ℝ := fun n τ ↦
    ((fmajStat (Phi n τ) : ℝ) - μ n) / σ n
  let s : ℕ → ℝ := fun n ↦ σ n / σ (n + 1)
  let c : ℕ → ℝ := fun n ↦ (μ n - μ (n + 1)) / σ (n + 1)
  have hW_eq : ∀ᶠ n in atTop, ∀ τ : SignedPerm (n + 1),
      ((fmajStat τ : ℝ) - ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (S (n + 1)))) /
          √(variance (fun ρ ↦ (fmajStat ρ : ℝ)) (uniformFinsetMeasure (S (n + 1)))) =
        A n τ + B n τ * s n + c n := by
    filter_upwards [eventually_ge_atTop 4] with n hn τ
    obtain ⟨hmean, hvar⟩ := hS_moments (n + 1) (by omega)
    rw [hmean, hvar, mean_fmajStat_signedPerm (n + 1), variance_fmajStat_signedPerm (n + 1)]
    dsimp only [A, B, s, c, μ, σ]
    have hσn : √(fmajVar n) ≠ 0 := (Real.sqrt_pos.mpr (fmajVar_pos (by omega))).ne'
    have hσn1 : √(fmajVar (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr (fmajVar_pos (Nat.succ_pos n))).ne'
    change ((fmajStat τ : ℝ) - ((n + 1 : ℕ) : ℝ) ^ 2 / 2) / √(fmajVar (n + 1)) = _
    field_simp [hσn, hσn1]
    ring
  have hA : TendstoInProb (fun n ↦ uniformFinsetMeasure (S (n + 1))) A (fun _ _ ↦ 0) := by
    refine tendstoInProb_zero_of_eventually_mem_abs_le (fun n ↦ S (n + 1))
      (b := fun n ↦ (2 * (n : ℝ) + 1) / σ (n + 1)) ?_ tendsto_fmaj_err_bound
    filter_upwards [eventually_ge_atTop 1] with n hn τ hτ
    have hcyc : τ ∈ cyclicSignedPerms (n + 1) := hS_sub n hn hτ
    have hlo : (fmajStat (Phi n τ) : ℝ) ≤ (fmajStat τ : ℝ) :=
      Nat.cast_le.mpr (fmajStat_Phi_le hcyc)
    have hhi : (fmajStat τ : ℝ) ≤ (fmajStat (Phi n τ) : ℝ) + (2 * (n : ℝ) + 1) := by
      exact_mod_cast fmajStat_le_fmajStat_Phi_add hcyc
    have hσ_pos : 0 < σ (n + 1) := Real.sqrt_pos.mpr (fmajVar_pos (Nat.succ_pos n))
    dsimp only [A]
    rw [abs_div, abs_of_pos hσ_pos, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact div_le_div_of_nonneg_right (by linarith) hσ_pos.le
  have hB : TendstoInDistribution B atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (S (n + 1))) (gaussianReal 0 1) :=
    tendstoInDistribution_comp_Phi hS_nonempty hS_map tendstoInDistribution_fmajStat_signedPerm
  have hc : Tendsto c atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) * ((2 * (n : ℝ) + 1) / σ (n + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_fmaj_err_bound.const_mul (-1 / 2 : ℝ)
    refine hlim.congr fun n ↦ ?_
    dsimp only [c, μ, σ]
    push_cast
    ring
  exact tendstoInDistribution_of_eventually_affine_slutsky
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hW_eq hA hB tendsto_fmaj_std_ratio hc

/-- **Theorem 5.2 (`\label{thm:CLTfmaj}`)** on $(\mathfrak{C}_{B, n})_{n \ge 1}$: the standardized
flag major index statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_fmajStat_cyclicSignedPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((fmajStat τ : ℝ) -
          ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
          √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicSignedPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_fmajStat_cyclic_family
    (fun _ hn ↦ cyclicSignedPerms_nonempty hn)
    (fun _ _ ↦ Finset.Subset.refl _)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicSignedPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_fmajStat_cyclicSignedPerms hn)

/-- **Theorem 5.2 (`\label{thm:CLTfmaj}`)** on $(\mathfrak{C}_{D, n})_{n \ge 1}$: the standardized
flag major index statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_fmajStat_cyclicTypeDPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((fmajStat τ : ℝ) -
          ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
          √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicTypeDPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_fmajStat_cyclic_family
    (fun _ hn ↦ cyclicTypeDPerms_nonempty hn)
    (fun _ _ τ hτ ↦ (mem_cyclicSignedPerms_iff τ).mpr ((mem_cyclicTypeDPerms_iff τ).mp hτ).1)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicTypeDPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_fmajStat_cyclicTypeDPerms hn)

/-- **Theorem 5.2 (`\label{thm:CLTfmaj}`)** on $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$: the
standardized flag major index statistic converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_fmajStat_cyclicTypeDComplPerms :
    TendstoInDistribution
      (fun (n : ℕ+) (τ : SignedPerm n) ↦
        ((fmajStat τ : ℝ) -
          ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
          √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
            (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
      atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_fmajStat_cyclic_family
    (fun _ hn ↦ cyclicTypeDComplPerms_nonempty hn)
    (fun _ _ τ hτ ↦ (mem_cyclicSignedPerms_iff τ).mpr ((mem_cyclicTypeDComplPerms_iff τ).mp hτ).1)
    (fun _ hn ↦ map_uniformFinsetMeasure_cyclicTypeDComplPerms_Phi hn)
    (fun _ hn ↦ mean_and_variance_fmajStat_cyclicTypeDComplPerms hn)

/-- **Theorem 5.2 (`\label{thm:CLTfmaj}`)** (`main.tex:1126-1136`): the standardized flag major
index statistic on each of $(\mathfrak{C}_{B, n})_{n \ge 1}$, $(\mathfrak{C}_{D, n})_{n \ge 1}$,
and $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$ converges in distribution to
$\mathcal{N}(0, 1)$. -/
theorem thm_CLTfmaj :
    TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicSignedPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
        (gaussianReal 0 1) :=
  ⟨tendstoInDistribution_fmajStat_cyclicSignedPerms,
    tendstoInDistribution_fmajStat_cyclicTypeDPerms,
    tendstoInDistribution_fmajStat_cyclicTypeDComplPerms⟩

end TheoremCLTfmaj

/-! ### Theorem 1.4 (`\label{thm:CLT}`): Combined Asymptotic Normality Theorem -/

section MainCLT

/-- **Theorem 1.4 (`\label{thm:CLT}`)** (`main.tex:120-122`): for both the descent statistic and
the flag major index statistic on $(\mathfrak{C}_{B, n})_{n \ge 1}$,
$(\mathfrak{C}_{D, n})_{n \ge 1}$, and $(\overline{\mathfrak{C}_{D, n}})_{n \ge 1}$, the
standardized random variable $(X_n - \mu_n) / \sigma_n$ converges in distribution to the standard
normal distribution $\mathcal{N}(0, 1)$. -/
theorem thm_CLT :
    TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicSignedPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((desStat τ : ℝ) -
            ∫ ρ, (desStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
            √(variance (fun ρ ↦ (desStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicSignedPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicSignedPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDPerms n))
        (gaussianReal 0 1) ∧
      TendstoInDistribution
        (fun (n : ℕ+) (τ : SignedPerm n) ↦
          ((fmajStat τ : ℝ) -
            ∫ ρ, (fmajStat ρ : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n))) /
            √(variance (fun ρ ↦ (fmajStat ρ : ℝ))
              (uniformFinsetMeasure (cyclicTypeDComplPerms n))))
        atTop (id : ℝ → ℝ) (fun n : ℕ+ ↦ uniformFinsetMeasure (cyclicTypeDComplPerms n))
        (gaussianReal 0 1) :=
  ⟨tendstoInDistribution_desStat_cyclicSignedPerms,
    tendstoInDistribution_desStat_cyclicTypeDPerms,
    tendstoInDistribution_desStat_cyclicTypeDComplPerms,
    tendstoInDistribution_fmajStat_cyclicSignedPerms,
    tendstoInDistribution_fmajStat_cyclicTypeDPerms,
    tendstoInDistribution_fmajStat_cyclicTypeDComplPerms⟩

end MainCLT

end Papers.arxiv_2508_02432
