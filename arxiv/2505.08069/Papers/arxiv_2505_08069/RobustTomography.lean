module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2505_08069.Distance
public import Papers.arxiv_2505_08069.TwinCircuit
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Pauli and Clifford Process Tomography via Majority Voting

Formalization of Lemma 6 (`lemma:LearnCloseP`, Section IV, lines 600–636) and Theorem 2
(Section IV, lines 668–712) of *Process Tomography for Clifford Unitaries* (`arXiv:2505.08069`,
Timothy Skaras and Paul Ginsparg), together with non-degenerate intended-domain joint-hypothesis
witnesses.

## Main definitions

* `Papers.arxiv_2505_08069.majorityVote`: strict-majority estimator over `N` samples.
* `Papers.arxiv_2505_08069.learnClosePauliShots`, `learnClosePauliPMF`: `N`-shot majority-vote
  protocol for Lemma 6 using `pauliLearnCircuit U` (`1` query to `U` per shot, zero `U†` queries).
* `Papers.arxiv_2505_08069.learnCloseCliffordShots`, `learnCloseCliffordQueries`,
  `learnCloseCliffordPMF`: two-stage adaptive protocol for Theorem 2 using `2n + 1` twin-oracle
  majority votes (`twinCircuit U`) followed by symplectic reconstruction, inverse Clifford
  compilation (`synthClifford`), and a Stage 2 Pauli majority vote (`stageTwoCircuit U C_inv`).

## Main results

* `Papers.arxiv_2505_08069.learn_closest_pauli` (**Lemma 6**, `lemma:LearnCloseP`): if
  `P ∈ 𝒫_n` satisfies `D(U, P) ≤ ε < ε^{(1)}`, then `learnClosePauliPMF` identifies `P` up to
  global phase with success probability `≥ 1 - δ` using `O(log(1/δ) / (ε^{(1)} - ε)²)` queries to
  `U` (`learnClosePauliShots_le`).
* `Papers.arxiv_2505_08069.learn_closest_clifford` (**Theorem 2**): if `C ∈ 𝒞_n` satisfies
  `D(U, C) ≤ ε < ε^{(2)}`, then `learnCloseCliffordPMF` identifies `C` up to global phase with
  success probability `≥ 1 - δ` using `(4n + 3) * N = O(n log(n/δ) / (ε^{(2)} - ε)²)` queries to
  `U` (`learnCloseCliffordQueries_le`), zero queries to `U†`, and `O(n² / log n)` gates per
  circuit execution.
* `Papers.arxiv_2505_08069.nondegenerate_witness_theorem2`: unconditional 2-qubit witness
  `(C = CNOT, U = CNOT · Controlled-T)` satisfying `C ∈ 𝒞_2 \ 𝒫_2`, `U ∉ 𝒞_2`, and
  `0 < D(U, C) < ε^{(2)}`.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators

/-! ### Majority-vote estimator, Hoeffding bound, and product union bound -/

/-- Return the unique element occurring strictly more than `N / 2` times in `samples : Fin N → α`
if one exists, and `default` otherwise. -/
noncomputable def majorityVote {α : Type*} [DecidableEq α] [Inhabited α] {N : ℕ}
    (samples : Fin N → α) : α :=
  @dite _ (∃ a : α, N < 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = a).card)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ default)

theorem majorityVote_eq_of_strict_majority {α : Type*} [DecidableEq α] [Inhabited α] {N : ℕ}
    {samples : Fin N → α} {target : α}
    (h : N < 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = target).card) :
    majorityVote samples = target := by
  have hex : ∃ a : α, N < 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = a).card :=
    ⟨target, h⟩
  unfold majorityVote
  rw [dite_eq_left hex]
  set chosen := Classical.choose hex
  have hchosen : N < 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = chosen).card :=
    Classical.choose_spec hex
  by_contra hne
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin N ↦ samples j = chosen)
      (Finset.univ.filter fun j : Fin N ↦ samples j = target) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hcard_le :
      (Finset.univ.filter fun j : Fin N ↦ samples j = chosen).card +
        (Finset.univ.filter fun j : Fin N ↦ samples j = target).card ≤ N := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub := Finset.card_le_card (Finset.subset_univ
      ((Finset.univ.filter fun j : Fin N ↦ samples j = chosen) ∪
        (Finset.univ.filter fun j : Fin N ↦ samples j = target)))
    simpa only [Finset.card_univ, Fintype.card_fin] using hsub
  omega

private theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  rw [PMF.map, PMF.toOuterMeasure_bind_apply, toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_congr fun a ↦ ?_
  simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply]
  by_cases ha : f a ∈ s <;> simp [ha]

private theorem majorityVote_failure_le_exp {α : Type*} [Finite α] [DecidableEq α] [Inhabited α]
    (p : PMF α) (target : α) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hp : 1 / 2 + γ ≤ (p target).toReal) :
    (((pi fun _ : Fin N ↦ p).map majorityVote).toOuterMeasure {a | a ≠ target}).toReal ≤
      Real.exp (-2 * (N : ℝ) * γ ^ 2) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_map_eq]
  let score : Fin N → α → ℝ := fun _ a ↦ if a = target then 1 else 0
  have hscore : ∀ (j : Fin N) (a : α), a ∈ p.support → score j a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    dsimp only [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : ∑ j : Fin N, ∑ a : α, (p a).toReal * score j a = (N : ℝ) * (p target).toReal := by
    have hinner : ∑ a : α, (p a).toReal * (if a = target then (1 : ℝ) else 0) =
        (p target).toReal := by
      rw [Finset.sum_eq_single target]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    simp only [score, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : majorityVote ⁻¹' {a | a ≠ target} ⊆
      {samples : Fin N → α | ∑ j : Fin N, score j (samples j) ≤
        (∑ j : Fin N, ∑ a : α, (p a).toReal * score j a) - (Fintype.card (Fin N) : ℝ) * γ} := by
    intro samples hfail
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hfail ⊢
    have hnot_maj : ¬ (N < 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = target).card) :=
      fun hmaj ↦ hfail (majorityVote_eq_of_strict_majority hmaj)
    have hle_nat : 2 * (Finset.univ.filter fun j : Fin N ↦ samples j = target).card ≤ N := by omega
    have hsum_eq : ∑ j : Fin N, score j (samples j) =
        ((Finset.univ.filter fun j : Fin N ↦ samples j = target).card : ℝ) := by
      simp [score]
    have hle_real : 2 * ((Finset.univ.filter fun j : Fin N ↦ samples j = target).card : ℝ) ≤
        (N : ℝ) := by exact_mod_cast hle_nat
    rw [hsum_eq, hmean, Fintype.card_fin]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hmono : ((pi fun _ : Fin N ↦ p).toOuterMeasure (majorityVote ⁻¹' {a | a ≠ target})).toReal ≤
      ((pi fun _ : Fin N ↦ p).toOuterMeasure {samples : Fin N → α |
        ∑ j : Fin N, score j (samples j) ≤
          (∑ j : Fin N, ∑ a : α, (p a).toReal * score j a) -
            (Fintype.card (Fin N) : ℝ) * γ}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hhoeff := pi_sum_le_mean_sub_card_mul (fun _ : Fin N ↦ p) score hscore hγ
  have hle := hmono.trans hhoeff
  simpa only [Fintype.card_fin] using hle

private theorem pi_exists_ne_toReal_le {ι : Type*} [Fintype ι] {α : Type*} [Finite α]
    (q : ι → PMF α) (target : ι → α) :
    ((pi q).toOuterMeasure {x : ι → α | ∃ i : ι, x i ≠ target i}).toReal ≤
      ∑ i : ι, ((q i).toOuterMeasure {a | a ≠ target i}).toReal := by
  have hunion : {x : ι → α | ∃ i : ι, x i ≠ target i} =
      ⋃ i ∈ (Finset.univ : Finset ι), (fun x : ι → α ↦ x i) ⁻¹' {a | a ≠ target i} := by
    ext x
    simp
  have hle_enn : (pi q).toOuterMeasure {x : ι → α | ∃ i : ι, x i ≠ target i} ≤
      ∑ i : ι, (q i).toOuterMeasure {a | a ≠ target i} := by
    rw [hunion]
    refine (MeasureTheory.measure_biUnion_finset_le (μ := (pi q).toOuterMeasure) _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← toOuterMeasure_map_eq, pi_map_eval]
  have hsum_ne_top : (∑ i : ι, (q i).toOuterMeasure {a | a ≠ target i}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top (q i) _
  calc ((pi q).toOuterMeasure {x : ι → α | ∃ i : ι, x i ≠ target i}).toReal
      ≤ (∑ i : ι, (q i).toOuterMeasure {a | a ≠ target i}).toReal :=
        ENNReal.toReal_mono hsum_ne_top hle_enn
    _ = ∑ i : ι, ((q i).toOuterMeasure {a | a ≠ target i}).toReal :=
        ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top (q i) _

private theorem two_mul_log_two_gt_one : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp
  rw [Real.log_pow] at hlog
  simpa using hlog

/-! ### Lemma 6 (`lemma:LearnCloseP`, Section IV, lines 600–636): Learning the Closest Pauli -/

/-- Number of single-query shots used by Lemma 6 (`lemma:LearnCloseP`) to identify the closest
Pauli operator to `U` with failure probability at most `δ`. -/
noncomputable def learnClosePauliShots (ε δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2)

/-- Majority-vote bit-string distribution over `N` independent runs of `pauliLearnCircuit U`
(Figure 2, `1` query to `U` per run, zero queries to `U†`). -/
noncomputable def learnClosePauliBitsPMF {n : ℕ} (U : Gate n) (N : ℕ) :
    PMF (Fin (n + n) → Bool) :=
  (pi fun _ : Fin N ↦ (pauliLearnCircuit U).measure 0).map majorityVote

/-- Majority-vote unitary distribution of Lemma 6 outputting `P^{a, b} ∈ 𝒫_n` after `N`
single-query runs of `pauliLearnCircuit U`. -/
noncomputable def learnClosePauliPMF {n : ℕ} (U : Gate n) (N : ℕ) : PMF (Gate n) :=
  (learnClosePauliBitsPMF U N).map fun y ↦
    let ab := splitBits n y
    pauliOpUnitary ab.1 ab.2

private theorem pauli_majority_failure_le_exp {n : ℕ} (U : Gate n) (a b : Fin n → Bool)
    {ε : ℝ} (hUP : unitaryDist U (pauliOpUnitary a b) ≤ ε) (hε : ε < epsLevel 1) (N : ℕ) :
    ((learnClosePauliBitsPMF U N).toOuterMeasure {y | y ≠ Fin.append a b}).toReal ≤
      Real.exp (-(N : ℝ) * (epsLevel 1 - ε) ^ 2) := by
  have hε0 : 0 ≤ ε := le_trans (unitaryDist_nonneg U (pauliOpUnitary a b)) hUP
  have hp : 1 - ε ^ 2 ≤ ((pauliLearnCircuit U).measure 0 (Fin.append a b)).toReal := by
    rw [pauliLearnCircuit_measure_apply]
    have hsq := unitaryDist_sq_eq_one_sub_conjTranspose_mul U (pauliOpUnitary a b)
    rw [coe_pauliOpUnitary] at hsq
    have hle_sq : unitaryDist U (pauliOpUnitary a b) ^ 2 ≤ ε ^ 2 := by
      nlinarith [unitaryDist_nonneg U (pauliOpUnitary a b)]
    linarith
  set γ : ℝ := 1 / 2 - ε ^ 2
  have hγ_ge : (epsLevel 1 - ε) / Real.sqrt 2 ≤ γ := by
    have h1 : γ = (epsLevel 1 - ε) * (epsLevel 1 + ε) := by
      have hsq := epsLevel_one_sq
      dsimp only [γ]
      linarith
    rw [h1]
    have hsqrt2 : (epsLevel 1) = (Real.sqrt 2)⁻¹ := by
      rw [epsLevel_eq, pow_one]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    have hdiff_pos : 0 < epsLevel 1 - ε := sub_pos.mpr hε
    calc (epsLevel 1 - ε) / Real.sqrt 2
        = (epsLevel 1 - ε) * epsLevel 1 := by rw [div_eq_mul_inv, ← hsqrt2]
      _ ≤ (epsLevel 1 - ε) * (epsLevel 1 + ε) := by nlinarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_ge
  have hp_margin : 1 / 2 + γ ≤ ((pauliLearnCircuit U).measure 0 (Fin.append a b)).toReal := by
    dsimp only [γ]; linarith
  have hhoeff := majorityVote_failure_le_exp ((pauliLearnCircuit U).measure 0) (Fin.append a b) N
    hγ0 hp_margin
  have hexp_le : -2 * (N : ℝ) * γ ^ 2 ≤ -(N : ℝ) * (epsLevel 1 - ε) ^ 2 := by
    have hsq : ((epsLevel 1 - ε) / Real.sqrt 2) ^ 2 ≤ γ ^ 2 := by
      have hpos : 0 ≤ (epsLevel 1 - ε) / Real.sqrt 2 := by
        have hdiff : 0 ≤ epsLevel 1 - ε := sub_nonneg.mpr hε.le
        positivity
      nlinarith
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  exact hhoeff.trans (Real.exp_le_exp.mpr hexp_le)

/-- **Lemma 6 (`lemma:LearnCloseP`, Section IV, lines 600–636)**:
Given oracle access to an unknown `n`-qubit unitary `U ∈ U(2^n)`, if `P ∈ 𝒫_n` satisfies
`D(U, P) ≤ ε < ε^{(1)}`, then for any `δ ∈ (0, 1)`, running `learnClosePauliPMF U N` with
`N = learnClosePauliShots ε δ` queries to `U` (and zero queries to `U†`) outputs `P_hat` agreeing
with `P` up to global phase with probability at least `1 - δ`. -/
theorem learn_closest_pauli {n : ℕ} (U P : Gate n) (hP : P ∈ pauliGroup n)
    {ε δ : ℝ} (hUP : unitaryDist U P ≤ ε) (hε : ε < epsLevel 1) (hδ0 : 0 < δ) :
    1 - δ ≤ ((learnClosePauliPMF U (learnClosePauliShots ε δ)).toOuterMeasure
      {P_hat | UpToGlobalPhase P_hat P}).toReal := by
  obtain ⟨k, a, b, hP_eq⟩ := (mem_pauliGroup_iff P).mp hP
  have hP_phase : UpToGlobalPhase P (pauliOpUnitary a b) :=
    (upToGlobalPhase_iff_exists_norm_one _ _).mpr
      ⟨Complex.I ^ (k : ℕ), by rw [norm_pow, Complex.norm_I, one_pow],
        by simpa only [coe_pauliOpUnitary] using hP_eq⟩
  have hUP_ab : unitaryDist U (pauliOpUnitary a b) ≤ ε := by
    rwa [← unitaryDist_congr_right hP_phase]
  set N := learnClosePauliShots ε δ
  have hfail_le : ((learnClosePauliPMF U N).toOuterMeasure
      {P_hat | UpToGlobalPhase P_hat P}ᶜ).toReal ≤ δ := by
    rw [learnClosePauliPMF, toOuterMeasure_map_eq]
    have hsub : (fun y : Fin (n + n) → Bool ↦
          let ab := splitBits n y
          pauliOpUnitary ab.1 ab.2) ⁻¹' {P_hat | UpToGlobalPhase P_hat P}ᶜ ⊆
        {y | y ≠ Fin.append a b} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hy ⊢
      intro heq
      apply hy
      subst heq
      simp only [splitBits_append]
      exact upToGlobalPhase_symm hP_phase
    have hmono : ((learnClosePauliBitsPMF U N).toOuterMeasure
          ((fun y : Fin (n + n) → Bool ↦
            let ab := splitBits n y
            pauliOpUnitary ab.1 ab.2) ⁻¹' {P_hat | UpToGlobalPhase P_hat P}ᶜ)).toReal ≤
        ((learnClosePauliBitsPMF U N).toOuterMeasure {y | y ≠ Fin.append a b}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    refine hmono.trans ((pauli_majority_failure_le_exp U a b hUP_ab hε N).trans ?_)
    have hdiff_pos : 0 < (epsLevel 1 - ε) ^ 2 := by
      have : 0 < epsLevel 1 - ε := sub_pos.mpr hε
      positivity
    have hN_ge : Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hexp_le : -(N : ℝ) * (epsLevel 1 - ε) ^ 2 ≤ -Real.log (1 / δ) := by
      have hmul : Real.log (1 / δ) ≤ (N : ℝ) * (epsLevel 1 - ε) ^ 2 := by
        exact (div_le_iff₀ hdiff_pos).mp hN_ge
      linarith
    calc Real.exp (-(N : ℝ) * (epsLevel 1 - ε) ^ 2)
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr hexp_le
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hadd := toOuterMeasure_toReal_add_compl (learnClosePauliPMF U N)
    {P_hat | UpToGlobalPhase P_hat P}
  linarith

/-- Explicit query-complexity bound for Lemma 6: for all `0 ≤ ε < ε^{(1)}` and `0 < δ < 1`,
`learnClosePauliShots ε δ ≤ log(1/δ) / (ε^{(1)} - ε)² + 1`, and for `δ ≤ 1/2`,
`learnClosePauliShots ε δ ≤ 2 * log(1/δ) / (ε^{(1)} - ε)²`. -/
theorem learnClosePauliShots_le {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < epsLevel 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (learnClosePauliShots ε δ : ℝ) ≤ Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2 + 1 ∧
    (δ ≤ 1 / 2 → (learnClosePauliShots ε δ : ℝ) ≤
      2 * (Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2)) := by
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hdiff_pos : 0 < (epsLevel 1 - ε) ^ 2 := by
    have : 0 < epsLevel 1 - ε := sub_pos.mpr hε
    positivity
  have hceil : (learnClosePauliShots ε δ : ℝ) ≤ Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlog_nonneg hdiff_pos.le)).le
  refine ⟨hceil, fun hδ_half ↦ ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hdiff_sq_le : (epsLevel 1 - ε) ^ 2 ≤ 1 / 2 := by
    rw [← epsLevel_one_sq]
    have hdiff_nonneg : 0 ≤ epsLevel 1 - ε := sub_nonneg.mpr hε.le
    nlinarith [epsLevel_pos 1]
  have hone_le : 1 ≤ Real.log (1 / δ) / (epsLevel 1 - ε) ^ 2 := by
    rw [one_le_div hdiff_pos]
    have h1 := two_mul_log_two_gt_one
    nlinarith
  linarith

/-! ### Theorem 2 (Section IV, lines 668–712): Learning the Closest Clifford Unitary -/

/-- Number of shots per learning task in Theorem 2 (`2n + 2` tasks total: `2n + 1` twin-circuit
tasks in Stage 1 and `1` single-oracle Pauli task in Stage 2). -/
noncomputable def learnCloseCliffordShots (n : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2))

/-- Total number of queries to `U` made by Theorem 2's two-stage protocol:
`2 * (2n + 1) * N` queries in Stage 1 plus `N` queries in Stage 2 equals `(4n + 3) * N`. -/
noncomputable def learnCloseCliffordQueries (n : ℕ) (ε δ : ℝ) : ℕ :=
  (4 * n + 3) * learnCloseCliffordShots n ε δ

/-- Input bit string for each of the `2n + 1` Stage 1 learning tasks (`none ↦ 0`,
`some r ↦ e_r`). -/
def stageOneInput {n : ℕ} : Option (Fin n ⊕ Fin n) → (Fin (n + n) → Bool)
  | none => 0
  | some r => twinBasisInput r

/-- Stage 1 output distribution: `2n + 1` independent `N`-shot majority votes of `twinCircuit U`
on inputs `0` and `e_r` (`r : Fin n ⊕ Fin n`). -/
noncomputable def stageOneOutcomesPMF {n : ℕ} (U : Gate n) (N : ℕ) :
    PMF (Option (Fin n ⊕ Fin n) → (Fin (n + n) → Bool)) :=
  pi fun idx ↦ (pi fun _ : Fin N ↦ (twinCircuit U).measure (stageOneInput idx)).map majorityVote

/-- Stage 2 adaptive kernel: if the reconstructed matrix `S_mat` is symplectic, compile
`C_inv := synthClifford S_mat⁻¹`, run `N` shots of `stageTwoCircuit U C_inv`, take the majority
vote `(h', f')`, and output `C_inv.matrix⁻¹ * P^{h', f'}`. -/
noncomputable def stageTwoKernel {n : ℕ} (U : Gate n) (N : ℕ)
    (S_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) : PMF (Gate n) :=
  @dite _ (S_mat ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) (Classical.propDecidable _)
    (fun hS ↦
      let S_grp : Matrix.symplecticGroup (Fin n) (ZMod 2) := ⟨S_mat, hS⟩
      let C_inv := synthClifford S_grp⁻¹
      ((pi fun _ : Fin N ↦ (stageTwoCircuit U C_inv).measure 0).map majorityVote).map fun y ↦
        let ab := splitBits n y
        C_inv.matrix⁻¹ * pauliOpUnitary ab.1 ab.2)
    (fun _ ↦ PMF.pure 1)

/-- Complete two-stage adaptive protocol for Theorem 2 (Section IV, lines 668–712), using only
forward oracle queries to `U` (zero queries to `U†`). -/
noncomputable def learnCloseCliffordPMF {n : ℕ} (U : Gate n) (N : ℕ) : PMF (Gate n) :=
  (stageOneOutcomesPMF U N).bind fun outcomes ↦
    stageTwoKernel U N (reconstructSymplectic (outcomes none) (fun r ↦ outcomes (some r)))

private theorem twin_majority_failure_le_exp {n : ℕ} (U : Gate n) (C : cliffordGroup n)
    (i j : Fin n → Bool) {ε : ℝ} (hUC : unitaryDist U C.1 ≤ ε) (hε : ε < epsLevel 2) (N : ℕ) :
    (((pi fun _ : Fin N ↦ (twinCircuit U).measure (Fin.append i j)).map majorityVote).toOuterMeasure
        {y | y ≠ twinCliffordOutput (cliffordSymplectic n C) i j}).toReal ≤
      Real.exp (-(N : ℝ) * (4 * (epsLevel 2 - ε) ^ 2)) := by
  have hε0 : 0 ≤ ε := le_trans (unitaryDist_nonneg U C.1) hUC
  set S := cliffordSymplectic n C
  set kl := (pairEquivSumZMod2 n).symm (S.1 *ᵥ pairEquivSumZMod2 n (i, j) + cliffordAffineOffset S)
  have htarget_eq : twinCliffordOutput S i j = Fin.append kl.1 kl.2 := twinCliffordOutput_eq S i j
  rw [htarget_eq]
  have hUPU : unitaryDist (U * pauliOpUnitary i j * unitaryTranspose U)
      (pauliOpUnitary kl.1 kl.2) ≤ 2 * ε := by
    have hphase := clifford_conj_transpose_pauliOp C i j
    rw [← unitaryDist_congr_right hphase]
    exact unitaryDist_conj_transpose_le hUC (pauliOpUnitary i j) (pauliOpUnitary_mem_pauliGroup i j)
  have hp : 1 - 4 * ε ^ 2 ≤
      ((twinCircuit U).measure (Fin.append i j) (Fin.append kl.1 kl.2)).toReal := by
    rw [twinCircuit_measure_apply]
    have hsq := unitaryDist_sq_eq_one_sub (U * pauliOpUnitary i j * unitaryTranspose U)
      (pauliOpUnitary kl.1 kl.2)
    simp only [Submonoid.coe_mul, coe_pauliOpUnitary, coe_unitaryTranspose,
      pauliOp_conjTranspose] at hsq
    have hle_sq : unitaryDist (U * pauliOpUnitary i j * unitaryTranspose U)
        (pauliOpUnitary kl.1 kl.2) ^ 2 ≤ (2 * ε) ^ 2 := by
      nlinarith [unitaryDist_nonneg (U * pauliOpUnitary i j * unitaryTranspose U)
        (pauliOpUnitary kl.1 kl.2)]
    linarith
  set γ : ℝ := 1 / 2 - 4 * ε ^ 2
  have hγ_ge : Real.sqrt 2 * (epsLevel 2 - ε) ≤ γ := by
    have h1 : γ = 4 * (epsLevel 2 - ε) * (epsLevel 2 + ε) := by
      have hsq := epsLevel_two_sq
      dsimp only [γ]
      linarith
    rw [h1]
    have h4e2 : 4 * epsLevel 2 = Real.sqrt 2 := by
      rw [epsLevel_eq]
      ring
    have hdiff_pos : 0 < epsLevel 2 - ε := sub_pos.mpr hε
    nlinarith
  have hγ0 : 0 ≤ γ := le_trans (by
    have hdiff : 0 ≤ epsLevel 2 - ε := sub_nonneg.mpr hε.le
    positivity) hγ_ge
  have hp_margin : 1 / 2 + γ ≤
      ((twinCircuit U).measure (Fin.append i j) (Fin.append kl.1 kl.2)).toReal := by
    dsimp only [γ]; linarith
  have hhoeff := majorityVote_failure_le_exp ((twinCircuit U).measure (Fin.append i j))
    (Fin.append kl.1 kl.2) N hγ0 hp_margin
  have hexp_le : -2 * (N : ℝ) * γ ^ 2 ≤ -(N : ℝ) * (4 * (epsLevel 2 - ε) ^ 2) := by
    have hpos : 0 ≤ Real.sqrt 2 * (epsLevel 2 - ε) := by
      have hdiff : 0 ≤ epsLevel 2 - ε := sub_nonneg.mpr hε.le
      positivity
    have hsq : (Real.sqrt 2 * (epsLevel 2 - ε)) ^ 2 ≤ γ ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  exact hhoeff.trans (Real.exp_le_exp.mpr hexp_le)

/-- **Theorem 2 (Section IV, lines 668–712)**:
Given oracle access to an unknown `n`-qubit unitary `U ∈ U(2^n)`, suppose `C ∈ 𝒞_n` satisfies
`D(U, C) ≤ ε < ε^{(2)}`. Then for any `δ ∈ (0, 1)`, running the two-stage adaptive protocol
`learnCloseCliffordPMF U (learnCloseCliffordShots n ε δ)` outputs `C_hat` agreeing with `C` up to
global phase with probability at least `1 - δ`, using `learnCloseCliffordQueries n ε δ` queries
to `U` (and zero queries to `U†`). -/
theorem learn_closest_clifford {n : ℕ} (U : Gate n) (C : cliffordGroup n)
    {ε δ : ℝ} (hUC : unitaryDist U C.1 ≤ ε) (hε : ε < epsLevel 2) (hδ0 : 0 < δ) :
    1 - δ ≤ ((learnCloseCliffordPMF U (learnCloseCliffordShots n ε δ)).toOuterMeasure
      {C_hat | UpToGlobalPhase C_hat C.1}).toReal := by
  have hε0 : 0 ≤ ε := le_trans (unitaryDist_nonneg U C.1) hUC
  set S := cliffordSymplectic n C
  set N := learnCloseCliffordShots n ε δ
  have hdenom_pos : 0 < 4 * (epsLevel 2 - ε) ^ 2 := by
    have : 0 < epsLevel 2 - ε := sub_pos.mpr hε
    positivity
  have htask_exp : Real.exp (-(N : ℝ) * (4 * (epsLevel 2 - ε) ^ 2)) ≤
      δ / (2 * (n : ℝ) + 2) := by
    have hN_ge : Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2) ≤ (N : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log ((2 * (n : ℝ) + 2) / δ) ≤ (N : ℝ) * (4 * (epsLevel 2 - ε) ^ 2) :=
      (div_le_iff₀ hdenom_pos).mp hN_ge
    calc Real.exp (-(N : ℝ) * (4 * (epsLevel 2 - ε) ^ 2))
        ≤ Real.exp (-Real.log ((2 * (n : ℝ) + 2) / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ / (2 * (n : ℝ) + 2) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let target : Option (Fin n ⊕ Fin n) → (Fin (n + n) → Bool) := fun idx ↦
    let ij := splitBits n (stageOneInput idx)
    twinCliffordOutput S ij.1 ij.2
  let pre : Set (Option (Fin n ⊕ Fin n) → (Fin (n + n) → Bool)) :=
    {outcomes | ∀ idx, outcomes idx = target idx}
  have hstage1_fail : ((stageOneOutcomesPMF U N).toOuterMeasure preᶜ).toReal ≤
      (2 * (n : ℝ) + 1) * (δ / (2 * (n : ℝ) + 2)) := by
    have hcompl : preᶜ = {outcomes | ∃ idx, outcomes idx ≠ target idx} := by
      ext outcomes
      simp [pre]
    rw [hcompl, stageOneOutcomesPMF]
    refine (pi_exists_ne_toReal_le _ target).trans ?_
    have hterm (idx : Option (Fin n ⊕ Fin n)) :
        (((pi fun _ : Fin N ↦ (twinCircuit U).measure (stageOneInput idx)).map
            majorityVote).toOuterMeasure {y | y ≠ target idx}).toReal ≤
          δ / (2 * (n : ℝ) + 2) := by
      set p := splitBits n (stageOneInput idx)
      have hsplit : stageOneInput idx = Fin.append p.1 p.2 := by
        rw [← splitBits_symm_apply, Prod.mk.eta]
        exact ((splitBits n).left_inv (stageOneInput idx)).symm
      dsimp only [target]
      rw [hsplit, splitBits_append]
      exact (twin_majority_failure_le_exp U C p.1 p.2 hUC hε N).trans htask_exp
    have hsum_le := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) ↦ hterm idx
    have hcard : (Fintype.card (Option (Fin n ⊕ Fin n)) : ℝ) = 2 * (n : ℝ) + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      ring
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using hsum_le
  have hstage2_fail : ∀ outcomes ∈ (stageOneOutcomesPMF U N).support, outcomes ∈ pre →
      ((stageTwoKernel U N (reconstructSymplectic (outcomes none)
          (fun r ↦ outcomes (some r)))).toOuterMeasure
        {C_hat | UpToGlobalPhase C_hat C.1}ᶜ).toReal ≤ δ / (2 * (n : ℝ) + 2) := by
    intro outcomes _ hpre
    have hrec : reconstructSymplectic (outcomes none) (fun r ↦ outcomes (some r)) = S.1 := by
      have h0 : outcomes none = twinCliffordOutput S 0 0 := by
        have h := hpre none
        have hsplit0 : splitBits n (0 : Fin (n + n) → Bool) = (0, 0) := by
          rw [← append_zero_zero n, splitBits_append]
        simpa only [target, stageOneInput, hsplit0] using h
      have hr : (fun r ↦ outcomes (some r)) = fun r ↦
          twinCliffordOutput S (splitBits n (twinBasisInput r)).1
            (splitBits n (twinBasisInput r)).2 := by
        funext r
        exact hpre (some r)
      rw [h0, hr]
      exact reconstructSymplectic_eq S
    rw [hrec]
    dsimp only [stageTwoKernel]
    rw [dite_eq_left S.2]
    set C_inv := synthClifford S⁻¹
    let C_inv_grp : cliffordGroup n := ⟨C_inv.matrix, synthClifford_matrix_mem_cliffordGroup S⁻¹⟩
    have hsymp_prod : cliffordSymplectic n (C_inv_grp * C) = 1 := by
      rw [map_mul, cliffordSymplectic_synthClifford S⁻¹, inv_mul_cancel]
    obtain ⟨h', f', hphase⟩ := (cliffordSymplectic_eq_one_iff (C_inv_grp * C)).mp hsymp_prod
    have hdist2 : unitaryDist (C_inv.matrix * U) (pauliOpUnitary h' f') ≤ ε := by
      rw [← unitaryDist_congr_right hphase]
      change unitaryDist (C_inv.matrix * U) (C_inv.matrix * C.1) ≤ ε
      rw [unitaryDist_mul_left]
      exact hUC
    have hε1 : ε < epsLevel 1 := by
      have heps2 : epsLevel 2 = epsLevel 1 / 2 := epsLevel_succ 1
      linarith [epsLevel_pos 1]
    have hmeas_eq : (pi fun _ : Fin N ↦ (stageTwoCircuit U C_inv).measure 0) =
        (pi fun _ : Fin N ↦ (pauliLearnCircuit (C_inv.matrix * U)).measure 0) := by
      congr 1
      funext _
      exact stageTwoCircuit_measure_eq U C_inv 0
    rw [hmeas_eq, toOuterMeasure_map_eq]
    have hsub : (fun y : Fin (n + n) → Bool ↦
          let ab := splitBits n y
          C_inv.matrix⁻¹ * pauliOpUnitary ab.1 ab.2) ⁻¹'
        {C_hat | UpToGlobalPhase C_hat C.1}ᶜ ⊆ {y | y ≠ Fin.append h' f'} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hy ⊢
      intro heq
      apply hy
      subst heq
      simp only [splitBits_append]
      obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp (upToGlobalPhase_symm hphase)
      refine (upToGlobalPhase_iff _ _).mpr ⟨θ, ?_⟩
      have hmul := congrArg (C_inv.matrix⁻¹.1 * ·) hθ
      have hinv : C_inv.matrix⁻¹.1 * C_inv.matrix.1 = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      simpa only [Subgroup.coe_mul, Submonoid.coe_mul, C_inv_grp, Matrix.mul_smul,
        ← Matrix.mul_assoc, hinv, Matrix.one_mul] using hmul
    have hmono : (((pi fun _ : Fin N ↦
            (pauliLearnCircuit (C_inv.matrix * U)).measure 0).map majorityVote).toOuterMeasure
          ((fun y : Fin (n + n) → Bool ↦
            let ab := splitBits n y
            C_inv.matrix⁻¹ * pauliOpUnitary ab.1 ab.2) ⁻¹'
            {C_hat | UpToGlobalPhase C_hat C.1}ᶜ)).toReal ≤
        ((learnClosePauliBitsPMF (C_inv.matrix * U) N).toOuterMeasure
          {y | y ≠ Fin.append h' f'}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    refine hmono.trans
      ((pauli_majority_failure_le_exp (C_inv.matrix * U) h' f' hdist2 hε1 N).trans ?_)
    have hmargin : 4 * (epsLevel 2 - ε) ^ 2 ≤ (epsLevel 1 - ε) ^ 2 := by
      have heps2 : epsLevel 2 = epsLevel 1 / 2 := epsLevel_succ 1
      nlinarith
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans htask_exp
  have htotal_fail : ((learnCloseCliffordPMF U N).toOuterMeasure
      {C_hat | UpToGlobalPhase C_hat C.1}ᶜ).toReal ≤ δ := by
    rw [learnCloseCliffordPMF]
    have hbind := toOuterMeasure_bind_failure_toReal_le (stageOneOutcomesPMF U N)
      (fun outcomes ↦ stageTwoKernel U N
        (reconstructSymplectic (outcomes none) (fun r ↦ outcomes (some r))))
      pre {C_hat | UpToGlobalPhase C_hat C.1}ᶜ (by positivity) hstage2_fail
    have hsum : (2 * (n : ℝ) + 1) * (δ / (2 * (n : ℝ) + 2)) + δ / (2 * (n : ℝ) + 2) = δ := by
      have hpos : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    linarith
  have hadd := toOuterMeasure_toReal_add_compl (learnCloseCliffordPMF U N)
    {C_hat | UpToGlobalPhase C_hat C.1}
  linarith

/-- Explicit query-complexity bound for Theorem 2:
`learnCloseCliffordQueries n ε δ = O(n log(n / δ) / (ε^{(2)} - ε)²)`, with explicit constant
`11` whenever `n ≥ 1`, `0 ≤ ε < ε^{(2)}`, `0 < δ < 1`, and `2 ≤ n / δ` (in particular for all
`n ≥ 2` and `0 < δ < 1`). -/
theorem learnCloseCliffordQueries_le {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < epsLevel 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hnd : 2 ≤ (n : ℝ) / δ) :
    (learnCloseCliffordQueries n ε δ : ℝ) ≤
      11 * ((n : ℝ) * Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdenom_pos : 0 < 4 * (epsLevel 2 - ε) ^ 2 := by
    have : 0 < epsLevel 2 - ε := sub_pos.mpr hε
    positivity
  have h4_le : (4 : ℝ) ≤ (2 * (n : ℝ) + 2) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog4 : 2 * Real.log 2 ≤ Real.log ((2 * (n : ℝ) + 2) / δ) := by
    have h := Real.log_le_log (by norm_num) h4_le
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow] at h
    simpa using h
  have hlog_nonneg : 0 ≤ Real.log ((2 * (n : ℝ) + 2) / δ) := by
    linarith [two_mul_log_two_gt_one]
  have hceil : (learnCloseCliffordShots n ε δ : ℝ) ≤
      Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlog_nonneg hdenom_pos.le)).le
  have hdenom_le : 4 * (epsLevel 2 - ε) ^ 2 ≤ 1 / 2 := by
    have hsq := epsLevel_two_sq
    have hdiff : 0 ≤ epsLevel 2 - ε := sub_nonneg.mpr hε.le
    nlinarith [epsLevel_pos 2]
  have hone_le_x : 1 ≤ Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2) := by
    rw [one_le_div hdenom_pos]
    linarith [two_mul_log_two_gt_one]
  have hN_le : (learnCloseCliffordShots n ε δ : ℝ) ≤
      2 * (Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2)) := by
    linarith
  have hratio_le : (2 * (n : ℝ) + 2) / δ ≤ ((n : ℝ) / δ) ^ 3 := by
    have h1 : (2 * (n : ℝ) + 2) / δ ≤ 4 * ((n : ℝ) / δ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hsq : 4 ≤ ((n : ℝ) / δ) ^ 2 := by nlinarith
    have h2 : 4 * ((n : ℝ) / δ) ≤ ((n : ℝ) / δ) ^ 3 := by
      have hpos : 0 ≤ (n : ℝ) / δ := by positivity
      nlinarith
    exact h1.trans h2
  have hlog_le : Real.log ((2 * (n : ℝ) + 2) / δ) ≤ 3 * Real.log ((n : ℝ) / δ) := by
    have h := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_pow] at h
    simpa using h
  have h4n3 : (4 * (n : ℝ) + 3) ≤ 7 * (n : ℝ) := by linarith
  have hN_le' : (learnCloseCliffordShots n ε δ : ℝ) ≤
      3 / 2 * (Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2) := by
    have hdiff_pos : 0 < (epsLevel 2 - ε) ^ 2 := by
      have : 0 < epsLevel 2 - ε := sub_pos.mpr hε
      positivity
    calc (learnCloseCliffordShots n ε δ : ℝ)
        ≤ 2 * (Real.log ((2 * (n : ℝ) + 2) / δ) / (4 * (epsLevel 2 - ε) ^ 2)) := hN_le
      _ ≤ 2 * ((3 * Real.log ((n : ℝ) / δ)) / (4 * (epsLevel 2 - ε) ^ 2)) := by
          gcongr
      _ = 3 / 2 * (Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2) := by
          field_simp [hdiff_pos.ne']
          ring
  have hlog_nd_nonneg : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith)
  have hdiff_pos : 0 < (epsLevel 2 - ε) ^ 2 := by
    have : 0 < epsLevel 2 - ε := sub_pos.mpr hε
    positivity
  unfold learnCloseCliffordQueries
  push_cast
  calc (4 * (n : ℝ) + 3) * (learnCloseCliffordShots n ε δ : ℝ)
      ≤ (7 * (n : ℝ)) * (3 / 2 * (Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2)) := by
        gcongr
    _ = (21 / 2) * ((n : ℝ) * Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2) := by ring
    _ ≤ 11 * ((n : ℝ) * Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2) := by
        have hfac : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) / δ) / (epsLevel 2 - ε) ^ 2 := by positivity
        linarith

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- Two-qubit controlled-`T` diagonal phase unitary `diag(1, 1, 1, e^{i π/4})`, a genuine
non-Clifford unitary (`∉ 𝒞_2`) strictly within distance `ε^{(2)}` of the identity. -/
private noncomputable def controlledTGate : Gate 2 :=
  ⟨Matrix.diagonal fun x : Fin 2 → Bool ↦
      if x = fun _ ↦ true then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        split_ifs with hx
        · rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
          have h0 : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
              (-Complex.I) * ((Real.pi / 4 : ℝ) : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
        · simp
      · simp [hxy, Ne.symm hxy]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp⟩

private theorem exp_I_pi_div_four_re_im :
    (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).re = Real.sqrt 2 / 2 ∧
    (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).im = Real.sqrt 2 / 2 := by
  have h : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.cos (Real.pi / 4) : ℝ) : ℂ) + ((Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem controlledTGate_not_mem_cliffordGroup :
    controlledTGate ∉ cliffordGroup 2 := by
  intro hC
  have hP := (mem_cliffordGroup_iff controlledTGate).mp hC
    (pauliXSingleUnitary (0 : Fin 2)) (pauliXSingleUnitary_mem_pauliGroup 0)
  obtain ⟨k, a, b, hEq⟩ := (mem_pauliGroup_iff _).mp hP
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  let x₂ : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  have hmul_entry :
      ((controlledTGate * pauliXSingleUnitary (0 : Fin 2) * controlledTGate⁻¹).1) x₁ x₂ =
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hinv : (controlledTGate⁻¹).1 = controlledTGate.1ᴴ :=
      Matrix.star_eq_conjTranspose controlledTGate.1
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv, coe_pauliXSingleUnitary,
      pauliXSingle_eq_pauliOp, Matrix.mul_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x₁]
      · have hx1 : controlledTGate.1 x₁ x₁ = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
          simp [controlledTGate, x₁]
        have hx2_ne : x₂ ≠ fun _ ↦ true := by
          intro h
          have := congrFun h 0
          simp [x₂] at this
        have hx2 : (controlledTGate.1ᴴ) x₂ x₂ = 1 := by
          simp [controlledTGate, Matrix.conjTranspose_apply, hx2_ne]
        have hX : pauliOp (0 : Fin 2 → Bool) (Pi.single (0 : Fin 2) true) x₁ x₂ = 1 := by
          rw [pauliOp_apply, dotNat_zero_left]
          have hadd : x₂ = x₁ + Pi.single (0 : Fin 2) true := by
            ext i; fin_cases i <;> decide
          simp [hadd, signVal]
        rw [hx1, hX, hx2, mul_one, mul_one]
      · intro z _ hz
        have hdiag : controlledTGate.1 x₁ z = 0 := by
          simp [controlledTGate, Ne.symm hz]
        rw [hdiag, zero_mul]
      · simp
    · intro z _ hz
      have hdiag : (controlledTGate.1ᴴ) z x₂ = 0 := by
        simp [controlledTGate, Matrix.conjTranspose_apply, Ne.symm hz]
      rw [hdiag, mul_zero]
    · simp
  have hentry_eq := congrFun (congrFun hEq x₁) x₂
  rw [hmul_entry] at hentry_eq
  -- Every entry of `i^k • P^{a, b}` has either vanishing real part or vanishing imaginary part
  have haxis : (Complex.I ^ (k : ℕ) • pauliOp a b) x₁ x₂ = 0 ∨
      ((Complex.I ^ (k : ℕ) • pauliOp a b) x₁ x₂).re = 0 ∨
      ((Complex.I ^ (k : ℕ) • pauliOp a b) x₁ x₂).im = 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, pauliOp_apply]
    split_ifs with hx
    · right
      have hre_im : ∀ m : ℕ, (Complex.I ^ m).re = 0 ∨ (Complex.I ^ m).im = 0 := by
        intro m
        induction m with
        | zero => right; simp
        | succ m ih =>
          rw [pow_succ]
          rcases ih with h | h
          · right; simp [Complex.mul_im, h]
          · left; simp [Complex.mul_re, h]
      have hnegI : (-Complex.I : ℂ) = Complex.I ^ 3 := by
        calc (-Complex.I : ℂ) = Complex.I ^ 2 * Complex.I := by rw [Complex.I_sq]; ring
          _ = Complex.I ^ 3 := by ring
      rw [hnegI, ← pow_mul, ← mul_assoc, ← pow_add]
      rcases hre_im ((k : ℕ) + 3 * dotNat a b) with h | h
      · left; simp [Complex.mul_re, h]
      · right; simp [Complex.mul_im, h]
    · left; simp
  have hsqrt_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  rw [← hentry_eq] at haxis
  rcases haxis with h0 | hre | him
  · have := congrArg Complex.re h0
    rw [exp_I_pi_div_four_re_im.1, Complex.zero_re] at this
    exact hsqrt_ne this
  · rw [exp_I_pi_div_four_re_im.1] at hre
    exact hsqrt_ne hre
  · rw [exp_I_pi_div_four_re_im.2] at him
    exact hsqrt_ne him

private theorem unitaryDist_controlledTGate_one :
    0 < unitaryDist controlledTGate 1 ∧ unitaryDist controlledTGate 1 < epsLevel 2 := by
  have htr : (controlledTGate.1 * (1 : Gate 2).1ᴴ).trace =
      3 + Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [Submonoid.coe_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace]
    have hsum : (∑ x : Fin 2 → Bool, controlledTGate.1 x x) =
        (∑ x ∈ Finset.univ.erase (fun _ : Fin 2 ↦ true), (1 : ℂ)) +
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : Fin 2 ↦ true))]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (by simp [controlledTGate])
      have hne : x ≠ fun _ ↦ true := (Finset.mem_erase.mp hx).1
      simp [controlledTGate, hne]
    have hcard : (Finset.univ.erase (fun _ : Fin 2 ↦ true) : Finset (Fin 2 → Bool)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      norm_num
    simpa [Matrix.diag, hcard] using hsum
  have hnorm_sq : ‖(controlledTGate.1 * (1 : Gate 2).1ᴴ).trace‖ ^ 2 = 10 + 3 * Real.sqrt 2 := by
    rw [htr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (3 + Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).re =
        3 + Real.sqrt 2 / 2 := by
      rw [Complex.add_re, exp_I_pi_div_four_re_im.1]
      norm_num
    have him : (3 + Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).im = Real.sqrt 2 / 2 := by
      rw [Complex.add_im, exp_I_pi_div_four_re_im.2]
      norm_num
    rw [hre, him]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdist_sq : unitaryDist controlledTGate 1 ^ 2 = (6 - 3 * Real.sqrt 2) / 16 := by
    rw [unitaryDist_sq_eq_one_sub, hnorm_sq]
    norm_num
    ring
  have hsqrt_gt : (4 : ℝ) / 3 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos_sq : 0 < unitaryDist controlledTGate 1 ^ 2 := by
    rw [hdist_sq]
    linarith
  have hlt_sq : unitaryDist controlledTGate 1 ^ 2 < epsLevel 2 ^ 2 := by
    rw [hdist_sq, epsLevel_two_sq]
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have h0 : unitaryDist controlledTGate 1 = 0 :=
      le_antisymm hle (unitaryDist_nonneg _ _)
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hpos_sq
    exact lt_irrefl 0 hpos_sq
  · nlinarith [unitaryDist_nonneg controlledTGate 1, epsLevel_pos 2]

/-- Unconditional non-degenerate intended-domain witness for Lemma 5 (`k = 2`), Lemma 7, and
Theorem 2 on `n = 2` qubits: `C = CNOT ∈ 𝒞_2 \ 𝒫_2` is an entangling Clifford unitary,
`U = CNOT · Controlled-T ∉ 𝒞_2` is genuinely non-Clifford, and `0 < D(U, C) < ε^{(2)}`. -/
theorem nondegenerate_witness_theorem2 :
    ∃ (C : cliffordGroup 2) (U : Gate 2),
      C.1 ∉ pauliGroup 2 ∧ U ∉ cliffordGroup 2 ∧
      0 < unitaryDist U C.1 ∧ unitaryDist U C.1 < epsLevel 2 := by
  let gCNOT := placeCNOT (0 : Fin 2) 1 (by decide)
  have hCNOT_mem : gCNOT.matrix ∈ cliffordGroup 2 :=
    placeCNOT_mem_cliffordGroup (0 : Fin 2) 1 (by decide)
  let C : cliffordGroup 2 := ⟨gCNOT.matrix, hCNOT_mem⟩
  let U : Gate 2 := C.1 * controlledTGate
  refine ⟨C, U, ?_, ?_, ?_, ?_⟩
  · intro hP
    have h1 : cliffordSymplectic 2 C = 1 := by
      obtain ⟨k, a, b, hEq⟩ := (mem_pauliGroup_iff C.1).mp hP
      refine (cliffordSymplectic_eq_one_iff C).mpr ⟨a, b, ?_⟩
      exact (upToGlobalPhase_iff_exists_norm_one _ _).mpr
        ⟨Complex.I ^ (k : ℕ), by rw [norm_pow, Complex.norm_I, one_pow],
          by simpa only [coe_pauliOpUnitary] using hEq⟩
    have hsymp : (cliffordSymplectic 2 C).1 = sympCNOTMat (0 : Fin 2) 1 :=
      cliffordSymplectic_placeCNOT (0 : Fin 2) 1 (by decide)
    have h10 := congrFun (congrFun (hsymp.symm.trans (congrArg Subtype.val h1))
      (Sum.inr 1)) (Sum.inr 0)
    simp [sympCNOTMat_eq, elemTransvection_eq] at h10
  · intro hU
    have hT : controlledTGate ∈ cliffordGroup 2 := by
      have h : C.1⁻¹ * U = controlledTGate := by simp [U]
      rw [← h]
      exact (cliffordGroup 2).mul_mem ((cliffordGroup 2).inv_mem C.2) hU
    exact controlledTGate_not_mem_cliffordGroup hT
  · have hdist : unitaryDist U C.1 = unitaryDist controlledTGate 1 := by
      calc unitaryDist (C.1 * controlledTGate) C.1
          = unitaryDist (C.1 * controlledTGate) (C.1 * 1) := by rw [mul_one]
        _ = unitaryDist controlledTGate 1 := unitaryDist_mul_left C.1 controlledTGate 1
    rw [hdist]
    exact unitaryDist_controlledTGate_one.1
  · have hdist : unitaryDist U C.1 = unitaryDist controlledTGate 1 := by
      calc unitaryDist (C.1 * controlledTGate) C.1
          = unitaryDist (C.1 * controlledTGate) (C.1 * 1) := by rw [mul_one]
        _ = unitaryDist controlledTGate 1 := unitaryDist_mul_left C.1 controlledTGate 1
    rw [hdist]
    exact unitaryDist_controlledTGate_one.2

end Papers.arxiv_2505_08069
