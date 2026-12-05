module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2508_03826.Defs
public import Papers.arxiv_2508_03826.KleeneSchutzenberger
public import Papers.arxiv_2508_03826.SRE
public import Papers.arxiv_2508_03826.Testing
public import Papers.arxiv_2508_03826.Truncation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# `ℓ_∞`-Identity Testing and Joint Non-Vacuity Witnesses

Formalization of Appendix B (`alg:linfty`, `lemma:infity-1`, `lemma:infity-2`, `main.tex:873-932`)
of Smayan Agarwal, Shobhit Singh, and Aalok Thakkar, *Identity Testing for Stochastic Languages*
(`arXiv:2508.03826`), together with concrete joint non-vacuity witnesses on the binary alphabet
`Bool`.

## Main definitions

- `Papers.arxiv_2508_03826.heavyHitters`: the `ε`-heavy-hitter set `{w | ε ≤ P(w)}`.
- `Papers.arxiv_2508_03826.empiricalProb`: empirical frequency of an element in `N` i.i.d. draws.
- `Papers.arxiv_2508_03826.linftyStage2Accept` and
  `Papers.arxiv_2508_03826.linftyTwoStageTester`: two-stage `ℓ_∞` identity tester combining
  heavy-hitter discovery (`lemma:infity-1`) and uniform empirical convergence (`lemma:infity-2`).

## Main results

- `Papers.arxiv_2508_03826.heavyHitters_covered_prob_ge` (`lemma:infity-1`, `main.tex:905-915`).
- `Papers.arxiv_2508_03826.empirical_linfty_error_prob_le` (`lemma:infity-2`, `main.tex:917-929`),
  reusing `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
- `Papers.arxiv_2508_03826.linfty_twoStage_tester_correct` (`alg:linfty`, `main.tex:876-903`).
- `Papers.arxiv_2508_03826.witness_kleene_schutzenberger`,
  `Papers.arxiv_2508_03826.witness_sre_testing`, and
  `Papers.arxiv_2508_03826.witness_linfty_testing`: non-degenerate joint non-vacuity witnesses
  on `Bool`.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal
open Cslib.DistributionTesting Cslib.Probability.PMF Filter Topology

public section

section OuterMeasureHelpers

private theorem toOuterMeasure_le_one {β : Type*} (μ : PMF β) (s : Set β) :
    μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum fun x ↦ Set.indicator_le_self s μ x

private theorem toOuterMeasure_ne_top {β : Type*} (μ : PMF β) (s : Set β) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one μ s)

private theorem toOuterMeasure_map_apply {γ δ : Type*} (μ : PMF γ) (g : γ → δ) (E : Set δ) :
    (μ.map g).toOuterMeasure E = μ.toOuterMeasure (g ⁻¹' E) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ y : δ,
      E.indicator (μ.map g) y = ∑' x : γ, if y = g x then (g ⁻¹' E).indicator μ x else 0 := by
    intro y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, PMF.map_apply]
      refine tsum_congr fun x ↦ ?_
      by_cases hgx : y = g x
      · subst hgx
        have hx : x ∈ g ⁻¹' E := hy
        simp [Set.indicator_of_mem hx]
      · simp [hgx]
    · rw [Set.indicator_of_notMem hy]
      have hz : ∀ x : γ, (if y = g x then (g ⁻¹' E).indicator μ x else 0) = 0 := by
        intro x
        by_cases hgx : y = g x
        · subst hgx
          have hx : x ∉ g ⁻¹' E := hy
          simp [Set.indicator_of_notMem hx]
        · simp [hgx]
      simp [hz]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (g x)]
  · simp
  · intro y hy; simp [hy]

private theorem toOuterMeasure_biUnion_finset_toReal_le {β ι : Type*} (μ : PMF β)
    (S : Finset ι) (E : ι → Set β) :
    (μ.toOuterMeasure (⋃ i ∈ S, E i)).toReal ≤ ∑ i ∈ S, (μ.toOuterMeasure (E i)).toReal := by
  have hle : μ.toOuterMeasure (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, μ.toOuterMeasure (E i) :=
    MeasureTheory.measure_biUnion_finset_le S E
  have hne : ∑ i ∈ S, μ.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top μ (E i)
  calc (μ.toOuterMeasure (⋃ i ∈ S, E i)).toReal
      ≤ (∑ i ∈ S, μ.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hne hle
    _ = ∑ i ∈ S, (μ.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top μ (E i)

private theorem toOuterMeasure_compl_toReal {β : Type*} (μ : PMF β) (s : Set β) :
    (μ.toOuterMeasure sᶜ).toReal = 1 - (μ.toOuterMeasure s).toReal := by
  have hadd : (μ.toOuterMeasure s).toReal + (μ.toOuterMeasure sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (toOuterMeasure_ne_top μ s) (toOuterMeasure_ne_top μ sᶜ),
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : (fun x : β ↦ s.indicator μ x + sᶜ.indicator μ x) = fun x ↦ μ x := by
      ext x
      by_cases hx : x ∈ s
      · have hnot : x ∉ sᶜ := not_not.mpr hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ sᶜ from hx)]
    rw [hpt, μ.tsum_coe, ENNReal.toReal_one]
  linarith

end OuterMeasureHelpers

section HeavyHitters

variable {A : Type*}

/-- The set `H_ε = {w | P(w) ≥ ε}` of `ε`-heavy words (`lemma:infity-1`, `main.tex:907`). -/
def heavyHitters (P : StochasticLanguage A) (ε : ℝ) : Set (NonemptyWord A) :=
  { w | ε ≤ P w }

/-- For `ε > 0`, the heavy-hitter set `H_ε` is finite. -/
theorem heavyHitters_finite (P : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) :
    (heavyHitters P ε).Finite := by
  have htend : Tendsto (fun w : NonemptyWord A ↦ P w) cofinite (𝓝 0) :=
    P.summable.tendsto_cofinite_zero
  have hev : ∀ᶠ w : NonemptyWord A in cofinite, P w < ε :=
    htend.eventually (Iio_mem_nhds hε)
  have hfin : { w : NonemptyWord A | ¬ P w < ε }.Finite := Filter.eventually_cofinite.mp hev
  simpa [heavyHitters, not_lt] using hfin

/-- At most `1 / ε` words can have probability `≥ ε` (`main.tex:912`). -/
theorem heavyHitters_card_le (P : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (NonemptyWord A)) (hS : ∀ w ∈ S, w ∈ heavyHitters P ε) :
    (S.card : ℝ) ≤ 1 / ε := by
  have hsum : (S.card : ℝ) * ε ≤ 1 := by
    have h1 : (S.card : ℝ) * ε = ∑ _w ∈ S, ε := by simp
    have h2 : ∑ _w ∈ S, ε ≤ ∑ w ∈ S, P w := Finset.sum_le_sum fun w hw ↦ hS w hw
    have hP_has : HasSum (fun w : NonemptyWord A ↦ P w) 1 := by
      simpa [StochasticLanguage.apply_eq_prob] using P.hasSum_one
    have h3 : ∑ w ∈ S, P w ≤ 1 := by
      rw [← hP_has.tsum_eq]
      exact hP_has.summable.sum_le_tsum S fun w _ ↦ P.apply_nonneg w
    linarith
  exact (le_div_iff₀ hε).mpr (by linarith)

private theorem missProb_single_eq_pow (P : StochasticLanguage A) (w : NonemptyWord A) (N : ℕ) :
    ((iid P.toPMF N).toOuterMeasure {v : Fin N → NonemptyWord A | ∀ i : Fin N, v i ≠ w}).toReal =
      (1 - P w) ^ N := by
  classical
  let f : NonemptyWord A → Bool := fun u ↦ decide (u = w)
  let q : PMF Bool := P.toPMF.map f
  have hq_true : (q true).toReal = P w := by
    rw [PMF.map_apply, tsum_eq_single w]
    · simp [f, P.apply_nonneg]
    · intro u hu; simp [f, hu]
  have hq_false : (q false).toReal = 1 - P w := by
    have hsum : (q true).toReal + (q false).toReal = 1 := by
      have hts : q true + q false = 1 := by
        have := q.tsum_coe
        rw [tsum_bool, add_comm] at this
        exact this
      rw [← ENNReal.toReal_add (q.apply_ne_top true) (q.apply_ne_top false), hts,
        ENNReal.toReal_one]
    linarith
  have hpre :
      {v : Fin N → NonemptyWord A | ∀ i : Fin N, v i ≠ w} =
      (fun v : Fin N → NonemptyWord A ↦ fun i : Fin N ↦ f (v i)) ⁻¹' {fun _ : Fin N ↦ false} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, f, decide_eq_false_iff_not]
    rfl
  rw [hpre, ← toOuterMeasure_map_apply, ← iid_map, PMF.toOuterMeasure_apply_singleton, iid_apply,
    ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hq_false]

/-- Exponential upper bound on the probability of missing at least one `ε`-heavy word in `N`
i.i.d. draws (`main.tex:912-913`). -/
theorem heavyHitters_missProb_le (P : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ((iid P.toPMF N).toOuterMeasure
      {v : Fin N → NonemptyWord A | ∃ w ∈ heavyHitters P ε, ∀ i : Fin N, v i ≠ w}).toReal ≤
      (1 / ε) * Real.exp (-ε * (N : ℝ)) := by
  by_cases hε1 : 1 < ε
  · have hempty : heavyHitters P ε = ∅ := by
      ext w
      simp only [heavyHitters, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hle1 : P w ≤ 1 := by
        have h := le_hasSum P.hasSum_one w (fun u _ ↦ P.nonneg u)
        simpa [StochasticLanguage.apply_eq_prob] using h
      linarith
    have hset :
        {v : Fin N → NonemptyWord A | ∃ w ∈ heavyHitters P ε, ∀ i : Fin N, v i ≠ w} = ∅ := by
      simp [hempty]
    rw [hset]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · push Not at hε1
    let S : Finset (NonemptyWord A) := (heavyHitters_finite P hε).toFinset
    have hunion :
        {v : Fin N → NonemptyWord A | ∃ w ∈ heavyHitters P ε, ∀ i : Fin N, v i ≠ w} =
        ⋃ w ∈ S, {v : Fin N → NonemptyWord A | ∀ i : Fin N, v i ≠ w} := by
      ext v
      simp [S, Set.Finite.mem_toFinset]
    rw [hunion]
    have hcard : (S.card : ℝ) ≤ 1 / ε :=
      heavyHitters_card_le P hε S fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw
    have hexp_le : (1 - ε) ^ N ≤ Real.exp (-ε * (N : ℝ)) := by
      have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
      calc (1 - ε) ^ N ≤ (Real.exp (-ε)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
        _ = Real.exp ((N : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) N).symm
        _ = Real.exp (-ε * (N : ℝ)) := by ring_nf
    calc ((iid P.toPMF N).toOuterMeasure
            (⋃ w ∈ S, {v : Fin N → NonemptyWord A | ∀ i : Fin N, v i ≠ w})).toReal
        ≤ ∑ w ∈ S, ((iid P.toPMF N).toOuterMeasure
            {v : Fin N → NonemptyWord A | ∀ i : Fin N, v i ≠ w}).toReal :=
          toOuterMeasure_biUnion_finset_toReal_le (iid P.toPMF N) S _
      _ = ∑ w ∈ S, (1 - P w) ^ N := by
          refine Finset.sum_congr rfl fun w _ ↦ missProb_single_eq_pow P w N
      _ ≤ ∑ _w ∈ S, Real.exp (-ε * (N : ℝ)) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw_ge : ε ≤ P w := (Set.Finite.mem_toFinset _).mp hw
          have hle1 : P w ≤ 1 := by
            have h := le_hasSum P.hasSum_one w (fun u _ ↦ P.nonneg u)
            simpa [StochasticLanguage.apply_eq_prob] using h
          exact (pow_le_pow_left₀ (by linarith) (by linarith) N).trans hexp_le
      _ = (S.card : ℝ) * Real.exp (-ε * (N : ℝ)) := by simp
      _ ≤ (1 / ε) * Real.exp (-ε * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

/-- **Lemma (`lemma:infity-1`, `main.tex:905-915`)**:
drawing `N ≥ (1 / ε) * log(1 / (ε * δ))` i.i.d. samples from `P` ensures that with probability at
least `1 - δ`, every `ε`-heavy word `w ∈ H_ε` appears at least once. -/
theorem heavyHitters_covered_prob_ge (P : StochasticLanguage A) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN : Real.log (1 / (ε * δ)) / ε ≤ (N : ℝ)) :
    1 - δ ≤ ((iid P.toPMF N).toOuterMeasure
      {v : Fin N → NonemptyWord A | ∀ w ∈ heavyHitters P ε, ∃ i : Fin N, v i = w}).toReal := by
  have hmiss : ((iid P.toPMF N).toOuterMeasure
      {v : Fin N → NonemptyWord A | ∃ w ∈ heavyHitters P ε, ∀ i : Fin N, v i ≠ w}).toReal ≤ δ := by
    refine (heavyHitters_missProb_le P hε N).trans ?_
    have hmul : Real.log (1 / (ε * δ)) ≤ ε * (N : ℝ) := by
      have h := (div_le_iff₀ hε).mp hN
      linarith
    have hexp : Real.exp (-ε * (N : ℝ)) ≤ ε * δ := by
      have h1 : Real.exp (-ε * (N : ℝ)) ≤ Real.exp (-Real.log (1 / (ε * δ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-Real.log (1 / (ε * δ))) = ε * δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      rwa [h2] at h1
    calc (1 / ε) * Real.exp (-ε * (N : ℝ)) ≤ (1 / ε) * (ε * δ) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ := by field_simp
  have hcompl :
      {v : Fin N → NonemptyWord A | ∀ w ∈ heavyHitters P ε, ∃ i : Fin N, v i = w} =
      {v : Fin N → NonemptyWord A | ∃ w ∈ heavyHitters P ε, ∀ i : Fin N, v i ≠ w}ᶜ := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rfl
  rw [hcompl, toOuterMeasure_compl_toReal]
  linarith

end HeavyHitters

section UniformEmpiricalConvergence

/-- Empirical probability `#{i | v i = x} / N` of an element `x` in `N` samples. -/
noncomputable def empiricalProb {β : Type*} [DecidableEq β] {N : ℕ}
    (v : Fin N → β) (x : β) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) / (N : ℝ)

/-- Single-point Hoeffding bound for empirical frequencies on any (possibly infinite) domain `β`,
reusing `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul` on `Bool`. -/
theorem empiricalProb_hoeffding {β : Type*} [DecidableEq β] (Q : PMF β) (x : β)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    ((iid Q N).toOuterMeasure {v : Fin N → β | ε ≤ |empiricalProb v x - (Q x).toReal|}).toReal ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  let f : β → Bool := fun y ↦ decide (y = x)
  let q : PMF Bool := Q.map f
  have hq_true : (q true).toReal = (Q x).toReal := by
    have hqeq : q true = Q x := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp [f]
      · intro y hy; simp [f, hy]
    rw [hqeq]
  let score : Fin N → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (i : Fin N) (b : Bool), b ∈ q.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hhoef := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin N ↦ q) score hscore hε
  rw [Fintype.card_fin, ← iid_eq_pi] at hhoef
  have hmean : (∑ _i : Fin N, ∑ b : Bool, (q b).toReal * score _i b) = (N : ℝ) * (Q x).toReal := by
    have hinner : ∀ i : Fin N, ∑ b : Bool, (q b).toReal * score i b = (Q x).toReal := by
      intro i
      simp [score, hq_true]
    simp_rw [hinner]
    simp
  rw [hmean] at hhoef
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpre :
      {v : Fin N → β | ε ≤ |empiricalProb v x - (Q x).toReal|} =
      (fun v : Fin N → β ↦ fun i : Fin N ↦ f (v i)) ⁻¹'
        {w : Fin N → Bool |
          (N : ℝ) * ε ≤ |(∑ i : Fin N, score i (w i)) - (N : ℝ) * (Q x).toReal|} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, empiricalProb]
    have hsum_eq : (∑ i : Fin N, score i (f (v i))) =
        ((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) := by
      simp [score, f, Finset.sum_boole]
    rw [hsum_eq]
    have hdiv :
        |((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) / (N : ℝ) - (Q x).toReal| =
        |((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) - (N : ℝ) * (Q x).toReal| /
          (N : ℝ) := by
      have hsub : ((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) / (N : ℝ) - (Q x).toReal =
          (((Finset.univ.filter fun i : Fin N ↦ v i = x).card : ℝ) - (N : ℝ) * (Q x).toReal) /
            (N : ℝ) := by
        have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
        field_simp
      rw [hsub, abs_div, abs_of_pos hN_pos]
    rw [hdiv, le_div_iff₀ hN_pos, mul_comm ε (N : ℝ)]
  rw [hpre, ← toOuterMeasure_map_apply, ← iid_map]
  exact hhoef

/-- Union-bound exponential tail for uniform empirical `ℓ_∞` error over any finite set `H`. -/
theorem empirical_linfty_error_prob_le_exp {β : Type*} [DecidableEq β] (Q : PMF β)
    (H : Finset β) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    ((iid Q N).toOuterMeasure
      {v : Fin N → β | ∃ x ∈ H, ε ≤ |empiricalProb v x - (Q x).toReal|}).toReal ≤
      2 * (H.card : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have hunion :
      {v : Fin N → β | ∃ x ∈ H, ε ≤ |empiricalProb v x - (Q x).toReal|} =
      ⋃ x ∈ H, {v : Fin N → β | ε ≤ |empiricalProb v x - (Q x).toReal|} := by
    ext v; simp
  rw [hunion]
  calc ((iid Q N).toOuterMeasure
          (⋃ x ∈ H, {v : Fin N → β | ε ≤ |empiricalProb v x - (Q x).toReal|})).toReal
      ≤ ∑ x ∈ H, ((iid Q N).toOuterMeasure
          {v : Fin N → β | ε ≤ |empiricalProb v x - (Q x).toReal|}).toReal :=
        toOuterMeasure_biUnion_finset_toReal_le (iid Q N) H _
    _ ≤ ∑ _x ∈ H, 2 * Real.exp (-2 * (N : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ empiricalProb_hoeffding Q x hN hε
    _ = 2 * (H.card : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by simp; ring

/-- **Lemma (`lemma:infity-2`, `main.tex:917-929`)**:
for any distribution `Q` and finite domain/subset `H` of size `k = |H| > 0`, taking
`N ≥ log(2k / δ) / (2 ε²)` i.i.d. samples from `Q` ensures that
`Pr(∃ x ∈ H, |q̂(x) - Q(x)| ≥ ε) ≤ δ`. -/
theorem empirical_linfty_error_prob_le {β : Type*} [DecidableEq β] (Q : PMF β)
    (H : Finset β) (hH : 0 < H.card) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN_pos : 0 < N)
    (hN : Real.log (2 * (H.card : ℝ) / δ) / (2 * ε ^ 2) ≤ (N : ℝ)) :
    ((iid Q N).toOuterMeasure
      {v : Fin N → β | ∃ x ∈ H, ε ≤ |empiricalProb v x - (Q x).toReal|}).toReal ≤ δ := by
  refine (empirical_linfty_error_prob_le_exp Q H hN_pos hε.le).trans ?_
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hH
  have hmul : Real.log (2 * (H.card : ℝ) / δ) ≤ 2 * (N : ℝ) * ε ^ 2 := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * ε ^ 2)).mp hN
    linarith
  have hexp : Real.exp (-2 * (N : ℝ) * ε ^ 2) ≤ δ / (2 * (H.card : ℝ)) := by
    have h1 : Real.exp (-2 * (N : ℝ) * ε ^ 2) ≤ Real.exp (-Real.log (2 * (H.card : ℝ) / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log (2 * (H.card : ℝ) / δ)) = δ / (2 * (H.card : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [h2] at h1
  calc 2 * (H.card : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2)
      ≤ 2 * (H.card : ℝ) * (δ / (2 * (H.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ := by field_simp

end UniformEmpiricalConvergence

section TwoStageLinftyTester

variable {A : Type*}

/-- Stage-2 empirical `ℓ_∞` acceptance decision on a finite evaluation set `H` (`alg:linfty`). -/
noncomputable def linftyStage2Accept [DecidableEq A] {n : ℕ}
    (P : StochasticLanguage A) (H : Finset (NonemptyWord A)) (τ : ℝ)
    (v : Fin n → NonemptyWord A) : Bool :=
  decide (∀ x ∈ H, |empiricalProb v x - P x| ≤ τ)

/-- Combined two-stage `ℓ_∞` identity tester (`alg:linfty`, `main.tex:876-903`):
Stage 1 draws `N₁` samples from `Q` and augments their support with the known `ε`-heavy hitters
of `P`; Stage 2 draws `n` fresh samples from `Q` and checks `max_{x ∈ H} |q̂(x) - P(x)| ≤ ε`. -/
noncomputable def linftyTwoStageTester [DecidableEq A]
    (P : StochasticLanguage A) (ε : ℝ) (hε : 0 < ε) (N₁ n : ℕ) :
    (Fin (N₁ + n) → NonemptyWord A) → PMF Bool :=
  fun v ↦
    let v₁ : Fin N₁ → NonemptyWord A := fun i ↦ v (Fin.castAdd n i)
    let v₂ : Fin n → NonemptyWord A := fun j ↦ v (Fin.natAdd N₁ j)
    let H : Finset (NonemptyWord A) :=
      Finset.univ.image v₁ ∪ (heavyHitters_finite P hε).toFinset
    PMF.pure (linftyStage2Accept P H ε v₂)

private theorem acceptProb_split_add {β : Type*} (μ : PMF β) (N₁ n : ℕ)
    (A_fn : (Fin N₁ → β) → (Fin n → β) → Bool) :
    acceptProb (fun v : Fin (N₁ + n) → β ↦
        PMF.pure (A_fn (fun i ↦ v (Fin.castAdd n i)) (fun j ↦ v (Fin.natAdd N₁ j)))) μ =
      ∑' v₁ : Fin N₁ → β, (iid μ N₁ v₁).toReal *
        ((iid μ n).toOuterMeasure {v₂ | A_fn v₁ v₂ = true}).toReal := by
  let e : ((Fin N₁ → β) × (Fin n → β)) ≃ (Fin (N₁ + n) → β) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun v ↦ (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd N₁ j))
      left_inv := fun ⟨v₁, v₂⟩ ↦ by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun v ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
          simp [Fin.append_left, Fin.append_right] }
  have hiid_split : ∀ v₁ v₂, iid μ (N₁ + n) (Fin.append v₁ v₂) = iid μ N₁ v₁ * iid μ n v₂ := by
    intro v₁ v₂
    simp only [iid_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [acceptProb_eq, PMF.bind_apply, ← e.tsum_eq]
  have hinner : ∀ v₁ : Fin N₁ → β,
      (∑' v₂ : Fin n → β, iid μ (N₁ + n) (Fin.append v₁ v₂) *
        PMF.pure (A_fn v₁ v₂) true) =
      iid μ N₁ v₁ * (iid μ n).toOuterMeasure {v₂ | A_fn v₁ v₂ = true} := by
    intro v₁
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v₂ ↦ ?_
    rw [hiid_split v₁ v₂, mul_assoc]
    congr 1
    by_cases hA : A_fn v₁ v₂ = true
    · simp [hA]
    · simp [hA]
  have hprod_eq :
      (∑' p : (Fin N₁ → β) × (Fin n → β),
        iid μ (N₁ + n) (e p) * PMF.pure (A_fn (fun i ↦ e p (Fin.castAdd n i))
          (fun j ↦ e p (Fin.natAdd N₁ j))) true) =
      ∑' v₁ : Fin N₁ → β, iid μ N₁ v₁ * (iid μ n).toOuterMeasure {v₂ | A_fn v₁ v₂ = true} := by
    rw [tsum_prod']
    refine tsum_congr fun v₁ ↦ ?_
    have hsimp : (fun v₂ : Fin n → β ↦
        iid μ (N₁ + n) (e (v₁, v₂)) *
          PMF.pure (A_fn (fun i ↦ e (v₁, v₂) (Fin.castAdd n i))
            (fun j ↦ e (v₁, v₂) (Fin.natAdd N₁ j))) true) =
        fun v₂ ↦ iid μ (N₁ + n) (Fin.append v₁ v₂) * PMF.pure (A_fn v₁ v₂) true := by
      ext v₂; simp [e, Fin.append_left, Fin.append_right]
    rw [hsimp, hinner v₁]
  rw [hprod_eq, ENNReal.tsum_toReal_eq (fun v₁ ↦
    ENNReal.mul_ne_top ((iid μ N₁).apply_ne_top v₁) (toOuterMeasure_ne_top _ _))]
  refine tsum_congr fun v₁ ↦ ENNReal.toReal_mul

/-- **Correctness of the two-stage `ℓ_∞` identity tester (`alg:linfty`, `main.tex:876-903`)**:
combining `lemma:infity-1` (Stage 1) and `lemma:infity-2` (Stage 2), with
`N₁ ≥ log(2 / (ε * δ)) / ε` and `2 * (N₁ + ⌊1 / ε⌋₊) * exp(-2 * n * (ε / 2)²) ≤ δ / 2`:
- if `‖P - Q‖_∞ ≤ ε / 2`, the tester accepts with probability `≥ 1 - δ`;
- if `‖P - Q‖_∞ ≥ 2 * ε`, the tester accepts with probability `≤ δ`. -/
theorem linfty_twoStage_tester_correct [DecidableEq A]
    (P Q : StochasticLanguage A) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N₁ n : ℕ}
    (hn : 0 < n) (hN₁ : Real.log (2 / (ε * δ)) / ε ≤ (N₁ : ℝ))
    (hn_bound : 2 * ((N₁ : ℝ) + 1 / ε) * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2) ≤ δ / 2) :
    (linftyDist P Q ≤ ε / 2 →
      1 - δ ≤ acceptProb (linftyTwoStageTester P ε hε N₁ n) Q.toPMF) ∧
    (2 * ε ≤ linftyDist P Q →
      acceptProb (linftyTwoStageTester P ε hε N₁ n) Q.toPMF ≤ δ) := by
  let HP : Finset (NonemptyWord A) := (heavyHitters_finite P hε).toFinset
  let H_of (v₁ : Fin N₁ → NonemptyWord A) : Finset (NonemptyWord A) := Finset.univ.image v₁ ∪ HP
  have hH_card : ∀ v₁ : Fin N₁ → NonemptyWord A, ((H_of v₁).card : ℝ) ≤ (N₁ : ℝ) + 1 / ε := by
    intro v₁
    have h1 : (H_of v₁).card ≤ (Finset.univ.image v₁).card + HP.card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image v₁).card ≤ N₁ := by
      simpa using Finset.card_image_le (f := v₁) (s := Finset.univ)
    have h3 : (HP.card : ℝ) ≤ 1 / ε :=
      heavyHitters_card_le P hε HP fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw
    have h12 : ((H_of v₁).card : ℝ) ≤ (N₁ : ℝ) + (HP.card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 HP.card)
    linarith
  have hstage2_err : ∀ v₁ : Fin N₁ → NonemptyWord A,
      ((iid Q.toPMF n).toOuterMeasure
        {v₂ | ∃ x ∈ H_of v₁, ε / 2 ≤ |empiricalProb v₂ x - Q x|}).toReal ≤ δ / 2 := by
    intro v₁
    have h0 := empirical_linfty_error_prob_le_exp Q.toPMF (H_of v₁) hn (by positivity : 0 ≤ ε / 2)
    have heq : {v₂ : Fin n → NonemptyWord A | ∃ x ∈ H_of v₁, ε / 2 ≤ |empiricalProb v₂ x - Q x|} =
        {v₂ | ∃ x ∈ H_of v₁, ε / 2 ≤ |empiricalProb v₂ x - (Q.toPMF x).toReal|} := by
      ext v₂; simp [Q.apply_nonneg]
    rw [heq]
    exact h0.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hH_card v₁) zero_le_two) (Real.exp_nonneg _)).trans hn_bound)
  have hQ1_summ : Summable (fun v₁ : Fin N₁ → NonemptyWord A ↦ (iid Q.toPMF N₁ v₁).toReal) :=
    ENNReal.summable_toReal (by rw [(iid Q.toPMF N₁).tsum_coe]; exact ENNReal.one_ne_top)
  have hQ1_one : ∑' v₁ : Fin N₁ → NonemptyWord A, (iid Q.toPMF N₁ v₁).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v₁ ↦ (iid Q.toPMF N₁).apply_ne_top v₁),
      (iid Q.toPMF N₁).tsum_coe, ENNReal.toReal_one]
  have hprob_eq : acceptProb (linftyTwoStageTester P ε hε N₁ n) Q.toPMF =
      ∑' v₁ : Fin N₁ → NonemptyWord A, (iid Q.toPMF N₁ v₁).toReal *
        ((iid Q.toPMF n).toOuterMeasure {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal :=
    acceptProb_split_add Q.toPMF N₁ n (fun v₁ v₂ ↦ linftyStage2Accept P (H_of v₁) ε v₂)
  constructor
  · intro hclose
    rw [hprob_eq]
    have hinner : ∀ v₁ : Fin N₁ → NonemptyWord A,
        1 - δ / 2 ≤ ((iid Q.toPMF n).toOuterMeasure
          {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal := by
      intro v₁
      have hsub :
          {v₂ : Fin n → NonemptyWord A | linftyStage2Accept P (H_of v₁) ε v₂ = true}ᶜ ⊆
          {v₂ | ∃ x ∈ H_of v₁, ε / 2 ≤ |empiricalProb v₂ x - Q x|} := by
        intro v₂ hv₂
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, linftyStage2Accept,
          decide_eq_true_eq] at hv₂
        push Not at hv₂
        rcases hv₂ with ⟨x, hx, hgt⟩
        refine ⟨x, hx, ?_⟩
        have hPQ : |P x - Q x| ≤ ε / 2 := (abs_sub_le_linftyDist P Q x).trans hclose
        have htri := abs_sub_le (empiricalProb v₂ x) (Q x) (P x)
        rw [abs_sub_comm (Q x) (P x)] at htri
        linarith
      have hfail : ((iid Q.toPMF n).toOuterMeasure
          {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}ᶜ).toReal ≤ δ / 2 :=
        (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((iid Q.toPMF n).toOuterMeasure.mono hsub)).trans (hstage2_err v₁)
      have hc := toOuterMeasure_compl_toReal (iid Q.toPMF n)
        {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}
      linarith
    have hterm_summ : Summable (fun v₁ : Fin N₁ → NonemptyWord A ↦
        (iid Q.toPMF N₁ v₁).toReal *
          ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v₁ ↦ by
        have hle1 : ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (iid Q.toPMF n)
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true})
          simpa using h
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1) hQ1_summ
    have hle : (1 - δ / 2) * ∑' v₁, (iid Q.toPMF N₁ v₁).toReal ≤
        ∑' v₁, (iid Q.toPMF N₁ v₁).toReal *
          ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal := by
      rw [← tsum_mul_left]
      refine (hQ1_summ.mul_left (1 - δ / 2)).tsum_le_tsum (fun v₁ ↦ ?_) hterm_summ
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hinner v₁) ENNReal.toReal_nonneg
    rw [hQ1_one, mul_one] at hle
    linarith
  · intro hfar
    rw [hprob_eq]
    -- Since `‖P - Q‖_∞ ≥ 2 ε`, pick a witness word `w*` with `3 ε / 2 < |P w* - Q w*|`.
    have hex_w : ∃ w : NonemptyWord A, 3 * ε / 2 < |P w - Q w| := by
      by_contra hall
      push Not at hall
      have hle : linftyDist P Q ≤ 3 * ε / 2 := by
        rw [linftyDist_eq]
        by_cases hne : Nonempty (NonemptyWord A)
        · exact ciSup_le hall
        · have : IsEmpty (NonemptyWord A) := not_nonempty_iff.mp hne
          rw [Real.iSup_of_isEmpty]
          linarith
      linarith
    rcases hex_w with ⟨wstar, hwstar⟩
    have hheavy : wstar ∈ heavyHitters P ε ∨ wstar ∈ heavyHitters Q ε := by
      have hP_nn := P.apply_nonneg wstar
      have hQ_nn := Q.apply_nonneg wstar
      by_cases hPQ : Q wstar ≤ P wstar
      · left
        change ε ≤ P wstar
        rw [abs_of_nonneg (sub_nonneg.mpr hPQ)] at hwstar
        linarith
      · right
        change ε ≤ Q wstar
        rw [abs_of_neg (by linarith)] at hwstar
        linarith
    have hgood_v1 : ∀ v₁ : Fin N₁ → NonemptyWord A, wstar ∈ H_of v₁ →
        ((iid Q.toPMF n).toOuterMeasure
          {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤ δ / 2 := by
      intro v₁ hw_in
      have hsub :
          {v₂ : Fin n → NonemptyWord A | linftyStage2Accept P (H_of v₁) ε v₂ = true} ⊆
          {v₂ | ∃ x ∈ H_of v₁, ε / 2 ≤ |empiricalProb v₂ x - Q x|} := by
        intro v₂ hv₂
        simp only [Set.mem_ofPred_eq, linftyStage2Accept, decide_eq_true_eq] at hv₂
        refine ⟨wstar, hw_in, ?_⟩
        have h1 := hv₂ wstar hw_in
        have htri := abs_sub_le (P wstar) (empiricalProb v₂ wstar) (Q wstar)
        rw [abs_sub_comm (P wstar) (empiricalProb v₂ wstar)] at htri
        linarith
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iid Q.toPMF n).toOuterMeasure.mono hsub)).trans (hstage2_err v₁)
    have hterm_summ : Summable (fun v₁ : Fin N₁ → NonemptyWord A ↦
        (iid Q.toPMF N₁ v₁).toReal *
          ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v₁ ↦ by
        have hle1 : ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (iid Q.toPMF n)
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true})
          simpa using h
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1) hQ1_summ
    have hmiss_le :
        ((iid Q.toPMF N₁).toOuterMeasure {v₁ | wstar ∉ H_of v₁}).toReal ≤ δ / 2 := by
      rcases hheavy with hP_h | hQ_h
      · have hempty : {v₁ : Fin N₁ → NonemptyWord A | wstar ∉ H_of v₁} = ∅ := by
          ext v₁
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, H_of,
            Finset.mem_union]
          right
          exact (Set.Finite.mem_toFinset _).mpr hP_h
        rw [hempty]
        simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
      · have hsub : {v₁ : Fin N₁ → NonemptyWord A | wstar ∉ H_of v₁} ⊆
            {v₁ | ∃ w ∈ heavyHitters Q ε, ∀ i : Fin N₁, v₁ i ≠ w} := by
          intro v₁ hv₁
          refine ⟨wstar, hQ_h, fun i hi ↦ hv₁ ?_⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((iid Q.toPMF N₁).toOuterMeasure.mono hsub)
        refine h1.trans ((heavyHitters_missProb_le Q hε N₁).trans ?_)
        have hmul : Real.log (2 / (ε * δ)) ≤ ε * (N₁ : ℝ) := by
          have h := (div_le_iff₀ hε).mp hN₁
          linarith
        have hexp : Real.exp (-ε * (N₁ : ℝ)) ≤ ε * δ / 2 := by
          have h2 : Real.exp (-ε * (N₁ : ℝ)) ≤ Real.exp (-Real.log (2 / (ε * δ))) :=
            Real.exp_le_exp.mpr (by linarith)
          have h3 : Real.exp (-Real.log (2 / (ε * δ))) = ε * δ / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          rwa [h3] at h2
        calc (1 / ε) * Real.exp (-ε * (N₁ : ℝ)) ≤ (1 / ε) * (ε * δ / 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = δ / 2 := by field_simp
    have hpw : ∀ v₁ : Fin N₁ → NonemptyWord A,
        (iid Q.toPMF N₁ v₁).toReal *
          ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤
        (if wstar ∉ H_of v₁ then (iid Q.toPMF N₁ v₁).toReal else 0) +
          (δ / 2) * (iid Q.toPMF N₁ v₁).toReal := by
      intro v₁
      by_cases hw : wstar ∈ H_of v₁
      · simp only [hw, not_true_eq_false, ↓reduceIte, zero_add]
        rw [mul_comm (δ / 2)]
        exact mul_le_mul_of_nonneg_left (hgood_v1 v₁ hw) ENNReal.toReal_nonneg
      · simp only [hw, not_false_eq_true, ↓reduceIte]
        have hle1 : ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (iid Q.toPMF n)
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true})
          simpa using h
        have h1 : (iid Q.toPMF N₁ v₁).toReal * ((iid Q.toPMF n).toOuterMeasure
            {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal ≤
            (iid Q.toPMF N₁ v₁).toReal := mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
        have h2 : 0 ≤ (δ / 2) * (iid Q.toPMF N₁ v₁).toReal := by positivity
        linarith
    have hmiss_summ : Summable (fun v₁ : Fin N₁ → NonemptyWord A ↦
        if wstar ∉ H_of v₁ then (iid Q.toPMF N₁ v₁).toReal else 0) :=
      Summable.of_nonneg_of_le
        (fun v₁ ↦ by
          by_cases hw : wstar ∈ H_of v₁
          · simp only [hw, not_true_eq_false, ↓reduceIte, le_refl]
          · simp only [hw, not_false_eq_true, ↓reduceIte]; exact ENNReal.toReal_nonneg)
        (fun v₁ ↦ by
          by_cases hw : wstar ∈ H_of v₁
          · simp only [hw, not_true_eq_false, ↓reduceIte]; exact ENNReal.toReal_nonneg
          · simp only [hw, not_false_eq_true, ↓reduceIte, le_refl]) hQ1_summ
    have hmiss_eq :
        (∑' v₁ : Fin N₁ → NonemptyWord A,
          if wstar ∉ H_of v₁ then (iid Q.toPMF N₁ v₁).toReal else 0) =
        ((iid Q.toPMF N₁).toOuterMeasure {v₁ | wstar ∉ H_of v₁}).toReal := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun v₁ ↦
        ne_top_of_le_ne_top ((iid Q.toPMF N₁).apply_ne_top v₁) (Set.indicator_le_self _ _ v₁))]
      refine tsum_congr fun v₁ ↦ ?_
      by_cases hw : wstar ∈ H_of v₁
      · simp [hw]
      · simp [hw]
    calc ∑' v₁, (iid Q.toPMF N₁ v₁).toReal *
            ((iid Q.toPMF n).toOuterMeasure
              {v₂ | linftyStage2Accept P (H_of v₁) ε v₂ = true}).toReal
        ≤ ∑' v₁, ((if wstar ∉ H_of v₁ then (iid Q.toPMF N₁ v₁).toReal else 0) +
            (δ / 2) * (iid Q.toPMF N₁ v₁).toReal) :=
          hterm_summ.tsum_le_tsum hpw (hmiss_summ.add (hQ1_summ.mul_left (δ / 2)))
      _ = ((iid Q.toPMF N₁).toOuterMeasure {v₁ | wstar ∉ H_of v₁}).toReal +
            (δ / 2) * ∑' v₁, (iid Q.toPMF N₁ v₁).toReal := by
          rw [hmiss_summ.tsum_add (hQ1_summ.mul_left (δ / 2)), hmiss_eq, tsum_mul_left]
      _ ≤ δ / 2 + (δ / 2) * 1 := by rw [hQ1_one]; linarith
      _ = δ := by ring

end TwoStageLinftyTester

section NonVacuityWitnesses

/-- Non-degenerate binary-alphabet SRE: `1/2 · (δ_false)^*_{1/2} + 1/2 · (δ_true · δ_false)`. -/
noncomputable def binaryWitnessSRE : SRE Bool :=
  SRE.choice (1 / 2) (by norm_num) (by norm_num)
    (SRE.star (1 / 2) (by norm_num) (by norm_num) (SRE.char false))
    (SRE.concat (SRE.char true) (SRE.char false))

/-- Joint non-vacuity witness for `kleene_schutzenberger_stochastic` and `SRE.isSubexponential`
on the non-trivial binary alphabet `Bool` with an infinite-support, non-Dirac SRE. -/
theorem witness_kleene_schutzenberger :
    IsNonnegRationalStochasticLanguage (binaryWitnessSRE.eval : FormalSeries Bool ℝ) ∧
    IsSubexponentialDist binaryWitnessSRE.eval ∧
    binaryWitnessSRE.eval (NonemptyWord.singleton false) ≠ 0 ∧
    binaryWitnessSRE.eval
      ((NonemptyWord.singleton true).append (NonemptyWord.singleton false)) ≠ 0 := by
  refine ⟨(kleene_schutzenberger_stochastic _).mpr ⟨binaryWitnessSRE, rfl⟩,
    binaryWitnessSRE.isSubexponential, ?_, ?_⟩
  · have hval : binaryWitnessSRE.eval (NonemptyWord.singleton false) = 1 / 4 := by
      simp only [binaryWitnessSRE, SRE.eval_choice, convexComb_apply, SRE.eval_star,
        discountedKleeneStar_apply, SRE.eval_char, SRE.eval_concat, cauchyProdDist_apply,
        cauchyProd_singleton, NonemptyWord.length_singleton, Finset.sum_range_one,
        cauchyPowSucc_zero, diracDist_self]
      norm_num
    rw [hval]; norm_num
  · let w := (NonemptyWord.singleton true).append (NonemptyWord.singleton false)
    have hnn : 0 ≤ (SRE.star (1 / 2) (by norm_num) (by norm_num) (SRE.char false)).eval w :=
      StochasticLanguage.apply_nonneg _ w
    have hcat : (SRE.concat (SRE.char true) (SRE.char false)).eval w = 1 := by
      have hw : w = ⟨[true, false], List.cons_ne_nil true [false]⟩ := rfl
      rw [SRE.eval_concat, cauchyProdDist_apply, cauchyProd_eq_takeSplit_dropSplit]
      have hlen : w.length - 1 = 1 := rfl
      rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_one]
      have h1 : takeSplit w (finCongr hlen.symm 0) = NonemptyWord.singleton true := by
        apply NonemptyWord.ext; rw [takeSplit_toList]; rfl
      have h2 : dropSplit w (finCongr hlen.symm 0) = NonemptyWord.singleton false := by
        apply NonemptyWord.ext; rw [dropSplit_toList]; rfl
      rw [h1, h2, SRE.eval_char, SRE.eval_char, diracDist_self, diracDist_self, mul_one]
    have hge : (1 / 2 : ℝ) ≤ binaryWitnessSRE.eval w := by
      simp only [binaryWitnessSRE, SRE.eval_choice, convexComb_apply, hcat]
      linarith
    linarith

/-- Joint non-vacuity witness for the `ℓ₁` exact and tolerant SRE identity testers on `Bool`
at `ε = 1 / 4` and confidence `0.8 = 4 / 5`. -/
theorem witness_sre_testing :
    IsExactL1Tester (sreExactIdentityTester binaryWitnessSRE (1 / 4))
      binaryWitnessSRE.eval (1 / 4) (1 / 5) ∧
    IsTolerantL1Tester (sreTolerantIdentityTester binaryWitnessSRE (1 / 4))
      binaryWitnessSRE.eval (1 / 4) (5 * (1 / 4) / 3) (1 / 5) :=
  ⟨sreExactIdentityTester_correct binaryWitnessSRE (by norm_num),
   sreTolerantIdentityTester_correct binaryWitnessSRE (by norm_num)⟩

/-- Joint non-vacuity witness for the two-stage `ℓ_∞` identity tester (`alg:linfty`) on `Bool`
at `ε = 1 / 4` and `δ = 1 / 5`. -/
theorem witness_linfty_testing :
    ∃ (N₁ n : ℕ), 0 < n ∧
      ∀ Q : StochasticLanguage Bool,
        (linftyDist binaryWitnessSRE.eval Q ≤ (1 / 4) / 2 →
          1 - 1 / 5 ≤
            acceptProb (linftyTwoStageTester binaryWitnessSRE.eval (1 / 4) (by norm_num) N₁ n)
              Q.toPMF) ∧
        (2 * (1 / 4) ≤ linftyDist binaryWitnessSRE.eval Q →
          acceptProb (linftyTwoStageTester binaryWitnessSRE.eval (1 / 4) (by norm_num) N₁ n)
            Q.toPMF ≤ 1 / 5) := by
  let N₁ : ℕ := Nat.ceil (Real.log (2 / ((1 / 4 : ℝ) * (1 / 5))) / (1 / 4))
  have hN₁ : Real.log (2 / ((1 / 4 : ℝ) * (1 / 5))) / (1 / 4) ≤ (N₁ : ℝ) := Nat.le_ceil _
  let K : ℝ := (N₁ : ℝ) + 1 / (1 / 4 : ℝ)
  have hK_pos : 0 < K := by positivity
  let n : ℕ := Nat.ceil (Real.log (4 * K / (1 / 5)) / (2 * ((1 / 4 : ℝ) / 2) ^ 2)) + 1
  refine ⟨N₁, n, Nat.succ_pos _, fun Q ↦
    linfty_twoStage_tester_correct binaryWitnessSRE.eval Q (by norm_num) (by norm_num)
      (Nat.succ_pos _) hN₁ ?_⟩
  have hn_ge : Real.log (4 * K / (1 / 5)) / (2 * ((1 / 4 : ℝ) / 2) ^ 2) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (4 * K / (1 / 5)) / (2 * ((1 / 4 : ℝ) / 2) ^ 2))
    have h2 : (Nat.ceil (Real.log (4 * K / (1 / 5)) / (2 * ((1 / 4 : ℝ) / 2) ^ 2)) : ℝ) ≤
        (n : ℝ) := by simp only [n]; push_cast; linarith
    exact h1.trans h2
  have hmul : Real.log (4 * K / (1 / 5)) ≤ 2 * (n : ℝ) * ((1 / 4 : ℝ) / 2) ^ 2 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((1 / 4 : ℝ) / 2) ^ 2)).mp hn_ge
    linarith
  have hexp : Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) / 2) ^ 2) ≤ (1 / 5 : ℝ) / (4 * K) := by
    have h1 : Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) / 2) ^ 2) ≤
        Real.exp (-Real.log (4 * K / (1 / 5))) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log (4 * K / (1 / 5))) = (1 / 5 : ℝ) / (4 * K) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [h2] at h1
  calc 2 * K * Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) / 2) ^ 2)
      ≤ 2 * K * ((1 / 5 : ℝ) / (4 * K)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 5 : ℝ) / 2 := by field_simp; ring

end NonVacuityWitnesses

end

end Papers.arxiv_2508_03826
