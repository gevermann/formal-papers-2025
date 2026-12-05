module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.Enhancement
public import Papers.arxiv_2510_17329.WienerHopf
public import Papers.arxiv_2510_17329.WienerHopfUniqueness
import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Survival Probabilities and Inhomogeneous Wiener--Hopf Analysis

Formalizes Section 2.4 (equations `(2.26)`--`(2.34)`) and Appendix `\ref{app2}` of
`paper.tex` (`arXiv:2510.17329v1`): recursion and positivity of the
step survival probabilities `g_{n, k}`, Spitzer--Sparre Andersen generating function identity for
`g_{n, 0}` and `g_0 = ℰ^2` (`\ref{gzero}`), uniform bound `0 < g_k ≤ ℰ^2`, inhomogeneous
Wiener--Hopf equation (`\ref{ginhomo}`) and uniqueness of bounded solutions, generating series
`ĝ(z)` (`\ref{gprod}`), relation to `G_k` (`\ref{gggrel}`), strict monotonicity of `G_k`,
exponential asymptotic convergence of `g_k`, and rational Wiener--Hopf factorization (`\ref{gwh}`).

## Main declarations

* `Papers.«arxiv-2510.17329».survivalProbStep_zero`,
  `Papers.«arxiv-2510.17329».survivalProbStep_succ`,
  `Papers.«arxiv-2510.17329».survivalProbStep_nonneg`,
  `Papers.«arxiv-2510.17329».survivalProbStep_le_one`,
  `Papers.«arxiv-2510.17329».survivalProbStep_pos_self`: recursion and bounds for `g_{n, k}`.
* `Papers.«arxiv-2510.17329».tsum_survivalProbStep_zero_mul_pow`,
  `Papers.«arxiv-2510.17329».summable_survivalProbStep`,
  `Papers.«arxiv-2510.17329».survivalGreen_zero`, `Papers.«arxiv-2510.17329».survivalGreen_le`,
  `Papers.«arxiv-2510.17329».survivalGreen_nonneg`, `Papers.«arxiv-2510.17329».survivalGreen_pos`:
  summability, `g_0 = ℰ^2`, and `0 < g_k ≤ ℰ^2`.
* `Papers.«arxiv-2510.17329».survivalGreen_eq`,
  `Papers.«arxiv-2510.17329».inhomWienerHopfGenFun_eq`,
  `Papers.«arxiv-2510.17329».existsUnique_inhomWienerHopfSol`: inhomogeneous Wiener--Hopf
  equation (`\ref{ginhomo}`) and bounded uniqueness.
* `Papers.«arxiv-2510.17329».survivalGenFun_eq`,
  `Papers.«arxiv-2510.17329».survivalGenFun_eq_mul_homWienerHopfGenFun`,
  `Papers.«arxiv-2510.17329».survivalGreen_succ`,
  `Papers.«arxiv-2510.17329».homWienerHopfSeq_strictMono`,
  `Papers.«arxiv-2510.17329».survivalGreen_asymptotic`,
  `Papers.«arxiv-2510.17329».survivalGreen_tendsto`,
  `Papers.«arxiv-2510.17329».survivalRat`,
  `Papers.«arxiv-2510.17329».survivalGenFun_eq_survivalRat`,
  `Papers.«arxiv-2510.17329».survivalRat_mul_inv`: generating series (`\ref{gprod}`), link to
  `G_k` (`\ref{gggrel}`), exponential convergence, and rational Wiener--Hopf product (`\ref{gwh}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.4 (`\ref{ginhomo}`--`\ref{gwh}`), and Appendix `\ref{app2}`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter PaperLib.Probability

public section

/-! ### Section 2.4: Step Survival Recursion and Positivity -/

/-- Nonnegativity `0 ≤ g_{n, k}` of step survival probabilities. -/
theorem survivalProbStep_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    0 ≤ survivalProbStep hρ n k := by
  rw [survivalProbStep_def]; exact measureReal_nonneg

/-- Upper bound `g_{n, k} ≤ 1` on step survival probabilities. -/
theorem survivalProbStep_le_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    survivalProbStep hρ n k ≤ 1 := by
  rw [survivalProbStep_def]; exact measureReal_le_one

/-- Initial condition `g_{0, k} = δ_{k 0}` for step survival probabilities. -/
theorem survivalProbStep_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    survivalProbStep hρ 0 k = if k = 0 then 1 else 0 := by
  rw [survivalProbStep_def, walkLaw_def]
  have hset : {ω : ℕ → ℤ | (∀ i ≤ 0, 0 ≤ ω i) ∧ ω 0 = (k : ℤ)} =
      (fun ω : ℕ → ℤ ↦ ω 0) ⁻¹' {(k : ℤ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ by rw [Nat.le_zero.mp hi, h]; omega, h⟩⟩
  rw [hset, Measure.real_def,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    TauCeti.Probability.markovChainLaw_map_eval_zero,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Backward recursion `g_{n + 1, k} = ∑'_{j ≥ 0} ρ_{k - j} g_{n, j}` for step survival
probabilities. -/
theorem survivalProbStep_succ {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    survivalProbStep hρ (n + 1) k =
      ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * survivalProbStep hρ n j := by
  let ν : Measure ℤ := Measure.dirac (0 : ℤ)
  let κ : Kernel ℤ ℤ := (stepPMF hρ).toMeasure.additiveWalk
  let pref : (ℕ → ℤ) → (Fin (n + 1) → ℤ) := fun ω i ↦ ω i.1
  let pair : (ℕ → ℤ) → (Fin (n + 1) → ℤ) × ℤ := fun ω ↦ (pref ω, ω (n + 1))
  let A : Set (Fin (n + 1) → ℤ) := {w | ∀ i : Fin (n + 1), 0 ≤ w i}
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  have hevent : {ω : ℕ → ℤ | (∀ i ≤ n + 1, 0 ≤ ω i) ∧ ω (n + 1) = (k : ℤ)} =
      pair ⁻¹' (A ×ˢ {(k : ℤ)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      pair, pref, A]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.le_of_lt i.2), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    intro i hi; rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact h1 ⟨i, hlt⟩
    · rw [h2]; omega
  have hκ_apply : ∀ z : ℤ, κ z {(k : ℤ)} = ENNReal.ofReal (ρ ((k : ℤ) - z)) := fun z ↦ by
    dsimp [κ]; rw [Measure.additiveWalk_apply' _ z (measurableSet_singleton _)]
    have hpre : (fun b : ℤ ↦ z + b) ⁻¹' {(k : ℤ)} = {(k : ℤ) - z} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    rw [hpre, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, stepPMF_apply]
  have hpref_j : ∀ j : ℕ, ((walkLaw hρ).map pref) (A ∩ {w | w (Fin.last n) = (j : ℤ)}) =
      (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (j : ℤ)} := fun j ↦ by
    rw [Measure.map_apply (by fun_prop) (hA_meas.inter MeasurableSet.of_discrete)]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, pref,
      Fin.val_last, A]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, Nat.lt_succ_of_le hi⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2⟩⟩
  have hmeas_eq : (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ n + 1, 0 ≤ ω i) ∧ ω (n + 1) = (k : ℤ)} =
      ∑ j ∈ Finset.range (k + K + 1), ENNReal.ofReal (ρ ((k : ℤ) - (j : ℤ))) *
        (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (j : ℤ)} := by
    rw [hevent, ← Measure.map_apply (by fun_prop) (hA_meas.prod (measurableSet_singleton _)),
      walkLaw_def,
      show (TauCeti.Probability.markovChainLaw ν κ).map pair =
        ((TauCeti.Probability.markovChainLaw ν κ).map pref) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) from
        TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n,
      Measure.compProd_apply_prod hA_meas (measurableSet_singleton _)]
    have hintegrand : Set.EqOn
        (fun w : Fin (n + 1) → ℤ ↦
          κ.comap (fun w : Fin (n + 1) → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) w {(k : ℤ)})
        (fun w : Fin (n + 1) → ℤ ↦ ∑ j ∈ Finset.range (k + K + 1),
          ({w' : Fin (n + 1) → ℤ | w' (Fin.last n) = (j : ℤ)}).indicator
            (fun _ ↦ ENNReal.ofReal (ρ ((k : ℤ) - (j : ℤ)))) w) A := fun w hw ↦ by
      simp only [Kernel.comap_apply, hκ_apply]
      have hw_nn : 0 ≤ w (Fin.last n) := hw (Fin.last n)
      by_cases hlt : w (Fin.last n) < (k + K + 1 : ℤ)
      · set j₀ : ℕ := (w (Fin.last n)).toNat
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem (by simp [j₀, Int.toNat_of_nonneg hw_nn]),
            Int.toNat_of_nonneg hw_nn]
        · intro j _ hj; rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      · have habs : (K : ℤ) < |(k : ℤ) - w (Fin.last n)| := by
          rw [abs_of_neg (by omega)]; omega
        rw [hρ.support_subset _ habs, ENNReal.ofReal_zero]; symm
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
    rw [setLIntegral_congr_fun hA_meas hintegrand, lintegral_finsetSum _ (fun j _ ↦
      Measurable.indicator measurable_const MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_meas : MeasurableSet {w' : Fin (n + 1) → ℤ | w' (Fin.last n) = (j : ℤ)} :=
      MeasurableSet.of_discrete
    rw [setLIntegral_indicator hj_meas, setLIntegral_const, Set.inter_comm _ A]
    dsimp [ν, κ]; rw [← walkLaw_def, ← hpref_j j]
  rw [survivalProbStep_def, Measure.real_def, hmeas_eq, ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ.nonneg _), ← Measure.real_def,
    ← survivalProbStep_def]
  symm; refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by rw [abs_of_neg (by omega)]; omega
  rw [hρ.support_subset _ habs, zero_mul]

/-- Strict positivity `0 < g_{k, k}` of the diagonal step survival probability since `ρ 1 > 0`. -/
theorem survivalProbStep_pos_self {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    0 < survivalProbStep hρ k k := by
  let w : Fin (k + 1) → ℤ := fun i ↦ (i.1 : ℤ)
  have hsub : ((fun ω : ℕ → ℤ ↦ fun i : Fin (k + 1) ↦ ω i.1) ⁻¹' {w}) ⊆
      {ω : ℕ → ℤ | (∀ i ≤ k, 0 ≤ ω i) ∧ ω k = (k : ℤ)} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w] at hω
    exact ⟨fun i hi ↦ by rw [hω ⟨i, Nat.lt_succ_of_le hi⟩]; omega, hω ⟨k, Nat.lt_succ_self k⟩⟩
  have hpath_mass : ((walkLaw hρ).map fun ω (i : Fin (k + 1)) ↦ ω i.1) {w} =
      ENNReal.ofReal (ρ 1) ^ k := by
    rw [walkLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
    have h0 : (Measure.dirac (0 : ℤ)) {w 0} = 1 := by simp [w]
    have hterm : ∀ i : Fin k,
        (stepPMF hρ).toMeasure.additiveWalk (w i.castSucc) {w i.succ} =
          ENNReal.ofReal (ρ 1) := fun i ↦ by
      rw [Measure.additiveWalk_apply' _ _ (measurableSet_singleton (w i.succ))]
      have hpre : (fun b : ℤ ↦ w i.castSucc + b) ⁻¹' {w i.succ} = {1} := by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, w, Fin.val_castSucc,
          Fin.val_succ]; omega
      rw [hpre, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, stepPMF_apply]
    rw [h0, one_mul]; simp_rw [hterm]; simp
  have hpos_enn : 0 < (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ k, 0 ≤ ω i) ∧ ω k = (k : ℤ)} := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpath_mass]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hρ.pos_one) k
  rw [survivalProbStep_def, Measure.real_def]
  exact ENNReal.toReal_pos (ne_of_gt hpos_enn) (measure_ne_top _ _)

/-! ### Section 2.4: Spitzer--Sparre Andersen Identity, `g_0 = ℰ^2`, and `0 < g_k ≤ ℰ^2` -/

private noncomputable def canonicalWalkMeasure {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stepPMF hρ).toMeasure)

private instance instIsProbCanonicalWalk {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : IsProbabilityMeasure (canonicalWalkMeasure hρ) := by
  dsimp [canonicalWalkMeasure]; infer_instance

private def canonicalWalkSum (u : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, u i

private lemma canonicalWalkSum_add (u : ℕ → ℤ) (m j : ℕ) :
    canonicalWalkSum u (m + j) = canonicalWalkSum u m + ∑ i ∈ Finset.range j, u (m + i) := by
  simp only [canonicalWalkSum, Finset.sum_range_add]

private lemma canonicalWalkSum_neg (u : ℕ → ℤ) (i : ℕ) :
    canonicalWalkSum (fun j ↦ -u j) i = -canonicalWalkSum u i := by
  simp [canonicalWalkSum, Finset.sum_neg_distrib]

private lemma measurable_canonicalWalkSum (n : ℕ) :
    Measurable (fun u : ℕ → ℤ ↦ canonicalWalkSum u n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private lemma measurableSet_nonnegPrefix (n : ℕ) :
    MeasurableSet {u : ℕ → ℤ | ∀ i ≤ n, 0 ≤ canonicalWalkSum u i} := by
  rw [show {u : ℕ → ℤ | ∀ i ≤ n, 0 ≤ canonicalWalkSum u i} =
      ⋂ i ∈ Finset.range (n + 1), {u : ℕ → ℤ | 0 ≤ canonicalWalkSum u i} by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]]
  exact Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le measurable_const (measurable_canonicalWalkSum i)

private lemma measurableSet_nonnegZeroEvent (m : ℕ) :
    MeasurableSet {u : ℕ → ℤ | (∀ i ≤ m, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u m = 0} :=
  (measurableSet_nonnegPrefix m).inter
    ((measurableSet_singleton 0).preimage (measurable_canonicalWalkSum m))

private lemma hasLaw_canonicalWalkSum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    HasLaw canonicalWalkSum (walkLaw hρ) (canonicalWalkMeasure hρ) := by
  have hind : iIndepFun (fun i (u : ℕ → ℤ) ↦ u i) (canonicalWalkMeasure hρ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ i : ℕ, HasLaw (fun u : ℕ → ℤ ↦ u i) (stepPMF hρ).toMeasure
      (canonicalWalkMeasure hρ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h := TauCeti.Probability.hasLaw_markovChainLaw_partialSums
    (fun i ↦ measurable_pi_apply i) hind hlaw (0 : ℤ)
  rw [← walkLaw_def] at h
  convert h using 1; ext u n; simp [canonicalWalkSum]

private lemma survivalProbStep_eq_canonical {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    survivalProbStep hρ n k = (canonicalWalkMeasure hρ).real
      {u : ℕ → ℤ | (∀ i ≤ n, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u n = (k : ℤ)} := by
  have hl := hasLaw_canonicalWalkSum hρ
  have hm : MeasurableSet {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (k : ℤ)} := by
    rw [show {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (k : ℤ)} =
        (⋂ i ∈ Finset.range (n + 1), {ω : ℕ → ℤ | 0 ≤ ω i}) ∩
          {ω : ℕ → ℤ | ω n = (k : ℤ)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Nat.lt_succ_iff]]
    exact (Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_le measurable_const (measurable_pi_apply i)).inter
      ((measurableSet_singleton (k : ℤ)).preimage (measurable_pi_apply n))
  rw [survivalProbStep_def, Measure.real_def, Measure.real_def, ← hl.map_eq,
    Measure.map_apply_of_aemeasurable hl.aemeasurable hm]; rfl

private lemma stepPMF_map_neg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (stepPMF hρ).toMeasure.map Neg.neg = (stepPMF hρ).toMeasure := by
  classical
  ext s _
  rw [Measure.map_apply measurable_neg MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum]
  refine (tsum_congr fun b : ℤ ↦ ?_).trans
    ((Equiv.neg ℤ).tsum_eq fun b : ℤ ↦ s.indicator (stepPMF hρ) b)
  simp [Set.indicator_apply, stepPMF_apply, hρ.symm b]

private lemma canonicalWalkMeasure_map_neg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (canonicalWalkMeasure hρ).map (fun u i ↦ -u i) = canonicalWalkMeasure hρ := by
  dsimp [canonicalWalkMeasure]
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg), stepPMF_map_neg hρ]

private def nonnegZeroPrefSet (m : ℕ) : Set (Fin m → ℤ) :=
  {w | (∀ i ≤ m, 0 ≤ ∑ j : Fin m, if j.1 < i then w j else 0) ∧ (∑ j : Fin m, w j) = 0}

private lemma canonicalWalkMeasure_split_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    let P := canonicalWalkMeasure hρ
    let E₁ : Set (ℕ → ℤ) := {u | (∀ i ≤ m, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u m = 0}
    let E₂ : Set (ℕ → ℤ) := (fun u i ↦ u (m + i)) ⁻¹' B
    P.real (E₁ ∩ E₂) = survivalProbStep hρ m 0 * P.real B := by
  dsimp only
  let P := canonicalWalkMeasure hρ
  have hind : iIndepFun (fun i (u : ℕ → ℤ) ↦ u i) P :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hind_set := hind.indepFun_set (Set.Iio m) (Set.Ici m) (Set.Iio_disjoint_Ici le_rfl)
    (fun i ↦ measurable_pi_apply i)
  let f : (Set.Iio m → ℤ) → (Fin m → ℤ) := fun w i ↦ w ⟨i.1, i.2⟩
  let g : (Set.Ici m → ℤ) → (ℕ → ℤ) := fun w i ↦ w ⟨m + i, Nat.le_add_right m i⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hm_prod := (indepFun_iff_measure_inter_preimage_eq_mul.mp (hind_set.comp hf hg))
    (nonnegZeroPrefSet m) B MeasurableSet.of_discrete hB
  have hpre₁ : (f ∘ fun (u : ℕ → ℤ) (i : Set.Iio m) ↦ u i.1) ⁻¹' nonnegZeroPrefSet m =
      {u : ℕ → ℤ | (∀ i ≤ m, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u m = 0} := by
    ext u; simp only [Function.comp_def, Set.mem_preimage, Set.mem_ofPred_eq, nonnegZeroPrefSet,
      canonicalWalkSum, f]
    have hsum_i : ∀ i ≤ m, (∑ j : Fin m, if j.1 < i then u j.1 else 0) =
        ∑ j ∈ Finset.range i, u j := fun i _ ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < i then u j else 0) m, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
    have hsum_m : (∑ j : Fin m, u j.1) = ∑ j ∈ Finset.range m, u j :=
      Fin.sum_univ_eq_sum_range u m
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ by rw [← hsum_i i hi]; exact h1 i hi, by rwa [← hsum_m]⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ by rw [hsum_i i hi]; exact h1 i hi, by rwa [hsum_m]⟩
  have hpre₂ : (g ∘ fun (u : ℕ → ℤ) (i : Set.Ici m) ↦ u i.1) ⁻¹' B =
      (fun u i ↦ u (m + i)) ⁻¹' B := rfl
  rw [hpre₁, hpre₂] at hm_prod
  have hE₂ : P ((fun u i ↦ u (m + i)) ⁻¹' B) = P B := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (m + i)) hB]
    exact congrArg (fun ν : Measure (ℕ → ℤ) ↦ ν B)
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ (stepPMF hρ).toMeasure)
        (add_right_injective m))
  rw [Measure.real_def, hm_prod, hE₂, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  change (canonicalWalkMeasure hρ).real
      {u | (∀ i ≤ m, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u m = ((0 : ℕ) : ℤ)} *
      (canonicalWalkMeasure hρ).real B = _
  rw [← survivalProbStep_eq_canonical hρ m 0]

private lemma weakSurvivalProb_canonical_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    let P := canonicalWalkMeasure hρ
    let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
    weakSurvivalProb P X n = P.real {u : ℕ → ℤ | ∀ i ≤ n, 0 ≤ canonicalWalkSum u i} := by
  dsimp only
  let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  have hwalk : ∀ k u, walkSum X k u = (canonicalWalkSum u k : ℝ) := fun k u ↦ by
    simp [walkSum_def, canonicalWalkSum, X]
  rw [weakSurvivalProb_def, Measure.real_def, Measure.real_def]
  have heq : {u : ℕ → ℤ | ∀ k ∈ Finset.Icc 1 n, walkSum X k u ≤ 0} =
      (fun u i ↦ -u i) ⁻¹' {u : ℕ → ℤ | ∀ i ≤ n, 0 ≤ canonicalWalkSum u i} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hwalk, canonicalWalkSum_neg,
      Left.nonneg_neg_iff]
    refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ by exact_mod_cast h k (Finset.mem_Icc.mp hk).2⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [canonicalWalkSum]
    · exact_mod_cast h i (Finset.mem_Icc.mpr ⟨hi_pos, hi⟩)
  have hneg_meas : Measurable (fun (u : ℕ → ℤ) i ↦ -u i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  rw [heq, ← Measure.map_apply hneg_meas (measurableSet_nonnegPrefix n),
    canonicalWalkMeasure_map_neg hρ]

private lemma strictSurvivalProb_canonical_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (r : ℕ) :
    let P := canonicalWalkMeasure hρ
    let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
    strictSurvivalProb P X r =
      P.real {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 r, 0 < canonicalWalkSum u j} := by
  dsimp only
  let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  have hwalk : ∀ k u, walkSum X k u = (canonicalWalkSum u k : ℝ) := fun k u ↦ by
    simp [walkSum_def, canonicalWalkSum, X]
  rw [strictSurvivalProb_def, Measure.real_def, Measure.real_def]
  have heq : {u : ℕ → ℤ | ∀ k ∈ Finset.Icc 1 r, walkSum X k u < 0} =
      (fun u i ↦ -u i) ⁻¹' {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 r, 0 < canonicalWalkSum u j} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hwalk, canonicalWalkSum_neg,
      Left.neg_pos_iff]
    exact forall₂_congr fun j _ ↦ by norm_cast
  have hm : MeasurableSet {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 r, 0 < canonicalWalkSum u j} := by
    rw [show {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 r, 0 < canonicalWalkSum u j} =
        ⋂ j ∈ Finset.Icc 1 r, {u : ℕ → ℤ | 0 < canonicalWalkSum u j} by ext u; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt measurable_const (measurable_canonicalWalkSum j)
  have hneg_meas : Measurable (fun (u : ℕ → ℤ) i ↦ -u i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  rw [heq, ← Measure.map_apply hneg_meas hm, canonicalWalkMeasure_map_neg hρ]

private lemma weakSurvivalProb_decomp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    let P := canonicalWalkMeasure hρ
    let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
    weakSurvivalProb P X n =
      ∑ m ∈ Finset.range (n + 1), survivalProbStep hρ m 0 * strictSurvivalProb P X (n - m) := by
  dsimp only
  let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  rw [weakSurvivalProb_canonical_eq hρ n]
  let E₁ : ℕ → Set (ℕ → ℤ) := fun m ↦
    {u : ℕ → ℤ | (∀ i ≤ m, 0 ≤ canonicalWalkSum u i) ∧ canonicalWalkSum u m = 0}
  let B : ℕ → Set (ℕ → ℤ) := fun r ↦
    {u : ℕ → ℤ | ∀ j ∈ Finset.Icc 1 r, 0 < canonicalWalkSum u j}
  let E₂ : ℕ → ℕ → Set (ℕ → ℤ) := fun m r ↦ (fun u i ↦ u (m + i)) ⁻¹' B r
  have hB_meas : ∀ r, MeasurableSet (B r) := fun r ↦ by
    rw [show B r = ⋂ j ∈ Finset.Icc 1 r, {u : ℕ → ℤ | 0 < canonicalWalkSum u j} by ext u; simp [B]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt measurable_const (measurable_canonicalWalkSum j)
  have hE₂_meas : ∀ m r, MeasurableSet (E₂ m r) := fun m r ↦
    (hB_meas r).preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (m + i))
  have hpartition : {u : ℕ → ℤ | ∀ i ≤ n, 0 ≤ canonicalWalkSum u i} =
      ⋃ m ∈ Finset.range (n + 1), (E₁ m ∩ E₂ m (n - m)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Finset.mem_range, exists_prop, E₁, E₂, B]
    constructor
    · intro hu
      let M := (Finset.range (n + 1)).filter fun m ↦ canonicalWalkSum u m = 0
      have hM : M.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp [canonicalWalkSum]⟩⟩
      let m := M.max' hM
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem M hM)
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem.1)
      refine ⟨m, Nat.lt_succ_of_le hm_le, ⟨fun i hi ↦ hu i (hi.trans hm_le), hm_mem.2⟩,
        fun j hj ↦ ?_⟩
      rw [Finset.mem_Icc] at hj
      have hmj : m + j ≤ n := by omega
      have hne : canonicalWalkSum u (m + j) ≠ 0 := fun hzero ↦ by
        have hle := Finset.le_max' M (m + j)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmj), hzero⟩)
        omega
      have hpos := lt_of_le_of_ne (hu (m + j) hmj) hne.symm
      rw [canonicalWalkSum_add, hm_mem.2, zero_add] at hpos; exact hpos
    · rintro ⟨m, hm_lt, ⟨h1, hm0⟩, h2⟩ i hi
      rcases le_or_gt i m with him | hmi
      · exact h1 i him
      · have hpos := h2 (i - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hadd := canonicalWalkSum_add u m (i - m)
        rw [show m + (i - m) = i by omega, hm0, zero_add] at hadd
        rw [hadd]; exact le_of_lt hpos
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (fun m ↦ E₁ m ∩ E₂ m (n - m)) := fun m₁ hm₁ m₂ hm₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro u ⟨⟨_, hm₁_0⟩, h₂₁⟩ ⟨⟨_, hm₂_0⟩, h₂₂⟩
    have hm₁_le : m₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    have hm₂_le : m₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := h₂₁ (m₂ - m₁) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsum := canonicalWalkSum_add u m₁ (m₂ - m₁)
      rw [show m₁ + (m₂ - m₁) = m₂ by omega, hm₁_0, hm₂_0, zero_add] at hsum
      dsimp only [Set.mem_preimage, E₂, B, canonicalWalkSum] at hpos hsum; omega
    · have hpos := h₂₂ (m₁ - m₂) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsum := canonicalWalkSum_add u m₂ (m₁ - m₂)
      rw [show m₂ + (m₁ - m₂) = m₁ by omega, hm₁_0, hm₂_0, zero_add] at hsum
      dsimp only [Set.mem_preimage, E₂, B, canonicalWalkSum] at hpos hsum; omega
  rw [hpartition, measureReal_biUnion_finset hdisj
    (fun m _ ↦ (measurableSet_nonnegZeroEvent m).inter (hE₂_meas m _))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [canonicalWalkMeasure_split_prob hρ m (hB_meas (n - m)),
    strictSurvivalProb_canonical_eq hρ (n - m)]

/-- Spitzer--Sparre Andersen generating function identity for `g_{m, 0}` on `[0, 1)`. -/
theorem tsum_survivalProbStep_zero_mul_pow {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' m : ℕ, survivalProbStep hρ m 0 * r ^ m) =
      Real.exp (∑' n : ℕ, r ^ (n + 1) / (n + 1 : ℝ) *
        (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp only [zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul, tsum_zero, Real.exp_zero]
    rw [tsum_eq_single 0 (fun m hm ↦ by simp [zero_pow hm]), pow_zero, mul_one,
      survivalProbStep_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hr_mem : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr.2⟩
  let P := canonicalWalkMeasure hρ
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i u ↦ (u i : ℝ)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℤ) ↦ (x : ℝ)) fun _ ↦ measurable_from_top
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦ by
    refine ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    have hmap : ∀ k : ℕ, P.map (X k) = (stepPMF hρ).toMeasure.map (Int.cast : ℤ → ℝ) := fun k ↦ by
      have hcomp : X k = (Int.cast : ℤ → ℝ) ∘ fun u : ℕ → ℤ ↦ u k := rfl
      dsimp [P, canonicalWalkMeasure]
      rw [hcomp, ← Measure.map_map measurable_from_top (measurable_pi_apply k),
        Measure.infinitePi_map_eval]
    rw [hmap j, hmap 0]
  have hsum_g : Summable (fun m : ℕ ↦ ‖survivalProbStep hρ m 0 * r ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one hr_pos.le hr.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (survivalProbStep_nonneg hρ m 0),
      abs_pow, abs_of_pos hr_pos]
    exact mul_le_of_le_one_left (pow_nonneg hr_pos.le m) (survivalProbStep_le_one hρ m 0)
  have hsum_s : Summable (fun j : ℕ ↦ ‖strictSurvivalProb P X j * r ^ j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (summable_geometric_of_lt_one hr_pos.le hr.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (strictSurvivalProb_nonneg P X j),
      abs_pow, abs_of_pos hr_pos]
    exact mul_le_of_le_one_left (pow_nonneg hr_pos.le j) (strictSurvivalProb_le_one P X j)
  have hprod := hasSum_sum_range_mul_of_summable_norm hsum_g hsum_s
  have hconv : (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
      (survivalProbStep hρ m 0 * r ^ m) * (strictSurvivalProb P X (n - m) * r ^ (n - m))) =
      fun n : ℕ ↦ r ^ n * weakSurvivalProb P X n := by
    ext n; rw [weakSurvivalProb_decomp hρ n, mul_comm (r ^ n), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : r ^ m * r ^ (n - m) = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hm_le]
    calc (survivalProbStep hρ m 0 * r ^ m) * (strictSurvivalProb P X (n - m) * r ^ (n - m))
        = (survivalProbStep hρ m 0 * strictSurvivalProb P X (n - m)) * (r ^ m * r ^ (n - m)) := by
          ring
      _ = (survivalProbStep hρ m 0 * strictSurvivalProb P X (n - m)) * r ^ n := by rw [hpow]
  rw [hconv] at hprod
  have hweak_tsum : (∑' n : ℕ, r ^ n * weakSurvivalProb P X n) =
      (∑' m : ℕ, survivalProbStep hρ m 0 * r ^ m) *
        (∑' j : ℕ, r ^ j * strictSurvivalProb P X j) := by
    rw [show (∑' j : ℕ, r ^ j * strictSurvivalProb P X j) =
      ∑' j : ℕ, strictSurvivalProb P X j * r ^ j from tsum_congr fun j ↦ mul_comm _ _]
    exact hprod.tsum_eq
  rw [tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hr_mem,
    tsum_pow_mul_strictSurvivalProb_eq_exp hind hident hr_mem] at hweak_tsum
  have hsum_exp : ∀ (E : ℕ → Set (ℕ → ℤ)), Summable (fun k : ℕ ↦
      r ^ (k + 1) / (k + 1 : ℝ) * P.real (E k)) := fun E ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg)
      (fun k ↦ ?_) (summable_geometric_of_lt_one hr_pos.le hr.2)
    have hle1 : r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ k := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      calc r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ (k + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg hr_pos.le _) zero_lt_one hk1
        _ = r ^ (k + 1) := div_one _
        _ ≤ r ^ k := by rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k, hr.2]
    exact (mul_le_of_le_one_right (by positivity) measureReal_le_one).trans hle1
  have hprob_diff : ∀ k : ℕ,
      P.real {u | walkSum X (k + 1) u ≤ 0} - P.real {u | walkSum X (k + 1) u < 0} =
        (walkLaw hρ).real {ω : ℕ → ℤ | ω (k + 1) = 0} := fun k ↦ by
    have hdisj : Disjoint {u : ℕ → ℤ | walkSum X (k + 1) u < 0}
        {u : ℕ → ℤ | walkSum X (k + 1) u = 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
    have hunion : {u : ℕ → ℤ | walkSum X (k + 1) u ≤ 0} =
        {u : ℕ → ℤ | walkSum X (k + 1) u < 0} ∪ {u : ℕ → ℤ | walkSum X (k + 1) u = 0} := by
      ext u; simp [le_iff_lt_or_eq]
    have hmeas2 : MeasurableSet {u : ℕ → ℤ | walkSum X (k + 1) u = 0} := by
      have hm : Measurable (fun u : ℕ → ℤ ↦ walkSum X (k + 1) u) := by
        simp_rw [walkSum_def]; exact Finset.measurable_sum _ fun i _ ↦ hX_meas i
      exact (measurableSet_singleton 0).preimage hm
    rw [hunion, measureReal_union hdisj hmeas2, add_sub_cancel_left]
    have hl := hasLaw_canonicalWalkSum hρ
    have heq0 : {u : ℕ → ℤ | walkSum X (k + 1) u = 0} =
        canonicalWalkSum ⁻¹' {ω : ℕ → ℤ | ω (k + 1) = 0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, walkSum_def, canonicalWalkSum, X]
      exact_mod_cast Iff.rfl
    have hmeas_walk : MeasurableSet {ω : ℕ → ℤ | ω (k + 1) = 0} :=
      (measurableSet_singleton 0).preimage (measurable_pi_apply (k + 1))
    rw [heq0, Measure.real_def, Measure.real_def, ← hl.map_eq,
      Measure.map_apply_of_aemeasurable hl.aemeasurable hmeas_walk]
  have hcancel : (∑' m : ℕ, survivalProbStep hρ m 0 * r ^ m) =
      Real.exp ((∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * P.real {u | walkSum X (k + 1) u ≤ 0}) -
        (∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * P.real {u | walkSum X (k + 1) u < 0})) := by
    rw [Real.exp_sub, eq_div_iff (Real.exp_ne_zero _), hweak_tsum]
  rw [hcancel, ← (hsum_exp _).tsum_sub (hsum_exp _)]
  congr 1; refine tsum_congr fun k ↦ ?_; rw [← mul_sub, hprob_diff k]

private lemma enhancementFactor_sq_eq_exp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    enhancementFactor hρ ^ 2 =
      Real.exp (∑' n : ℕ, (1 / (n + 1 : ℝ)) *
        (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) := by
  rw [enhancementFactor_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma summable_inv_mul_returnProb' {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Summable (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) := by
  simpa [Nat.cast_add, Nat.cast_one] using summable_inv_mul_returnProb hρ

private lemma summable_survivalProbStep_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Summable (fun n : ℕ ↦ survivalProbStep hρ n 0) := by
  refine summable_of_sum_range_le (fun n ↦ survivalProbStep_nonneg hρ n 0)
    (c := enhancementFactor hρ ^ 2) fun N ↦ ?_
  let f : ℝ → ℝ := fun r ↦ ∑ m ∈ Finset.range N, survivalProbStep hρ m 0 * r ^ m
  have hf_lim : Tendsto f (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ m ∈ Finset.range N, survivalProbStep hρ m 0)) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    have h1 : f 1 = ∑ m ∈ Finset.range N, survivalProbStep hρ m 0 := by simp [f]
    exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hf_le : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), f r ≤ enhancementFactor hρ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hsum_r : Summable (fun m : ℕ ↦ survivalProbStep hρ m 0 * r ^ m) :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (survivalProbStep_nonneg hρ m 0) (pow_nonneg hr.1.le m))
        (fun m ↦ mul_le_of_le_one_left (pow_nonneg hr.1.le m) (survivalProbStep_le_one hρ m 0))
        (summable_geometric_of_lt_one hr.1.le hr.2)
    have hterm_le : ∀ n : ℕ, r ^ (n + 1) / (n + 1 : ℝ) *
        (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0} ≤
        (1 / (n + 1 : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0} := fun n ↦ by
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [div_eq_mul_inv, one_div]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) (pow_le_one₀ hr.1.le hr.2.le)
    have hsum_r1 : Summable (fun n : ℕ ↦
        r ^ (n + 1) / (n + 1 : ℝ) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hr.1.le _)
        (by positivity)) measureReal_nonneg) hterm_le (summable_inv_mul_returnProb' hρ)
    calc f r ≤ ∑' m : ℕ, survivalProbStep hρ m 0 * r ^ m :=
          hsum_r.sum_le_tsum (Finset.range N) fun m _ ↦
            mul_nonneg (survivalProbStep_nonneg hρ m 0) (pow_nonneg hr.1.le m)
      _ = Real.exp (∑' n : ℕ, r ^ (n + 1) / (n + 1 : ℝ) *
            (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) :=
          tsum_survivalProbStep_zero_mul_pow hρ ⟨hr.1.le, hr.2⟩
      _ ≤ enhancementFactor hρ ^ 2 := by
          rw [enhancementFactor_sq_eq_exp hρ, Real.exp_le_exp]
          exact Summable.tsum_le_tsum hterm_le hsum_r1 (summable_inv_mul_returnProb' hρ)
  exact le_of_tendsto hf_lim hf_le

/-- Boundary value `g_0 = ℰ^2` of the temporal survival Green sum at position zero. -/
theorem survivalGreen_zero {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    survivalGreen hρ 0 = enhancementFactor hρ ^ 2 := by
  let rseq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m + 2 : ℕ) : ℝ)
  have hr_bounds : ∀ m : ℕ, 0 ≤ rseq m ∧ rseq m < 1 := fun m ↦ by
    dsimp [rseq]
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have hdiv_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hm2
    have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hr_tendsto : Tendsto rseq atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have heq : rseq = fun m : ℕ ↦ 1 - (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := by
      ext m; dsimp [rseq]; push_cast; ring
    rw [heq]; simpa using tendsto_const_nhds.sub hinv
  have hlim_lhs : Tendsto (fun m : ℕ ↦ ∑' n : ℕ, survivalProbStep hρ n 0 * rseq m ^ n)
      atTop (nhds (survivalGreen hρ 0)) := by
    rw [survivalGreen_def]
    refine tendsto_tsum_of_dominated_convergence (g := fun n : ℕ ↦ survivalProbStep hρ n 0)
      (summable_survivalProbStep_zero hρ) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun m n ↦ ?_)
    · simpa using (tendsto_const_nhds (x := survivalProbStep hρ n 0)).mul (hr_tendsto.pow n)
    · rcases hr_bounds m with ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (survivalProbStep_nonneg hρ n 0)
        (pow_nonneg h0 n))]
      exact mul_le_of_le_one_right (survivalProbStep_nonneg hρ n 0) (pow_le_one₀ h0 h1.le)
  have hlim_exp : Tendsto (fun m : ℕ ↦
      ∑' n : ℕ, rseq m ^ (n + 1) / (n + 1 : ℝ) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0})
      atTop (nhds (∑' n : ℕ,
        (1 / (n + 1 : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0})) := by
    refine tendsto_tsum_of_dominated_convergence (summable_inv_mul_returnProb' hρ) (fun n ↦
      (by simpa [one_div] using ((hr_tendsto.pow (n + 1)).div_const (n + 1 : ℝ)).mul_const _))
      (Filter.Eventually.of_forall fun m n ↦ ?_)
    rcases hr_bounds m with ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    rw [div_eq_mul_inv, one_div]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) (pow_le_one₀ h0 h1.le)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ Real.exp
      (∑' n : ℕ, rseq m ^ (n + 1) / (n + 1 : ℝ) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}))
      atTop (nhds (enhancementFactor hρ ^ 2)) := by
    rw [enhancementFactor_sq_eq_exp hρ]
    exact Real.continuous_exp.continuousAt.tendsto.comp hlim_exp
  exact tendsto_nhds_unique (hlim_lhs.congr fun m ↦
    tsum_survivalProbStep_zero_mul_pow hρ ⟨(hr_bounds m).1, (hr_bounds m).2⟩) hlim_rhs

private lemma survivalGreen_partial_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (N k : ℕ) :
    (∑ n ∈ Finset.range N, survivalProbStep hρ n k) ≤ enhancementFactor hρ ^ 2 := by
  induction N generalizing k with
  | zero => simp [sq_nonneg]
  | succ N ih =>
    cases k with
    | zero =>
      rw [← survivalGreen_zero hρ, survivalGreen_def]
      exact (summable_survivalProbStep_zero hρ).sum_le_tsum (Finset.range (N + 1))
        fun n _ ↦ survivalProbStep_nonneg hρ n 0
    | succ k =>
      rw [Finset.sum_range_succ', survivalProbStep_zero,
        ite_eq_right_iff.mpr (by omega), add_zero]
      have hsucc : ∀ n : ℕ, survivalProbStep hρ (n + 1) (k + 1) =
          ∑ j ∈ Finset.range (k + 1 + K + 1),
            ρ ((k + 1 : ℤ) - (j : ℤ)) * survivalProbStep hρ n j := fun n ↦ by
        rw [survivalProbStep_succ hρ n (k + 1)]
        refine tsum_eq_sum fun j hj ↦ ?_
        rw [Finset.mem_range, not_lt] at hj
        have habs : (K : ℤ) < |(((k + 1 : ℕ) : ℤ) - (j : ℤ))| := by
          rw [abs_of_neg (by omega)]; omega
        rw [hρ.support_subset _ habs, zero_mul]
      simp_rw [hsucc]
      rw [Finset.sum_comm]
      have hstep : (∑ j ∈ Finset.range (k + 1 + K + 1), ∑ n ∈ Finset.range N,
          ρ ((k + 1 : ℤ) - (j : ℤ)) * survivalProbStep hρ n j) ≤
          (∑ j ∈ Finset.range (k + 1 + K + 1), ρ ((k + 1 : ℤ) - (j : ℤ))) *
            enhancementFactor hρ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih j) (hρ.nonneg _)
      have hrho_le : (∑ j ∈ Finset.range (k + 1 + K + 1), ρ ((k + 1 : ℤ) - (j : ℤ))) ≤ 1 := by
        classical
        have hinj : Function.Injective (fun j : ℕ ↦ (k + 1 : ℤ) - (j : ℤ)) := fun a b hab ↦ by
          dsimp only at hab; exact Nat.cast_injective (R := ℤ) (sub_right_injective hab)
        rw [← Finset.sum_image (f := ρ) (g := fun j : ℕ ↦ (k + 1 : ℤ) - (j : ℤ))
          (fun a _ b _ hab ↦ hinj hab), ← hρ.tsum_eq_one]
        exact hρ.summable.sum_le_tsum _ fun m _ ↦ hρ.nonneg m
      exact hstep.trans (mul_le_of_le_one_left (sq_nonneg _) hrho_le)

/-- Summability of the step survival probabilities `∑_{n ≥ 0} g_{n, k}` for every `k : ℕ`. -/
theorem summable_survivalProbStep {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    Summable (fun n : ℕ ↦ survivalProbStep hρ n k) :=
  summable_of_sum_range_le (fun n ↦ survivalProbStep_nonneg hρ n k)
    (fun N ↦ survivalGreen_partial_le hρ N k)

/-- Uniform upper bound `g_k ≤ ℰ^2` on the temporal survival sums. -/
theorem survivalGreen_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    survivalGreen hρ k ≤ enhancementFactor hρ ^ 2 := by
  rw [survivalGreen_def]
  exact (summable_survivalProbStep hρ k).tsum_le_of_sum_range_le
    (fun N ↦ survivalGreen_partial_le hρ N k)

/-- Nonnegativity `0 ≤ g_k` of the temporal survival sums. -/
theorem survivalGreen_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    0 ≤ survivalGreen hρ k := by
  rw [survivalGreen_def]; exact tsum_nonneg fun n ↦ survivalProbStep_nonneg hρ n k

/-- Strict positivity `0 < g_k` of the temporal survival sums. -/
theorem survivalGreen_pos {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    0 < survivalGreen hρ k := by
  rw [survivalGreen_def]
  exact lt_of_lt_of_le (survivalProbStep_pos_self hρ k)
    ((summable_survivalProbStep hρ k).le_tsum k fun n _ ↦ survivalProbStep_nonneg hρ n k)

private lemma abs_survivalGreen_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    |survivalGreen hρ k| ≤ enhancementFactor hρ ^ 2 := by
  rw [abs_of_nonneg (survivalGreen_nonneg hρ k)]; exact survivalGreen_le hρ k

private lemma enhancementFactor_sq_complex {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) =
      (∏ a : Fin (K - 1), rf.roots a) / (ρ K : ℂ) := by
  have h1 := enhancementFactor_eq_rootEnhancement hρ rf
  rw [rootEnhancement_def] at h1
  have hpos_arg : 0 < (1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re :=
    mul_pos (one_div_pos.mpr hρ.pos_range) (prod_roots_re_pos hρ rf)
  have hsq : enhancementFactor hρ ^ 2 = (1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re := by
    rw [h1, Real.sq_sqrt hpos_arg.le]
  have him := (rootFactorization_im_eq_zero hρ rf).1
  have hprod_eq : (((∏ a : Fin (K - 1), rf.roots a).re : ℝ) : ℂ) =
      ∏ a : Fin (K - 1), rf.roots a := Complex.ext rfl him.symm
  rw [hsq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, hprod_eq]; ring

/-! ### Section 2.4 & Appendix A.2: Inhomogeneous Wiener--Hopf Equation and Generating Series -/

/-- Inhomogeneous Wiener--Hopf equation `g_k = δ_{k 0} + ∑_{j ≥ 0} ρ_{k - j} g_j` satisfied by
the temporal survival Green sums. -/
theorem survivalGreen_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    survivalGreen hρ k =
      (if k = 0 then 1 else 0) + ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * survivalGreen hρ j := by
  rw [survivalGreen_def, (summable_survivalProbStep hρ k).tsum_eq_zero_add,
    survivalProbStep_zero hρ k]
  congr 1
  have hterm : ∀ n : ℕ, survivalProbStep hρ (n + 1) k =
      ∑ j ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (j : ℤ)) * survivalProbStep hρ n j := fun n ↦ by
    rw [survivalProbStep_succ hρ n k]
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by rw [abs_of_neg (by omega)]; omega
    rw [hρ.support_subset _ habs, zero_mul]
  simp_rw [hterm, Summable.tsum_finsetSum fun j _ ↦ (summable_survivalProbStep hρ j).mul_left _]
  have hpull : (∑ j ∈ Finset.range (k + K + 1),
      ∑' n : ℕ, ρ ((k : ℤ) - (j : ℤ)) * survivalProbStep hρ n j) =
      ∑ j ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (j : ℤ)) * survivalGreen hρ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, survivalGreen_def]
  rw [hpull]; symm; refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by rw [abs_of_neg (by omega)]; omega
  rw [hρ.support_subset _ habs, zero_mul]

private lemma summable_of_bounded_mul_pow {g : ℕ → ℝ} {M : ℝ} (hbdd : ∀ k : ℕ, |g k| ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (g k : ℂ) * z ^ k) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
    (max M 0)) fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hbdd k).trans (le_max_left M 0)) (by positivity)

private lemma tsum_halfLine_finite {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (g : ℕ → ℝ) (k : ℕ) :
    (∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j) =
      ∑ j ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (j : ℤ)) * g j := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by rw [abs_of_neg (by omega)]; omega
  rw [hρ.support_subset _ habs, zero_mul]

private lemma homWienerHopfSeq_boundary_sum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ r ∈ Finset.Icc 1 K, ρ (r : ℤ) * homWienerHopfSeq rf (r - 1) =
      (enhancementFactor hρ ^ 2)⁻¹ := by
  let G := homWienerHopfSeq rf
  let P₁ : Polynomial ℂ := ∑ r ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range r,
    Polynomial.C ((ρ r * G j : ℝ) : ℂ) * Polynomial.X ^ (K - r + j)
  let R : Polynomial ℂ := Polynomial.C ((enhancementFactor hρ ^ 2 : ℝ) : ℂ)⁻¹ *
    ∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a))
  have hconv_finite : ∀ k : ℕ, (∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 := fun k ↦ by
    let sj := (Finset.range (k + K + 1)).filter fun j : ℕ ↦ (k : ℤ) - (j : ℤ) ≤ (K : ℤ)
    have hfin : (∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j) =
        ∑ j ∈ sj, ρ ((k : ℤ) - (j : ℤ)) * G j := by
      refine tsum_eq_sum fun j hj ↦ ?_
      simp only [sj, Finset.mem_filter, Finset.mem_range, not_and_or, not_lt, not_le] at hj
      have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by
        rcases hj with h1 | h2
        · rw [abs_of_neg (by omega)]; omega
        · exact lt_abs.mpr (Or.inl h2)
      simp [hρ.support_subset _ habs]
    rw [hfin, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j : ℕ ↦ (k : ℤ) - (j : ℤ))
      (fun m : ℤ ↦ ((k : ℤ) - m).toNat) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [sj, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨?_, hj.2⟩, ?_⟩ <;> omega
    · intro m hm; simp only [sj, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m := Int.toNat_of_nonneg (by omega)
      constructor <;> omega
    · intro j _; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m := Int.toNat_of_nonneg (by omega)
      omega
    · intro j _; rw [show (k : ℤ) - ((k : ℤ) - (j : ℤ)) = (j : ℤ) by omega, Int.toNat_natCast]
  have hpoly_eq_disk : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → P₁.eval z = R.eval z := fun z hz0 hz1 ↦ by
    have hg := summable_homWienerHopfSeq_mul_pow hρ rf hz1
    let Gz : ℂ := ∑' k : ℕ, (G k : ℂ) * z ^ k
    have hGzK : (∑' k : ℕ, (G k : ℂ) * z ^ (k + K)) = z ^ K * Gz := by
      have h := (hg.hasSum.mul_right (z ^ K)).tsum_eq
      rw [mul_comm] at h; convert h using 1; refine tsum_congr fun k ↦ ?_; rw [pow_add]; ring
    have hterm_sum : ∀ m ∈ Finset.Icc (-(K : ℤ)) K,
        HasSum (fun k : ℕ ↦
          ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ (k + K))
          ((ρ m : ℂ) * z ^ K * z ^ m * Gz -
            if m < 0 then (ρ (-m) : ℂ) * z ^ (K - (-m).toNat) *
              ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      have hzpow : (z ^ ((m + K).toNat) : ℂ) = z ^ K * z ^ m := by
        rw [← zpow_natCast, show ((m + K).toNat : ℤ) = (K : ℤ) + m by omega, zpow_add₀ hz0,
          zpow_natCast]
      by_cases hm0 : m < 0
      · set r : ℕ := (-m).toNat
        have hr_eq : m = -(r : ℤ) := by omega
        rw [ite_eq_left_of_eq_true (c := m < 0) (h := eq_true hm0)]
        have hsub : ∀ k : ℕ, ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
            z ^ (k + K) = ((ρ r : ℂ) * z ^ (K - r)) * ((G (k + r) : ℂ) * z ^ (k + r)) := fun k ↦ by
          have hle : m ≤ (k : ℤ) := by omega
          have htoNat : ((k : ℤ) - m).toNat = k + r := by omega
          rw [ite_eq_left_of_eq_true (c := m ≤ (k : ℤ)) (h := eq_true hle), htoNat, hr_eq,
            hρ.symm (r : ℤ), Complex.ofReal_mul]
          rw [show z ^ (k + K) = z ^ (K - r) * z ^ (k + r) by rw [← pow_add]; congr 1; omega]; ring
        simp_rw [hsub]
        have htail : HasSum (fun k : ℕ ↦ (G (k + r) : ℂ) * z ^ (k + r))
            (Gz - ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j) := by
          refine (hasSum_nat_add_iff r (f := fun j : ℕ ↦ (G j : ℂ) * z ^ j)).mpr ?_
          rw [sub_add_cancel]; exact hg.hasSum
        convert htail.mul_left ((ρ r : ℂ) * z ^ (K - r)) using 1
        rw [show (ρ m : ℂ) = (ρ r : ℂ) by rw [hr_eq, hρ.symm (r : ℤ)],
          show (ρ r : ℂ) * z ^ K * z ^ m * Gz = (ρ r : ℂ) * (z ^ K * z ^ m) * Gz by ring,
          show (-m : ℤ) = (r : ℤ) by omega, ← hzpow, show (m + K).toNat = K - r by omega]; ring
      · set r : ℕ := m.toNat
        rw [ite_eq_right_of_eq_false (c := m < 0) (h := eq_false hm0), sub_zero]
        have htot := (hasSum_nat_add_iff r (g := (ρ m : ℂ) * z ^ (K + r) * Gz)
          (f := fun k : ℕ ↦ ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
            z ^ (k + K))).mp ?_
        · have hinit : ∑ i ∈ Finset.range r,
              ((if m ≤ (i : ℤ) then ρ m * G ((i : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
                z ^ (i + K) = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have := Finset.mem_range.mp hi; simp [show ¬ m ≤ (i : ℤ) by omega]
          rw [hinit, add_zero] at htot
          convert htot using 1
          rw [mul_assoc (ρ m : ℂ) (z ^ K) (z ^ m), ← hzpow, show (m + K).toNat = K + r by omega]
        · convert (hg.hasSum.mul_left ((ρ m : ℂ) * z ^ (K + r))) using 1; ext k
          have hle : m ≤ ((k + r : ℕ) : ℤ) := by omega
          have htoNat : (((k + r : ℕ) : ℤ) - m).toNat = k := by omega
          rw [ite_eq_left_of_eq_true (c := m ≤ ((k + r : ℕ) : ℤ)) (h := eq_true hle), htoNat,
            Complex.ofReal_mul, show z ^ (k + r + K) = z ^ (K + r) * z ^ k by
              rw [← pow_add]; congr 1; omega]; ring
    have hconv_sum := hasSum_sum hterm_sum
    have hconv_eq : (fun k : ℕ ↦ (G k : ℂ) * z ^ (k + K)) = fun k : ℕ ↦
        ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
          ((if m ≤ (k : ℤ) then ρ m * G ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ (k + K) := by
      ext k
      have heq : G k = ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j :=
        (homWienerHopfSeq_isHomWienerHopfSol hρ rf).wienerHopf_eq k
      conv_lhs => rw [heq, hconv_finite k, Complex.ofReal_sum, Finset.sum_mul]
    rw [← hconv_eq] at hconv_sum
    have hG_split := hGzK.symm.trans hconv_sum.tsum_eq
    have hneg_part : (∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        if m < 0 then (ρ (-m) : ℂ) * z ^ (K - (-m).toNat) *
          ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0) =
        ∑ r ∈ Finset.Icc 1 K, (ρ r : ℂ) * z ^ (K - r) *
          ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(K : ℤ)) K)
        (fun m : ℤ ↦ m < 0) (fun m : ℤ ↦ if m < 0 then (ρ (-m) : ℂ) * z ^ (K - (-m).toNat) *
          ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0)
      have hnot : (∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ ¬ m < 0),
          if m < 0 then (ρ (-m) : ℂ) * z ^ (K - (-m).toNat) *
            ∑ j ∈ Finset.range (-m).toNat, (G j : ℂ) * z ^ j else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_filter] at hm
          rw [ite_eq_right_of_eq_false (c := m < 0) (h := eq_false hm.2)]
      rw [← hpart, hnot, add_zero]
      refine Finset.sum_nbij' (fun m : ℤ ↦ (-m).toNat) (fun r : ℕ ↦ -(r : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_filter] at hm; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m hm; rw [Finset.mem_filter] at hm
        rw [ite_eq_left_of_eq_true (c := m < 0) (h := eq_true hm.2),
          show (-m : ℤ) = (((-m).toNat : ℤ)) by omega, Int.toNat_natCast]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hneg_part] at hG_split
    have hP1_eval : P₁.eval z = ∑ r ∈ Finset.Icc 1 K, (ρ r : ℂ) * z ^ (K - r) *
        ∑ j ∈ Finset.range r, (G j : ℂ) * z ^ j := by
      dsimp [P₁]
      rw [← Polynomial.coe_evalRingHom z, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_evalRingHom, pow_add]; ring
    have hchar_eval : ((charPoly K ρ).map (algebraMap ℝ ℂ)).eval z =
        z ^ K - ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (ρ m : ℂ) * z ^ K * z ^ m := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ hz0, charLaurent_def,
        stepGenFun_def, mul_sub, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hP1_char : P₁.eval z = -(((charPoly K ρ).map (algebraMap ℝ ℂ)).eval z * Gz) := by
      rw [hP1_eval, hchar_eval, sub_mul, hG_split]; ring
    have hGz_eq : Gz = homWienerHopfGenFun G z := (homWienerHopfGenFun_def G z).symm
    rw [hP1_char, hGz_eq, Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ hz0,
      charLaurent_eq_prod₁ K ρ rf hz0, homWienerHopfGenFun_eq hρ rf hz1]
    have h1z1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz1; simp at hz1
    have h1z : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 h1z1
    have hp1 : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
    have hp2 : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
        have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        rw [norm_mul, norm_neg, norm_one] at hn
        have := mul_lt_mul'' hz1 (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _); linarith
    have hfactor : (∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹))) =
        (∏ a : Fin (K - 1), (z + rf.roots a)) * (∏ a : Fin (K - 1), (1 + z * rf.roots a)) /
          (∏ a : Fin (K - 1), rf.roots a) := by
      rw [eq_div_iff hp1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have := rf.ne_zero a; field_simp; ring
    rw [hfactor, show (z - 1) ^ 2 = (1 - z) ^ 2 by ring]
    have hρK : (ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range)
    have hE_ne : ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by linarith [one_le_enhancementFactor hρ]))
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X]
    rw [enhancementFactor_sq_complex hρ rf]
    field_simp [hz0, h1z1, h1z, hp1, hp2, hρK, hE_ne]
  have hpoly_eq : P₁ = R := by
    refine Polynomial.eq_of_infinite_eval_eq P₁ R ?_
    have hinj : Function.Injective (fun n : ℕ ↦ (((1 : ℝ) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
      intro a b hab; have h1 := Complex.ofReal_inj.mp hab
      have h2 := congrArg Inv.inv h1; simp only [one_div, inv_inv, Nat.cast_inj] at h2; omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
    rintro z ⟨n, rfl⟩
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have ht0 : (((1 : ℝ) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have ht1 : ‖(((1 : ℝ) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (one_div_le_one_div_of_le (by norm_num) hn2).trans_lt (by norm_num)
    exact hpoly_eq_disk _ ht0 ht1
  have hK := hρ.one_le_range
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (K - 1)) hpoly_eq
  have hR_coeff : R.coeff (K - 1) = ((enhancementFactor hρ ^ 2 : ℝ) : ℂ)⁻¹ := by
    dsimp [R]
    let prodP : Polynomial ℂ := ∏ a : Fin (K - 1), (Polynomial.X + Polynomial.C (rf.roots a))
    have hmonic : prodP.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C _
    have hdeg : prodP.natDegree = K - 1 := by
      dsimp [prodP]
      rw [Polynomial.natDegree_prod _ _ fun a _ ↦ (Polynomial.monic_X_add_C _).ne_zero]; simp
    have hlead : prodP.coeff (K - 1) = 1 :=
      (congrArg (fun n ↦ prodP.coeff n) hdeg.symm).trans
        (by rw [Polynomial.coeff_natDegree, hmonic.leadingCoeff])
    change (Polynomial.C ((enhancementFactor hρ ^ 2 : ℝ) : ℂ)⁻¹ * prodP).coeff (K - 1) = _
    rw [Polynomial.coeff_C_mul, hlead, mul_one]
  have hP1_coeff : P₁.coeff (K - 1) =
      ∑ r ∈ Finset.Icc 1 K, ((ρ (r : ℤ) * G (r - 1) : ℝ) : ℂ) := by
    dsimp [P₁]
    rw [← Polynomial.lcoeff_apply (R := ℂ) (K - 1), map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.mem_Icc] at hr
    rw [Finset.sum_eq_single (r - 1)]
    · simp [show K - 1 = K - r + (r - 1) by omega]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      simp [show K - 1 ≠ K - r + j by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [hR_coeff, hP1_coeff, ← Complex.ofReal_sum, ← Complex.ofReal_inv] at hcoeff
  exact Complex.ofReal_inj.mp hcoeff

private noncomputable def canonicalSurvivalSol {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) : ℝ :=
  if k = 0 then enhancementFactor hρ ^ 2
  else enhancementFactor hρ ^ 2 * (homWienerHopfSeq rf k - homWienerHopfSeq rf (k - 1))

private lemma canonicalSurvivalSol_bounded {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∃ M : ℝ, ∀ k : ℕ, |canonicalSurvivalSol hρ rf k| ≤ M := by
  obtain ⟨⟨c, C₁, hc0, hc1, hC₁0, hG⟩, _⟩ := homWienerHopfSeq_asymptotic hρ rf
  let E := enhancementFactor hρ
  let D := diffusionCoeff K ρ
  have hD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (diffusionCoeff_pos hρ)
  refine ⟨max (E ^ 2) (E ^ 2 * (1 / (E * Real.sqrt D) + 2 * C₁)), fun k ↦ ?_⟩
  cases k with
  | zero =>
    simp [canonicalSurvivalSol, E, abs_of_nonneg (sq_nonneg (enhancementFactor hρ))]
  | succ k =>
    simp only [canonicalSurvivalSol, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hdiff : (((k + 1 : ℕ) : ℝ) + extrapolationLength rf) / (E * Real.sqrt D) -
        ((k : ℝ) + extrapolationLength rf) / (E * Real.sqrt D) = 1 / (E * Real.sqrt D) := by
      push_cast; ring
    let e₁ := homWienerHopfSeq rf (k + 1) -
      (((k + 1 : ℕ) : ℝ) + extrapolationLength rf) / (E * Real.sqrt D)
    let e₀ := homWienerHopfSeq rf k - ((k : ℝ) + extrapolationLength rf) / (E * Real.sqrt D)
    have hrew : homWienerHopfSeq rf (k + 1) - homWienerHopfSeq rf k =
        1 / (E * Real.sqrt D) + e₁ - e₀ := by
      dsimp [e₁, e₀]; linarith [hdiff]
    rw [abs_mul, abs_of_nonneg (sq_nonneg E), hrew]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg E)) (le_max_right _ _)
    calc |1 / (E * Real.sqrt D) + e₁ - e₀|
        ≤ |1 / (E * Real.sqrt D) + e₁| + |e₀| := abs_sub _ _
      _ ≤ |1 / (E * Real.sqrt D)| + |e₁| + |e₀| := by gcongr; exact abs_add_le _ _
      _ ≤ 1 / (E * Real.sqrt D) + C₁ * c ^ (k + 1) + C₁ * c ^ k := by
          rw [abs_of_nonneg (by have := one_le_enhancementFactor hρ; positivity)]
          gcongr; exacts [hG (k + 1), hG k]
      _ ≤ 1 / (E * Real.sqrt D) + 2 * C₁ := by
          have hc1_le : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0.le hc1.le
          have hc_le : c ^ k ≤ 1 := pow_le_one₀ hc0.le hc1.le
          nlinarith [hC₁0]

private lemma canonicalSurvivalSol_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    canonicalSurvivalSol hρ rf k =
      (if k = 0 then 1 else 0) +
        ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * canonicalSurvivalSol hρ rf j := by
  let G := homWienerHopfSeq rf
  let E2 := enhancementFactor hρ ^ 2
  have hE2_ne : E2 ≠ 0 := pow_ne_zero 2 (by linarith [one_le_enhancementFactor hρ])
  have hG_sol : ∀ n : ℕ, G n = ∑' j : ℕ, ρ ((n : ℤ) - (j : ℤ)) * G j :=
    (homWienerHopfSeq_isHomWienerHopfSol hρ rf).wienerHopf_eq
  cases k with
  | zero =>
    simp only [↓reduceIte, canonicalSurvivalSol]
    rw [tsum_halfLine_finite hρ]
    have hsum1 : (∑ j ∈ Finset.range (0 + K + 1), ρ ((0 : ℤ) - (j : ℤ)) * G j) =
        ρ 0 * G 0 + ∑ m ∈ Finset.range K, ρ (-((m + 1 : ℕ) : ℤ)) * G (m + 1) := by
      rw [Finset.sum_range_succ', add_comm]; simp
    have hsum2 : (∑ r ∈ Finset.Icc 1 K, ρ (r : ℤ) * G (r - 1)) =
        ∑ m ∈ Finset.range K, ρ ((m + 1 : ℕ) : ℤ) * G m := by
      refine Finset.sum_nbij' (fun r ↦ r - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m _; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; congr 2; omega
    have hsplit : (∑ j ∈ Finset.range (0 + K + 1), ρ ((0 : ℤ) - (j : ℤ)) *
        (if j = 0 then E2 else E2 * (G j - G (j - 1)))) =
        E2 * ((∑ j ∈ Finset.range (0 + K + 1), ρ ((0 : ℤ) - (j : ℤ)) * G j) -
          ∑ r ∈ Finset.Icc 1 K, ρ (r : ℤ) * G (r - 1)) := by
      rw [Finset.sum_range_succ', hsum1, hsum2, ite_eq_left rfl,
        show (0 : ℤ) - (0 : ℕ) = 0 by simp,
        show (G 0 : ℝ) = 1 from (homWienerHopfSeq_zero rf)]
      have hsub : (∑ m ∈ Finset.range K, ρ ((0 : ℤ) - ((m + 1 : ℕ) : ℤ)) *
          (if m + 1 = 0 then E2 else E2 * (G (m + 1) - G (m + 1 - 1)))) =
          E2 * ((∑ m ∈ Finset.range K, ρ (-((m + 1 : ℕ) : ℤ)) * G (m + 1)) -
            ∑ m ∈ Finset.range K, ρ ((m + 1 : ℕ) : ℤ) * G m) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
          show (0 : ℤ) - ((m + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by omega,
          hρ.symm ((m + 1 : ℕ) : ℤ)]
        ring
      rw [zero_add K, hsub]; ring
    have hG0_sum : (∑ j ∈ Finset.range (0 + K + 1), ρ ((0 : ℤ) - (j : ℤ)) * G j) = 1 := by
      simpa only [Nat.cast_zero] using
        (tsum_halfLine_finite hρ G 0).symm.trans ((hG_sol 0).symm.trans (homWienerHopfSeq_zero rf))
    have hbdy : (∑ r ∈ Finset.Icc 1 K, ρ (r : ℤ) * G (r - 1)) = E2⁻¹ :=
      homWienerHopfSeq_boundary_sum hρ rf
    change E2 = 1 + ∑ j ∈ Finset.range (0 + K + 1), ρ ((0 : ℤ) - (j : ℤ)) *
      (if j = 0 then E2 else E2 * (G j - G (j - 1)))
    rw [hsplit, hG0_sum, hbdy, mul_sub, mul_one, mul_inv_cancel₀ hE2_ne]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, canonicalSurvivalSol, Nat.add_sub_cancel]
    rw [tsum_halfLine_finite hρ, Finset.sum_range_succ', ite_eq_left rfl]
    have htail : (∑ m ∈ Finset.range (k + 1 + K), ρ ((k + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) *
        (if m + 1 = 0 then E2 else E2 * (G (m + 1) - G (m + 1 - 1)))) =
        E2 * ((∑ m ∈ Finset.range (k + 1 + K), ρ ((k + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) * G (m + 1)) -
          ∑ m ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (m : ℤ)) * G m) := by
      rw [show k + 1 + K = k + K + 1 by omega, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
        show (k + 1 : ℤ) - ((m + 1 : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) by push_cast; ring]
      ring
    have hG_succ : ρ ((k + 1 : ℤ) - (0 : ℤ)) * E2 +
        E2 * ((∑ m ∈ Finset.range (k + 1 + K),
          ρ ((k + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) * G (m + 1)) -
          ∑ m ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (m : ℤ)) * G m) =
        E2 * ((∑ j ∈ Finset.range (k + 1 + K + 1), ρ ((k + 1 : ℤ) - (j : ℤ)) * G j) -
          ∑ m ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (m : ℤ)) * G m) := by
      rw [Finset.sum_range_succ' (f := fun j ↦ ρ ((k + 1 : ℤ) - (j : ℤ)) * G j),
        show G 0 = 1 from homWienerHopfSeq_zero rf]
      simp only [Nat.cast_zero, mul_one]; ring
    have hs₁ : (∑ j ∈ Finset.range (k + 1 + K + 1), ρ ((k + 1 : ℤ) - (j : ℤ)) * G j) =
        G (k + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tsum_halfLine_finite hρ G (k + 1)).symm.trans (hG_sol (k + 1)).symm
    have hs₀ : (∑ m ∈ Finset.range (k + K + 1), ρ ((k : ℤ) - (m : ℤ)) * G m) = G k :=
      (tsum_halfLine_finite hρ G k).symm.trans (hG_sol k).symm
    change E2 * (G (k + 1) - G k) =
      (∑ m ∈ Finset.range (k + 1 + K), ρ ((k + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) *
        (if m + 1 = 0 then E2 else E2 * (G (m + 1) - G (m + 1 - 1)))) +
      ρ ((k + 1 : ℤ) - (0 : ℤ)) * E2
    rw [htail, add_comm (E2 * _), hG_succ, hs₁, hs₀]

private lemma bounded_hom_wienerHopf_eq_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {d : ℕ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, |d k| ≤ M)
    (heq : ∀ k : ℕ, d k = ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * d j) :
    ∀ k : ℕ, d k = 0 := by
  rcases hbdd with ⟨M, hM⟩
  rcases exists_rootFactorization hρ with ⟨rf⟩
  have hG_sol := homWienerHopfSeq_isHomWienerHopfSol hρ rf
  by_cases hd0 : d 0 = 0
  · let G' : ℕ → ℝ := fun k ↦ homWienerHopfSeq rf k + d k
    have hG' : IsHomWienerHopfSol ρ G' :=
      { zero_eq_one := by simp [G', hG_sol.zero_eq_one, hd0]
        wienerHopf_eq := fun k ↦ by
          rw [tsum_halfLine_finite hρ G' k]
          dsimp [G']
          simp_rw [mul_add, Finset.sum_add_distrib, ← tsum_halfLine_finite hρ]
          rw [← hG_sol.wienerHopf_eq k, ← heq k]
        summable_disk := fun z hz ↦ by
          refine ((hG_sol.summable_disk z hz).add
            (summable_of_bounded_mul_pow hM hz)).congr fun k ↦ ?_
          dsimp [G']; push_cast; ring }
    have huniq := (existsUnique_isHomWienerHopfSol hρ rf).unique hG' hG_sol
    intro k; have := congrFun huniq k; dsimp [G'] at this; linarith
  · let G'' : ℕ → ℝ := fun k ↦ (d 0)⁻¹ * d k
    have hG'' : IsHomWienerHopfSol ρ G'' :=
      { zero_eq_one := by simp [G'', inv_mul_cancel₀ hd0]
        wienerHopf_eq := fun k ↦ by
          dsimp [G'']; simp_rw [← mul_assoc, mul_comm (ρ _) (d 0)⁻¹, mul_assoc, tsum_mul_left,
            ← heq k]
        summable_disk := fun z hz ↦ by
          refine ((summable_of_bounded_mul_pow hM hz).mul_left ((d 0 : ℂ)⁻¹)).congr fun k ↦ ?_
          dsimp [G'']; push_cast; ring }
    have huniq := (existsUnique_isHomWienerHopfSol hρ rf).unique hG'' hG_sol
    have hdk : ∀ k : ℕ, d k = d 0 * homWienerHopfSeq rf k := fun k ↦ by
      have := congrFun huniq k; dsimp [G''] at this
      calc d k = d 0 * ((d 0)⁻¹ * d k) := by rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
        _ = d 0 * homWienerHopfSeq rf k := by rw [this]
    obtain ⟨⟨c, C₁, hc0, hc1, hC₁0, hG⟩, _⟩ := homWienerHopfSeq_asymptotic hρ rf
    have hE_pos : 0 < enhancementFactor hρ := by linarith [one_le_enhancementFactor hρ]
    have hD_pos : 0 < Real.sqrt (diffusionCoeff K ρ) := Real.sqrt_pos.mpr (diffusionCoeff_pos hρ)
    have hten : Tendsto (fun k : ℕ ↦ homWienerHopfSeq rf k) atTop atTop := by
      have hlin : Tendsto (fun k : ℕ ↦
          ((k : ℝ) + extrapolationLength rf) / (enhancementFactor hρ *
            Real.sqrt (diffusionCoeff K ρ)) - C₁) atTop atTop := by
        simpa [sub_eq_add_neg] using
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
            (mul_pos hE_pos hD_pos)).atTop_add (tendsto_const_nhds (x := -C₁))
      refine tendsto_atTop_mono (fun k ↦ ?_) hlin
      have hk := abs_sub_le_iff.mp (hG k)
      have hc_le : C₁ * c ^ k ≤ C₁ := by
        have h1 : c ^ k ≤ 1 := pow_le_one₀ hc0.le hc1.le
        nlinarith [hC₁0]
      linarith [hk.2]
    obtain ⟨k, hk⟩ := (hten.eventually_gt_atTop (max 0 (M / |d 0|))).exists
    have hnn : 0 ≤ homWienerHopfSeq rf k := (le_max_left 0 (M / |d 0|)).trans hk.le
    have hk_gt : M / |d 0| < homWienerHopfSeq rf k := (le_max_right 0 (M / |d 0|)).trans_lt hk
    have hbd : |d 0| * homWienerHopfSeq rf k ≤ M := by
      have := hM k; rw [hdk k, abs_mul, abs_of_nonneg hnn] at this; exact this
    rw [div_lt_iff₀ (abs_pos.mpr hd0), mul_comm] at hk_gt
    linarith

private lemma eq_canonicalSurvivalSol {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {g : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M)
    (heq : ∀ k : ℕ, g k = (if k = 0 then 1 else 0) +
      ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j) :
    ∀ k : ℕ, g k = canonicalSurvivalSol hρ rf k := by
  rcases hbdd with ⟨M, hM⟩
  rcases canonicalSurvivalSol_bounded hρ rf with ⟨M₀, hM₀⟩
  let d : ℕ → ℝ := fun k ↦ g k - canonicalSurvivalSol hρ rf k
  have hd_eq : ∀ k : ℕ, d k = ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * d j := fun k ↦ by
    dsimp [d]
    rw [heq k, canonicalSurvivalSol_eq hρ rf k, tsum_halfLine_finite hρ g k,
      tsum_halfLine_finite hρ (canonicalSurvivalSol hρ rf) k, tsum_halfLine_finite hρ]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hd0 := bounded_hom_wienerHopf_eq_zero hρ
    ⟨M + M₀, fun k ↦
      (abs_sub (g k) (canonicalSurvivalSol hρ rf k)).trans (add_le_add (hM k) (hM₀ k))⟩
    hd_eq
  intro k; linarith [hd0 k]

/-- Generating series of any bounded solution to the inhomogeneous Wiener--Hopf equation on
`‖z‖ < 1`. -/
theorem inhomWienerHopfGenFun_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {g : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M)
    (heq : ∀ k : ℕ, g k = (if k = 0 then 1 else 0) +
      ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (g k : ℂ) * z ^ k) =
      (enhancementFactor hρ ^ 2 : ℂ) /
        ((1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) := by
  have hg_canon : ∀ k : ℕ, g k = canonicalSurvivalSol hρ rf k :=
    eq_canonicalSurvivalSol hρ rf hbdd heq
  simp_rw [hg_canon]
  have hG_sum := summable_homWienerHopfSeq_mul_pow hρ rf hz
  let Gz : ℂ := homWienerHopfGenFun (homWienerHopfSeq rf) z
  let E2 : ℂ := (enhancementFactor hρ ^ 2 : ℂ)
  have hshift1 : HasSum (fun k : ℕ ↦ (homWienerHopfSeq rf (k + 1) : ℂ) * z ^ (k + 1)) (Gz - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (homWienerHopfSeq rf k : ℂ) * z ^ k)).mpr
      hG_sum.hasSum
    simpa [Finset.sum_range_one, homWienerHopfSeq_zero, Gz, homWienerHopfGenFun_def] using h
  have hshift2 : HasSum (fun k : ℕ ↦ (homWienerHopfSeq rf k : ℂ) * z ^ (k + 1)) (z * Gz) := by
    dsimp [Gz]; rw [homWienerHopfGenFun_def]
    refine (hG_sum.hasSum.mul_left z).congr_fun fun k ↦ ?_
    rw [pow_succ']; ring
  have htail : HasSum (fun k : ℕ ↦ (canonicalSurvivalSol hρ rf (k + 1) : ℂ) * z ^ (k + 1))
      (E2 * ((Gz - 1) - z * Gz)) := by
    refine ((hshift1.sub hshift2).mul_left E2).congr_fun fun k ↦ ?_
    simp only [canonicalSurvivalSol, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, E2]
    ring
  have hfull : HasSum (fun k : ℕ ↦ (canonicalSurvivalSol hρ rf k : ℂ) * z ^ k)
      (E2 + E2 * ((Gz - 1) - z * Gz)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [Finset.sum_range_one, canonicalSurvivalSol, E2] using htail
  have hid : E2 + E2 * ((Gz - 1) - z * Gz) = E2 * (1 - z) * Gz := by ring
  rw [hfull.tsum_eq, hid]
  dsimp [Gz, E2]
  rw [homWienerHopfGenFun_eq hρ rf hz]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
  have hp : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
      rw [norm_mul, norm_neg, norm_one] at hn
      have := mul_lt_mul'' hz (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _); linarith
  field_simp [h1z, hp]

/-- Existence and uniqueness of bounded solutions to the inhomogeneous Wiener--Hopf equation. -/
theorem existsUnique_inhomWienerHopfSol {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∃! g : ℕ → ℝ, (∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) ∧
      ∀ k : ℕ, g k = (if k = 0 then 1 else 0) +
        ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  exact ⟨canonicalSurvivalSol hρ rf,
    ⟨canonicalSurvivalSol_bounded hρ rf, canonicalSurvivalSol_eq hρ rf⟩,
    fun g ⟨hbdd, heq⟩ ↦ funext (eq_canonicalSurvivalSol hρ rf hbdd heq)⟩

/-- Product generating series formula for `survivalGenFun` on the open unit disk `‖z‖ < 1`. -/
theorem survivalGenFun_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    survivalGenFun hρ z =
      (enhancementFactor hρ ^ 2 : ℂ) /
        ((1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) := by
  rw [survivalGenFun_def]
  exact inhomWienerHopfGenFun_eq hρ rf ⟨enhancementFactor hρ ^ 2, abs_survivalGreen_le hρ⟩
    (survivalGreen_eq hρ) hz

/-- Generating series relation `ĝ(z) = ℰ^2 (1 - z) Ĝ(z)` on the open unit disk `‖z‖ < 1`. -/
theorem survivalGenFun_eq_mul_homWienerHopfGenFun {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    survivalGenFun hρ z =
      (enhancementFactor hρ ^ 2 : ℂ) * (1 - z) *
        homWienerHopfGenFun (homWienerHopfSeq rf) z := by
  rw [survivalGenFun_eq hρ rf hz, homWienerHopfGenFun_eq hρ rf hz]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
  have hp : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
      rw [norm_mul, norm_neg, norm_one] at hn
      have := mul_lt_mul'' hz (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _); linarith
  field_simp [h1z, hp]

/-- Difference relation `g_k = ℰ^2 (G_k - G_{k - 1})` for `k ≥ 1`. -/
theorem survivalGreen_succ {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    survivalGreen hρ k =
      enhancementFactor hρ ^ 2 * (homWienerHopfSeq rf k - homWienerHopfSeq rf (k - 1)) := by
  have heq := eq_canonicalSurvivalSol hρ rf
    ⟨enhancementFactor hρ ^ 2, abs_survivalGreen_le hρ⟩ (survivalGreen_eq hρ) k
  rw [heq, canonicalSurvivalSol, ite_eq_right_iff.mpr (by omega)]

/-- Strict monotonicity of the homogeneous Wiener--Hopf sequence `G_k`. -/
theorem homWienerHopfSeq_strictMono {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    StrictMono (homWienerHopfSeq rf) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hsucc := survivalGreen_succ hρ rf (k := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hsucc
  have hE_pos : 0 < enhancementFactor hρ ^ 2 :=
    pow_pos (by linarith [one_le_enhancementFactor hρ]) 2
  have hg_pos := survivalGreen_pos hρ (k + 1)
  nlinarith

/-- Exponential convergence `|g_k - ℰ / √D| ≤ C c^k` with geometric rate `0 < c < 1`. -/
theorem survivalGreen_asymptotic {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 ≤ C ∧ ∀ k : ℕ,
      |survivalGreen hρ k - enhancementFactor hρ / Real.sqrt (diffusionCoeff K ρ)| ≤
        C * c ^ k := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  obtain ⟨⟨c, C₁, hc0, hc1, hC₁0, hG⟩, _⟩ := homWienerHopfSeq_asymptotic hρ rf
  let E := enhancementFactor hρ
  let D := diffusionCoeff K ρ
  have hE_pos : 0 < E := by linarith [one_le_enhancementFactor hρ]
  have hD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (diffusionCoeff_pos hρ)
  let C := max (|survivalGreen hρ 0 - E / Real.sqrt D|) (E ^ 2 * C₁ * (1 + c⁻¹))
  refine ⟨c, C, hc0, hc1, le_trans (abs_nonneg _) (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero => rw [pow_zero, mul_one]; exact le_max_left _ _
  | succ k =>
    have hsucc := survivalGreen_succ hρ rf (k := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsucc
    let L₁ : ℝ := ((k + 1 : ℕ) : ℝ) + extrapolationLength rf
    let L₀ : ℝ := (k : ℝ) + extrapolationLength rf
    have hdiff_lim : E ^ 2 * (L₁ / (E * Real.sqrt D) - L₀ / (E * Real.sqrt D)) =
        E / Real.sqrt D := by
      dsimp [L₁, L₀]; push_cast; field_simp [ne_of_gt hE_pos, ne_of_gt hD_pos]; ring
    have hrewrite : survivalGreen hρ (k + 1) - E / Real.sqrt D =
        E ^ 2 * ((homWienerHopfSeq rf (k + 1) - L₁ / (E * Real.sqrt D)) -
          (homWienerHopfSeq rf k - L₀ / (E * Real.sqrt D))) := by
      rw [hsucc, ← hdiff_lim]; ring
    calc |survivalGreen hρ (k + 1) - E / Real.sqrt D|
        = E ^ 2 * |(homWienerHopfSeq rf (k + 1) - L₁ / (E * Real.sqrt D)) -
            (homWienerHopfSeq rf k - L₀ / (E * Real.sqrt D))| := by
          rw [hrewrite, abs_mul, abs_of_pos (pow_pos hE_pos 2)]
      _ ≤ E ^ 2 * (|homWienerHopfSeq rf (k + 1) - L₁ / (E * Real.sqrt D)| +
            |homWienerHopfSeq rf k - L₀ / (E * Real.sqrt D)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ E ^ 2 * (C₁ * c ^ (k + 1) + C₁ * c ^ k) := by
          gcongr; exacts [by simpa [L₁, E, D] using hG (k + 1), by simpa [L₀, E, D] using hG k]
      _ = (E ^ 2 * C₁ * (1 + c⁻¹)) * c ^ (k + 1) := by
          rw [pow_succ c k]; field_simp [ne_of_gt hc0]
      _ ≤ C * c ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hc0.le _)

/-- Asymptotic limit `g_k → ℰ / √D` as `k → ∞`. -/
theorem survivalGreen_tendsto {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Tendsto (survivalGreen hρ) atTop
      (nhds (enhancementFactor hρ / Real.sqrt (diffusionCoeff K ρ))) := by
  obtain ⟨c, C, hc0, hc1, _, hbound⟩ := survivalGreen_asymptotic hρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ C * c ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  simpa [Real.norm_eq_abs] using hbound k

/-- Rational Wiener--Hopf continuation `ℰ^2 / ((1 - z) ∏_a (1 + z z_a))` of `ĝ(z)`. -/
noncomputable def survivalRat {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (z : ℂ) : ℂ :=
  (enhancementFactor hρ ^ 2 : ℂ) / ((1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a))

/-- Unfolding lemma for `survivalRat`. -/
theorem survivalRat_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (z : ℂ) :
    survivalRat hρ rf z =
      (enhancementFactor hρ ^ 2 : ℂ) / ((1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) := by
  rfl

/-- Identification `ĝ(z) = survivalRat hρ rf z` on the open unit disk `‖z‖ < 1`. -/
theorem survivalGenFun_eq_survivalRat {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    survivalGenFun hρ z = survivalRat hρ rf z := by
  rw [survivalRat_def]; exact survivalGenFun_eq hρ rf hz

/-- Rational Wiener--Hopf factorization `ĝ(z) ĝ(1 / z) = ℰ^2 / ϕ(z)` away from the poles. -/
theorem survivalRat_mul_inv {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hza : ∀ a : Fin (K - 1), 1 + z * rf.roots a ≠ 0)
    (hza_inv : ∀ a : Fin (K - 1), 1 + z⁻¹ * rf.roots a ≠ 0) :
    survivalRat hρ rf z * survivalRat hρ rf z⁻¹ =
      (enhancementFactor hρ ^ 2 : ℂ) / charLaurent K ρ z := by
  rw [survivalRat_def, survivalRat_def, charLaurent_eq_prod₂ hρ rf hz0]
  have hprod_id : (∏ a : Fin (K - 1), ((rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a)) =
      (∏ a : Fin (K - 1), ((1 + z * rf.roots a) * (1 + z⁻¹ * rf.roots a))) /
        ∏ a : Fin (K - 1), rf.roots a := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have := rf.ne_zero a; field_simp; ring
  rw [hprod_id, Finset.prod_mul_distrib,
    show ((enhancementFactor hρ : ℂ) ^ 2) = ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    enhancementFactor_sq_complex hρ rf]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zi : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hz1 (inv_eq_one.mp h.symm)
  have hρK : (ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range)
  have hp1 : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
  have hpz : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ hza a
  have hpzi : (∏ a : Fin (K - 1), (1 + z⁻¹ * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ hza_inv a
  field_simp [h1z, h1zi, hρK, hp1, hpz, hpzi]

end

end Papers.arxiv_2510_17329
