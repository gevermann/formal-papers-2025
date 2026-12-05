module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Kac-Stroock
   type approximations for the Brownian motion", arXiv:2511.17281,
   https://arxiv.org/abs/2511.17281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.HalfLineDonsker
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Papers.arxiv_2511_17281.ProcessDefinitions
public import Papers.arxiv_2511_17281.RemainderBounds

import Mathlib.Probability.Moments.Variance

/-!
# Donsker Invariance Principle for Paired Differences on $D([0, \infty), \mathbb{R})$

Establishes the i.i.d. centered $L^2$ properties of the paired inter-arrival differences
$U_{2j-1} - U_{2j}$ (`evenDiff T j`) and proves the half-line Donsker functional central limit
theorems for the paired random walks $\tilde{\tilde{W}}_n$, $\tilde{W}_n$, and time-rescaled
$\tilde{W}_n(\cdot / \mu)$ on $D([0, \infty), \mathbb{R})$ (`SkorokhodSpace ℝ`).

## Main declarations

* `Papers.«arxiv-2511.17281».iIndepFun_evenDiff`,
  `Papers.«arxiv-2511.17281».identDistrib_evenDiff`,
  `Papers.«arxiv-2511.17281».memLp_two_evenDiff`,
  `Papers.«arxiv-2511.17281».integrable_rpow_abs_evenDiff`,
  `Papers.«arxiv-2511.17281».integral_evenDiff_eq_zero`,
  `Papers.«arxiv-2511.17281».variance_evenDiff`: i.i.d. centered $L^2$ properties of
  `evenDiff T j`.
* `Papers.«arxiv-2511.17281».cadlagEvenDiffWalk`,
  `Papers.«arxiv-2511.17281».tendstoInDistribution_cadlagEvenDiffWalk`: half-line càdlàg
  realization of $\tilde{\tilde{W}}_n$ converging in distribution to $\sqrt{\mathrm{Var}(U_1)} B$.
* `Papers.«arxiv-2511.17281».cadlagPairedWalk`,
  `Papers.«arxiv-2511.17281».tendstoInDistribution_cadlagPairedWalk`: half-line càdlàg
  realization of $\tilde{W}_n$ converging in distribution to $C\sqrt{\mathrm{Var}(U_1)} B$.
* `Papers.«arxiv-2511.17281».scaledPairedWalk`,
  `Papers.«arxiv-2511.17281».tendstoInDistribution_scaledPairedWalk`: time-rescaled paired walk
  $t \mapsto \tilde{W}_n(t / \mu)$ converging in distribution to standard Brownian motion.

## Source correspondence

Corresponds to Section 2 (`arXiv:2511.17281`, `main.tex`,
lines 200–226):
* Moments and i.i.d. property of $U_{2j-1} - U_{2j}$ (lines 214–217):
  `iIndepFun_evenDiff`, `identDistrib_evenDiff`, `integral_evenDiff_eq_zero`, `variance_evenDiff`.
* Half-line Donsker convergence of $\tilde{\tilde{W}}_n$, $\tilde{W}_n$, and
  $\tilde{W}_n(\cdot / \mu)$ (lines 218–226): `tendstoInDistribution_cadlagEvenDiffWalk`,
  `tendstoInDistribution_cadlagPairedWalk`, `tendstoInDistribution_scaledPairedWalk`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_17281

/-! ### 1. Independent identically distributed $L^2$ properties of paired differences -/

section EvenDiffMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_coe_of_identDistrib {T : ℕ → Ω → ℝ≥0}
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) (k : ℕ) :
    AEMeasurable (fun ω ↦ (T k ω : ℝ)) P :=
  measurable_coe_nnreal_real.comp_aemeasurable (hid k).aemeasurable_fst

private lemma iIndepFun_coe_of_iIndepFun {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P) :
    iIndepFun (fun k ω ↦ (T k ω : ℝ)) P :=
  hindep.comp (fun _ (x : ℝ≥0) ↦ (x : ℝ)) (fun _ ↦ measurable_coe_nnreal_real)

/-- **Mutual independence of paired differences (`main.tex` line 214)**: if `(T k)` are mutually
independent, then `(evenDiff T j)` are mutually independent. -/
theorem iIndepFun_evenDiff {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) :
    iIndepFun (evenDiff T) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ (T k ω : ℝ)
  have hX_meas : ∀ k, AEMeasurable (X k) P := aemeasurable_coe_of_identDistrib hid
  have hindepX : iIndepFun X P := iIndepFun_coe_of_iIndepFun hindep
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hins : (⋂ j ∈ insert a S, evenDiff T j ⁻¹' sets j) =
          evenDiff T a ⁻¹' sets a ∩ (⋂ j ∈ S, evenDiff T j ⁻¹' sets j) := by
        ext ω; simp
      rw [hins, Finset.prod_insert ha]
      let Fa : Finset ℕ := {2 * a, 2 * a + 1}
      let FS : Finset ℕ := S.biUnion fun j ↦ {2 * j, 2 * j + 1}
      have hdisj : Disjoint Fa FS := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Fa, Finset.mem_insert, Finset.mem_singleton] at hk1
        simp only [FS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hk2
        obtain ⟨j, hjS, _⟩ := hk2
        have haj : a ≠ j := fun h ↦ ha (h ▸ hjS)
        omega
      have hindep_blk := hindepX.indepFun_finset₀ Fa FS hdisj hX_meas
      let φ : (Fa → ℝ) → ℝ := fun f ↦ f ⟨2 * a, by simp [Fa]⟩ - f ⟨2 * a + 1, by simp [Fa]⟩
      have hφ : Measurable φ := (measurable_pi_apply _).sub (measurable_pi_apply _)
      let goodS : Set (FS → ℝ) :=
        ⋂ j ∈ S, {f : FS → ℝ |
          f ⟨2 * j, Finset.mem_biUnion.mpr ⟨j, ‹_›, by simp⟩⟩ -
            f ⟨2 * j + 1, Finset.mem_biUnion.mpr ⟨j, ‹_›, by simp⟩⟩ ∈ sets j}
      have hgoodS : MeasurableSet goodS := by
        refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
        have hsub_meas : Measurable (fun f : FS → ℝ ↦
            f ⟨2 * j, Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩⟩ -
              f ⟨2 * j + 1, Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩⟩) :=
          (measurable_pi_apply _).sub (measurable_pi_apply _)
        exact hsub_meas (hsets j (Finset.mem_insert_of_mem hj))
      classical
      let ψ : (FS → ℝ) → ℝ := goodS.indicator (fun _ ↦ 1)
      have hψ : Measurable ψ := measurable_const.indicator hgoodS
      have hpair := (hindep_blk.comp hφ hψ).measure_inter_preimage_eq_mul
        (sets a) {1} (hsets a (Finset.mem_insert_self a S)) (measurableSet_singleton 1)
      have hpre1 : (φ ∘ fun ω (i : Fa) ↦ X i.1 ω) ⁻¹' sets a = evenDiff T a ⁻¹' sets a := by
        ext ω; simp [φ, X, evenDiff_def]
      have hpre2 : (ψ ∘ fun ω (i : FS) ↦ X i.1 ω) ⁻¹' {1} =
          ⋂ j ∈ S, evenDiff T j ⁻¹' sets j := by
        ext ω
        simp only [Function.comp_apply, ψ, Set.mem_preimage, Set.mem_singleton_iff]
        by_cases h : (fun i : FS ↦ X i.1 ω) ∈ goodS
        · rw [Set.indicator_of_mem h]
          simp only [true_iff, Set.mem_iInter, Set.mem_preimage, evenDiff_def]
          simp only [goodS, Set.mem_iInter, Set.mem_ofPred_eq, X] at h
          exact h
        · rw [Set.indicator_of_notMem h]
          simp only [zero_ne_one, false_iff, Set.mem_iInter, Set.mem_preimage, evenDiff_def]
          simp only [goodS, Set.mem_iInter, Set.mem_ofPred_eq, X] at h
          exact h
      rw [hpre1, hpre2] at hpair
      rw [hpair, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

/-- **Identical distribution of paired differences (`main.tex` line 214)**: if `(T k)` are
independent and identically distributed, then `evenDiff T j` has the same law as `evenDiff T 0`. -/
theorem identDistrib_evenDiff {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) (j : ℕ) :
    IdentDistrib (evenDiff T j) (evenDiff T 0) P P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ (T k ω : ℝ)
  have hX_meas : ∀ k, AEMeasurable (X k) P := aemeasurable_coe_of_identDistrib hid
  have hindepX : iIndepFun X P := iIndepFun_coe_of_iIndepFun hindep
  have h1 : IndepFun (X (2 * j)) (X (2 * j + 1)) P :=
    hindepX.indepFun (i := 2 * j) (j := 2 * j + 1) (by omega)
  have h2 : IndepFun (X 0) (X 1) P :=
    hindepX.indepFun (i := 0) (j := 1) (by omega)
  have hid1 : IdentDistrib (X (2 * j)) (X 0) P P :=
    (hid (2 * j)).comp measurable_coe_nnreal_real
  have hid2 : IdentDistrib (X (2 * j + 1)) (X 1) P P :=
    ((hid (2 * j + 1)).trans (hid 1).symm).comp measurable_coe_nnreal_real
  have hprod : IdentDistrib (fun ω ↦ (X (2 * j) ω, X (2 * j + 1) ω))
      (fun ω ↦ (X 0 ω, X 1 ω)) P P := by
    refine ⟨(hX_meas _).prodMk (hX_meas _), (hX_meas _).prodMk (hX_meas _), ?_⟩
    rw [h1.map_prod_eq_prod_map_map (hX_meas _) (hX_meas _),
      h2.map_prod_eq_prod_map_map (hX_meas _) (hX_meas _), hid1.map_eq, hid2.map_eq]
  have hcomp := hprod.comp (continuous_fst.sub continuous_snd).measurable
  convert hcomp using 1 <;> ext ω <;> simp [X, evenDiff_def]

/-- Square-integrability of `evenDiff T j` when `E[T 0 ^ p] < ∞` (`p > 2`). -/
theorem memLp_two_evenDiff {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) (j : ℕ) :
    MemLp (evenDiff T j) 2 P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL2_0 : MemLp (fun ω ↦ (T 0 ω : ℝ)) 2 P :=
    rpow_integrable_imp_memLp_two (aemeasurable_coe_of_identDistrib hid 0) hp
      (by simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp)
  have hid10 : IdentDistrib (fun ω ↦ (T 1 ω : ℝ)) (fun ω ↦ (T 0 ω : ℝ)) P P :=
    (hid 1).comp measurable_coe_nnreal_real
  have hL2_1 : MemLp (fun ω ↦ (T 1 ω : ℝ)) 2 P := hid10.memLp_iff.mpr hL2_0
  have hL2_even0 : MemLp (evenDiff T 0) 2 P := by
    have heq : evenDiff T 0 = (fun ω ↦ (T 0 ω : ℝ)) - (fun ω ↦ (T 1 ω : ℝ)) := by
      ext ω; simp [evenDiff_def]
    rw [heq]; exact hL2_0.sub hL2_1
  exact (identDistrib_evenDiff hindep hid j).memLp_iff.mpr hL2_even0

/-- Finite `p`-th moment of `|evenDiff T 0|` when `E[T 0 ^ p] < ∞` (`p > 2`). -/
theorem integrable_rpow_abs_evenDiff {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) :
    Integrable (fun ω ↦ |evenDiff T 0 ω| ^ p) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  have hid10 : IdentDistrib (fun ω ↦ (T 1 ω : ℝ) ^ p) (fun ω ↦ (T 0 ω : ℝ) ^ p) P P :=
    (hid 1).comp (measurable_coe_nnreal_real.pow_const p)
  have hLp1 : Integrable (fun ω ↦ (T 1 ω : ℝ) ^ p) P :=
    hid10.integrable_iff.mpr hLp
  have hae : AEStronglyMeasurable (fun ω ↦ |evenDiff T 0 ω| ^ p) P := by
    have heq : (fun ω ↦ |evenDiff T 0 ω| ^ p) =
        fun ω ↦ ‖(T 0 ω : ℝ) - (T 1 ω : ℝ)‖ ^ p := by
      ext ω; simp [evenDiff_def, Real.norm_eq_abs]
    rw [heq]
    exact (((aemeasurable_coe_of_identDistrib hid 0).sub
      (aemeasurable_coe_of_identDistrib hid 1)).norm.pow_const p).aestronglyMeasurable
  refine Integrable.mono' ((hLp.add hLp1).const_mul ((2 : ℝ) ^ p)) hae
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), evenDiff_def]
  have habs : |(T 0 ω : ℝ) - (T 1 ω : ℝ)| ≤ 2 * max (T 0 ω : ℝ) (T 1 ω : ℝ) := by
    have h0 : 0 ≤ (T 0 ω : ℝ) := (T 0 ω).coe_nonneg
    have h1 : 0 ≤ (T 1 ω : ℝ) := (T 1 ω).coe_nonneg
    rcases le_total (T 0 ω : ℝ) (T 1 ω : ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; linarith
  calc |(T 0 ω : ℝ) - (T 1 ω : ℝ)| ^ p
    _ ≤ (2 * max (T 0 ω : ℝ) (T 1 ω : ℝ)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) habs hp0
    _ = (2 : ℝ) ^ p * (max (T 0 ω : ℝ) (T 1 ω : ℝ)) ^ p :=
        Real.mul_rpow (by positivity) (le_max_of_le_left (T 0 ω).coe_nonneg)
    _ ≤ (2 : ℝ) ^ p * ((T 0 ω : ℝ) ^ p + (T 1 ω : ℝ) ^ p) := by
        gcongr
        rcases le_total (T 0 ω : ℝ) (T 1 ω : ℝ) with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (T 0 ω).coe_nonneg p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (T 1 ω).coe_nonneg p]

/-- **Zero mean of paired differences (`main.tex` line 216)**: `E[U_1 - U_2] = 0`. -/
theorem integral_evenDiff_eq_zero {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) :
    P[evenDiff T 0] = 0 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hint0 : Integrable (fun ω ↦ (T 0 ω : ℝ)) P :=
    rpow_integrable_imp_integrable (aemeasurable_coe_of_identDistrib hid 0) hp
      (by simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp)
  have hid10 : IdentDistrib (fun ω ↦ (T 1 ω : ℝ)) (fun ω ↦ (T 0 ω : ℝ)) P P :=
    (hid 1).comp measurable_coe_nnreal_real
  have hint1 : Integrable (fun ω ↦ (T 1 ω : ℝ)) P := hid10.integrable_iff.mpr hint0
  simp only [evenDiff_def]
  rw [integral_sub hint0 hint1, hid10.integral_eq, sub_self]

/-- **Variance of paired differences (`main.tex` line 216)**: `Var(U_1 - U_2) = 2 * Var(U_1)`. -/
theorem variance_evenDiff {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) :
    Var[evenDiff T 0; P] = 2 * Var[fun ω ↦ (T 0 ω : ℝ); P] := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL2_0 : MemLp (fun ω ↦ (T 0 ω : ℝ)) 2 P :=
    rpow_integrable_imp_memLp_two (aemeasurable_coe_of_identDistrib hid 0) hp
      (by simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp)
  have hid10 : IdentDistrib (fun ω ↦ (T 1 ω : ℝ)) (fun ω ↦ (T 0 ω : ℝ)) P P :=
    (hid 1).comp measurable_coe_nnreal_real
  have hL2_1 : MemLp (fun ω ↦ (T 1 ω : ℝ)) 2 P := hid10.memLp_iff.mpr hL2_0
  have hindep01 : IndepFun (fun ω ↦ (T 0 ω : ℝ)) (fun ω ↦ -(T 1 ω : ℝ)) P :=
    ((iIndepFun_coe_of_iIndepFun hindep).indepFun (i := 0) (j := 1) zero_ne_one).neg_right
  have heq : evenDiff T 0 = fun ω ↦ (T 0 ω : ℝ) + -(T 1 ω : ℝ) := by
    ext ω; simp [evenDiff_def, sub_eq_add_neg]
  rw [heq]
  have hvar_add := hindep01.variance_fun_add hL2_0 hL2_1.neg
  simpa [variance_neg, hid10.variance_eq, two_mul] using hvar_add

end EvenDiffMoments

/-! ### 2. Half-line càdlàg walks and Donsker convergence in `SkorokhodSpace ℝ` -/

section HalfLineWalks

variable {Ω : Type*}

/-- Monotonicity of the half-floor clock `t ↦ ⌊n * t⌋₊ / 2` on `ℝ≥0`. -/
lemma monotone_floor_mul_div_two (n : ℕ) :
    Monotone (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2) := fun _ _ hst ↦
  Nat.div_le_div_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (Nat.cast_nonneg n)))

/-- Right-continuity of the half-floor clock `t ↦ ⌊n * t⌋₊ / 2` on `ℝ≥0`. -/
lemma isRightContinuous_floor_mul_div_two (n : ℕ) :
    IsRightContinuous (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2) := fun t ↦
  (continuous_of_discreteTopology (f := fun m : ℕ ↦ m / 2)).continuousAt.comp_continuousWithinAt
    (isRightContinuous_floor_mul (Nat.cast_nonneg n) t)

/-- Càdlàg realization of `\tilde{\tilde{W}}_n` on `ℝ≥0` (`SkorokhodSpace ℝ`). -/
def cadlagEvenDiffWalk (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : SkorokhodSpace ℝ :=
  cadlagStepPath (1 / √(n : ℝ)) 0 (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2)
    (monotone_floor_mul_div_two n) (isRightContinuous_floor_mul_div_two n) (fun j ↦ evenDiff T j ω)

theorem cadlagEvenDiffWalk_def (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    cadlagEvenDiffWalk T n ω =
      cadlagStepPath (1 / √(n : ℝ)) 0 (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2)
        (monotone_floor_mul_div_two n) (isRightContinuous_floor_mul_div_two n)
        (fun j ↦ evenDiff T j ω) := by rfl

@[simp, grind =]
theorem cadlagEvenDiffWalk_apply (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    cadlagEvenDiffWalk T n ω t = evenDiffWalk T n ω t := by
  simp [cadlagEvenDiffWalk_def, evenDiffWalk_def]

/-- `P`-a.e. measurability of `cadlagEvenDiffWalk T n` in `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem aemeasurable_cadlagEvenDiffWalk [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, AEMeasurable (T k) P) (n : ℕ) :
    AEMeasurable (cadlagEvenDiffWalk T n) P := by
  have heq : cadlagEvenDiffWalk T n = fun ω ↦
      cadlagStepPath (1 / √(n : ℝ)) 0 (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2)
        (monotone_floor_mul_div_two n) (isRightContinuous_floor_mul_div_two n)
        (fun j ↦ (T (2 * j) ω : ℝ) - (T (2 * j + 1) ω : ℝ)) :=
    funext fun ω ↦ by simp [cadlagEvenDiffWalk_def, evenDiff_def]
  rw [heq]
  exact aemeasurable_cadlagStepPath (monotone_floor_mul_div_two n)
    (isRightContinuous_floor_mul_div_two n)
    fun j ↦ (measurable_coe_nnreal_real.comp_aemeasurable (hT (2 * j))).sub
      (measurable_coe_nnreal_real.comp_aemeasurable (hT (2 * j + 1)))

private lemma continuous_const_smul_skorokhod (c : ℝ) :
    Continuous (fun x : SkorokhodSpace ℝ ↦ c • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  have heq : (fun y : SkorokhodSpace ℝ ↦ c • y) =
      fun y : SkorokhodSpace ℝ ↦
        SkorokhodSpace.pointwiseSMul
          (SkorokhodSpace.ofContinuous (ContinuousMap.const ℝ≥0 c)) y :=
    funext fun y ↦ by ext t; rfl
  rw [heq]
  exact SkorokhodSpace.tendsto_pointwiseSMul_of_tendsto_of_continuous tendsto_const_nhds tendsto_id
    continuous_const

private lemma floor_div_two (x : ℝ) : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Nat.floor_of_nonpos (by linarith), Nat.floor_of_nonpos hx.le, Nat.zero_div]
  · refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ zero_lt_two]
      have h1 : ((⌊x⌋₊ / 2 * 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ 2)
      push_cast at h1
      exact h1.trans (Nat.floor_le hx)
    · rw [div_lt_iff₀ zero_lt_two]
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ⌊x⌋₊ + 1 ≤ 2 * (⌊x⌋₊ / 2 + 1) := by omega
      have h2' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * (⌊x⌋₊ / 2 + 1) : ℕ) := Nat.cast_le.mpr h2
      push_cast at h2' ⊢
      linarith

/-- **Half-line Donsker convergence of `\tilde{\tilde{W}}_n` (`main.tex` line 226)**:
`cadlagEvenDiffWalk T n` converges in distribution in `SkorokhodSpace ℝ` to `√v • B`, where
`v = Var(U_1)` and `B` is standard glued Brownian motion. -/
theorem tendstoInDistribution_cadlagEvenDiffWalk [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    TendstoInDistribution (cadlagEvenDiffWalk T) atTop
      (SkorokhodSpace.ofContinuous ∘
        fun ω' : ℕ → C(unitInterval, ℝ) ↦ √(Var[fun ω ↦ (T 0 ω : ℝ); P]) • gluedWienerPath ω')
      (fun _ ↦ P) stdWienerInfinitePi := by
  let v : ℝ := Var[fun ω ↦ (T 0 ω : ℝ); P]
  let stdEven : ℝ := √(2 * v)
  have hσ : 0 < stdEven := Real.sqrt_pos.mpr (by positivity)
  have hvar_even : Var[evenDiff T 0; P] = stdEven ^ 2 := by
    rw [variance_evenDiff hindep hid hp hLp, Real.sq_sqrt (by positivity)]
  have hmean_even : P[evenDiff T 0] = 0 := integral_evenDiff_eq_zero hindep hid hp hLp
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have ha : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hdonsk := tendstoInDistribution_cadlagFloorSumPath_of_iid
    (iIndepFun_evenDiff hindep hid) (identDistrib_evenDiff hindep hid)
    (memLp_two_evenDiff hindep hid hp hLp 0) hσ hvar_even ha0 ha
  rw [hmean_even] at hdonsk
  have hsmul := hdonsk.continuous_comp (continuous_const_smul_skorokhod (√v))
  refine ⟨fun n ↦ aemeasurable_cadlagEvenDiffWalk (fun k ↦ (hid k).aemeasurable_fst) n,
    hsmul.aemeasurable_limit,
    hsmul.tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)⟩
  refine congrArg (fun f ↦ (P.map f).toProbabilityMeasure) (funext fun ω ↦ ?_)
  ext t
  simp only [Function.comp_apply, SkorokhodSpace.smul_apply, smul_eq_mul,
    cadlagFloorSumPath_apply, sub_zero, cadlagEvenDiffWalk_apply, evenDiffWalk_def]
  have hfl : ⌊((n : ℝ) / 2) * (t : ℝ)⌋₊ = ⌊(n : ℝ) * (t : ℝ)⌋₊ / 2 := by
    rw [show ((n : ℝ) / 2) * (t : ℝ) = ((n : ℝ) * (t : ℝ)) / 2 by ring, floor_div_two]
  have hcoeff : √v * (stdEven * √((n : ℝ) / 2))⁻¹ = 1 / √(n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : stdEven * √((n : ℝ) / 2) = √v * √(n : ℝ) := by
      dsimp only [stdEven]
      rw [← Real.sqrt_mul (by positivity),
        show 2 * v * ((n : ℝ) / 2) = v * (n : ℝ) by ring,
        Real.sqrt_mul hv.le]
    rw [h1]
    field_simp [(Real.sqrt_pos.mpr hv).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    exact div_self (Real.sqrt_pos.mpr hv).ne'
  dsimp only [a]
  rw [hfl, ← mul_assoc, hcoeff]

/-- Càdlàg realization of `\tilde{W}_n` on `ℝ≥0` (`SkorokhodSpace ℝ`). -/
def cadlagPairedWalk (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) : SkorokhodSpace ℝ :=
  cadlagStepPath (C / √(n : ℝ)) 0 (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊)
    (monotone_floor_mul (Nat.cast_nonneg n)) (isRightContinuous_floor_mul (Nat.cast_nonneg n))
    (fun j ↦ (-1 : ℝ) ^ j * (T j ω : ℝ))

theorem cadlagPairedWalk_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    cadlagPairedWalk T C n ω =
      cadlagStepPath (C / √(n : ℝ)) 0 (fun t : ℝ≥0 ↦ ⌊(n : ℝ) * (t : ℝ)⌋₊)
        (monotone_floor_mul (Nat.cast_nonneg n)) (isRightContinuous_floor_mul (Nat.cast_nonneg n))
        (fun j ↦ (-1 : ℝ) ^ j * (T j ω : ℝ)) := by rfl

@[simp, grind =]
theorem cadlagPairedWalk_apply (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    cadlagPairedWalk T C n ω t = pairedWalk T C n ω t := by
  simp [cadlagPairedWalk_def, pairedWalk_def]

/-- `P`-a.e. measurability of `cadlagPairedWalk T C n` in `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem aemeasurable_cadlagPairedWalk [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, AEMeasurable (T k) P) (C : ℝ) (n : ℕ) :
    AEMeasurable (cadlagPairedWalk T C n) P :=
  aemeasurable_cadlagStepPath (monotone_floor_mul (Nat.cast_nonneg n))
    (isRightContinuous_floor_mul (Nat.cast_nonneg n))
    fun j ↦ (measurable_coe_nnreal_real.comp_aemeasurable (hT j)).const_mul _

/-- **Half-line Donsker convergence of `\tilde{W}_n` (`main.tex` line 226)**:
`cadlagPairedWalk T C n` converges in distribution in `SkorokhodSpace ℝ` to `(C * √v) • B`. -/
theorem tendstoInDistribution_cadlagPairedWalk [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P]) (C : ℝ) :
    TendstoInDistribution (cadlagPairedWalk T C) atTop
      (SkorokhodSpace.ofContinuous ∘
        fun ω' : ℕ → C(unitInterval, ℝ) ↦
          (C * √(Var[fun ω ↦ (T 0 ω : ℝ); P])) • gluedWienerPath ω')
      (fun _ ↦ P) stdWienerInfinitePi := by
  let v : ℝ := Var[fun ω ↦ (T 0 ω : ℝ); P]
  have hbase := (tendstoInDistribution_cadlagEvenDiffWalk hindep hid hp hLp hv).continuous_comp
    (continuous_const_smul_skorokhod C)
  have hlim_eq : ((fun x : SkorokhodSpace ℝ ↦ C • x) ∘
      (SkorokhodSpace.ofContinuous ∘
        fun ω' : ℕ → C(unitInterval, ℝ) ↦ √v • gluedWienerPath ω')) =
      SkorokhodSpace.ofContinuous ∘
        fun ω' : ℕ → C(unitInterval, ℝ) ↦ (C * √v) • gluedWienerPath ω' := by
    ext ω' t
    simp [mul_smul]
  rw [hlim_eq] at hbase
  refine SkorokhodSpace.tendstoInDistribution_of_uniform_approx_on_Iic
    (fun n ↦ aemeasurable_cadlagPairedWalk (fun k ↦ (hid k).aemeasurable_fst) C n)
    hbase fun K ε hε ↦ ?_
  refine (tendstoInMeasure_sup_oddTermRemainder hid hp hLp C K hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.dist_eq, cadlagPairedWalk_apply,
    SkorokhodSpace.smul_apply, smul_eq_mul, cadlagEvenDiffWalk_apply,
    pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder, add_sub_cancel_left]

/-- Monotonicity of `t ↦ Real.toNNReal (t / μ)` on `ℝ≥0` for `0 < μ`. -/
lemma monotone_toNNReal_div_const {μ : ℝ} (hμ : 0 < μ) :
    Monotone (fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) / μ)) := fun _ _ hst ↦
  Real.toNNReal_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst) hμ.le)

/-- Right-continuity of `t ↦ Real.toNNReal (t / μ)` on `ℝ≥0`. -/
lemma isRightContinuous_toNNReal_div_const (μ : ℝ) :
    IsRightContinuous (fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) / μ)) :=
  (continuous_real_toNNReal.comp (NNReal.continuous_coe.div_const μ)).isRightContinuous

/-- Time-scaled paired walk `t ↦ \tilde{W}_n(t / μ)` on `ℝ≥0` (`SkorokhodSpace ℝ`). -/
def scaledPairedWalk (T : ℕ → Ω → ℝ≥0) (C μ : ℝ) (hμ : 0 < μ) (n : ℕ) (ω : Ω) :
    SkorokhodSpace ℝ :=
  (cadlagPairedWalk T C n ω).compTimeChange
    (fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) / μ))
    (monotone_toNNReal_div_const hμ) (isRightContinuous_toNNReal_div_const μ)

@[simp, grind =]
theorem scaledPairedWalk_apply (T : ℕ → Ω → ℝ≥0) (C μ : ℝ) (hμ : 0 < μ) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) :
    scaledPairedWalk T C μ hμ n ω t = pairedWalk T C n ω ((t : ℝ) / μ) := by
  simp [scaledPairedWalk, Real.coe_toNNReal _ (div_nonneg t.coe_nonneg hμ.le)]

/-- `P`-a.e. measurability of `scaledPairedWalk T C μ hμ n` in `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem aemeasurable_scaledPairedWalk [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, AEMeasurable (T k) P) (C μ : ℝ) (hμ : 0 < μ) (n : ℕ) :
    AEMeasurable (scaledPairedWalk T C μ hμ n) P :=
  (SkorokhodSpace.measurable_compTimeChange _ _ _).comp_aemeasurable
    (aemeasurable_cadlagPairedWalk hT C n)

private lemma clampRayPath_neg (K : ℝ≥0) (f : C(ℝ≥0, ℝ)) :
    clampRayPath K (-f) = -clampRayPath K f := by
  ext t; simp

private lemma scaleUnitIntervalToRay_neg (K : ℝ≥0) (γ : C(unitInterval, ℝ)) :
    scaleUnitIntervalToRay K ((-1 : ℝ) • γ) = -scaleUnitIntervalToRay K γ := by
  ext t; simp [scaleUnitIntervalToRay_apply]

private lemma map_neg_gluedWienerPath :
    stdWienerInfinitePi.map
      (fun ω' : ℕ → C(unitInterval, ℝ) ↦ SkorokhodSpace.ofContinuous (-gluedWienerPath ω')) =
      stdWienerInfinitePi.map (SkorokhodSpace.ofContinuous ∘ gluedWienerPath) := by
  have hmap_ray : stdWienerInfinitePi.map (fun ω' ↦ -gluedWienerPath ω') =
      stdWienerInfinitePi.map gluedWienerPath := by
    have hlim1 : Tendsto (β := ProbabilityMeasure C(ℝ≥0, ℝ))
        (fun K : ℕ ↦ (stdWienerInfinitePi.map
          (fun ω' ↦ clampRayPath (K : ℝ≥0) (-gluedWienerPath ω'))).toProbabilityMeasure)
        atTop
        (𝓝 (stdWienerInfinitePi.map (fun ω' ↦ -gluedWienerPath ω')).toProbabilityMeasure) :=
      (tendstoInDistribution_of_ae_tendsto
        (fun K : ℕ ↦ (continuous_clampRayPath (K : ℝ≥0)).measurable.comp_aemeasurable
          measurable_gluedWienerPath.neg.aemeasurable)
        measurable_gluedWienerPath.neg.aemeasurable
        (Eventually.of_forall fun ω' ↦ tendsto_clampRayPath (-gluedWienerPath ω'))).tendsto
    have hlim2 : Tendsto (β := ProbabilityMeasure C(ℝ≥0, ℝ))
        (fun K : ℕ ↦ (stdWienerInfinitePi.map
          (fun ω' ↦ clampRayPath (K : ℝ≥0) (gluedWienerPath ω'))).toProbabilityMeasure)
        atTop (𝓝 (stdWienerInfinitePi.map gluedWienerPath).toProbabilityMeasure) :=
      tendstoInDistribution_clampRayPath_gluedWienerPath.tendsto
    have hK_eq (K : ℕ) : (stdWienerInfinitePi.map
        (fun ω' ↦ clampRayPath (K : ℝ≥0) (-gluedWienerPath ω'))).toProbabilityMeasure =
        (stdWienerInfinitePi.map
          (fun ω' ↦ clampRayPath (K : ℝ≥0) (gluedWienerPath ω'))).toProbabilityMeasure := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
      rcases eq_or_ne K 0 with rfl | hK
      · congr 1; ext ω' t; simp
      · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
        have hcomp1 : (fun ω' : ℕ → C(unitInterval, ℝ) ↦
              clampRayPath (K : ℝ≥0) (-gluedWienerPath ω')) =
            (fun f : C(ℝ≥0, ℝ) ↦ -f) ∘
              (fun ω' ↦ clampRayPath (K : ℝ≥0) (gluedWienerPath ω')) :=
          funext fun ω' ↦ clampRayPath_neg (K : ℝ≥0) (gluedWienerPath ω')
        have hcomp2 : ((fun f : C(ℝ≥0, ℝ) ↦ -f) ∘ scaleUnitIntervalToRay (K : ℝ≥0)) =
            scaleUnitIntervalToRay (K : ℝ≥0) ∘
              (fun γ : C(unitInterval, ℝ) ↦ (-1 : ℝ) • γ) :=
          funext fun γ ↦ (scaleUnitIntervalToRay_neg (K : ℝ≥0) γ).symm
        rw [hcomp1, ← AEMeasurable.map_map_of_aemeasurable
          (f := fun ω' : ℕ → C(unitInterval, ℝ) ↦ clampRayPath (K : ℝ≥0) (gluedWienerPath ω'))
          continuous_neg.aemeasurable
          ((continuous_clampRayPath (K : ℝ≥0)).measurable.comp_aemeasurable
            measurable_gluedWienerPath.aemeasurable),
          map_clampRayPath_gluedWienerPath hK1,
          AEMeasurable.map_map_of_aemeasurable
            (f := scaleUnitIntervalToRay (K : ℝ≥0))
            continuous_neg.aemeasurable
            (continuous_scaleUnitIntervalToRay (K : ℝ≥0)).aemeasurable,
          hcomp2, ← AEMeasurable.map_map_of_aemeasurable
            (f := fun γ : C(unitInterval, ℝ) ↦ (-1 : ℝ) • γ)
            (continuous_scaleUnitIntervalToRay (K : ℝ≥0)).aemeasurable (by fun_prop),
          coe_map_smul_wienerMeasure 1 (-1)]
        norm_num
    simp_rw [hK_eq] at hlim1
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim1 hlim2)
  have hof : (fun ω' : ℕ → C(unitInterval, ℝ) ↦
      SkorokhodSpace.ofContinuous (-gluedWienerPath ω')) =
      SkorokhodSpace.ofContinuous ∘ (fun ω' ↦ -gluedWienerPath ω') := rfl
  rw [hof, ← AEMeasurable.map_map_of_aemeasurable
    (f := fun ω' : ℕ → C(unitInterval, ℝ) ↦ -gluedWienerPath ω')
    SkorokhodSpace.continuous_ofContinuous.aemeasurable
    measurable_gluedWienerPath.neg.aemeasurable, hmap_ray,
    AEMeasurable.map_map_of_aemeasurable
      (f := gluedWienerPath)
      SkorokhodSpace.continuous_ofContinuous.aemeasurable
      measurable_gluedWienerPath.aemeasurable]

/-- **Time-scaled paired walk Donsker limit (`main.tex` line 226)**:
when `C ^ 2 = μ / Var(U_1)`, the time-rescaled paired walk `t ↦ \tilde{W}_n(t / μ)` converges in
distribution in `SkorokhodSpace ℝ` to standard glued Brownian motion. -/
theorem tendstoInDistribution_scaledPairedWalk [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    {μ : ℝ} (hμ : 0 < μ) {C : ℝ}
    (hC : C ^ 2 = μ / Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    TendstoInDistribution (scaledPairedWalk T C μ hμ) atTop
      (SkorokhodSpace.ofContinuous ∘ gluedWienerPath)
      (fun _ ↦ P) stdWienerInfinitePi := by
  let v : ℝ := Var[fun ω ↦ (T 0 ω : ℝ); P]
  let stdEven : ℝ := √(2 * v)
  have hσ : 0 < stdEven := Real.sqrt_pos.mpr (by positivity)
  have hvar_even : Var[evenDiff T 0; P] = stdEven ^ 2 := by
    rw [variance_evenDiff hindep hid hp hLp, Real.sq_sqrt (by positivity)]
  have hmean_even : P[evenDiff T 0] = 0 := integral_evenDiff_eq_zero hindep hid hp hLp
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / (2 * μ)
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have ha : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * μ)
  have hdonsk := tendstoInDistribution_cadlagFloorSumPath_of_iid
    (iIndepFun_evenDiff hindep hid) (identDistrib_evenDiff hindep hid)
    (memLp_two_evenDiff hindep hid hp hLp 0) hσ hvar_even ha0 ha
  rw [hmean_even] at hdonsk
  let sgnC : ℝ := if 0 ≤ C then 1 else -1
  have hC_eq : C = sgnC * (√μ / √v) := by
    have hCv : (C * √v) ^ 2 = (√μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hμ.le, hC, div_mul_cancel₀ _ hv.ne']
    have habs : |C * √v| = √μ := by
      rw [← Real.sqrt_sq_eq_abs, hCv, Real.sqrt_sq (Real.sqrt_nonneg μ)]
    have hmul : C * √v = sgnC * √μ := by
      dsimp only [sgnC]
      split_ifs with hC0
      · rw [← abs_of_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)), habs, one_mul]
      · push Not at hC0
        rw [← neg_neg (C * √v),
          ← abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC0.le (Real.sqrt_nonneg _)), habs]
        ring
    calc C = (C * √v) / √v := (mul_div_cancel_right₀ C (Real.sqrt_pos.mpr hv).ne').symm
      _ = sgnC * (√μ / √v) := by rw [hmul]; ring
  have hsmul : TendstoInDistribution
      (fun n ω ↦ sgnC • cadlagFloorSumPath (a n) (stdEven * √(a n))⁻¹ 0 (ha0 n)
        (fun j ↦ evenDiff T j ω))
      atTop (SkorokhodSpace.ofContinuous ∘ gluedWienerPath)
      (fun _ ↦ P) stdWienerInfinitePi := by
    have h1 := hdonsk.continuous_comp (continuous_const_smul_skorokhod sgnC)
    refine ⟨h1.forall_aemeasurable,
      SkorokhodSpace.continuous_ofContinuous.aemeasurable.comp_aemeasurable
        measurable_gluedWienerPath.aemeasurable, ?_⟩
    have htend := h1.tendsto
    have hlim_law : (⟨stdWienerInfinitePi.map
        ((fun x : SkorokhodSpace ℝ ↦ sgnC • x) ∘
          (SkorokhodSpace.ofContinuous ∘ gluedWienerPath)), inferInstance⟩ :
        ProbabilityMeasure (SkorokhodSpace ℝ)) =
        ⟨stdWienerInfinitePi.map (SkorokhodSpace.ofContinuous ∘ gluedWienerPath),
          inferInstance⟩ := by
      dsimp only [sgnC]
      split_ifs
      · refine ProbabilityMeasure.toMeasure_injective
          (congrArg (fun f ↦ stdWienerInfinitePi.map f) ?_)
        ext ω' t; simp
      · refine ProbabilityMeasure.toMeasure_injective ?_
        refine (congrArg (fun f ↦ stdWienerInfinitePi.map f) ?_).trans map_neg_gluedWienerPath
        ext ω' t; simp
    rwa [hlim_law] at htend
  refine SkorokhodSpace.tendstoInDistribution_of_uniform_approx_on_Iic
    (aemeasurable_scaledPairedWalk (fun k ↦ (hid k).aemeasurable_fst) C μ hμ)
    hsmul fun K ε hε ↦ ?_
  let K' : ℝ≥0 := Real.toNNReal ((K : ℝ) / μ)
  have hodd := tendstoInMeasure_sup_oddTermRemainder hid hp hLp C K' hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hodd
    (Eventually.of_forall fun _ ↦ bot_le) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine measure_mono fun ω ⟨t, ht, hdist⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, scaledPairedWalk_apply,
    SkorokhodSpace.smul_apply, smul_eq_mul, cadlagFloorSumPath_apply, sub_zero] at hdist ⊢
  have hfl : ⌊((n : ℝ) / (2 * μ)) * (t : ℝ)⌋₊ = ⌊(n : ℝ) * ((t : ℝ) / μ)⌋₊ / 2 := by
    rw [show ((n : ℝ) / (2 * μ)) * (t : ℝ) = ((n : ℝ) * ((t : ℝ) / μ)) / 2 by ring,
      floor_div_two]
  have hcoeff : sgnC * (stdEven * √(a n))⁻¹ = C / √(n : ℝ) := by
    have h1 : stdEven * √(a n) = (√v * √(n : ℝ)) / √μ := by
      dsimp only [stdEven, a]
      rw [← Real.sqrt_mul (by positivity),
        show 2 * v * ((n : ℝ) / (2 * μ)) = (v * (n : ℝ)) / μ by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul hv.le]
    rw [h1, hC_eq]
    field_simp [(Real.sqrt_pos.mpr hμ).ne', (Real.sqrt_pos.mpr hv).ne',
      (Real.sqrt_pos.mpr hn_pos).ne']
  have hwalk_eq : sgnC * ((stdEven * √(a n))⁻¹ *
      ∑ j ∈ Finset.range ⌊a n * (t : ℝ)⌋₊, evenDiff T j ω) =
      C * evenDiffWalk T n ω ((t : ℝ) / μ) := by
    rw [← mul_assoc, hcoeff, hfl, evenDiffWalk_def]
    ring
  rw [hwalk_eq, pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder, add_sub_cancel_left] at hdist
  refine ⟨Real.toNNReal ((t : ℝ) / μ), Real.toNNReal_mono
    (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hμ.le), ?_⟩
  rwa [Real.coe_toNNReal _ (div_nonneg t.coe_nonneg hμ.le)]

end HalfLineWalks

end Papers.arxiv_2511_17281
