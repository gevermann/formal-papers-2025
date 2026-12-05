module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2506_10256.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Short-Memory Moving Average Operator Bounds, Summability, and Stationarity

Operator-norm bounds, sublinear remainder weight estimates, almost-sure summability, Fubini
innovation-weight representation, $C_n + D_n$ decomposition, and strict shift stationarity for
doubly infinite short-memory heavy-tailed moving averages (`arXiv:2506.10256v1`), proved under
standard Lean axioms.

## Main declarations

* Pushforward tail-measure identities (`\label{eq:def_Gamma}`):
  `map_tailMeasureEuclidean_apply`, `map_tailMeasureEuclidean_frontier`.
* Operator bounds and sublinear remainder growth (`\label{eq:def_coeff1}`,
  `\label{eq:coef_tot_bdd}`): `coeffAbsSum_nonneg`, `norm_totalCoeff_le_coeffAbsSum`,
  `coeffAbsSum_pos`, `norm_windowWeight_le`, `norm_secondaryWeight_le`,
  `norm_sub_windowWeight_le_tail`, `tendsto_tail_norm_A_zero`, `summable_norm_windowWeight`,
  `summable_norm_secondaryWeight`, `truncCoeffs`, `tailCoeffs`,
  `tendsto_tsum_norm_secondaryWeight_div_zero`.
* Summability, moments, Fubini representation (`\label{e:S0n}`), and split (`\label{e:split.S_n}`):
  `ae_summable_and_integrable_tsum_op`, `integrable_innovation`, `ae_forall_summable_movingAvg`,
  `integrable_movingAvg`, `aemeasurable_movingAvg`, `integral_movingAvg_eq_zero`,
  `integrable_partialSum`, `aemeasurable_partialSum`, `integral_partialSum_eq_zero`,
  `partialSum_ae_eq_tsum_windowWeight`, `partialSum_zero_ae_eq_mainPart_add_secondarySum`.
* Shift stationarity and sequence-space invariance: `shiftedNoise`, `map_reindexed_seq_eq`,
  `identDistrib_comp_reindexed_seq`, `iIndepFun_shiftedNoise`, `identDistrib_shiftedNoise`,
  `movingAvg_add_shift`, `partialSum_add_shift`, `seqMovingAvg`, `seqPartialSum`,
  `partialSum_eq_seqPartialSum`, `aemeasurable_seqPartialSum`, `identDistrib_partialSum_shift`,
  `measure_rareEvent_shift`, `measureReal_rareEvent_shift`, `measure_iInter_rareEvent_shift`,
  `measureReal_iInter_rareEvent_shift`.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{eq:def_Gamma}`: `map_tailMeasureEuclidean_apply`, `map_tailMeasureEuclidean_frontier`.
* `\label{eq:def_coeff1}`, `\label{eq:coef_tot_bdd}`: `coeffAbsSum_nonneg`,
  `norm_totalCoeff_le_coeffAbsSum`, `coeffAbsSum_pos`, `norm_windowWeight_le`,
  `norm_secondaryWeight_le`, `tendsto_tsum_norm_secondaryWeight_div_zero`.
* `\label{e:S0n}`, `\label{e:split.S_n}`: `partialSum_ae_eq_tsum_windowWeight`,
  `partialSum_zero_ae_eq_mainPart_add_secondarySum`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

private lemma tsum_finset_sum {ι α G : Type*} [AddCommGroup G] [UniformSpace G] [T2Space G]
    [IsUniformAddGroup G] (s : Finset ι) {f : ι → α → G} (hf : ∀ k ∈ s, Summable (f k)) :
    (∑' a : α, ∑ k ∈ s, f k a) = ∑ k ∈ s, ∑' a : α, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have hfs : ∀ r ∈ s, Summable (f r) := fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
      simp_rw [Finset.sum_insert hk]
      rw [Summable.tsum_add (hf k (Finset.mem_insert_self k s)) (summable_sum hfs), ih hfs]

private lemma integrable_finset_fun_sum {Ω G ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] (s : Finset ι) {f : ι → Ω → G} (hf : ∀ k ∈ s, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : (fun ω ↦ ∑ r ∈ insert k s, f r ω) = fun ω ↦ f k ω + ∑ r ∈ s, f r ω :=
        funext fun _ ↦ Finset.sum_insert hk
      rw [h1]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma integral_finset_fun_sum {Ω G ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (s : Finset ι) {f : ι → Ω → G}
    (hf : ∀ k ∈ s, Integrable (f k) P) :
    ∫ ω, (∑ k ∈ s, f k ω) ∂P = ∑ k ∈ s, ∫ ω, f k ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : (fun ω ↦ ∑ r ∈ insert k s, f r ω) = fun ω ↦ f k ω + ∑ r ∈ s, f r ω :=
        funext fun _ ↦ Finset.sum_insert hk
      rw [h1, Finset.sum_insert hk,
        integral_add (hf k (Finset.mem_insert_self k s))
          (integrable_finset_fun_sum s fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)),
        ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

private lemma hasSum_ite_finset {α G : Type*} [DecidableEq α] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (S : Finset α) (f : α → G) :
    HasSum (fun a : α ↦ if a ∈ S then f a else 0) (∑ a ∈ S, f a) := by
  convert hasSum_sum fun a (_ : a ∈ S) ↦
    hasSum_single a (f := fun b ↦ if b = a then f a else 0)
      fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim using 1
  · ext b; by_cases hb : b ∈ S <;> simp [hb]
  · simp

/-! ### 0. Pushforward Tail-Measure Identities -/

/-- Pushforward evaluation identity $(\nu_{\mathbb{R}^d} \circ \mathcal{A}^{-1})(\Gamma) =
\nu_{\mathbb{R}^d}(\mathcal{A}^{-1} \Gamma)$ for Borel sets $\Gamma \subset \mathbb{R}^d$. -/
@[simp]
theorem map_tailMeasureEuclidean_apply {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : MeasurableSet Γ) :
    ((tailMeasureEuclidean ν).map 𝒜) Γ = tailMeasureEuclidean ν (𝒜 ⁻¹' Γ) :=
  Measure.map_apply 𝒜.continuous.measurable hΓ

/-- Boundary pushforward identity $(\nu_{\mathbb{R}^d} \circ \mathcal{A}^{-1})(\partial \Gamma) =
\nu_{\mathbb{R}^d}(\partial(\mathcal{A}^{-1} \Gamma))$ under an invertible continuous linear map
$\mathcal{A}$. -/
@[simp]
theorem map_tailMeasureEuclidean_frontier {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    ((tailMeasureEuclidean ν).map 𝒜) (frontier Γ) =
      tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) := by
  rw [Measure.map_apply 𝒜.continuous.measurable isClosed_frontier.measurableSet]
  congr 1; simpa using 𝒜.toHomeomorph.preimage_frontier Γ

/-! ### 1. Operator-Norm Bounds and Sublinear Remainder Weight Estimates -/

section OperatorWeights

variable {d : ℕ} {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}

/-- Nonnegativity of `coeffAbsSum A`. -/
theorem coeffAbsSum_nonneg
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    0 ≤ coeffAbsSum A := by
  rw [coeffAbsSum_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- Triangle inequality bound $\|\mathcal{A}\| \le A_{\mathrm{abs}}$ on `totalCoeff A`. -/
theorem norm_totalCoeff_le_coeffAbsSum (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) :
    ‖totalCoeff A‖ ≤ coeffAbsSum A := by
  rw [totalCoeff_def, coeffAbsSum_def]; exact norm_tsum_le_tsum_norm hA_sum

/-- Strict positivity $A_{\mathrm{abs}} > 0$ when $d \ge 1$ and $\mathcal{A}$ is invertible. -/
theorem coeffAbsSum_pos [NeZero d] (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A) :
    0 < coeffAbsSum A := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hAe0_ne : 𝒜 e0 ≠ 0 := fun h0 ↦ by
    have he0_0 : e0 = 0 := 𝒜.injective (by simpa using h0)
    simp [he0_0] at he0_norm
  have hpos_op : 0 < ‖(𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
    have h2 := (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm e0
    rw [he0_norm, mul_one] at h2; exact (norm_pos_iff.mpr hAe0_ne).trans_le h2
  rw [h𝒜] at hpos_op; exact hpos_op.trans_le (norm_totalCoeff_le_coeffAbsSum hA_sum)

/-- Uniform operator-norm bound $\|\gamma_{i, n}\| \le A_{\mathrm{abs}}$. -/
theorem norm_windowWeight_le (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (n : ℕ) (i : ℤ) :
    ‖windowWeight A n i‖ ≤ coeffAbsSum A := by
  rw [windowWeight_def, coeffAbsSum_def]
  exact (norm_sum_le _ _).trans (hA_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)

private lemma norm_totalCoeff_sub_windowWeight_le (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    (n : ℕ) (i : ℤ) : ‖totalCoeff A - windowWeight A n i‖ ≤
      ∑' k : ℤ, if k ∈ Finset.Icc (-i) ((n : ℤ) - i - 1) then 0 else ‖A k‖ := by
  let S : Finset ℤ := Finset.Icc (-i) ((n : ℤ) - i - 1)
  let g : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ if k ∈ S then 0 else A k
  have hf_sum : HasSum (fun k ↦ if k ∈ S then A k else 0) (windowWeight A n i) := by
    rw [windowWeight_def]; exact hasSum_ite_finset S A
  have hg_norm_sum : Summable fun k : ℤ ↦ ‖g k‖ :=
    hA_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by dsimp only [g]; split_ifs <;> simp
  have htot : totalCoeff A = windowWeight A n i + ∑' k : ℤ, g k := by
    rw [totalCoeff_def, ← (hf_sum.add hg_norm_sum.of_norm.hasSum).tsum_eq]
    exact tsum_congr fun _ ↦ by dsimp only [g]; split_ifs <;> simp
  rw [htot, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hg_norm_sum).trans (le_of_eq (tsum_congr fun _ ↦ ?_))
  dsimp only [g]; split_ifs <;> simp

/-- Uniform operator-norm bound $\|\zeta_{i, n}\| \le A_{\mathrm{abs}}$ on `secondaryWeight`. -/
theorem norm_secondaryWeight_le
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (h𝒜 : 𝒜 = totalCoeff A) (n : ℕ) (i : ℤ) :
    ‖secondaryWeight A 𝒜 n i‖ ≤ coeffAbsSum A := by
  rw [secondaryWeight_def, h𝒜]; split_ifs
  · rw [norm_sub_rev]
    refine (norm_totalCoeff_sub_windowWeight_le hA_sum n i).trans ?_
    rw [coeffAbsSum_def]
    exact Summable.tsum_le_tsum (fun _ ↦ by split_ifs <;> simp [norm_nonneg])
      (hA_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun _ ↦ by split_ifs <;> simp [norm_nonneg]) hA_sum
  · exact norm_windowWeight_le hA_sum n i

/-- Interior window-weight approximation bound: for $m \le r \le n - 1 - m$,
$\|\mathcal{A} - \gamma_{r, n}\| \le \sum_{|k| > m} \|A_k\|$. -/
theorem norm_sub_windowWeight_le_tail
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (h𝒜 : 𝒜 = totalCoeff A)
    {n m : ℕ} {r : ℤ} (hm_lo : (m : ℤ) ≤ r) (hm_hi : r ≤ (n : ℤ) - 1 - (m : ℤ)) :
    ‖𝒜 - windowWeight A n r‖ ≤ ∑' k : ℤ, if (m : ℤ) < |k| then ‖A k‖ else 0 := by
  rw [h𝒜]; refine (norm_totalCoeff_sub_windowWeight_le hA_sum n r).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (hA_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> simp [norm_nonneg])
    (hA_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> simp [norm_nonneg])
  split_ifs with hk1 hk2 hk2
  · positivity
  · rfl
  · rfl
  · exfalso; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk1; apply hk2
    rcases hk1 with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

/-- Vanishing of the operator-norm tail $\sum_{|k| > m} \|A_k\| \to 0$ as $m \to \infty$. -/
theorem tendsto_tail_norm_A_zero (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) :
    Tendsto (fun m : ℕ ↦ ∑' k : ℤ, if (m : ℤ) < |k| then ‖A k‖ else 0) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ ∑' k : ℤ, if (m : ℤ) < |k| then ‖A k‖ else (0 : ℝ))
      atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hA_sum (fun k ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k.natAbs] with m hm
      have hle : |k| ≤ (m : ℤ) := by
        have h1 : (k.natAbs : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hm
        rwa [Int.natCast_natAbs] at h1
      simp [not_lt.mpr hle]
    · exact Filter.Eventually.of_forall fun _ _ ↦ by split_ifs <;> simp
  simpa using hlim

private lemma windowWeight_norm_le_range_sum (n : ℕ) (i : ℤ) :
    ‖windowWeight A n i‖ ≤ ∑ m ∈ Finset.range n, ‖A ((m : ℤ) - i)‖ := by
  rw [windowWeight_def]; refine (norm_sum_le _ _).trans (le_of_eq ?_)
  have himg : Finset.Icc (-i) ((n : ℤ) - i - 1) =
      (Finset.range n).image (fun m : ℕ ↦ (m : ℤ) - i) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(k + i).toNat, by omega, by omega⟩, fun ⟨m, hm, hr⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image fun a _ b _ hab ↦ by omega]

/-- Summability $\sum_{i \in \mathbb{Z}} \|\gamma_{i, n}\| < \infty$ for every fixed $n \in
\mathbb{N}$. -/
theorem summable_norm_windowWeight (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (n : ℕ) :
    Summable fun i : ℤ ↦ ‖windowWeight A n i‖ :=
  (summable_sum (s := Finset.range n) fun m _ ↦
    (Equiv.subLeft (m : ℤ)).summable_iff.mpr hA_sum).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun i ↦ windowWeight_norm_le_range_sum n i)

/-- Summability $\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| < \infty$ of the secondary weights for
every fixed $n \in \mathbb{N}$. -/
theorem summable_norm_secondaryWeight
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (n : ℕ) :
    Summable fun i : ℤ ↦ ‖secondaryWeight A 𝒜 n i‖ := by
  have h2 : Summable fun i : ℤ ↦ if 0 ≤ i ∧ i < (n : ℤ) then ‖𝒜‖ else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (n : ℤ)) fun _ hi ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hi (Finset.mem_Ico.mpr h))
  refine ((summable_norm_windowWeight hA_sum n).add h2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [secondaryWeight_def]; split_ifs with h <;> simp [norm_sub_le]

/-- Finite-lag truncated moving-average coefficient operators $A_k^{(m)} \coloneqq
A_k \mathbf{1}_{|k| \le m}$. -/
def truncCoeffs (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (k : ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if |k| ≤ (m : ℤ) then A k else 0

/-- Definitional formula for `truncCoeffs`. -/
theorem truncCoeffs_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (k : ℤ) : truncCoeffs A m k = if |k| ≤ (m : ℤ) then A k else 0 := by rfl

/-- Far-lag tail moving-average coefficient operators $A_k^{ (> m) } \coloneqq
A_k \mathbf{1}_{|k| > m}$. -/
def tailCoeffs (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (k : ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if (m : ℤ) < |k| then A k else 0

/-- Definitional formula for `tailCoeffs`. -/
theorem tailCoeffs_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (k : ℤ) : tailCoeffs A m k = if (m : ℤ) < |k| then A k else 0 := by rfl

/-- Decomposition $A_k^{(m)} + A_k^{(> m)} = A_k$ into finite-lag and tail coefficients. -/
theorem truncCoeffs_add_tailCoeffs (m : ℕ) (k : ℤ) :
    truncCoeffs A m k + tailCoeffs A m k = A k := by
  rw [truncCoeffs_def, tailCoeffs_def]
  by_cases hk : |k| ≤ (m : ℤ) <;> simp [hk, not_lt.mpr, lt_of_not_ge]

/-- Operator-norm summability of `truncCoeffs A m`. -/
theorem summable_norm_truncCoeffs (m : ℕ) : Summable fun k : ℤ ↦ ‖truncCoeffs A m k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(m : ℤ)) (m : ℤ)) fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    simp [truncCoeffs_def, show ¬ |k| ≤ (m : ℤ) from fun hle ↦ hk (abs_le.mp hle)]

/-- Operator-norm summability of `tailCoeffs A m` under short memory. -/
theorem summable_norm_tailCoeffs (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (m : ℕ) :
    Summable fun k : ℤ ↦ ‖tailCoeffs A m k‖ :=
  hA_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by rw [tailCoeffs_def]; split_ifs <;> simp

/-- Exact formula for `coeffAbsSum (tailCoeffs A m)`. -/
theorem coeffAbsSum_tailCoeffs (m : ℕ) :
    coeffAbsSum (tailCoeffs A m) = ∑' k : ℤ, if (m : ℤ) < |k| then ‖A k‖ else 0 := by
  rw [coeffAbsSum_def]; exact tsum_congr fun _ ↦ by rw [tailCoeffs_def]; split_ifs <;> simp

private lemma tsum_norm_secondaryWeight_le_two_mul_coeffAbsSum
    {B : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hB : Summable fun i : ℤ ↦ ‖B i‖) (n : ℕ) :
    ∑' i : ℤ, ‖secondaryWeight B (totalCoeff B) n i‖ ≤ 2 * (n : ℝ) * coeffAbsSum B := by
  have hpt : ∀ i : ℤ, ‖secondaryWeight B (totalCoeff B) n i‖ ≤
      (if i ∈ Finset.Ico (0 : ℤ) (n : ℤ) then coeffAbsSum B else 0) +
        ∑ m ∈ Finset.range n, ‖B ((m : ℤ) - i)‖ := fun i ↦ by
    by_cases hi : i ∈ Finset.Ico (0 : ℤ) (n : ℤ)
    · simp only [hi, ↓reduceIte]
      exact (norm_secondaryWeight_le hB rfl n i).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · simp only [hi, ↓reduceIte, zero_add]
      rw [secondaryWeight_def, ite_eq_right_iff.mpr fun h ↦ (hi (Finset.mem_Ico.mpr h)).elim]
      exact windowWeight_norm_le_range_sum n i
  have hs1 : Summable fun i : ℤ ↦
      if i ∈ Finset.Ico (0 : ℤ) (n : ℤ) then coeffAbsSum B else 0 :=
    summable_of_ne_finset_zero fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim
  have hs2 : Summable fun i : ℤ ↦ ∑ m ∈ Finset.range n, ‖B ((m : ℤ) - i)‖ :=
    summable_sum fun m _ ↦ (Equiv.subLeft (m : ℤ)).summable_iff.mpr hB
  calc ∑' i : ℤ, ‖secondaryWeight B (totalCoeff B) n i‖
      ≤ ∑' i : ℤ, ((if i ∈ Finset.Ico (0 : ℤ) (n : ℤ) then coeffAbsSum B else 0) +
          ∑ m ∈ Finset.range n, ‖B ((m : ℤ) - i)‖) :=
        Summable.tsum_le_tsum hpt (summable_norm_secondaryWeight hB n) (hs1.add hs2)
    _ = (∑' i : ℤ, if i ∈ Finset.Ico (0 : ℤ) (n : ℤ) then coeffAbsSum B else 0) +
          ∑' i : ℤ, ∑ m ∈ Finset.range n, ‖B ((m : ℤ) - i)‖ :=
        Summable.tsum_add hs1 hs2
    _ = (n : ℝ) * coeffAbsSum B + (n : ℝ) * coeffAbsSum B := by
        congr 1
        · rw [tsum_eq_sum fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
            Finset.sum_congr rfl fun _ hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
          simp [Int.card_Ico]
        · rw [tsum_finset_sum (Finset.range n) (f := fun m i ↦ ‖B ((m : ℤ) - i)‖)
            fun m _ ↦ (Equiv.subLeft (m : ℤ)).summable_iff.mpr hB]
          have heq : ∀ m : ℕ, (∑' i : ℤ, ‖B ((m : ℤ) - i)‖) = coeffAbsSum B := fun m ↦ by
            rw [coeffAbsSum_def]; exact (Equiv.subLeft (m : ℤ)).tsum_eq fun k ↦ ‖B k‖
          simp [heq]
    _ = 2 * (n : ℝ) * coeffAbsSum B := by ring

private lemma secondaryWeight_truncCoeffs_eq_zero_of_notMem (m n : ℕ) (i : ℤ)
    (hi : i ∉ Finset.Ico (-(m : ℤ)) (m : ℤ) ∪
      Finset.Ico ((n : ℤ) - (m : ℤ)) ((n : ℤ) + (m : ℤ))) :
    secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i = 0 := by
  simp only [Finset.mem_union, Finset.mem_Ico, not_or, not_and, not_lt] at hi
  rw [secondaryWeight_def]; split_ifs with hin
  · have hlo : (m : ℤ) ≤ i := by
      by_contra hlt; push Not at hlt; exact absurd hlt (not_lt.mpr (hi.1 (by omega)))
    have hhi : i ≤ (n : ℤ) - 1 - (m : ℤ) := by
      by_contra hgt; push Not at hgt; have := hi.2 (by omega); omega
    have hsub := norm_sub_windowWeight_le_tail (summable_norm_truncCoeffs (A := A) m) rfl hlo hhi
    have hzero : (∑' k : ℤ, if (m : ℤ) < |k| then ‖truncCoeffs A m k‖ else 0) = 0 :=
      (tsum_congr fun k ↦ by
        split_ifs with hk
        · simp [truncCoeffs_def, not_le.mpr hk]
        · rfl).trans tsum_zero
    rw [hzero, norm_sub_rev, norm_le_zero_iff] at hsub; exact hsub
  · rw [windowWeight_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hgt : ¬ |k| ≤ (m : ℤ) := fun hle ↦ by
      have habs := abs_le.mp hle
      rcases lt_or_ge i 0 with hi0 | hi0
      · have := hi.1 (by omega); omega
      · have := hi.2 (by omega); omega
    simp [truncCoeffs_def, hgt]

/-- Sublinear $\ell_1$ growth $\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| / n \to 0$ as $n \to
\infty$. -/
theorem tendsto_tsum_norm_secondaryWeight_div_zero
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (h𝒜 : 𝒜 = totalCoeff A) :
    Tendsto (fun n : ℕ ↦ (∑' i : ℤ, ‖secondaryWeight A 𝒜 n i‖) / (n : ℝ)) atTop (𝓝 0) := by
  rw [h𝒜, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_tail_norm_A_zero hA_sum).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  have htrunc_sum := summable_norm_truncCoeffs (A := A) m
  have htail_sum := summable_norm_tailCoeffs hA_sum m
  have htot_split : totalCoeff A =
      totalCoeff (truncCoeffs A m) + totalCoeff (tailCoeffs A m) := by
    rw [totalCoeff_def, totalCoeff_def, totalCoeff_def,
      ← Summable.tsum_add htrunc_sum.of_norm htail_sum.of_norm]
    exact tsum_congr fun k ↦ (truncCoeffs_add_tailCoeffs m k).symm
  have hsec_split : ∀ n i, secondaryWeight A (totalCoeff A) n i =
      secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i +
        secondaryWeight (tailCoeffs A m) (totalCoeff (tailCoeffs A m)) n i := fun n i ↦ by
    have hwin : windowWeight A n i =
        windowWeight (truncCoeffs A m) n i + windowWeight (tailCoeffs A m) n i := by
      rw [windowWeight_def, windowWeight_def, windowWeight_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (truncCoeffs_add_tailCoeffs m k).symm
    rw [secondaryWeight_def, secondaryWeight_def, secondaryWeight_def, hwin, htot_split]
    split_ifs <;> abel
  have hfin_lim : Tendsto (fun n : ℕ ↦ ((4 * m : ℝ) * coeffAbsSum A) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hfin_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hfin_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) hn_pos.le)]
  have htrunc_bdd : ∑' i : ℤ,
      ‖secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i‖ ≤
        (4 * m : ℝ) * coeffAbsSum A := by
    let F : Finset ℤ := Finset.Ico (-(m : ℤ)) (m : ℤ) ∪
      Finset.Ico ((n : ℤ) - (m : ℤ)) ((n : ℤ) + (m : ℤ))
    rw [tsum_eq_sum (s := F) fun i hi ↦ by
      rw [secondaryWeight_truncCoeffs_eq_zero_of_notMem m n i hi, norm_zero]]
    have hcard : F.card ≤ 4 * m := by
      calc F.card ≤ (Finset.Ico (-(m : ℤ)) (m : ℤ)).card +
              (Finset.Ico ((n : ℤ) - (m : ℤ)) ((n : ℤ) + (m : ℤ))).card := Finset.card_union_le _ _
        _ = 4 * m := by simp [Int.card_Ico]; omega
    have hnorm_le : coeffAbsSum (truncCoeffs A m) ≤ coeffAbsSum A := by
      rw [coeffAbsSum_def, coeffAbsSum_def]
      exact Summable.tsum_le_tsum (fun _ ↦ by rw [truncCoeffs_def]; split_ifs <;> simp)
        htrunc_sum hA_sum
    calc ∑ i ∈ F, ‖secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i‖
        ≤ ∑ _ ∈ F, coeffAbsSum (truncCoeffs A m) :=
          Finset.sum_le_sum fun i _ ↦ norm_secondaryWeight_le htrunc_sum rfl n i
      _ = (F.card : ℝ) * coeffAbsSum (truncCoeffs A m) := by simp
      _ ≤ (4 * m : ℝ) * coeffAbsSum A :=
          mul_le_mul (by exact_mod_cast hcard) hnorm_le (coeffAbsSum_nonneg _) (by positivity)
  have hsum_le : ∑' i : ℤ, ‖secondaryWeight A (totalCoeff A) n i‖ ≤
      (4 * m : ℝ) * coeffAbsSum A + 2 * (n : ℝ) * coeffAbsSum (tailCoeffs A m) := by
    have hs1 := summable_norm_secondaryWeight (𝒜 := totalCoeff (truncCoeffs A m)) htrunc_sum n
    have hs2 := summable_norm_secondaryWeight (𝒜 := totalCoeff (tailCoeffs A m)) htail_sum n
    calc ∑' i : ℤ, ‖secondaryWeight A (totalCoeff A) n i‖
        ≤ ∑' i : ℤ, (‖secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i‖ +
            ‖secondaryWeight (tailCoeffs A m) (totalCoeff (tailCoeffs A m)) n i‖) :=
          Summable.tsum_le_tsum (fun i ↦ by rw [hsec_split n i]; exact norm_add_le _ _)
            (summable_norm_secondaryWeight hA_sum n) (hs1.add hs2)
      _ = (∑' i : ℤ, ‖secondaryWeight (truncCoeffs A m) (totalCoeff (truncCoeffs A m)) n i‖) +
            ∑' i : ℤ, ‖secondaryWeight (tailCoeffs A m) (totalCoeff (tailCoeffs A m)) n i‖ :=
          Summable.tsum_add hs1 hs2
      _ ≤ (4 * m : ℝ) * coeffAbsSum A + 2 * (n : ℝ) * coeffAbsSum (tailCoeffs A m) :=
          add_le_add htrunc_bdd (tsum_norm_secondaryWeight_le_two_mul_coeffAbsSum htail_sum n)
  calc (∑' i : ℤ, ‖secondaryWeight A (totalCoeff A) n i‖) / (n : ℝ)
      ≤ ((4 * m : ℝ) * coeffAbsSum A + 2 * (n : ℝ) * coeffAbsSum (tailCoeffs A m)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = ((4 * m : ℝ) * coeffAbsSum A) / (n : ℝ) + 2 * coeffAbsSum (tailCoeffs A m) := by
        rw [add_div]; congr 1; field_simp [hn_pos.ne']
    _ < ε / 2 + 2 * (ε / 4) := by rw [coeffAbsSum_tailCoeffs]; linarith
    _ = ε := by ring

end OperatorWeights

/-! ### 2. Almost-Sure Summability, Fubini Representation, Split, and Stationarity -/

section SummabilityAndStationarity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

private def intEquivNat : ℕ ≃ ℤ :=
  (Equiv.natSumNatEquivNat.symm).trans
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by rcases s with n | n <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }

private lemma aestronglyMeasurable_tsum_int {G : Type*} [NormedAddCommGroup G]
    {f : ℤ → Ω → G} (hf : ∀ i : ℤ, AEStronglyMeasurable (f i) P)
    (hsum : ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ f i ω) :
    AEStronglyMeasurable (fun ω ↦ ∑' i : ℤ, f i ω) P := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun (N : ℕ) ω ↦ ∑ n ∈ Finset.range N, f (intEquivNat n) ω)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hf (intEquivNat n)) ?_
  filter_upwards [hsum] with ω hω
  rw [← intEquivNat.tsum_eq fun i ↦ f i ω]
  exact (intEquivNat.summable_iff.mpr hω).hasSum.tendsto_sum_nat

/-- Almost-sure absolute summability, Bochner integrability, Fubini expectation interchange, and
$L^1$ norm bound for doubly infinite operator-weighted series $\sum_{i \in \mathbb{Z}} W_i Y_i$. -/
theorem ae_summable_and_integrable_tsum_op
    {W : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hW : Summable fun i : ℤ ↦ ‖W i‖) {Y : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hY_int : Integrable (Y 0) P) :
    (∀ᵐ ω ∂P, Summable fun i : ℤ ↦ ‖W i‖ * ‖Y i ω‖) ∧
      (∀ᵐ ω ∂P, Summable fun i : ℤ ↦ W i (Y i ω)) ∧
      Integrable (fun ω ↦ ∑' i : ℤ, W i (Y i ω)) P ∧
      ∫ ω, (∑' i : ℤ, W i (Y i ω)) ∂P = ∑' i : ℤ, ∫ ω, W i (Y i ω) ∂P ∧
      ∫ ω, ‖∑' i : ℤ, W i (Y i ω)‖ ∂P ≤ (∑' i : ℤ, ‖W i‖) * ∫ ω, ‖Y 0 ω‖ ∂P := by
  have hYi_int : ∀ i : ℤ, Integrable (Y i) P := fun i ↦ (hY_ident i).integrable_iff.mpr hY_int
  have hWY_int : ∀ i : ℤ, Integrable (fun ω ↦ W i (Y i ω)) P :=
    fun i ↦ (W i).integrable_comp (hYi_int i)
  have hnorm_eq : ∀ i : ℤ, ∫ ω, ‖Y i ω‖ ∂P = ∫ ω, ‖Y 0 ω‖ ∂P :=
    fun i ↦ ((hY_ident i).comp measurable_norm).integral_eq
  have hsum_int : Summable fun i : ℤ ↦ ∫ ω, ‖W i‖ * ‖Y i ω‖ ∂P := by
    have heq : (fun i : ℤ ↦ ∫ ω, ‖W i‖ * ‖Y i ω‖ ∂P) =
        fun i : ℤ ↦ ‖W i‖ * ∫ ω, ‖Y 0 ω‖ ∂P := funext fun i ↦ by rw [integral_const_mul, hnorm_eq]
    rw [heq]; exact hW.mul_right _
  have hsum_WY_norm : Summable fun i : ℤ ↦ ∫ ω, ‖W i (Y i ω)‖ ∂P :=
    hsum_int.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦
      integral_mono (hWY_int i).norm ((hYi_int i).norm.const_mul ‖W i‖)
        fun ω ↦ (W i).le_opNorm (Y i ω)
  have hm_enn : ∀ i : ℤ, AEMeasurable (fun ω ↦ ENNReal.ofReal (‖W i‖ * ‖Y i ω‖)) P := fun i ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (((hYi_int i).aemeasurable.norm).const_mul ‖W i‖)
  have hlint_lt : (∫⁻ ω, ∑' i : ℤ, ENNReal.ofReal (‖W i‖ * ‖Y i ω‖) ∂P) < ⊤ := by
    rw [lintegral_tsum hm_enn]
    have hterm : ∀ i : ℤ, ∫⁻ ω, ENNReal.ofReal (‖W i‖ * ‖Y i ω‖) ∂P =
        ENNReal.ofReal (∫ ω, ‖W i‖ * ‖Y i ω‖ ∂P) := fun i ↦
      (ofReal_integral_eq_lintegral_ofReal ((hYi_int i).norm.const_mul ‖W i‖)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_sum_prod : ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ ‖W i‖ * ‖Y i ω‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm_enn) hlint_lt.ne] with ω hω
    exact NNReal.summable_coe.mpr <| ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
      convert hω.ne with i; exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hae_sum_WY : ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ W i (Y i ω) := by
    filter_upwards [hae_sum_prod] with ω hω
    exact (hω.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun i ↦ (W i).le_opNorm (Y i ω)).of_norm
  have hpt_bound : ∀ᵐ ω ∂P, ‖∑' i : ℤ, W i (Y i ω)‖ ≤ ∑' i : ℤ, ‖W i‖ * ‖Y i ω‖ := by
    filter_upwards [hae_sum_prod] with ω hω
    have hns : Summable fun i : ℤ ↦ ‖W i (Y i ω)‖ :=
      hω.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ (W i).le_opNorm (Y i ω)
    exact (norm_tsum_le_tsum_norm hns).trans
      (Summable.tsum_le_tsum (fun i ↦ (W i).le_opNorm (Y i ω)) hns hω)
  have hint_WY : Integrable (fun ω ↦ ∑' i : ℤ, W i (Y i ω)) P := by
    refine ⟨aestronglyMeasurable_tsum_int (fun i ↦ (hWY_int i).1) hae_sum_WY,
      lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt⟩
    filter_upwards [hae_sum_prod, hpt_bound] with ω hω hle
    calc ‖∑' i : ℤ, W i (Y i ω)‖ₑ
        = ENNReal.ofReal ‖∑' i : ℤ, W i (Y i ω)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑' i : ℤ, (‖W i‖ * ‖Y i ω‖)) := ENNReal.ofReal_le_ofReal hle
      _ = ∑' i : ℤ, ENNReal.ofReal (‖W i‖ * ‖Y i ω‖) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hω
  have hnorm_int_le : ∫ ω, ‖∑' i : ℤ, W i (Y i ω)‖ ∂P ≤
      (∑' i : ℤ, ‖W i‖) * ∫ ω, ‖Y 0 ω‖ ∂P := by
    have hsum_prod_int : Integrable (fun ω ↦ ∑' i : ℤ, ‖W i‖ * ‖Y i ω‖) P := by
      refine ⟨aestronglyMeasurable_tsum_int
        (fun i ↦ ((hYi_int i).norm.const_mul ‖W i‖).1) hae_sum_prod,
        lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt⟩
      filter_upwards [hae_sum_prod] with ω hω
      rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hω]
    calc ∫ ω, ‖∑' i : ℤ, W i (Y i ω)‖ ∂P
        ≤ ∫ ω, (∑' i : ℤ, ‖W i‖ * ‖Y i ω‖) ∂P :=
          integral_mono_ae hint_WY.norm hsum_prod_int hpt_bound
      _ = ∑' i : ℤ, ∫ ω, ‖W i‖ * ‖Y i ω‖ ∂P := by
          refine (integral_tsum_of_summable_integral_norm
            (fun i ↦ (hYi_int i).norm.const_mul ‖W i‖) ?_).symm
          exact hsum_int.congr fun _ ↦ integral_congr_ae
            (Filter.Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
      _ = (∑' i : ℤ, ‖W i‖) * ∫ ω, ‖Y 0 ω‖ ∂P := by
          simp_rw [integral_const_mul, hnorm_eq, tsum_mul_right]
  exact ⟨hae_sum_prod, hae_sum_WY, hint_WY,
    (integral_tsum_of_summable_integral_norm hWY_int hsum_WY_norm).symm, hnorm_int_le⟩

/-- Every innovation $Z_i$ is Bochner integrable when $Z_0 \in \mathrm{RV}(\nu, \alpha)$ with
$\alpha > 1$. -/
theorem integrable_innovation [IsProbabilityMeasure P] {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α) (i : ℤ) : Integrable (Z i) P :=
  (h_ident i).integrable_iff.mpr (hRV.integrable (h_ident 0).aemeasurable_fst hα)

section ProcessMoments

variable [IsProbabilityMeasure P]
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include hA_sum h_ident hRV hα

/-- Almost-sure convergence of the doubly infinite moving-average series
$\sum_{i \in \mathbb{Z}} A_i Z_{k - i}(\omega)$ simultaneously for all $k \in \mathbb{Z}$. -/
theorem ae_forall_summable_movingAvg :
    ∀ᵐ ω ∂P, ∀ k : ℤ, Summable fun i : ℤ ↦ A i (Z (k - i) ω) :=
  ae_all_iff.mpr fun k ↦ (ae_summable_and_integrable_tsum_op hA_sum
    (fun i ↦ (h_ident (k - i)).trans (h_ident (k - 0)).symm)
    (integrable_innovation h_ident hRV hα (k - 0))).2.1

/-- Bochner integrability of each moving-average variable $X_k$. -/
theorem integrable_movingAvg (k : ℤ) : Integrable (movingAvg A Z k) P := by
  rw [movingAvg_def]
  exact (ae_summable_and_integrable_tsum_op hA_sum
    (fun i ↦ (h_ident (k - i)).trans (h_ident (k - 0)).symm)
    (integrable_innovation h_ident hRV hα (k - 0))).2.2.1

/-- Almost-everywhere measurability of each moving-average variable $X_k$. -/
theorem aemeasurable_movingAvg (k : ℤ) : AEMeasurable (movingAvg A Z k) P :=
  (integrable_movingAvg hA_sum h_ident hRV hα k).aemeasurable

/-- Zero-mean identity $\mathbb{E}[X_k] = 0$ for every $k \in \mathbb{Z}$. -/
theorem integral_movingAvg_eq_zero (hmean0 : ∫ ω, Z 0 ω ∂P = 0) (k : ℤ) :
    ∫ ω, movingAvg A Z k ω ∂P = 0 := by
  have hint := (ae_summable_and_integrable_tsum_op hA_sum
    (fun i ↦ (h_ident (k - i)).trans (h_ident (k - 0)).symm)
    (integrable_innovation h_ident hRV hα (k - 0))).2.2.2.1
  simp_rw [movingAvg_apply]; rw [hint]
  refine (tsum_congr fun i ↦ ?_).trans tsum_zero
  rw [(A i).integral_comp_comm (integrable_innovation h_ident hRV hα (k - i)),
    (h_ident (k - i)).integral_eq, hmean0, map_zero]

/-- Bochner integrability of each partial sum $S_j^n$. -/
theorem integrable_partialSum (n : ℕ) (j : ℤ) : Integrable (partialSum A Z n j) P := by
  rw [partialSum_def]
  exact integrable_finset_fun_sum _ fun k _ ↦ integrable_movingAvg hA_sum h_ident hRV hα k

/-- Almost-everywhere measurability of each partial sum $S_j^n$. -/
theorem aemeasurable_partialSum (n : ℕ) (j : ℤ) : AEMeasurable (partialSum A Z n j) P :=
  (integrable_partialSum hA_sum h_ident hRV hα n j).aemeasurable

/-- Zero-mean identity $\mathbb{E}[S_j^n] = 0$ for every $n \in \mathbb{N}$ and $j \in
\mathbb{Z}$. -/
theorem integral_partialSum_eq_zero (hmean0 : ∫ ω, Z 0 ω ∂P = 0) (n : ℕ) (j : ℤ) :
    ∫ ω, partialSum A Z n j ω ∂P = 0 := by
  simp_rw [partialSum_apply]
  rw [integral_finset_fun_sum _ fun k _ ↦ integrable_movingAvg hA_sum h_ident hRV hα k]
  exact Finset.sum_eq_zero fun k _ ↦ integral_movingAvg_eq_zero hA_sum h_ident hRV hα hmean0 k

/-- Fubini innovation-weight representation $S_j^n = \sum_{i \in \mathbb{Z}} \gamma_{i - j, n} Z_i$
almost surely. -/
theorem partialSum_ae_eq_tsum_windowWeight (n : ℕ) (j : ℤ) :
    ∀ᵐ ω ∂P, partialSum A Z n j ω = ∑' i : ℤ, windowWeight A n (i - j) (Z i ω) := by
  filter_upwards [ae_forall_summable_movingAvg hA_sum h_ident hRV hα] with ω hω
  rw [partialSum_apply]
  have hreidx : ∀ k : ℤ, movingAvg A Z k ω = ∑' i : ℤ, A (k - i) (Z i ω) := fun k ↦ by
    rw [movingAvg_apply, ← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun i ↦ by rw [Equiv.subLeft_apply, show k - (k - i) = i by omega]
  have hsum_k : ∀ k : ℤ, Summable fun i : ℤ ↦ A (k - i) (Z i ω) := fun k ↦
    (Equiv.subLeft k).summable_iff.mp <| (hω k).congr fun r ↦ by
      simp [Equiv.subLeft_apply, show k - (k - r) = r by omega]
  simp_rw [hreidx]; rw [← tsum_finset_sum _ fun k _ ↦ hsum_k k]
  refine tsum_congr fun i ↦ ?_
  rw [windowWeight_apply]
  have himg : Finset.Icc (-(i - j)) ((n : ℤ) - (i - j) - 1) =
      (Finset.Ico j (j + (n : ℤ))).image (fun k : ℤ ↦ k - i) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r + i, by omega, by omega⟩, fun ⟨k, hk, hr⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image fun a _ b _ hab ↦ by omega]

/-- Canonical decomposition $S_0^n = C_n + D_n$ almost surely (`mainPart` plus `secondarySum`). -/
theorem partialSum_zero_ae_eq_mainPart_add_secondarySum
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ᵐ ω ∂P, partialSum A Z n 0 ω = mainPart 𝒜 Z n ω + secondarySum A 𝒜 Z n ω := by
  have hsec_ae := (ae_summable_and_integrable_tsum_op
    (summable_norm_secondaryWeight (𝒜 := 𝒜) hA_sum n) h_ident
    (integrable_innovation h_ident hRV hα 0)).2.1
  filter_upwards [partialSum_ae_eq_tsum_windowWeight hA_sum h_ident hRV hα n 0, hsec_ae]
    with ω hS hsec
  rw [hS, mainPart_apply, secondarySum_apply,
    ← ((hasSum_ite_finset (Finset.Ico (0 : ℤ) (n : ℤ)) fun i ↦ 𝒜 (Z i ω)).add
      hsec.hasSum).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  simp only [sub_zero, secondaryWeight_def, Finset.mem_Ico]; split_ifs <;> simp

end ProcessMoments

/-- Time-shifted innovation sequence $Z_i^{(m)}(\omega) \coloneqq Z_{i + m}(\omega)$. -/
def shiftedNoise (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (m i : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := Z (i + m) ω

omit [MeasurableSpace Ω] in
theorem shiftedNoise_def (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℤ) :
    shiftedNoise Z m = fun i ω ↦ Z (i + m) ω := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem shiftedNoise_apply (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (m i : ℤ) (ω : Ω) :
    shiftedNoise Z m i ω = Z (i + m) ω := by rfl

/-- Permutation invariance of the sequence law and mutual independence of an i.i.d. $\mathbb{Z}$-
indexed Euclidean sequence under any bijection $e : \mathbb{Z} \simeq \mathbb{Z}$. -/
theorem map_reindexed_seq_eq [IsProbabilityMeasure P] {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (e : ℤ ≃ ℤ) :
    P.map (fun ω (i : ℤ) ↦ Z (e i) ω) = P.map (fun ω (i : ℤ) ↦ Z i ω) ∧
      iIndepFun (fun i ω ↦ Z (e i) ω) P := by
  have hmZ : ∀ i : ℤ, AEMeasurable (Z i) P := fun i ↦ (h_ident i).aemeasurable_fst
  have hmap_base : P.map (fun ω (i : ℤ) ↦ Z i ω) =
      Measure.infinitePi (fun _ : ℤ ↦ P.map (Z 0)) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' hmZ).mp h_indep]
    congr 1; ext i : 1; exact (h_ident i).map_eq
  let Z_mk : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hmZ i).mk (Z i)
  have hae_base : (fun ω (i : ℤ) ↦ Z i ω) =ᵐ[P] (fun ω (i : ℤ) ↦ Z_mk i ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hmZ i).ae_eq_mk] with ω hω; exact funext hω
  have hae_reidx : (fun ω (i : ℤ) ↦ Z (e i) ω) =ᵐ[P] (fun ω (i : ℤ) ↦ Z_mk (e i) ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hmZ (e i)).ae_eq_mk] with ω hω; exact funext hω
  have hm_mk_tup : Measurable (fun ω (i : ℤ) ↦ Z_mk i ω) :=
    measurable_pi_iff.mpr fun i ↦ (hmZ i).measurable_mk
  have hm_pi : Measurable (Equiv.piCongrLeft (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin d)) e.symm) :=
    measurable_pi_iff.mpr fun i ↦ by
      simpa [Equiv.piCongrLeft_apply] using measurable_pi_apply (e i)
  have hmap_eq : P.map (fun ω (i : ℤ) ↦ Z (e i) ω) =
      Measure.infinitePi (fun _ : ℤ ↦ P.map (Z 0)) := by
    calc P.map (fun ω (i : ℤ) ↦ Z (e i) ω)
        = P.map (fun ω (i : ℤ) ↦ Z_mk (e i) ω) := Measure.map_congr hae_reidx
      _ = P.map ((Equiv.piCongrLeft (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin d)) e.symm) ∘
            (fun ω (i : ℤ) ↦ Z_mk i ω)) := by
          congr 1; ext ω i; simp [Equiv.piCongrLeft_apply]
      _ = (P.map (fun ω (i : ℤ) ↦ Z_mk i ω)).map
            (Equiv.piCongrLeft (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin d)) e.symm) :=
          (Measure.map_map hm_pi hm_mk_tup).symm
      _ = (Measure.infinitePi (fun _ : ℤ ↦ P.map (Z 0))).map
            (Equiv.piCongrLeft (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin d)) e.symm) := by
          rw [← Measure.map_congr hae_base, hmap_base]
      _ = Measure.infinitePi (fun _ : ℤ ↦ P.map (Z 0)) :=
          Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ P.map (Z 0)) e.symm
  refine ⟨hmap_eq.trans hmap_base.symm, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun i ↦ hmZ (e i), hmap_eq]
  congr 1; ext i : 1; exact (h_ident (e i)).map_eq.symm

/-- Identical distribution of measurable sequence functionals composed with an i.i.d. sequence and
any bijection $e : \mathbb{Z} \simeq \mathbb{Z}$. -/
theorem identDistrib_comp_reindexed_seq [IsProbabilityMeasure P]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (e : ℤ ≃ ℤ) {β : Type*} [MeasurableSpace β]
    (Φ : (ℤ → EuclideanSpace ℝ (Fin d)) → β)
    (hΦ : AEMeasurable Φ (P.map fun ω (i : ℤ) ↦ Z i ω))
    {f g : Ω → β} (hf_meas : AEMeasurable f P) (hg_meas : AEMeasurable g P)
    (hf_eq : ∀ ω, f ω = Φ (fun i ↦ Z (e i) ω)) (hg_eq : ∀ ω, g ω = Φ (fun i ↦ Z i ω)) :
    IdentDistrib f g P P := by
  let Q : Measure (ℤ → EuclideanSpace ℝ (Fin d)) := P.map fun ω (i : ℤ) ↦ Z i ω
  have hmZ : ∀ i : ℤ, AEMeasurable (Z i) P := fun i ↦ (h_ident i).aemeasurable_fst
  have hm_tup0 : AEMeasurable (fun ω (i : ℤ) ↦ Z i ω) P := aemeasurable_pi_iff.mpr hmZ
  have hm_tupe : AEMeasurable (fun ω (i : ℤ) ↦ Z (e i) ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hmZ (e i)
  have hQ_e : P.map (fun ω (i : ℤ) ↦ Z (e i) ω) = Q := (map_reindexed_seq_eq h_indep h_ident e).1
  let Φ_mk := hΦ.mk Φ
  have hae0 : g =ᵐ[P] (Φ_mk ∘ fun ω (i : ℤ) ↦ Z i ω) := by
    filter_upwards [ae_of_ae_map hm_tup0 hΦ.ae_eq_mk] with ω hω; rw [hg_eq ω, hω]; rfl
  have haee : f =ᵐ[P] (Φ_mk ∘ fun ω (i : ℤ) ↦ Z (e i) ω) := by
    have hae_e : Φ =ᵐ[P.map fun ω (i : ℤ) ↦ Z (e i) ω] Φ_mk := hQ_e.symm ▸ hΦ.ae_eq_mk
    filter_upwards [ae_of_ae_map hm_tupe hae_e] with ω hω; rw [hf_eq ω, hω]; rfl
  refine ⟨hf_meas, hg_meas, ?_⟩
  calc P.map f = P.map (Φ_mk ∘ fun ω (i : ℤ) ↦ Z (e i) ω) := Measure.map_congr haee
    _ = (P.map fun ω (i : ℤ) ↦ Z (e i) ω).map Φ_mk :=
        ((hΦ.measurable_mk.aemeasurable).map_map_of_aemeasurable hm_tupe).symm
    _ = Q.map Φ_mk := by rw [hQ_e]
    _ = P.map (Φ_mk ∘ fun ω (i : ℤ) ↦ Z i ω) :=
        (hΦ.measurable_mk.aemeasurable).map_map_of_aemeasurable hm_tup0
    _ = P.map g := Measure.map_congr hae0.symm

/-- Mutual independence of the shifted innovation sequence `shiftedNoise Z m`. -/
theorem iIndepFun_shiftedNoise [IsProbabilityMeasure P] {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (m : ℤ) :
    iIndepFun (shiftedNoise Z m) P := by
  rw [shiftedNoise_def]; exact (map_reindexed_seq_eq h_indep h_ident (Equiv.addRight m)).2

/-- Identical marginal distributions of `shiftedNoise Z m` and `Z 0`. -/
theorem identDistrib_shiftedNoise {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (m i : ℤ) :
    IdentDistrib (shiftedNoise Z m i) (Z 0) P P := by
  rw [shiftedNoise_def]; exact h_ident (i + m)

omit [MeasurableSpace Ω] in
/-- Pointwise shift covariance $X_{k + m}(Z) = X_k(Z^{(m)})$ of `movingAvg`. -/
theorem movingAvg_add_shift
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (k m : ℤ) (ω : Ω) :
    movingAvg A Z (k + m) ω = movingAvg A (shiftedNoise Z m) k ω := by
  simp only [movingAvg_apply, shiftedNoise_apply]; exact tsum_congr fun i ↦ by congr 2; omega

omit [MeasurableSpace Ω] in
/-- Pointwise shift covariance $S_{j + m}^n(Z) = S_j^n(Z^{(m)})$ of `partialSum`. -/
theorem partialSum_add_shift
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (j m : ℤ) (ω : Ω) :
    partialSum A Z n (j + m) ω = partialSum A (shiftedNoise Z m) n j ω := by
  simp only [partialSum_apply]
  have himg : Finset.Ico (j + m) (j + m + (n : ℤ)) =
      (Finset.Ico j (j + (n : ℤ))).image (fun k : ℤ ↦ k + m) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - m, by omega, by omega⟩, fun ⟨k, hk, hr⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image fun a _ b _ hab ↦ by omega]
  exact Finset.sum_congr rfl fun k _ ↦ movingAvg_add_shift A Z k m ω

/-- Sequence-space moving-average functional $z \mapsto \sum_{i \in \mathbb{Z}} A_i z_{k - i}$. -/
def seqMovingAvg (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (k : ℤ) (z : ℤ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑' i : ℤ, A i (z (k - i))

/-- Definitional formula for `seqMovingAvg`. -/
theorem seqMovingAvg_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    seqMovingAvg A = fun k z ↦ ∑' i : ℤ, A i (z (k - i)) := by rfl

@[simp, grind =]
theorem seqMovingAvg_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (k : ℤ) (z : ℤ → EuclideanSpace ℝ (Fin d)) :
    seqMovingAvg A k z = ∑' i : ℤ, A i (z (k - i)) := by rfl

/-- Sequence-space consecutive block partial sum functional
$z \mapsto \sum_{k = j}^{j + n - 1} \sum_{i \in \mathbb{Z}} A_i z_{k - i}$. -/
def seqPartialSum (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (j : ℤ) (z : ℤ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico j (j + (n : ℤ)), seqMovingAvg A k z

/-- Definitional formula for `seqPartialSum`. -/
theorem seqPartialSum_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (j : ℤ) :
    seqPartialSum A n j = fun z ↦ ∑ k ∈ Finset.Ico j (j + (n : ℤ)), seqMovingAvg A k z := by rfl

@[simp, grind =]
theorem seqPartialSum_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (j : ℤ) (z : ℤ → EuclideanSpace ℝ (Fin d)) :
    seqPartialSum A n j z = ∑ k ∈ Finset.Ico j (j + (n : ℤ)), seqMovingAvg A k z := by rfl

omit [MeasurableSpace Ω] in
/-- Representation of `partialSum` as `seqPartialSum` evaluated along the innovation path. -/
theorem partialSum_eq_seqPartialSum
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (j : ℤ) (ω : Ω) :
    partialSum A Z n j ω = seqPartialSum A n j (fun i ↦ Z i ω) := by
  simp [partialSum_apply, movingAvg_apply]

/-- Almost-everywhere measurability of `seqPartialSum` under the sequence law of $Z$. -/
theorem aemeasurable_seqPartialSum [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α) (n : ℕ) (j : ℤ) :
    AEMeasurable (seqPartialSum A n j) (P.map fun ω (i : ℤ) ↦ Z i ω) := by
  let Q : Measure (ℤ → EuclideanSpace ℝ (Fin d)) := P.map fun ω (i : ℤ) ↦ Z i ω
  have hmZ : ∀ i : ℤ, AEMeasurable (Z i) P := fun i ↦ (h_ident i).aemeasurable_fst
  have hQ_eq : Q = Measure.infinitePi (fun _ : ℤ ↦ P.map (Z 0)) := by
    dsimp only [Q]; rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' hmZ).mp h_indep]
    congr 1; ext i : 1; exact (h_ident i).map_eq
  have : IsProbabilityMeasure Q := by rw [hQ_eq]; infer_instance
  have hcoord_ident : ∀ i : ℤ,
      IdentDistrib (fun z : ℤ → EuclideanSpace ℝ (Fin d) ↦ z i) (fun z ↦ z 0) Q Q := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply (0 : ℤ)).aemeasurable, by
      rw [hQ_eq, Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ P.map (Z 0)) i,
        Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ P.map (Z 0)) (0 : ℤ)]⟩
  have hcoord_int : Integrable (fun z : ℤ → EuclideanSpace ℝ (Fin d) ↦ z 0) Q :=
    (IdentDistrib.integrable_iff ⟨(measurable_pi_apply (0 : ℤ)).aemeasurable, hmZ 0, by
      rw [hQ_eq, Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ P.map (Z 0)) (0 : ℤ)]⟩).mpr
      (integrable_innovation h_ident hRV hα 0)
  rw [seqPartialSum_def]; refine Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
  rw [seqMovingAvg_def]
  exact (ae_summable_and_integrable_tsum_op hA_sum
    (fun i ↦ (hcoord_ident (k - i)).trans (hcoord_ident (k - 0)).symm)
    ((hcoord_ident (k - 0)).integrable_iff.mpr hcoord_int)).2.2.1.aemeasurable

private lemma identDistrib_finiteTuple_partialSum_shift [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    (n : ℕ) (m : ℤ) (S : Finset ℤ) :
    IdentDistrib (fun ω (j : S) ↦ partialSum A Z n (j.val + m) ω)
      (fun ω (j : S) ↦ partialSum A Z n j.val ω) P P :=
  identDistrib_comp_reindexed_seq h_indep h_ident (Equiv.addRight m)
    (fun z (j : S) ↦ seqPartialSum A n j.val z)
    (aemeasurable_pi_iff.mpr fun j ↦
      aemeasurable_seqPartialSum hA_sum h_indep h_ident hRV hα n j.val)
    (aemeasurable_pi_iff.mpr fun j ↦
      aemeasurable_partialSum hA_sum h_ident hRV hα n (j.val + m))
    (aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_partialSum hA_sum h_ident hRV hα n j.val)
    (fun ω ↦ funext fun j ↦ (partialSum_add_shift A Z n j.val m ω).trans
      (partialSum_eq_seqPartialSum A (shiftedNoise Z m) n j.val ω))
    (fun ω ↦ funext fun j ↦ partialSum_eq_seqPartialSum A Z n j.val ω)

/-- Borel measurability of scalar-dilated Euclidean Borel sets $n \Gamma$ for every $n \in
\mathbb{N}$. -/
theorem measurableSet_nat_smul (n : ℕ) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) : MeasurableSet ((n : ℝ) • Γ) := by
  by_cases hn : n = 0
  · subst hn; rcases Γ.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Nat.cast_zero, zero_smul_set hne]; exact measurableSet_singleton 0
  · exact (Homeomorph.smulOfNeZero (n : ℝ) (Nat.cast_ne_zero.mpr hn)).isOpenEmbedding
      |>.measurableEmbedding.measurableSet_image.mpr hΓ

section ShiftInvariance

variable [IsProbabilityMeasure P]
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
  (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include hA_sum h_indep h_ident hRV hα

/-- Shift stationarity of window partial sums: $S_{j + m}^n \stackrel{d}{=} S_j^n$. -/
theorem identDistrib_partialSum_shift (n : ℕ) (j m : ℤ) :
    IdentDistrib (partialSum A Z n (j + m)) (partialSum A Z n j) P P := by
  let j0 : ({j} : Finset ℤ) := ⟨j, Finset.mem_singleton_self j⟩
  change IdentDistrib ((fun f : ({j} : Finset ℤ) → EuclideanSpace ℝ (Fin d) ↦ f j0) ∘
    fun ω (r : ({j} : Finset ℤ)) ↦ partialSum A Z n (r.val + m) ω)
    ((fun f : ({j} : Finset ℤ) → EuclideanSpace ℝ (Fin d) ↦ f j0) ∘
      fun ω (r : ({j} : Finset ℤ)) ↦ partialSum A Z n r.val ω) P P
  exact (identDistrib_finiteTuple_partialSum_shift hA_sum h_indep h_ident hRV hα n m {j}).comp
    (measurable_pi_apply j0)

/-- Shift invariance $P(B_{j + m}(n, \Gamma)) = P(B_j(n, \Gamma))$ of rare-event probabilities. -/
theorem measure_rareEvent_shift {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (j m : ℤ) :
    P (rareEvent A Z n Γ (j + m)) = P (rareEvent A Z n Γ j) := by
  rw [rareEvent_def, rareEvent_def]
  exact (identDistrib_partialSum_shift hA_sum h_indep h_ident hRV hα n j m).measure_mem_eq
    (measurableSet_nat_smul n hΓ)

/-- Real-valued shift invariance $P_{\mathbb{R}}(B_{j + m}(n, \Gamma)) =
P_{\mathbb{R}}(B_j(n, \Gamma))$. -/
theorem measureReal_rareEvent_shift {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (j m : ℤ) :
    P.real (rareEvent A Z n Γ (j + m)) = P.real (rareEvent A Z n Γ j) := by
  rw [measureReal_def, measureReal_def,
    measure_rareEvent_shift hA_sum h_indep h_ident hRV hα hΓ n j m]

/-- Joint shift invariance of finite intersections of rare events:
$P(\bigcap_{j \in S} B_{j + m}(n, \Gamma)) = P(\bigcap_{j \in S} B_j(n, \Gamma))$. -/
theorem measure_iInter_rareEvent_shift {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (m : ℤ) (S : Finset ℤ) :
    P (⋂ j ∈ S, rareEvent A Z n Γ (j + m)) = P (⋂ j ∈ S, rareEvent A Z n Γ j) := by
  have htup := identDistrib_finiteTuple_partialSum_shift hA_sum h_indep h_ident hRV hα n m S
  let T : Set (S → EuclideanSpace ℝ (Fin d)) := Set.univ.pi fun _ : S ↦ (n : ℝ) • Γ
  have h1 : (⋂ j ∈ S, rareEvent A Z n Γ (j + m)) =
      (fun ω (j : S) ↦ partialSum A Z n (j.val + m) ω) ⁻¹' T := by
    ext ω; simp [T, mem_rareEvent_iff]
  have h2 : (⋂ j ∈ S, rareEvent A Z n Γ j) =
      (fun ω (j : S) ↦ partialSum A Z n j.val ω) ⁻¹' T := by ext ω; simp [T, mem_rareEvent_iff]
  rw [h1, h2]
  exact htup.measure_mem_eq (MeasurableSet.univ_pi fun _ ↦ measurableSet_nat_smul n hΓ)

/-- Real-valued joint shift invariance of finite intersections of rare events. -/
theorem measureReal_iInter_rareEvent_shift {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (m : ℤ) (S : Finset ℤ) :
    P.real (⋂ j ∈ S, rareEvent A Z n Γ (j + m)) = P.real (⋂ j ∈ S, rareEvent A Z n Γ j) := by
  rw [measureReal_def, measureReal_def,
    measure_iInter_rareEvent_shift hA_sum h_indep h_ident hRV hα hΓ n m S]

end ShiftInvariance

end SummabilityAndStationarity

end Papers.arxiv_2506_10256

end
