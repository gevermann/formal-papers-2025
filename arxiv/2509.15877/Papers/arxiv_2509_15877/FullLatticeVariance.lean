module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15877.DiscrepancyDiscretization
public import Papers.arxiv_2509_15877.KorobovLattice

import Mathlib.Probability.Independence.Integration

/-!
# Shifted Discrepancy Sums, Shift Product Measure, and Parseval Variance (`arXiv:2509.15877v2`)

Aggregated signed local discrepancy $T_{2^m}(J)$, Walsh pair-correlation sums, product digital-shift
measure on $(\mathbb{R}^s)^{2^m}$, and exact Parseval second-moment identities and upper bounds
in `Papers.«arxiv-2509.15877»` for Josef Dick and Friedrich Pillichshammer, *The star discrepancy of
a union of randomly digitally shifted Korobov polynomial lattice point sets depends polynomially
on the dimension* (`arXiv:2509.15877v2`, `Lat_Star_Dis_acc.tex`,
Section 2.4 `\label{sec:main2}`).

## Main declarations

* `shiftedDiscrepancySum`, `shiftedDiscrepancySum_def`,
  `signedLocalDiscrepancy_shiftedPointSetUnion_eq`: aggregated signed local discrepancy
  $T_{2^m}(J) = \sum_{r=0}^{2^m - 1} \Delta(P_r \oplus \bm{\sigma}_r, J)$.
* `walshPairCorrelationSum`, `walshPairCorrelationSum_def`, `walshPairCorrelationSum_eq_sum_sq`,
  `walshPairCorrelationSum_nonneg`: Walsh pair-correlation sum and sum-of-squares identity.
* `coarseNonzeroFreqCube`, `mem_coarseNonzeroFreqCube_iff`,
  `coarseNonzeroFreqCube_subset_nonzeroFreqCube`, `coarseNonzeroFreqCube_one`,
  `coarseNonzeroFreqCube_nonempty`, `nonzeroFreqCube_nonempty`: coarse nonzero frequency cube
  $\{0, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$.
* `shiftTupleMeasure`, `instIsProbabilityMeasureShiftTupleMeasure`,
  `map_eval_shiftTupleMeasure`, `iIndepFun_eval_shiftTupleMeasure`: product probability measure on
  $(\mathbb{R}^s)^{2^m}$ for $2^m$ independent uniform depth-$m$ digital shifts.
* `integral_shiftedDiscrepancySum_eq_zero`,
  `integral_shiftedDiscrepancySum_shiftTupleMeasure_eq_zero`,
  `integral_sq_signedLocalDiscrepancy_digitalShiftPointSet_eq`,
  `sum_integral_sq_signedLocalDiscrepancy_eq_integral_sq_shiftedDiscrepancySum`,
  `integral_sq_shiftedDiscrepancySum_eq`, `integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_eq`:
  unbiasedness and exact Parseval second-moment formula for $T_{2^m}(J(\bm{b}))$.
* `integral_sq_shiftedDiscrepancySum_le_mul_prod`, `integral_sq_shiftedDiscrepancySum_le`,
  `integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_le`, `counterexamplePointFamily`,
  `lem_EDeltaP2_coarse_freq_counterexample`: full-frequency second-moment upper bounds and
  concrete $m = 2, s = 2$ counterexample under the coarse-frequency hypothesis.

## Source correspondence

* `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`):
  * Section 2.4 (`\label{sec:main2}`): `shiftedDiscrepancySum`,
    `walshPairCorrelationSum`, `coarseNonzeroFreqCube`, `shiftTupleMeasure`,
    `integral_shiftedDiscrepancySum_eq_zero`.
  * Section 2.4, Lemma 2.5 (`\label{lem_EDeltaP2}`, `\label{assume_PB}`):
    `integral_sq_shiftedDiscrepancySum_eq`, `integral_sq_shiftedDiscrepancySum_le_mul_prod`,
    `integral_sq_shiftedDiscrepancySum_le`,
    `integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_le`,
    `lem_EDeltaP2_coarse_freq_counterexample`.

## Formalization notes

* Statement discrepancy in Lemma 2.5 (`\label{lem_EDeltaP2}`, `Lat_Star_Dis_acc.tex`, Section 2.4,
  `arXiv:2509.15877v2`): the hypothesis assumes the Walsh pair-correlation bound `≤ B` on
  $\bm{k} \in \{0, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$ (`coarseNonzeroFreqCube m s`), whereas
  line 544 sums $|c_{\bm{k}}(\bm{b})|^2$ over $\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus
  \{\bm{0}\}$ (`nonzeroFreqCube m s`). At $m = 2, s = 2$, the distinct 4-point family
  $P_r = \{(0, 0), (3/4, 0), (0, 3/4), (3/4, 3/4)\} \subseteq \mathbb{Q}_4^2$
  (`counterexamplePointFamily`) satisfies the coarse bound with $B = 0$, yet
  $\mathbb{E}[T_4^2(J(1/4, 1/4))] = 3 / 64 > 0$ (`lem_EDeltaP2_coarse_freq_counterexample`).
  Replacing $2^{m-1}$ by $2^m - 1$ gives `integral_sq_shiftedDiscrepancySum_le_mul_prod` and
  `integral_sq_shiftedDiscrepancySum_le` (deriving $0 \le B$ automatically for $1 \le m, 1 \le s$).
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Polynomial Papers.arxiv_2509_15877

/-! ### 1. Shifted Discrepancy Sums, Walsh Pair-Correlation Sums, and Shift Product Space -/

/-- Sum $T_{2^m}(J) = \sum_{r=0}^{2^m - 1} \Delta(P_r \oplus \bm{\sigma}_r, J)$ of signed
normalized local discrepancies across $2^m$ digitally shifted $2^m$-point sets. -/
noncomputable def shiftedDiscrepancySum (m : ℕ) {s : ℕ}
    (P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) : ℝ :=
  ∑ r : Fin (2 ^ m), signedLocalDiscrepancy (digitalShiftPointSet m (P r) (σ r)) J
theorem shiftedDiscrepancySum_def (m : ℕ) {s : ℕ}
    (P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) : shiftedDiscrepancySum m P σ J =
      ∑ r : Fin (2 ^ m), signedLocalDiscrepancy (digitalShiftPointSet m (P r) (σ r)) J := by rfl
/-- Signed local discrepancy of `shiftedPointSetUnion m P σ` equals $2^{-m} T_{2^m}(J)$. -/
theorem signedLocalDiscrepancy_shiftedPointSetUnion_eq (m : ℕ) {s : ℕ}
    (P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) : signedLocalDiscrepancy (shiftedPointSetUnion m P σ) J =
      (1 / (2 : ℝ) ^ m) * shiftedDiscrepancySum m P σ J := by
  rw [signedLocalDiscrepancy_shiftedPointSetUnion, shiftedDiscrepancySum_def]

/-- Walsh pair-correlation sum $\sum_{r=0}^{2^m - 1} 2^{-2m} \sum_{n, n' = 0}^{2^m - 1}
\mathrm{wal}_{\bm{k}}(\bm{x}_n(r) \oplus \bm{x}_{n'}(r))$ across $2^m$ point sets of size $2^m$. -/
noncomputable def walshPairCorrelationSum (m : ℕ) {s : ℕ}
    (P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ) (k : Fin s → ℕ) : ℝ :=
  ∑ r : Fin (2 ^ m), (1 / (2 : ℝ) ^ (2 * m)) * ∑ n : Fin (2 ^ m), ∑ n' : Fin (2 ^ m),
    dyadicWalshMulti k (digitalShiftVec m (P r n) (P r n'))
theorem walshPairCorrelationSum_def (m : ℕ) {s : ℕ}
    (P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ) (k : Fin s → ℕ) :
    walshPairCorrelationSum m P k =
      ∑ r : Fin (2 ^ m), (1 / (2 : ℝ) ^ (2 * m)) * ∑ n : Fin (2 ^ m), ∑ n' : Fin (2 ^ m),
        dyadicWalshMulti k (digitalShiftVec m (P r n) (P r n')) := by rfl

/-- Coarse nonzero dyadic frequency cube $\{0, 1, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$. -/
def coarseNonzeroFreqCube (m s : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 0 (2 ^ (m - 1))).erase 0
theorem coarseNonzeroFreqCube_def (m s : ℕ) :
    coarseNonzeroFreqCube m s =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 0 (2 ^ (m - 1))).erase 0 := by rfl
@[simp, grind =] theorem mem_coarseNonzeroFreqCube_iff {m s : ℕ} {k : Fin s → ℕ} :
    k ∈ coarseNonzeroFreqCube m s ↔ k ≠ 0 ∧ ∀ j, k j ≤ 2 ^ (m - 1) := by
  simp [coarseNonzeroFreqCube_def]
/-- For $m \ge 1$, `coarseNonzeroFreqCube m s` is a subset of `nonzeroFreqCube m s`. -/
theorem coarseNonzeroFreqCube_subset_nonzeroFreqCube {m s : ℕ} (hm : 1 ≤ m) :
    coarseNonzeroFreqCube m s ⊆ nonzeroFreqCube m s := fun _ hk ↦ by
  rcases mem_coarseNonzeroFreqCube_iff.mp hk with ⟨hk0, hkle⟩
  have hpow : 2 ^ (m - 1) < 2 ^ m := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
    nth_rw 2 [hm_eq]; rw [pow_succ]; omega
  exact mem_nonzeroFreqCube_iff.mpr ⟨hk0, fun j ↦ (hkle j).trans_lt hpow⟩
/-- At $m = 1$, `coarseNonzeroFreqCube 1 s` coincides with `nonzeroFreqCube 1 s`. -/
theorem coarseNonzeroFreqCube_one (s : ℕ) :
    coarseNonzeroFreqCube 1 s = nonzeroFreqCube 1 s := by
  ext k; rw [mem_coarseNonzeroFreqCube_iff, mem_nonzeroFreqCube_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by omega
/-- For $s \ge 1$, `coarseNonzeroFreqCube m s` is nonempty for every $m \in \mathbb{N}$. -/
theorem coarseNonzeroFreqCube_nonempty {m s : ℕ} (hs : 1 ≤ s) :
    (coarseNonzeroFreqCube m s).Nonempty := by
  let e₀ : Fin s → ℕ := fun j ↦ if j = ⟨0, hs⟩ then 1 else 0
  refine ⟨e₀, mem_coarseNonzeroFreqCube_iff.mpr ⟨fun h0 ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa [e₀] using congrFun h0 ⟨0, hs⟩
  · dsimp only [e₀]; split_ifs
    · exact Nat.one_le_pow (m - 1) 2 (by norm_num)
    · exact Nat.zero_le _
/-- For $m \ge 1$ and $s \ge 1$, `nonzeroFreqCube m s` is nonempty. -/
theorem nonzeroFreqCube_nonempty {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (nonzeroFreqCube m s).Nonempty :=
  (coarseNonzeroFreqCube_nonempty hs).mono (coarseNonzeroFreqCube_subset_nonzeroFreqCube hm)

/-- Product probability measure on $(\mathbb{R}^s)^{2^m}$ modeling $2^m$ independent depth-$m$
digital shifts each uniformly distributed on $\mathbb{Q}_{2^m}^s$. -/
noncomputable def shiftTupleMeasure (m s : ℕ) :
    MeasureTheory.Measure (Fin (2 ^ m) → Fin s → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin (2 ^ m) ↦
    ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))
theorem shiftTupleMeasure_def (m s : ℕ) : shiftTupleMeasure m s =
    MeasureTheory.Measure.pi fun _ : Fin (2 ^ m) ↦
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)) := by rfl
/-- `shiftTupleMeasure m s` is a probability measure for all $m, s \in \mathbb{N}$. -/
instance instIsProbabilityMeasureShiftTupleMeasure (m s : ℕ) :
    MeasureTheory.IsProbabilityMeasure (shiftTupleMeasure m s) := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) :=
    isProbabilityMeasure_uniformOn_dyadicGridCube m s
  rw [shiftTupleMeasure_def]; infer_instance
/-- Each coordinate projection on `shiftTupleMeasure m s` has law
`ProbabilityTheory.uniformOn (dyadicGridCube m s)`. -/
theorem map_eval_shiftTupleMeasure (m s : ℕ) (r : Fin (2 ^ m)) :
    MeasureTheory.Measure.map (fun σ : Fin (2 ^ m) → Fin s → ℝ ↦ σ r) (shiftTupleMeasure m s) =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)) := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) :=
    isProbabilityMeasure_uniformOn_dyadicGridCube m s
  rw [shiftTupleMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin (2 ^ m) ↦
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) r).map_eq
/-- Coordinate projections on `shiftTupleMeasure m s` are mutually independent. -/
theorem iIndepFun_eval_shiftTupleMeasure (m s : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun (r : Fin (2 ^ m)) (σ : Fin (2 ^ m) → Fin s → ℝ) ↦ σ r) (shiftTupleMeasure m s) := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) :=
    isProbabilityMeasure_uniformOn_dyadicGridCube m s
  rw [shiftTupleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Sum-of-squares representation of `walshPairCorrelationSum m P k` for point sets in
$[0, 1)^s$ and frequencies $\bm{k} \in \{0, \dots, 2^m - 1\}^s$. -/
theorem walshPairCorrelationSum_eq_sum_sq {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ}
    (hP : ∀ r n, P r n ∈ unitCube s) {k : Fin s → ℕ} (hk : k ∈ freqCube m s) :
    walshPairCorrelationSum m P k = ∑ r : Fin (2 ^ m),
      ((1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m), dyadicWalshMulti k (P r n)) ^ 2 := by
  have hk_lt : ∀ j, k j < 2 ^ m := mem_freqCube_iff.mp hk
  rw [walshPairCorrelationSum_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner : ∑ n : Fin (2 ^ m), ∑ n' : Fin (2 ^ m),
      dyadicWalshMulti k (digitalShiftVec m (P r n) (P r n')) =
      (∑ n : Fin (2 ^ m), dyadicWalshMulti k (P r n)) ^ 2 := by
    simp_rw [dyadicWalshMulti_digitalShiftVec hk_lt (hP r _) (P r _), ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  rw [hinner, mul_pow, show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [mul_comm 2 m, pow_mul],
    one_div_pow]
/-- Nonnegativity of `walshPairCorrelationSum m P k` for $P_r \subseteq [0, 1)^s$ and
$\bm{k} \in \{0, \dots, 2^m - 1\}^s$. -/
theorem walshPairCorrelationSum_nonneg {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ}
    (hP : ∀ r n, P r n ∈ unitCube s) {k : Fin s → ℕ} (hk : k ∈ freqCube m s) :
    0 ≤ walshPairCorrelationSum m P k := by
  rw [walshPairCorrelationSum_eq_sum_sq hP hk]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Unbiasedness of $T_{2^m}(J(\bm{b}))$ for point sets $P_r \subseteq [0, 1)^s$ and
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$. -/
theorem integral_shiftedDiscrepancySum_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, shiftedDiscrepancySum m P (fun r ↦ σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b) ∂μ = 0 := by
  simp_rw [shiftedDiscrepancySum_def]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox
      (hσ_meas r).aemeasurable (hσ_unif r) (P r) b]
  exact Finset.sum_eq_zero fun r _ ↦
    integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero
      (hσ_meas r).aemeasurable (hσ_unif r) (hP r) hb
/-- Unbiasedness of $T_{2^m}(J(\bm{b}))$ on `shiftTupleMeasure m s`. -/
theorem integral_shiftedDiscrepancySum_shiftTupleMeasure_eq_zero {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ σ, shiftedDiscrepancySum m P σ (NumberTheory.BracketingCover.anchoredBox b)
      ∂(shiftTupleMeasure m s) = 0 :=
  integral_shiftedDiscrepancySum_eq_zero hP (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) hb

private lemma xor_lt_two_pow_of_lt {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    Nat.xor a b < 2 ^ m := by
  by_contra hge; push Not at hge
  have hne : Nat.xor a b ≠ 0 := by have := Nat.two_pow_pos m; omega
  let j := Nat.log 2 (Nat.xor a b)
  have hmj : m ≤ j := Nat.le_log_of_pow_le (by norm_num) hge
  have hdig := QMC.digit_log_ne_zero (b := 2) (by norm_num) hne
  rw [show Nat.log 2 (Nat.xor a b) = j from rfl, digit_two_xor,
    QMC.digit_eq_zero_of_lt (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hmj)),
    QMC.digit_eq_zero_of_lt (hb.trans_le (Nat.pow_le_pow_right (by norm_num) hmj))] at hdig
  exact hdig rfl

private lemma xor_eq_zero_iff_eq_of_lt {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    Nat.xor a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpoly := natToPoly_xor m a b
    rw [h, show QMC.natToPoly 2 m 0 = 0 by simp] at hpoly
    have hnat := congrArg (polyToNat m) (CharTwo.add_eq_zero.mp hpoly.symm)
    rwa [polyToNat_natToPoly ha, polyToNat_natToPoly hb] at hnat
  · subst h; rw [← polyToNat_natToPoly (xor_lt_two_pow_of_lt ha ha), natToPoly_xor,
      CharTwo.add_self_eq_zero, polyToNat_zero]

/-- Exact Walsh Parseval identity for a single uniformly digitally shifted $2^m$-point set. -/
theorem integral_sq_signedLocalDiscrepancy_digitalShiftPointSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {m s : ℕ}
    {E : Fin (2 ^ m) → Fin s → ℝ} (hE : ∀ n, E n ∈ unitCube s)
    {σ : Ω → Fin s → ℝ} (hσ_meas : Measurable σ)
    (hσ_unif : MeasureTheory.Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (signedLocalDiscrepancy (digitalShiftPointSet m E (σ ω))
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ =
      ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 *
        ((1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m), dyadicWalshMulti k (E n)) ^ 2 := by
  rw [integral_uniformOn_dyadicGridCube hσ_meas.aemeasurable hσ_unif
    ((measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m E b).pow_const 2)]
  let A : (Fin s → ℕ) → ℝ := fun k ↦ dyadicBoxWalshCoeffMulti m k b *
    ((1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m), dyadicWalshMulti k (E n))
  have hexp : ∀ u ∈ dyadicGridCube m s,
      (signedLocalDiscrepancy (digitalShiftPointSet m E u)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 =
      ∑ k ∈ nonzeroFreqCube m s, ∑ k' ∈ nonzeroFreqCube m s,
        (A k * A k') * dyadicWalshMulti (fun j ↦ Nat.xor (k j) (k' j)) u := by
    intro u _
    have h1 := signedLocalDiscrepancy_anchoredBox_eq_sum_walsh (m := m) (Nat.two_pow_pos m).ne'
      (E := digitalShiftPointSet m E u)
      (fun n ↦ by rw [digitalShiftPointSet_apply]; exact digitalShiftVec_mem_unitCube (hE n) u) hb
    have h2 : signedLocalDiscrepancy (digitalShiftPointSet m E u)
        (NumberTheory.BracketingCover.anchoredBox b) =
        ∑ k ∈ nonzeroFreqCube m s, A k * dyadicWalshMulti k u := by
      rw [h1]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp_rw [digitalShiftPointSet_apply,
        dyadicWalshMulti_digitalShiftVec (mem_nonzeroFreqCube_iff.mp hk).2 (hE _) u,
        ← Finset.sum_mul]
      dsimp only [A]; rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m by push_cast; rfl]; ring
    rw [h2, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [show (A k * dyadicWalshMulti k u) * (A k' * dyadicWalshMulti k' u) =
      (A k * A k') * (dyadicWalshMulti k u * dyadicWalshMulti k' u) by ring,
      dyadicWalshMulti_mul_dyadicWalshMulti]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  have hk_lt := (mem_nonzeroFreqCube_iff.mp hk).2
  have hterm : ∀ k' ∈ nonzeroFreqCube m s, (1 / (2 : ℝ) ^ (m * s)) * ∑ x ∈ dyadicGridCube m s,
      (A k * A k') * dyadicWalshMulti (fun j ↦ Nat.xor (k j) (k' j)) x =
      if k' = k then A k ^ 2 else 0 := by
    intro k' hk'; have hk'_lt := (mem_nonzeroFreqCube_iff.mp hk').2
    rw [← Finset.mul_sum, mul_left_comm, sum_dyadicWalshMulti_dyadicGridCube
      (mem_freqCube_iff.mpr fun j ↦ xor_lt_two_pow_of_lt (hk_lt j) (hk'_lt j))]
    have hzero_iff : (fun j ↦ Nat.xor (k j) (k' j)) = 0 ↔ k' = k := by
      rw [funext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
      rw [Pi.zero_apply, xor_eq_zero_iff_eq_of_lt (hk_lt j) (hk'_lt j), eq_comm]
    by_cases hkk : k' = k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hzero_iff.mpr hkk) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hkk hn, hkk, mul_one, sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hzero_iff.mp h) hkk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkk, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ A k ^ 2),
    ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
  dsimp only [A]; ring

/-- Additivity of second moments across independent uniformly digitally shifted point sets:
$\mathbb{E}[T_{2^m}^2(J(\bm{b}))] = \sum_{r=0}^{2^m - 1} \mathbb{E}[X_r^2(J(\bm{b}))]$. -/
theorem sum_integral_sq_signedLocalDiscrepancy_eq_integral_sq_shiftedDiscrepancySum
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (∑ r : Fin (2 ^ m), ∫ ω,
      (signedLocalDiscrepancy (digitalShiftPointSet m (P r) (σ r ω))
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ) =
      ∫ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ := by
  let fX : Fin (2 ^ m) → Ω → ℝ := fun r ω ↦
    signedLocalDiscrepancy (digitalShiftPointSet m (P r) (σ r ω))
      (NumberTheory.BracketingCover.anchoredBox b)
  have hX_meas : ∀ r, Measurable (fX r) := fun r ↦
    (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m (P r) b).comp (hσ_meas r)
  have hX_bdd : ∀ r ω, |fX r ω| ≤ 1 := fun r ω ↦
    abs_signedLocalDiscrepancy_anchoredBox_le_one _
      (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb)
  have hprod_int : ∀ r r', Integrable (fun ω ↦ fX r ω * fX r' ω) μ := fun r r' ↦ by
    refine Integrable.of_bound ((hX_meas r).mul (hX_meas r')).aestronglyMeasurable 1 ?_
    filter_upwards with ω; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hX_bdd r ω, hX_bdd r' ω, abs_nonneg (fX r ω), abs_nonneg (fX r' ω)]
  have hexp_sq : ∀ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 =
      ∑ r : Fin (2 ^ m), ∑ r' : Fin (2 ^ m), fX r ω * fX r' ω := fun ω ↦ by
    rw [shiftedDiscrepancySum_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp_sq]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun r' _ ↦ hprod_int r r']
  symm; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun r' _ ↦ hprod_int r r']
  have hterm : ∀ r' : Fin (2 ^ m),
      ∫ ω, fX r ω * fX r' ω ∂μ = if r' = r then ∫ ω, (fX r ω) ^ 2 ∂μ else 0 := by
    intro r'
    by_cases hrr : r' = r
    · subst hrr; simp only [↓reduceIte, sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrr]
      have hind : ProbabilityTheory.IndepFun (fX r) (fX r') μ :=
        (h_indep.indepFun (Ne.symm hrr)).comp
          (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m (P r) b)
          (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m (P r') b)
      rw [hind.integral_fun_mul_eq_mul_integral (hX_meas r).aestronglyMeasurable
        (hX_meas r').aestronglyMeasurable,
        integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero
          (hσ_meas r).aemeasurable (hσ_unif r) (hP r) hb, zero_mul]
  simp_rw [hterm]; simp [fX]

/-- Exact Parseval second-moment identity for $T_{2^m}(J(\bm{b}))$:
$\mathbb{E}[T_{2^m}^2(J(\bm{b}))] = \sum_{\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}}
c_{\bm{k}}(\bm{b})^2 \cdot \mathrm{walshPairCorrelationSum}_m(P, \bm{k})$. -/
theorem integral_sq_shiftedDiscrepancySum_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ =
      ∑ k ∈ nonzeroFreqCube m s,
        (dyadicBoxWalshCoeffMulti m k b) ^ 2 * walshPairCorrelationSum m P k := by
  rw [← sum_integral_sq_signedLocalDiscrepancy_eq_integral_sq_shiftedDiscrepancySum
    hP hσ_meas hσ_unif h_indep hb]
  simp_rw [fun r ↦ integral_sq_signedLocalDiscrepancy_digitalShiftPointSet_eq
    (hP r) (hσ_meas r) (hσ_unif r) hb]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum,
    walshPairCorrelationSum_eq_sum_sq hP (mem_freqCube_iff.mpr (mem_nonzeroFreqCube_iff.mp hk).2)]
/-- Exact Parseval second-moment identity for $T_{2^m}(J(\bm{b}))$ on `shiftTupleMeasure m s`. -/
theorem integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_eq {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ σ, (shiftedDiscrepancySum m P σ (NumberTheory.BracketingCover.anchoredBox b)) ^ 2
      ∂(shiftTupleMeasure m s) = ∑ k ∈ nonzeroFreqCube m s,
        (dyadicBoxWalshCoeffMulti m k b) ^ 2 * walshPairCorrelationSum m P k :=
  integral_sq_shiftedDiscrepancySum_eq hP (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hb

/-! ### 2. Second-Moment Discrepancy Bounds and Coarse-Frequency Counterexample -/

/-- Unconditional product-form second-moment bound for $T_{2^m}(J(\bm{b}))$ across all
$m, s \in \mathbb{N}$ under a Walsh pair-correlation cap on `nonzeroFreqCube m s`. -/
theorem integral_sq_shiftedDiscrepancySum_le_mul_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ)
    {B : ℝ} (hB_bound : ∀ k ∈ nonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤
      B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  rw [integral_sq_shiftedDiscrepancySum_eq hP hσ_meas hσ_unif h_indep hb]
  calc
    ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 * walshPairCorrelationSum m P k
      ≤ ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 * B :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB_bound k hk)) (sq_nonneg _)
    _ = (∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2) * B :=
        (Finset.sum_mul _ _ B).symm
    _ = B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
        rw [sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq hb]; ring

private lemma prod_corner_mem_Icc {m s : ℕ} {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (∏ j : Fin s, b j) ∈ Set.Icc (0 : ℝ) 1 := by
  have hj : ∀ j : Fin s, b j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    mem_Icc_of_mem_dyadicClosedGrid (mem_dyadicClosedGridCube_iff_forall.mp hb j)
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hj j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hj j).1) (fun j _ ↦ (hj j).2)⟩

/-- Second-moment upper bound $\mathbb{E}[T_{2^m}^2(J(\bm{b}))] \le B \prod_j b_j (1 - \prod_j b_j)
\le B$ for $1 \le m$ and $1 \le s$ under a Walsh pair-correlation cap on `nonzeroFreqCube m s`
(deriving $0 \le B$ automatically from nonemptiness of `nonzeroFreqCube m s`). -/
theorem integral_sq_shiftedDiscrepancySum_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ)
    {B : ℝ} (hB_bound : ∀ k ∈ nonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤
        B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) ∧
      B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) ≤ B := by
  refine ⟨integral_sq_shiftedDiscrepancySum_le_mul_prod hP hσ_meas hσ_unif h_indep hB_bound hb, ?_⟩
  obtain ⟨k₀, hk₀⟩ := nonzeroFreqCube_nonempty hm hs
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB_bound k₀ hk₀)
  rcases prod_corner_mem_Icc hb with ⟨hu0, hu1⟩
  set u : ℝ := ∏ j : Fin s, b j
  have hmul : B * (u * (1 - u)) ≤ B * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hB0
  linarith
/-- Specialization of `integral_sq_shiftedDiscrepancySum_le` to `shiftTupleMeasure m s`. -/
theorem integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_le {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_bound : ∀ k ∈ nonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ σ, (shiftedDiscrepancySum m P σ (NumberTheory.BracketingCover.anchoredBox b)) ^ 2
        ∂(shiftTupleMeasure m s) ≤ B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) ∧
      B * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) ≤ B :=
  integral_sq_shiftedDiscrepancySum_le hm hs hP (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hB_bound hb

/-- Concrete 4-point distinct family in $\mathbb{Q}_4^2$ at $m = 2, s = 2$, where each $P_r$
enumerates $(0, 0), (3/4, 0), (0, 3/4), (3/4, 3/4)$. -/
noncomputable def counterexamplePointFamily : Fin (2 ^ 2) → Fin (2 ^ 2) → Fin 2 → ℝ :=
  fun _ n j ↦ if (n.1 / 2 ^ j.1) % 2 = 0 then 0 else 3 / 4
theorem counterexamplePointFamily_def :
    counterexamplePointFamily = fun (_ : Fin (2 ^ 2)) (n : Fin (2 ^ 2)) (j : Fin 2) ↦
      if (n.1 / 2 ^ j.1) % 2 = 0 then (0 : ℝ) else 3 / 4 := by rfl
@[simp, grind =] theorem counterexamplePointFamily_apply (r n : Fin (2 ^ 2)) (j : Fin 2) :
    counterexamplePointFamily r n j = if (n.1 / 2 ^ j.1) % 2 = 0 then 0 else 3 / 4 := by rfl

private lemma dyadicWalsh_three_quarters {k : ℕ} (hk : k < 4) :
    dyadicWalsh k (3 / 4 : ℝ) = if k = 0 ∨ k = 3 then 1 else -1 := by
  have hd0 : QMC.realDigit 2 (3 / 4 : ℝ) 0 = 1 := by
    rw [QMC.realDigit_def, show Nat.floor ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ (0 + 1)) = 1 from
      (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  have hd1 : QMC.realDigit 2 (3 / 4 : ℝ) 1 = 1 := by
    rw [QMC.realDigit_def, show Nat.floor ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ (1 + 1)) = 3 from
      (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  have hlen : QMC.digitLen 2 k ≤ 2 := QMC.digitLen_le_of_lt_pow (M := 2) (by omega)
  rw [dyadicWalsh_def, ← Finset.prod_pow_eq_pow_sum, Finset.prod_subset (Finset.range_mono hlen)
    fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hj, zero_mul, pow_zero]]
  rw [Finset.prod_range_succ, Finset.prod_range_one, hd0, hd1, ← pow_add]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [QMC.digit_def]

private lemma sum_dyadicWalshMulti_counterexample (k : Fin 2 → ℕ) :
    ∑ n : Fin (2 ^ 2), dyadicWalshMulti k (counterexamplePointFamily 0 n) =
      (1 + dyadicWalsh (k 0) (3 / 4 : ℝ)) * (1 + dyadicWalsh (k 1) (3 / 4 : ℝ)) := by
  have hprod : ∀ x : Fin 2 → ℝ,
      dyadicWalshMulti k x = dyadicWalsh (k 0) (x 0) * dyadicWalsh (k 1) (x 1) := fun x ↦ by
    rw [dyadicWalshMulti_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.prod_pair (by decide)]
  rw [show (Finset.univ : Finset (Fin (2 ^ 2))) = {0, 1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, hprod, counterexamplePointFamily_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num [show ∀ m : ℕ, dyadicWalsh m 0 = 1 from fun m ↦ by simp [dyadicWalsh_def]]; ring

/-- Counterexample at $m = 2, s = 2$ showing that the coarse-frequency bound
`∀ k ∈ coarseNonzeroFreqCube 2 2, |walshPairCorrelationSum 2 P k| ≤ 0` does not imply
$\mathbb{E}[T_4^2(J(\bm{b}))] \le 0$: each $P_r$ is an injective 4-point subset of
$\mathbb{Q}_4^2$, every coarse nonzero frequency has vanishing pair-correlation sum, yet at
$\bm{b} = (1/4, 1/4) \in \overline{\mathbb{Q}}_4^2$ the second moment equals $3 / 64 > 0$. -/
theorem lem_EDeltaP2_coarse_freq_counterexample :
    (∀ r, Function.Injective (counterexamplePointFamily r)) ∧
    (∀ r n, counterexamplePointFamily r n ∈ dyadicGridCube 2 2) ∧
    (∀ k ∈ coarseNonzeroFreqCube 2 2,
      |walshPairCorrelationSum 2 counterexamplePointFamily k| ≤ (0 : ℝ)) ∧
    ((fun _ : Fin 2 ↦ (1 / 4 : ℝ)) ∈ dyadicClosedGridCube 2 2 ∧
      ∫ σ, (shiftedDiscrepancySum 2 counterexamplePointFamily σ
        (NumberTheory.BracketingCover.anchoredBox (fun _ : Fin 2 ↦ (1 / 4 : ℝ)))) ^ 2
        ∂(shiftTupleMeasure 2 2) = 3 / 64) := by
  have hgrid : ∀ r n, counterexamplePointFamily r n ∈ dyadicGridCube 2 2 := fun r n ↦
    mem_dyadicGridCube_iff.mpr fun j ↦ by
      rw [counterexamplePointFamily_apply]; split_ifs
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
  have hunit : ∀ r n, counterexamplePointFamily r n ∈ unitCube 2 :=
    fun r n ↦ mem_unitCube_of_mem_dyadicGridCube (hgrid r n)
  have hinj : ∀ r, Function.Injective (counterexamplePointFamily r) := by
    intro r n n' hnn
    have h0 := congrFun hnn 0; have h1 := congrFun hnn 1
    simp only [counterexamplePointFamily_apply, Fin.val_zero, Fin.val_one] at h0 h1
    fin_cases n <;> fin_cases n' <;> solve | rfl | norm_num at h0 | norm_num at h1
  have hpair : ∀ k ∈ freqCube 2 2, walshPairCorrelationSum 2 counterexamplePointFamily k =
      if (k 0 = 0 ∨ k 0 = 3) ∧ (k 1 = 0 ∨ k 1 = 3) then 4 else 0 := by
    intro k hk
    have hk0 : k 0 < 4 := by simpa using mem_freqCube_iff.mp hk 0
    have hk1 : k 1 < 4 := by simpa using mem_freqCube_iff.mp hk 1
    rw [walshPairCorrelationSum_eq_sum_sq hunit hk]
    simp_rw [show ∀ r : Fin (2 ^ 2), counterexamplePointFamily r = counterexamplePointFamily 0 from
      fun _ ↦ by ext n j; simp, sum_dyadicWalshMulti_counterexample k,
      dyadicWalsh_three_quarters hk0, dyadicWalsh_three_quarters hk1]
    by_cases hc0 : k 0 = 0 ∨ k 0 = 3 <;> by_cases hc1 : k 1 = 0 ∨ k 1 = 3 <;>
      norm_num [hc0, hc1]
  have hcoarse : ∀ k ∈ coarseNonzeroFreqCube 2 2,
      |walshPairCorrelationSum 2 counterexamplePointFamily k| ≤ (0 : ℝ) := by
    intro k hk
    have hk_nz := coarseNonzeroFreqCube_subset_nonzeroFreqCube (by norm_num) hk
    rcases mem_coarseNonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_le⟩
    have hk0_le : k 0 ≤ 2 := by simpa using hk_le 0
    have hk1_le : k 1 ≤ 2 := by simpa using hk_le 1
    have hnot : ¬ ((k 0 = 0 ∨ k 0 = 3) ∧ (k 1 = 0 ∨ k 1 = 3)) := by
      rintro ⟨h0, h1⟩; apply hk_ne; ext j; fin_cases j <;> simp <;> omega
    rw [hpair k (mem_freqCube_iff.mpr (mem_nonzeroFreqCube_iff.mp hk_nz).2),
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, abs_zero]
  let b : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hb_mem : b ∈ dyadicClosedGridCube 2 2 :=
    mem_dyadicClosedGridCube_iff.mpr fun _ ↦ Or.inr ⟨1, by norm_num, by norm_num⟩
  have hcoeff_b : ∀ k : Fin 2 → ℕ, dyadicBoxWalshCoeffMulti 2 k b = 1 / 16 := fun k ↦ by
    have hc1 : ∀ m : ℕ, dyadicBoxWalshCoeff 2 m (1 / 4 : ℝ) = 1 / 4 := fun m ↦ by
      rw [dyadicBoxWalshCoeff_def, show Nat.floor ((1 / 4 : ℝ) * (2 : ℝ) ^ 2) = 1 from
        (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num), Finset.sum_range_one]
      simp [dyadicWalsh_def]; norm_num
    rw [dyadicBoxWalshCoeffMulti_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.prod_pair (by decide)]
    dsimp only [b]; rw [hc1, hc1]; norm_num
  refine ⟨hinj, hgrid, hcoarse, hb_mem, ?_⟩
  rw [integral_sq_shiftedDiscrepancySum_shiftTupleMeasure_eq hunit hb_mem]
  let S : Finset (Fin 2 → ℕ) := {![3, 0], ![0, 3], ![3, 3]}
  have hterm : ∀ k ∈ nonzeroFreqCube 2 2, (dyadicBoxWalshCoeffMulti 2 k b) ^ 2 *
      walshPairCorrelationSum 2 counterexamplePointFamily k =
      if k ∈ S then (1 / 64 : ℝ) else 0 := by
    intro k hk; rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_lt⟩
    rw [hcoeff_b k, hpair k (mem_freqCube_iff.mpr hk_lt)]
    have hiff : ((k 0 = 0 ∨ k 0 = 3) ∧ (k 1 = 0 ∨ k 1 = 3)) ↔ k ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact absurd (funext fun j ↦ by fin_cases j <;> simp [h0, h1]) hk_ne
        · exact Or.inr (Or.inl (funext fun j ↦ by fin_cases j <;> simp [h0, h1]))
        · exact Or.inl (funext fun j ↦ by fin_cases j <;> simp [h0, h1])
        · exact Or.inr (Or.inr (funext fun j ↦ by fin_cases j <;> simp [h0, h1]))
      · rcases h with rfl | rfl | rfl <;> simp
    by_cases hc : k ∈ S
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hc) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hc hn]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]; norm_num
  have hS_sub : S ⊆ nonzeroFreqCube 2 2 := by
    intro k hk; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;>
      refine mem_nonzeroFreqCube_iff.mpr ⟨?_, fun j ↦ by fin_cases j <;> norm_num⟩ <;> intro h0
    · have := congrFun h0 0; norm_num at this
    · have := congrFun h0 1; norm_num at this
    · have := congrFun h0 0; norm_num at this
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hS_sub]
  have hne1 : (![3, 0] : Fin 2 → ℕ) ∉ ({![0, 3], ![3, 3]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrFun h 0; norm_num at this,
      fun h ↦ by have := congrFun h 1; norm_num at this⟩
  have hne2 : (![0, 3] : Fin 2 → ℕ) ≠ ![3, 3] := fun h ↦ by have := congrFun h 0; norm_num at this
  dsimp only [S]; rw [Finset.sum_insert hne1, Finset.sum_pair hne2]; norm_num

end Papers.arxiv_2509_15877
