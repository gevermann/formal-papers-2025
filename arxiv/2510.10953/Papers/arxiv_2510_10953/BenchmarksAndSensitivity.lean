module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.GroupDuality
public import Papers.arxiv_2510_10953.ClusteringHeuristics

/-!
# Benchmarks, Ambiguity Radius Sensitivity, MM-DRO Comparison, and Overrides (`arXiv:2510.10953`)

Sample Average Approximation (SAA) and discretized monolithic SIP lower bounds, monotonicity in the
variation radius $\rho$, comparison between asymmetry-unaware MM-DRO and MMA-DRO (with a strict
separation witness), and Mayo Clinic schedule override comparisons for Zhu, Yu, and Huang
(`arXiv:2510.10953`).

## Main declarations

- **SAA & discretized SIP benchmarks**: `empiricalModeMeasure`, `saaInnerCost`, `saaObjective`,
  `saaObjective_le_mmaDroObjective`, `isMonolithicSipFeasible_mono_support`,
  `sInf_monolithicSipObj_mono_support`, `bddBelow_monolithicSipObj_of_nonempty`.
- **$\rho$-monotonicity**: `modeVariationSet_mono_rho`, `groupWorstCaseCost_mono_rho`,
  `mmaDroObjective_mono_rho`, `sInf_mmaDroObjective_mono_rho`.
- **MM-DRO vs MMA-DRO & Mayo Clinic overrides**: `mmModeAmbiguitySet`, `mmInnerModeCost`,
  `mmDroObjective`, `innerModeCost_le_mmInnerModeCost`, `mmaDroObjective_le_mmDroObjective`,
  `exists_innerModeCost_lt_mmInnerModeCost`, `mayoClinic_override_comparison`.

## Source correspondence

Corresponds to `main.tex`:
- Section 5 (`\label{sec:performance-comparison}`, lines 1494–2508): SAA/discretized
  benchmarks, $\rho$-sensitivity, and MM-DRO vs MMA-DRO comparison.
- Section 6 (`\label{sec:override}`, Table 11, lines 2509–2844): Mayo Clinic override
  verification (`(25, 14, 33)` slots at `(39, 60, 216)` min yields `8,943 <= 8,970` minutes,
  `72 <= 79` slots, and `17 < 37` overrides).

-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2510_10953

/-! ### 3. Benchmarks, $\rho$-Monotonicity, MM-DRO vs MMA-DRO, and Mayo Overrides -/
section BenchmarksAndSensitivity
/-- Empirical mode distribution $(1 / K) \sum_{k=1}^K \delta_{\xi_k}$ (`0` when `K = 0`). -/
noncomputable def empiricalModeMeasure {K : ℕ} (ξ : Fin K → ℝ) : Measure ℝ :=
  ∑ k : Fin K, ENNReal.ofReal (1 / (K : ℝ)) • Measure.dirac (ξ k)
lemma empiricalModeMeasure_def {K : ℕ} (ξ : Fin K → ℝ) : empiricalModeMeasure ξ =
    ∑ k : Fin K, ENNReal.ofReal (1 / (K : ℝ)) • Measure.dirac (ξ k) := rfl

private lemma measure_finset_sum_apply_local {K : ℕ} (S : Finset (Fin K)) (μ : Fin K → Measure ℝ)
    (A : Set ℝ) : (∑ k ∈ S, μ k) A = ∑ k ∈ S, μ k A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

private lemma integral_finset_sum_ofReal_smul_dirac {K : ℕ} (S : Finset (Fin K))
    {p : Fin K → ℝ} (hp : ∀ k ∈ S, 0 ≤ p k) (ξ : Fin K → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ k ∈ S, ENNReal.ofReal (p k) • Measure.dirac (ξ k)) ∧
      ∫ x, f x ∂(∑ k ∈ S, ENNReal.ofReal (p k) • Measure.dirac (ξ k)) = ∑ k ∈ S, p k * f (ξ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a S ha ih =>
    have hfa : Integrable f (ENNReal.ofReal (p a) • Measure.dirac (ξ a)) :=
      (integrable_dirac (a := ξ a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
    obtain ⟨hfS, hintS⟩ := ih (fun k hk ↦ hp k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hfS, by rw [integral_add_measure hfa hfS, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (hp a (Finset.mem_insert_self a S)), smul_eq_mul,
      hintS]⟩

/-- `empiricalModeMeasure ξ` is a probability measure whenever `0 < K`. -/
theorem isProbabilityMeasure_empiricalModeMeasure {K : ℕ} (hK : 0 < K) (ξ : Fin K → ℝ) :
    IsProbabilityMeasure (empiricalModeMeasure ξ) := by
  refine ⟨?_⟩; rw [empiricalModeMeasure_def, measure_finset_sum_apply_local]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
    mul_one_div_cancel (Nat.cast_pos.mpr hK).ne', ENNReal.ofReal_one]

/-- Support vanishing `(empiricalModeMeasure ξ) Ξᶜ = 0` whenever every sample lies in `Ξ`. -/
theorem empiricalModeMeasure_compl_eq_zero {K : ℕ} {Ξ : Set ℝ} {ξ : Fin K → ℝ}
    (hsupp : ∀ k : Fin K, ξ k ∈ Ξ) : empiricalModeMeasure ξ Ξᶜ = 0 := by
  rw [empiricalModeMeasure_def, measure_finset_sum_apply_local]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hsupp k))]

/-- Expectation under `empiricalModeMeasure ξ` equals `(1 / K) ∑ k, f (ξ k)`. -/
theorem integral_empiricalModeMeasure {K : ℕ} (ξ : Fin K → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(empiricalModeMeasure ξ) = (1 / (K : ℝ)) * ∑ k : Fin K, f (ξ k) := by
  rw [empiricalModeMeasure_def, (integral_finset_sum_ofReal_smul_dirac Finset.univ
    (fun _ _ ↦ by positivity) ξ f).2, ← Finset.mul_sum]

/-- Integrability of any real function under `empiricalModeMeasure ξ`. -/
theorem integrable_empiricalModeMeasure {K : ℕ} (ξ : Fin K → ℝ) (f : ℝ → ℝ) :
    Integrable f (empiricalModeMeasure ξ) := by
  rw [empiricalModeMeasure_def]
  exact (integral_finset_sum_ofReal_smul_dirac Finset.univ (fun _ _ ↦ by positivity) ξ f).1

/-- Membership of `empiricalModeMeasure ξ` in `modeAmbiguitySet Ξ m σ s`. -/
theorem empiricalModeMeasure_mem_modeAmbiguitySet {K : ℕ} (hK : 0 < K) {Ξ : Set ℝ}
    {ξ : Fin K → ℝ} (hsupp : ∀ k : Fin K, ξ k ∈ Ξ) {m σ s : ℝ}
    (hm : (1 / (K : ℝ)) * ∑ k : Fin K, ξ k = m)
    (hvar : (1 / (K : ℝ)) * ∑ k : Fin K, (ξ k - m) ^ 2 = σ ^ 2)
    (hsemi : (1 / (K : ℝ)) * (∑ k : Fin K, max (ξ k - m) 0 ^ 2 -
        ∑ k : Fin K, max (m - ξ k) 0 ^ 2) = s * σ ^ 2) :
    empiricalModeMeasure ξ ∈ modeAmbiguitySet Ξ m σ s := by
  rw [mem_modeAmbiguitySet_iff]
  refine ⟨isProbabilityMeasure_empiricalModeMeasure hK ξ, empiricalModeMeasure_compl_eq_zero hsupp,
    integrable_empiricalModeMeasure ξ id, integrable_empiricalModeMeasure ξ (fun x ↦ (x - m) ^ 2),
    by simpa [integral_empiricalModeMeasure] using hm,
    by simpa [integral_empiricalModeMeasure] using hvar, ?_⟩
  rw [integral_empiricalModeMeasure, integral_empiricalModeMeasure, ← mul_sub]; exact hsemi

/-- Sample Average Approximation (SAA) inner expected cost for mode sample `ξ : Fin K → ℝ`. -/
noncomputable def saaInnerCost {K : ℕ} (ξ : Fin K → ℝ) (b q t : ℝ) : ℝ :=
  ∫ x, newsvendorCost b q t x ∂(empiricalModeMeasure ξ)
lemma saaInnerCost_def {K : ℕ} (ξ : Fin K → ℝ) (b q t : ℝ) :
    saaInnerCost ξ b q t = ∫ x, newsvendorCost b q t x ∂(empiricalModeMeasure ξ) := rfl
@[simp, grind =] lemma saaInnerCost_apply {K : ℕ} (ξ : Fin K → ℝ) (b q t : ℝ) :
    saaInnerCost ξ b q t = ∫ x, newsvendorCost b q t x ∂(empiricalModeMeasure ξ) := rfl

/-- Explicit empirical average evaluation of `saaInnerCost`. -/
theorem saaInnerCost_eq_avg {K : ℕ} (ξ : Fin K → ℝ) (b q t : ℝ) :
    saaInnerCost ξ b q t = (1 / (K : ℝ)) * ∑ k : Fin K, newsvendorCost b q t (ξ k) := by
  rw [saaInnerCost_apply, integral_empiricalModeMeasure]

/-- `saaInnerCost ≤ innerModeCost` whenever `empiricalModeMeasure ξ ∈ modeAmbiguitySet`. -/
theorem saaInnerCost_le_innerModeCost {K : ℕ} {Ξ : Set ℝ} {ξ : Fin K → ℝ} {m σ s b q : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ) (hmem : empiricalModeMeasure ξ ∈ modeAmbiguitySet Ξ m σ s) :
    saaInnerCost ξ b q t ≤ innerModeCost Ξ m σ s b q t := by
  rw [saaInnerCost_apply, innerModeCost_apply]
  exact le_csSup (bddAbove_innerModeCost m σ s hb hq t) (Set.mem_image_of_mem _ hmem)

/-- Sample Average Approximation (SAA) objective over empirical mode distributions. -/
noncomputable def saaObjective {L G : ℕ} {K : Fin L → ℕ} (ξ : ∀ l : Fin L, Fin (K l) → ℝ)
    (pHat : Fin L → ℝ) (c : Fin G → ℝ) (b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool)
    (t : Fin G → ℝ) : ℝ := (∑ g, c g * boolIndicator (y g)) + (1 / ∑ g, boolIndicator (y g)) *
  ∑ g, ∑ l, (boolIndicator (x l g) * pHat l / ∑ k, boolIndicator (x k g) * pHat k) *
    saaInnerCost (ξ l) b q (t g)
lemma saaObjective_def {L G : ℕ} {K : Fin L → ℕ} (ξ : ∀ l : Fin L, Fin (K l) → ℝ) (pHat : Fin L → ℝ)
    (c : Fin G → ℝ) (b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) :
    saaObjective ξ pHat c b q x y t = (∑ g, c g * boolIndicator (y g)) +
      (1 / ∑ g, boolIndicator (y g)) * ∑ g, ∑ l, (boolIndicator (x l g) * pHat l /
        ∑ k, boolIndicator (x k g) * pHat k) * saaInnerCost (ξ l) b q (t g) := rfl
@[simp, grind =] lemma saaObjective_apply {L G : ℕ} {K : Fin L → ℕ}
    (ξ : ∀ l : Fin L, Fin (K l) → ℝ) (pHat : Fin L → ℝ) (c : Fin G → ℝ) (b q : ℝ)
    (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) : saaObjective ξ pHat c b q x y t
    = (∑ g, c g * boolIndicator (y g)) + (1 / ∑ g, boolIndicator (y g)) * ∑ g, ∑ l,
    (boolIndicator (x l g) * pHat l / ∑ k, boolIndicator (x k g) * pHat k) *
      saaInnerCost (ξ l) b q (t g) := rfl

/-- **Benchmark I (SAA lower bound)**: `saaObjective ≤ mmaDroObjective` for feasible schedules
when empirical mode distributions lie in `modeAmbiguitySet`. -/
theorem saaObjective_le_mmaDroObjective {L G : ℕ} (hL : 0 < L) {K : Fin L → ℕ}
    {Ξ : Set ℝ} {ξ : ∀ l : Fin L, Fin (K l) → ℝ} {m σ s pHat : Fin L → ℝ}
    {c : Fin G → ℝ} {ρ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l) (hρ : 0 ≤ ρ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x y t)
    (hpos : ∀ g : Fin G, y g = true → 0 < ∑ k, boolIndicator (x k g) * pHat k)
    (hmem : ∀ l : Fin L, empiricalModeMeasure (ξ l) ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l)) :
    saaObjective ξ pHat c b q x y t ≤ mmaDroObjective Ξ m σ s pHat c ρ b q x y t := by
  have hy_pos := sum_boolIndicator_pos_of_isFeasibleSchedule hL hsched
  rw [saaObjective_def, mmaDroObjective_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ ?_)
    (one_div_nonneg.mpr hy_pos.le))
  let xg : Fin L → ℝ := fun l ↦ boolIndicator (x l g)
  let p₀ : Fin L → ℝ := fun l ↦ xg l * pHat l / ∑ k, xg k * pHat k
  cases hy : y g
  · have hzero : ∀ l : Fin L, xg l = 0 := fun l ↦ by
      cases hx : x l g
      · simp [xg, hx]
      · exact False.elim (Bool.false_ne_true (hy ▸ hsched.2.1 l g hx))
    have hΔ : modeVariationSet pHat xg (boolIndicator false) ρ = {0} := by
      rw [show xg = 0 from funext hzero, show boolIndicator false = 0 from by simp]
      exact modeVariationSet_eq_singleton_zero pHat ρ
    change ∑ l, p₀ l * saaInnerCost (ξ l) b q (t g) ≤
      groupWorstCaseCost Ξ m σ s pHat xg (boolIndicator false) ρ b q (t g)
    rw [Finset.sum_eq_zero (fun l _ ↦ by simp [p₀, hzero l]), groupWorstCaseCost_def, hΔ,
      Set.image_singleton, csSup_singleton]; simp
  · have hS_pos : 0 < ∑ k, xg k * pHat k := hpos g hy
    have hp₀_mem_zero : p₀ ∈ modeVariationSet pHat xg (boolIndicator true) 0 := by
      rw [show boolIndicator true = 1 from by simp,
        modeVariationSet_rho_zero_eq_singleton hpHat (fun l ↦ boolIndicator_eq_zero_or_one _)
        hS_pos]; rfl
    have hp₀_mem : p₀ ∈ modeVariationSet pHat xg (boolIndicator true) ρ :=
      ⟨hp₀_mem_zero.1, hp₀_mem_zero.2.1, hp₀_mem_zero.2.2.1,
        hp₀_mem_zero.2.2.2.trans (by rw [zero_mul]; exact mul_nonneg hρ hS_pos.le)⟩
    have hcont : Continuous (fun p : Fin L → ℝ ↦
        ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q (t g)) := by fun_prop
    change ∑ l, p₀ l * saaInnerCost (ξ l) b q (t g) ≤
      groupWorstCaseCost Ξ m σ s pHat xg (boolIndicator true) ρ b q (t g)
    refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
      (saaInnerCost_le_innerModeCost hb hq (t g) (hmem l)) (hp₀_mem.1 l)).trans ?_
    rw [groupWorstCaseCost_def]
    exact le_csSup ((isCompact_modeVariationSet pHat xg (boolIndicator true) ρ).image
      hcont).bddAbove (Set.mem_image_of_mem _ hp₀_mem)

/-- **Benchmark I (SAA lower bound, positive weights)**: specialization for `∀ l, 0 < pHat l`. -/
theorem saaObjective_le_mmaDroObjective_of_pos {L G : ℕ} (hL : 0 < L) {K : Fin L → ℕ}
    {Ξ : Set ℝ} {ξ : ∀ l : Fin L, Fin (K l) → ℝ} {m σ s pHat : Fin L → ℝ}
    {c : Fin G → ℝ} {ρ b q T : ℝ} (hpHat : ∀ l, 0 < pHat l) (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (hq : 0 ≤ q) {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x y t)
    (hmem : ∀ l : Fin L, empiricalModeMeasure (ξ l) ∈ modeAmbiguitySet Ξ (m l) (σ l) (s l)) :
    saaObjective ξ pHat c b q x y t ≤ mmaDroObjective Ξ m σ s pHat c ρ b q x y t := by
  refine saaObjective_le_mmaDroObjective hL (fun l ↦ (hpHat l).le) hρ hb hq hsched
    (fun g hy ↦ ?_) hmem
  obtain ⟨l₀, hl₀⟩ := hsched.2.2.1 g hy
  exact (show 0 < boolIndicator (x l₀ g) * pHat l₀ by simp [hl₀, hpHat l₀]).trans_le
    (Finset.single_le_sum (f := fun k ↦ boolIndicator (x k g) * pHat k)
      (fun k _ ↦ mul_nonneg (boolIndicator_nonneg _) (hpHat k).le) (Finset.mem_univ l₀))

/-- Support monotonicity of `IsPiDualFeasible`. -/
theorem isPiDualFeasible_mono_support {Ξ_disc Ξ : Set ℝ} (hsub : Ξ_disc ⊆ Ξ)
    {m b q t γ ν κ ζ : ℝ} (hdual : IsPiDualFeasible Ξ m b q t γ ν κ ζ) :
    IsPiDualFeasible Ξ_disc m b q t γ ν κ ζ := fun ξ hξ ↦ hdual ξ (hsub hξ)

/-- **Benchmark II (Discretized SIP relaxation)**: feasibility over `Ξ` implies feasibility over
any subset `Ξ_disc ⊆ Ξ`. -/
theorem isMonolithicSipFeasible_mono_support {L G : ℕ} {Ξ_disc Ξ : Set ℝ} (hsub : Ξ_disc ⊆ Ξ)
    {m σ s pHat : Fin L → ℝ} {b q T : ℝ} {x : Fin L → Fin G → Bool} {y : Fin G → Bool}
    {t μ τ : Fin G → ℝ} {lam α β γ ν κ ζ : Fin G → Fin L → ℝ}
    (hfeas : IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ) :
    IsMonolithicSipFeasible Ξ_disc m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1,
    fun g l ↦ isPiDualFeasible_mono_support hsub (hfeas.2.2.2.2 g l)⟩

/-- **Benchmark II (Discretized lower bound)**: discretized monolithic SIP optimal value is at
most the continuous optimal value when `Ξ_disc ⊆ Ξ`. -/
theorem sInf_monolithicSipObj_mono_support {L G : ℕ} {Ξ_disc Ξ : Set ℝ} (hsub : Ξ_disc ⊆ Ξ)
    (m σ s pHat : Fin L → ℝ) (c : Fin G → ℝ) (ρ b q T : ℝ)
    (hne : {z : ℝ | ∃ x y t μ τ lam α β γ ν κ ζ,
      IsMonolithicSipFeasible Ξ (L := L) (G := G) m σ s pHat b q T x y t μ τ lam α β γ ν κ ζ ∧
        z = monolithicSipObj pHat c ρ x y μ τ lam α β}.Nonempty)
    (hbdd : BddBelow {z : ℝ | ∃ x y t μ τ lam α β γ ν κ ζ,
      IsMonolithicSipFeasible Ξ_disc (L := L) (G := G) m σ s pHat b q T x y t μ τ lam α β γ ν
        κ ζ ∧ z = monolithicSipObj pHat c ρ x y μ τ lam α β}) :
    sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t μ τ : Fin G → ℝ)
        (lam α β γ ν κ ζ : Fin G → Fin L → ℝ), IsMonolithicSipFeasible Ξ_disc m σ s pHat b q T x y
        t μ τ lam α β γ ν κ ζ ∧ z = monolithicSipObj pHat c ρ x y μ τ lam α β} ≤
      sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t μ τ : Fin G → ℝ)
        (lam α β γ ν κ ζ : Fin G → Fin L → ℝ), IsMonolithicSipFeasible Ξ m σ s pHat b q T x y t μ
        τ lam α β γ ν κ ζ ∧ z = monolithicSipObj pHat c ρ x y μ τ lam α β} :=
  csInf_le_csInf hbdd hne fun _ ⟨x, y, t, μ, τ, lam, α, β, γ, ν, κ, ζ, hfeas, h_eq⟩ ↦
    ⟨x, y, t, μ, τ, lam, α, β, γ, ν, κ, ζ, isMonolithicSipFeasible_mono_support hsub hfeas, h_eq⟩

private lemma mmaDroObjective_ge_sum_min_zero {L G : ℕ} (hL : 0 < L) {Ξ : Set ℝ}
    {m σ s pHat : Fin L → ℝ} {c : Fin G → ℝ} {ρ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l)
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x y t) :
    ∑ g : Fin G, min 0 (c g) ≤ mmaDroObjective Ξ m σ s pHat c ρ b q x y t := by
  rw [mmaDroObjective_def]
  have hc_le : ∑ g, min 0 (c g) ≤ ∑ g, c g * boolIndicator (y g) :=
    Finset.sum_le_sum fun g _ ↦ by cases y g <;> simp
  have hcost_nn : ∀ g : Fin G, 0 ≤ groupWorstCaseCost Ξ m σ s pHat
      (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b q (t g) := fun g ↦ by
    rw [groupWorstCaseCost_def]
    obtain ⟨p', hp'⟩ := nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ g
    refine (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp'.1 l) ?_).trans
      (le_csSup (((isCompact_modeVariationSet pHat (fun l ↦ boolIndicator (x l g))
        (boolIndicator (y g)) ρ).image (by fun_prop : Continuous fun p : Fin L → ℝ ↦
        ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q (t g))).bddAbove)
        (Set.mem_image_of_mem _ hp'))
    rw [innerModeCost_def]; obtain ⟨ν', hν'⟩ := hU l
    exact (integral_nonneg fun ξ ↦ newsvendorCost_nonneg hb hq (t g) ξ).trans (le_csSup
      (bddAbove_innerModeCost (m l) (σ l) (s l) hb hq (t g)) (Set.mem_image_of_mem _ hν'))
  have hterm_nn : 0 ≤ (1 / ∑ g, boolIndicator (y g)) * ∑ g, groupWorstCaseCost Ξ m σ s pHat
      (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b q (t g) := mul_nonneg
    (one_div_nonneg.mpr (sum_boolIndicator_pos_of_isFeasibleSchedule hL hsched).le)
    (Finset.sum_nonneg fun g _ ↦ hcost_nn g)
  linarith

/-- Sufficient boundedness-below condition for the discretized monolithic SIP objective. -/
theorem bddBelow_monolithicSipObj_of_nonempty {L G : ℕ} (hL : 0 < L) {Ξ_disc : Set ℝ}
    {m σ s pHat : Fin L → ℝ} (c : Fin G → ℝ) {ρ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l)
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : ∀ l, (modeAmbiguitySet Ξ_disc (m l) (σ l) (s l)).Nonempty) :
    BddBelow {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t μ τ : Fin G → ℝ)
      (lam α β γ ν κ ζ : Fin G → Fin L → ℝ), IsMonolithicSipFeasible Ξ_disc m σ s pHat b q T x y t
      μ τ lam α β γ ν κ ζ ∧ z = monolithicSipObj pHat c ρ x y μ τ lam α β} :=
  ⟨∑ g : Fin G, min 0 (c g), fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfeas, h_eq⟩ ↦
    h_eq ▸ (mmaDroObjective_ge_sum_min_zero hL hpHat hρ hb hq hU hfeas.1).trans
      (mmaDroObjective_le_monolithicSipObj hL hpHat hρ hU hfeas)⟩

/-- Monotonicity of `modeVariationSet` with respect to `ρ`. -/
theorem modeVariationSet_mono_rho {L : ℕ} (pHat x : Fin L → ℝ) (y : ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hS : 0 ≤ ∑ k, x k * pHat k) :
    modeVariationSet pHat x y ρ₁ ⊆ modeVariationSet pHat x y ρ₂ :=
  fun _ ⟨hp0, hpx, hpy, hpv⟩ ↦ ⟨hp0, hpx, hpy, hpv.trans (mul_le_mul_of_nonneg_right hρ hS)⟩

/-- Monotonicity of `groupWorstCaseCost` with respect to `ρ`. -/
theorem groupWorstCaseCost_mono_rho {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ) (y : ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hS : 0 ≤ ∑ k, x k * pHat k)
    (hne : (modeVariationSet pHat x y ρ₁).Nonempty) (b q t : ℝ) : groupWorstCaseCost Ξ m σ s pHat
      x y ρ₁ b q t ≤ groupWorstCaseCost Ξ m σ s pHat x y ρ₂ b q t := by
  rw [groupWorstCaseCost_def, groupWorstCaseCost_def]
  have hcont : Continuous (fun p : Fin L → ℝ ↦
      ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t) := by fun_prop
  exact csSup_le_csSup (((isCompact_modeVariationSet pHat x y ρ₂).image hcont).bddAbove)
    (hne.image _) (Set.image_mono (modeVariationSet_mono_rho pHat x y hρ hS))

/-- Pointwise monotonicity of `mmaDroObjective` with respect to `ρ`. -/
theorem mmaDroObjective_mono_rho {L G : ℕ} (hL : 0 < L) (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (c : Fin G → ℝ) {ρ₁ ρ₂ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    {x : Fin L → Fin G → Bool} {y : Fin G → Bool} {t : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x y t) :
    mmaDroObjective Ξ m σ s pHat c ρ₁ b q x y t ≤ mmaDroObjective Ξ m σ s pHat c ρ₂ b q x y t := by
  have hy_pos := sum_boolIndicator_pos_of_isFeasibleSchedule hL hsched
  rw [mmaDroObjective_def, mmaDroObjective_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun g _ ↦ groupWorstCaseCost_mono_rho Ξ m σ s pHat
      (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) hρ
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (boolIndicator_nonneg _) (hpHat k))
      (nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ₁ g) b q (t g))
    (one_div_nonneg.mpr hy_pos.le))

/-- Optimal-value (`sInf`) monotonicity of the MMA-DRO problem with respect to `ρ`. -/
theorem sInf_mmaDroObjective_mono_rho {L G : ℕ} (hL : 0 < L) (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (c : Fin G → ℝ) {ρ₁ ρ₂ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
        IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ₁ b q x y t} ≤
      sInf {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
        IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ₂ b q x y t} := by
  let S₁ := {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
    IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ₁ b q x y t}
  let S₂ := {z : ℝ | ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
    IsFeasibleSchedule T x y t ∧ z = mmaDroObjective Ξ m σ s pHat c ρ₂ b q x y t}
  by_cases hex : ∃ (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ),
      IsFeasibleSchedule T x y t
  · obtain ⟨x₀, y₀, t₀, hsched₀⟩ := hex
    have hbdd₁ : BddBelow S₁ := ⟨∑ g : Fin G, min 0 (c g), fun _ ⟨x, y, t, hsched, h_eq⟩ ↦
      h_eq ▸ mmaDroObjective_ge_sum_min_zero hL hpHat hρ₁ hb hq hU hsched⟩
    refine le_csInf ⟨_, x₀, y₀, t₀, hsched₀, rfl⟩ fun _ ⟨x, y, t, hsched, h_eq⟩ ↦ h_eq ▸
      (csInf_le hbdd₁ ⟨x, y, t, hsched, rfl⟩).trans
        (mmaDroObjective_mono_rho hL Ξ m σ s pHat c hpHat hρ₁ hρ hsched)
  · have hS₁ : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, y, t, h, _⟩ ↦ hex ⟨x, y, t, h⟩
    have hS₂ : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, y, t, h, _⟩ ↦ hex ⟨x, y, t, h⟩
    change sInf S₁ ≤ sInf S₂; rw [hS₁, hS₂]

/-- Asymmetry-unaware MM-DRO mode ambiguity set (mean and variance only). -/
def mmModeAmbiguitySet (Ξ : Set ℝ) (m σ : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
    Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧ ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2}
lemma mmModeAmbiguitySet_def (Ξ : Set ℝ) (m σ : ℝ) :
    mmModeAmbiguitySet Ξ m σ = {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
      Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧ ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2} := rfl
@[simp, grind =] lemma mem_mmModeAmbiguitySet_iff {Ξ : Set ℝ} {m σ : ℝ} {μ : Measure ℝ} :
    μ ∈ mmModeAmbiguitySet Ξ m σ ↔ IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
      Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧ ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2 := .rfl

/-- Asymmetry-unaware MM-DRO inner mode worst-case cost. -/
noncomputable def mmInnerModeCost (Ξ : Set ℝ) (m σ b q t : ℝ) : ℝ :=
  sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' mmModeAmbiguitySet Ξ m σ)
lemma mmInnerModeCost_def (Ξ : Set ℝ) (m σ b q t : ℝ) : mmInnerModeCost Ξ m σ b q t =
    sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' mmModeAmbiguitySet Ξ m σ) := rfl
@[simp, grind =] lemma mmInnerModeCost_apply (Ξ : Set ℝ) (m σ b q t : ℝ) : mmInnerModeCost Ξ m σ
    b q t = sSup ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) ''
    mmModeAmbiguitySet Ξ m σ) := rfl

/-- Asymmetry-unaware MM-DRO group-level worst-case cost. -/
noncomputable def mmGroupWorstCaseCost {L : ℕ} (Ξ : Set ℝ) (m σ pHat x : Fin L → ℝ)
    (y ρ b q t : ℝ) : ℝ := sSup ((fun p : Fin L → ℝ ↦
  ∑ l, p l * mmInnerModeCost Ξ (m l) (σ l) b q t) '' modeVariationSet pHat x y ρ)
lemma mmGroupWorstCaseCost_def {L : ℕ} (Ξ : Set ℝ) (m σ pHat x : Fin L → ℝ) (y ρ b q t : ℝ) :
    mmGroupWorstCaseCost Ξ m σ pHat x y ρ b q t = sSup ((fun p : Fin L → ℝ ↦
      ∑ l, p l * mmInnerModeCost Ξ (m l) (σ l) b q t) '' modeVariationSet pHat x y ρ) := rfl
@[simp, grind =] lemma mmGroupWorstCaseCost_apply {L : ℕ} (Ξ : Set ℝ) (m σ pHat x : Fin L → ℝ)
    (y ρ b q t : ℝ) : mmGroupWorstCaseCost Ξ m σ pHat x y ρ b q t = sSup ((fun p : Fin L → ℝ ↦
      ∑ l, p l * mmInnerModeCost Ξ (m l) (σ l) b q t) '' modeVariationSet pHat x y ρ) := rfl

/-- Overall asymmetry-unaware MM-DRO objective function. -/
noncomputable def mmDroObjective {L G : ℕ} (Ξ : Set ℝ) (m σ pHat : Fin L → ℝ) (c : Fin G → ℝ)
    (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) : ℝ :=
  (∑ g, c g * boolIndicator (y g)) + (1 / ∑ g, boolIndicator (y g)) * ∑ g, mmGroupWorstCaseCost
    Ξ m σ pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b q (t g)
lemma mmDroObjective_def {L G : ℕ} (Ξ : Set ℝ) (m σ pHat : Fin L → ℝ) (c : Fin G → ℝ)
    (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) : mmDroObjective Ξ m
    σ pHat c ρ b q x y t = (∑ g, c g * boolIndicator (y g)) + (1 / ∑ g, boolIndicator (y g)) *
    ∑ g, mmGroupWorstCaseCost Ξ m σ pHat (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b
    q (t g) := rfl
@[simp, grind =] lemma mmDroObjective_apply {L G : ℕ} (Ξ : Set ℝ) (m σ pHat : Fin L → ℝ)
    (c : Fin G → ℝ) (ρ b q : ℝ) (x : Fin L → Fin G → Bool) (y : Fin G → Bool) (t : Fin G → ℝ) :
    mmDroObjective Ξ m σ pHat c ρ b q x y t = (∑ g, c g * boolIndicator (y g)) +
      (1 / ∑ g, boolIndicator (y g)) * ∑ g, mmGroupWorstCaseCost Ξ m σ pHat
        (fun l ↦ boolIndicator (x l g)) (boolIndicator (y g)) ρ b q (t g) := rfl

private lemma sq_integral_le_integral_sq_local {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ξ ↦ (f ξ) ^ 2) μ) :
    (∫ ξ, f ξ ∂μ) ^ 2 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ := by
  let c : ℝ := ∫ ξ, f ξ ∂μ
  have hnn : 0 ≤ ∫ ξ, (f ξ - c) ^ 2 ∂μ := integral_nonneg fun ξ ↦ sq_nonneg (f ξ - c)
  have hlin : Integrable (fun ξ ↦ 2 * c * f ξ - c ^ 2) μ :=
    (hf.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  rw [show (fun ξ ↦ (f ξ - c) ^ 2) = fun ξ ↦ (f ξ) ^ 2 - (2 * c * f ξ - c ^ 2) by ext ξ; ring,
    integral_sub hf2 hlin, integral_sub (hf.const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ - (2 * c * c - c ^ 2) at hnn; nlinarith

private lemma integral_newsvendorCost_le_of_mm {Ξ : Set ℝ} {m σ b q : ℝ} (hb : 0 ≤ b) (t : ℝ)
    {μ : Measure ℝ} (hμ : μ ∈ mmModeAmbiguitySet Ξ m σ) :
    ∫ ξ, newsvendorCost b q t ξ ∂μ ≤ max b q * (|σ| + |m - t|) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint_abs : Integrable (fun ξ ↦ |ξ - m|) μ := (hμ.2.2.1.sub (integrable_const m)).abs
  have habs_le : ∫ ξ, |ξ - m| ∂μ ≤ |σ| := le_of_sq_le_sq (by
    rw [sq_abs, ← hμ.2.2.2.2.2]; simpa [sq_abs] using sq_integral_le_integral_sq_local hint_abs
      (by simpa [sq_abs] using hμ.2.2.2.1 : Integrable (fun ξ ↦ |ξ - m| ^ 2) μ)) (abs_nonneg σ)
  have hmax_nn : 0 ≤ max b q := hb.trans (le_max_left b q)
  have htri : ∀ ξ : ℝ, |ξ - t| ≤ |ξ - m| + |m - t| := fun ξ ↦ by
    rw [show ξ - t = (ξ - m) + (m - t) by ring]; exact abs_add_le _ _
  calc ∫ ξ, newsvendorCost b q t ξ ∂μ ≤ ∫ ξ, max b q * (|ξ - m| + |m - t|) ∂μ := integral_mono
        (integrable_newsvendorCost hμ.2.2.1 b q t) ((hint_abs.add (integrable_const
        |m - t|)).const_mul (max b q)) fun ξ ↦ (newsvendorCost_le_max_mul_abs b q t ξ).trans
        (mul_le_mul_of_nonneg_left (htri ξ) hmax_nn)
    _ = max b q * (∫ ξ, |ξ - m| ∂μ + |m - t|) := by
      rw [integral_const_mul, integral_add hint_abs (integrable_const _), integral_const,
        probReal_univ, one_smul]
    _ ≤ max b q * (|σ| + |m - t|) := mul_le_mul_of_nonneg_left (add_le_add habs_le le_rfl) hmax_nn

/-- Boundedness above of the expectation image defining `mmInnerModeCost` when `0 ≤ b`. -/
theorem bddAbove_mmInnerModeCost {Ξ : Set ℝ} (m σ : ℝ) {b : ℝ} (hb : 0 ≤ b) (q t : ℝ) :
    BddAbove ((fun μ : Measure ℝ ↦ ∫ ξ, newsvendorCost b q t ξ ∂μ) '' mmModeAmbiguitySet Ξ m σ) :=
  ⟨max b q * (|σ| + |m - t|), fun _ ⟨_, hμ, h_eq⟩ ↦ h_eq ▸ integral_newsvendorCost_le_of_mm hb t hμ⟩

/-- Inclusion `modeAmbiguitySet Ξ m σ s ⊆ mmModeAmbiguitySet Ξ m σ`. -/
theorem modeAmbiguitySet_subset_mmModeAmbiguitySet (Ξ : Set ℝ) (m σ s : ℝ) :
    modeAmbiguitySet Ξ m σ s ⊆ mmModeAmbiguitySet Ξ m σ :=
  fun _ ⟨h1, h2, h3, h4, h5, h6, _⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩

/-- `innerModeCost ≤ mmInnerModeCost` when `0 ≤ b` and `0 ≤ q`. -/
theorem innerModeCost_le_mmInnerModeCost {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (t : ℝ) : innerModeCost Ξ m σ s b q t ≤ mmInnerModeCost Ξ m σ b q t := by
  rw [innerModeCost_def, mmInnerModeCost_def]
  rcases (modeAmbiguitySet Ξ m σ s).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    rcases (mmModeAmbiguitySet Ξ m σ).eq_empty_or_nonempty with hemp2 | ⟨μ, hμ⟩
    · simp [hemp2]
    · exact (integral_nonneg fun ξ ↦ newsvendorCost_nonneg hb hq t ξ).trans
        (le_csSup (bddAbove_mmInnerModeCost m σ hb q t) (Set.mem_image_of_mem _ hμ))
  · exact csSup_le_csSup (bddAbove_mmInnerModeCost m σ hb q t) (hne.image _)
      (Set.image_mono (modeAmbiguitySet_subset_mmModeAmbiguitySet Ξ m σ s))

/-- `groupWorstCaseCost ≤ mmGroupWorstCaseCost` when `0 ≤ b` and `0 ≤ q`. -/
theorem groupWorstCaseCost_le_mmGroupWorstCaseCost {L : ℕ} {Ξ : Set ℝ} {m σ s pHat x : Fin L → ℝ}
    {y ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat x y ρ b q t ≤ mmGroupWorstCaseCost Ξ m σ pHat x y ρ b q t := by
  rw [groupWorstCaseCost_def, mmGroupWorstCaseCost_def]
  rcases (modeVariationSet pHat x y ρ).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hcont : Continuous (fun p : Fin L → ℝ ↦
        ∑ l, p l * mmInnerModeCost Ξ (m l) (σ l) b q t) := by fun_prop
    refine csSup_le (hne.image _) fun _ ⟨p, hp, h_eq⟩ ↦ h_eq ▸
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
        (innerModeCost_le_mmInnerModeCost hb hq t) (hp.1 l)).trans
      (le_csSup (((isCompact_modeVariationSet pHat x y ρ).image hcont).bddAbove)
        (Set.mem_image_of_mem _ hp))

/-- `mmaDroObjective ≤ mmDroObjective` when `0 ≤ b` and `0 ≤ q`. -/
theorem mmaDroObjective_le_mmDroObjective {L G : ℕ} {Ξ : Set ℝ} {m σ s pHat : Fin L → ℝ}
    {c : Fin G → ℝ} {ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (x : Fin L → Fin G → Bool)
    (y : Fin G → Bool) (t : Fin G → ℝ) :
    mmaDroObjective Ξ m σ s pHat c ρ b q x y t ≤ mmDroObjective Ξ m σ pHat c ρ b q x y t := by
  rw [mmaDroObjective_def, mmDroObjective_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun g _ ↦ groupWorstCaseCost_le_mmGroupWorstCaseCost hb hq (t g))
    (one_div_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ boolIndicator_nonneg _)))

/-- **Strict asymmetry separation witness**: on `(m, σ, s) = (10, 2, 3/5)` over `[0, ∞)` with
`(b, q, t) = (20, 30, 10)`, `innerModeCost < mmInnerModeCost` (`≤ 45 < 50`). -/
theorem exists_innerModeCost_lt_mmInnerModeCost : IsAsymmetricMomentFeasible 10 2 (3 / 5) ∧
    innerModeCost (Set.Ici 0) 10 2 (3 / 5) 20 30 10 <
      mmInnerModeCost (Set.Ici 0) 10 2 20 30 10 := by
  have hfeas : IsAsymmetricMomentFeasible 10 2 (3 / 5) := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hneU := (nonempty_modeAmbiguitySet_Ici_iff hfeas.1 hfeas.2.1).mpr hfeas
  have hinner_le : innerModeCost (Set.Ici 0) 10 2 (3 / 5) 20 30 10 ≤ 45 := by
    rw [innerModeCost_def]; refine csSup_le (hneU.image _) fun _ ⟨μ, hμ, h_eq⟩ ↦ h_eq ▸ ?_
    have : IsProbabilityMeasure μ := hμ.1
    have hp := integrable_posPart_of_mem_modeAmbiguitySet hμ
    have hn := integrable_negPart_of_mem_modeAmbiguitySet hμ
    have hsq := sq_integral_le_integral_sq_local hn
      (integrable_negPart_sq_of_mem_modeAmbiguitySet hμ)
    rw [integral_negPart_sq_eq_w2 hμ, w2Val_def] at hsq
    have hint_n_nn : 0 ≤ ∫ ξ, max (10 - ξ) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have hint_n_le : ∫ ξ, max (10 - ξ) 0 ∂μ ≤ 9 / 10 := by nlinarith
    have heq_nv : (fun ξ ↦ newsvendorCost 20 30 10 ξ) =
        fun ξ ↦ 30 * max (ξ - 10) 0 + 20 * max (10 - ξ) 0 := by ext ξ; rw [newsvendorCost_apply]
    dsimp only; rw [heq_nv, integral_add (hp.const_mul 30) (hn.const_mul 20), integral_const_mul,
      integral_const_mul, integral_posPart_eq_negPart hμ]; linarith
  let ν := empiricalModeMeasure ![8, 12]
  have hν_mem : ν ∈ mmModeAmbiguitySet (Set.Ici 0) 10 2 := by
    rw [mem_mmModeAmbiguitySet_iff]
    refine ⟨isProbabilityMeasure_empiricalModeMeasure two_pos _,
      empiricalModeMeasure_compl_eq_zero (fun k ↦ by fin_cases k <;> norm_num),
      integrable_empiricalModeMeasure _ _, integrable_empiricalModeMeasure _ _,
      by rw [integral_empiricalModeMeasure]; simp [Fin.sum_univ_two]; norm_num,
      by rw [integral_empiricalModeMeasure]; simp [Fin.sum_univ_two]; norm_num⟩
  have hmm_ge : 50 ≤ mmInnerModeCost (Set.Ici 0) 10 2 20 30 10 := by
    rw [mmInnerModeCost_def]
    exact (by rw [integral_empiricalModeMeasure]; simp [Fin.sum_univ_two, newsvendorCost_apply];
              norm_num : (50 : ℝ) ≤ ∫ ξ, newsvendorCost 20 30 10 ξ ∂ν).trans
      (le_csSup (bddAbove_mmInnerModeCost 10 2 (by norm_num) 30 10) (Set.mem_image_of_mem _ hν_mem))
  exact ⟨hfeas, by linarith⟩

/-- Mayo Clinic current daily slot durations (minutes) across the 7 regimen categories. -/
noncomputable def mayoCurrentDuration : Fin 7 → ℝ := ![30, 60, 120, 180, 240, 300, 360]
lemma mayoCurrentDuration_def : mayoCurrentDuration = ![30, 60, 120, 180, 240, 300, 360] := rfl
@[simp, grind =] lemma mayoCurrentDuration_apply (l : Fin 7) :
    mayoCurrentDuration l = (![30, 60, 120, 180, 240, 300, 360] : Fin 7 → ℝ) l := rfl

/-- Mayo Clinic current daily allocated slot counts across the 7 regimen categories. -/
def mayoCurrentSlots : Fin 7 → ℕ := ![27, 17, 11, 10, 7, 3, 4]
lemma mayoCurrentSlots_def : mayoCurrentSlots = ![27, 17, 11, 10, 7, 3, 4] := rfl
@[simp, grind =] lemma mayoCurrentSlots_apply (l : Fin 7) :
    mayoCurrentSlots l = (![27, 17, 11, 10, 7, 3, 4] : Fin 7 → ℕ) l := rfl

/-- Mayo Clinic current validation override counts across the 7 regimen categories. -/
def mayoCurrentOverrides : Fin 7 → ℕ := ![2, 0, 4, 27, 3, 1, 0]
lemma mayoCurrentOverrides_def : mayoCurrentOverrides = ![2, 0, 4, 27, 3, 1, 0] := rfl
@[simp, grind =] lemma mayoCurrentOverrides_apply (l : Fin 7) :
    mayoCurrentOverrides l = (![2, 0, 4, 27, 3, 1, 0] : Fin 7 → ℕ) l := rfl

/-- MMA-DRO optimized daily slot durations (minutes) across the 3 pooled groups. -/
noncomputable def mayoNewDuration : Fin 3 → ℝ := ![39, 60, 216]
lemma mayoNewDuration_def : mayoNewDuration = ![39, 60, 216] := rfl
@[simp, grind =] lemma mayoNewDuration_apply (g : Fin 3) :
    mayoNewDuration g = (![39, 60, 216] : Fin 3 → ℝ) g := rfl

/-- MMA-DRO optimized daily allocated slot counts across the 3 pooled groups. -/
def mayoNewSlots : Fin 3 → ℕ := ![25, 14, 33]
lemma mayoNewSlots_def : mayoNewSlots = ![25, 14, 33] := rfl
@[simp, grind =] lemma mayoNewSlots_apply (g : Fin 3) :
    mayoNewSlots g = (![25, 14, 33] : Fin 3 → ℕ) g := rfl

/-- MMA-DRO validation override counts across the 3 pooled groups. -/
def mayoNewOverrides : Fin 3 → ℕ := ![15, 2, 0]
lemma mayoNewOverrides_def : mayoNewOverrides = ![15, 2, 0] := rfl
@[simp, grind =] lemma mayoNewOverrides_apply (g : Fin 3) :
    mayoNewOverrides g = (![15, 2, 0] : Fin 3 → ℕ) g := rfl

/-- Patient-type-to-group assignment `(30) | (60) | (120, 180, 240, 300, 360)`. -/
def mayoNewAssign : Fin 7 → Fin 3 := ![0, 1, 2, 2, 2, 2, 2]
lemma mayoNewAssign_def : mayoNewAssign = ![0, 1, 2, 2, 2, 2, 2] := rfl
@[simp, grind =] lemma mayoNewAssign_apply (l : Fin 7) :
    mayoNewAssign l = (![0, 1, 2, 2, 2, 2, 2] : Fin 7 → Fin 3) l := rfl

/-- **Mayo Clinic daily template and override verification**: capacity `8,970` vs `8,943 ≤ 8,970`,
slots `79` vs `72`, overrides `37` vs `17` (`> 50%` reduction), and schedule feasibility. -/
theorem mayoClinic_override_comparison :
    ∑ l : Fin 7, mayoCurrentDuration l * (mayoCurrentSlots l : ℝ) = 8970 ∧
      ∑ g : Fin 3, mayoNewDuration g * (mayoNewSlots g : ℝ) = 8943 ∧
      ∑ g : Fin 3, mayoNewDuration g * (mayoNewSlots g : ℝ) ≤
        ∑ l : Fin 7, mayoCurrentDuration l * (mayoCurrentSlots l : ℝ) ∧
      ∑ l : Fin 7, mayoCurrentSlots l = 79 ∧ ∑ g : Fin 3, mayoNewSlots g = 72 ∧
      ∑ l : Fin 7, mayoCurrentOverrides l = 37 ∧ ∑ g : Fin 3, mayoNewOverrides g = 17 ∧
      ((∑ l : Fin 7, (mayoCurrentOverrides l : ℝ)) - ∑ g : Fin 3, (mayoNewOverrides g : ℝ)) /
        (∑ l : Fin 7, (mayoCurrentOverrides l : ℝ)) > 1 / 2 ∧ IsFeasibleSchedule 360
        (scheduleOfClusterAssign mayoNewAssign).1 (scheduleOfClusterAssign mayoNewAssign).2
        mayoNewDuration :=
  ⟨by simp [Fin.sum_univ_seven, mayoCurrentDuration_apply, mayoCurrentSlots_apply]; norm_num,
   by simp [Fin.sum_univ_three, mayoNewDuration_apply, mayoNewSlots_apply]; norm_num,
   by simp [Fin.sum_univ_seven, Fin.sum_univ_three, mayoCurrentDuration_apply,
       mayoCurrentSlots_apply, mayoNewDuration_apply, mayoNewSlots_apply]; norm_num,
   by simp [Fin.sum_univ_seven, mayoCurrentSlots_apply],
   by simp [Fin.sum_univ_three, mayoNewSlots_apply], by simp [Fin.sum_univ_seven,
       mayoCurrentOverrides_apply], by simp [Fin.sum_univ_three, mayoNewOverrides_apply],
   by simp [Fin.sum_univ_seven, Fin.sum_univ_three, mayoCurrentOverrides_apply,
       mayoNewOverrides_apply]; norm_num, isFeasibleSchedule_scheduleOfClusterAssign
     mayoNewAssign fun g ↦ by fin_cases g <;> norm_num [mayoNewDuration_apply]⟩
end BenchmarksAndSensitivity

end Papers.arxiv_2510_10953
