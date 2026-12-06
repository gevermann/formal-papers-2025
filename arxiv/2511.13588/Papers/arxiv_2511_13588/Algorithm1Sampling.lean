module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2511_13588.Performance

import Mathlib.Tactic.Linarith

/-!
# Sample Complexity of Algorithm 1

Formalizes Section 5 (Algorithm 1, Proposition 4) and Appendix B.4 of
*Data-driven Acceleration of MPC with Guarantees* (`arXiv:2511.13588v2`).

## Main declarations

- `Papers.arxiv_2511_13588.sampleRadiusBeta`, `Papers.arxiv_2511_13588.sampleRadiusFeas`,
  `Papers.arxiv_2511_13588.sampleRadius`, `Papers.arxiv_2511_13588.sampleRadiusFeasReg`,
  `Papers.arxiv_2511_13588.sampleRadiusReg`: covering half-radii for Algorithm 1.
- `Papers.arxiv_2511_13588.isCover_two_mul_of_hit`: doubling argument from a hit `r`-cover
  to a `(2 * r)`-cover (`main.tex:1079`, draft `eq:180` at `1115`).
- `Papers.arxiv_2511_13588.prob_sample_cover_ge`: `Measure.pi` finite-sample covering
  guarantee with probability `≥ 1 - δ` (`prop:sample-complexity`, `main.tex:507-515`, `1061-1097`).
- `Papers.arxiv_2511_13588.hypercube_cond_volume_closedBall_ge`: positive ball-measure lower
  bound on hypercubes under `ProbabilityTheory.cond MeasureTheory.volume`.
- `Papers.arxiv_2511_13588.alg1RolloutStates`,
  `Papers.arxiv_2511_13588.alg1RolloutPolicy`: explicit Algorithm 1 trajectory-rollout dataset
  and nonparametric lookup policy mapping `K` sampled initial states across horizon `T + 1` into
  `Fin (K * (T + 1)) → E`.
- `Papers.arxiv_2511_13588.algorithm1_sample_complexity`,
  `Papers.arxiv_2511_13588.algorithm1_rollout_sample_complexity`,
  `Papers.arxiv_2511_13588.algorithm1_sample_complexity_bigO`,
  `Papers.arxiv_2511_13588.algorithm1_rollout_sample_complexity_bigO`,
  `Papers.arxiv_2511_13588.algorithm1_sample_complexity_hypercube`,
  `Papers.arxiv_2511_13588.algorithm1_rollout_sample_complexity_hypercube`: combined
  finite-sample recursive feasibility, $\beta$-optimality, and explicit
  $O(M \log M \log(1/\delta))$ bounds for Algorithm 1.

## Source correspondence

- `alg:1`, `prop:sample-complexity` (`main.tex:465-480`, `507-515`, `1025-1097`):
  `sampleRadius`, `sampleRadiusReg`, `prob_sample_cover_ge`, `alg1RolloutStates`,
  `alg1RolloutPolicy`, `algorithm1_sample_complexity`, `algorithm1_rollout_sample_complexity`,
  `algorithm1_sample_complexity_bigO`, `algorithm1_rollout_sample_complexity_bigO`,
  `algorithm1_sample_complexity_hypercube`, `algorithm1_rollout_sample_complexity_hypercube`.

## Formalization notes

Proposition 4 (`main.tex:507-515`) uses the `ε / (2 L_f)` half-radius from Proposition 3; for
`nearestNeighborPolicy` this suffices directly, whereas for `nonparamPolicy` with `lam > L_J` the
feasibility half-radius must be tightened by `(lam - L_J) / (lam + L_J)` (`sampleRadiusReg`). It
also implicitly requires `β * (η - L * ε) - L * ε > 0` and a positive lower bound `c₀ / M` on
the ball sampling probabilities (established explicitly on hypercubes without assuming `r ≤ H`,
which follows from `2 ≤ M`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_13588

section Algorithm1SampleRadii

/-- Performance covering half-radius $r_\beta$ in Proposition 4 (`main.tex:509`, `1057-1058`). -/
@[nolint defsWithUnderscore]
def sampleRadiusBeta (ε L lam β η : ℝ) : ℝ :=
  ((β * (η - L * ε) - L * ε) * η) /
    (2 * lam * (2 * η + β * (η - L * ε) - L * ε))

/-- Definitional formula for `sampleRadiusBeta`. -/
theorem sampleRadiusBeta_def (ε L lam β η : ℝ) :
    sampleRadiusBeta ε L lam β η =
      ((β * (η - L * ε) - L * ε) * η) /
        (2 * lam * (2 * η + β * (η - L * ε) - L * ε)) := by
  rfl

/-- Feasibility covering half-radius $\varepsilon / (2 L_f)$ for 1-NN in Proposition 4
(`main.tex:509`). -/
@[nolint defsWithUnderscore]
def sampleRadiusFeas (ε L_f : ℝ) : ℝ :=
  ε / (2 * L_f)

/-- Definitional formula for `sampleRadiusFeas`. -/
theorem sampleRadiusFeas_def (ε L_f : ℝ) :
    sampleRadiusFeas ε L_f = ε / (2 * L_f) := by
  rfl

/-- Tightened feasibility covering half-radius for `nonparamPolicy` with `lam > L_J`. -/
@[nolint defsWithUnderscore]
def sampleRadiusFeasReg (ε L_f L_J lam : ℝ) : ℝ :=
  ((lam - L_J) / (lam + L_J)) * (ε / (2 * L_f))

/-- Definitional formula for `sampleRadiusFeasReg`. -/
theorem sampleRadiusFeasReg_def (ε L_f L_J lam : ℝ) :
    sampleRadiusFeasReg ε L_f L_J lam = ((lam - L_J) / (lam + L_J)) * (ε / (2 * L_f)) := by
  rfl

/-- Unregularized/1-NN Proposition 4 combined covering half-radius (`main.tex:509`). -/
@[nolint defsWithUnderscore]
def sampleRadius (ε L_f L lam β η : ℝ) : ℝ :=
  min (sampleRadiusBeta ε L lam β η) (sampleRadiusFeas ε L_f)

/-- Definitional formula for `sampleRadius`. -/
theorem sampleRadius_def (ε L_f L lam β η : ℝ) :
    sampleRadius ε L_f L lam β η =
      min (sampleRadiusBeta ε L lam β η) (sampleRadiusFeas ε L_f) := by
  rfl

/-- Repaired Proposition 4 combined covering half-radius for `nonparamPolicy`. -/
@[nolint defsWithUnderscore]
def sampleRadiusReg (ε L_f L_J L lam β η : ℝ) : ℝ :=
  min (sampleRadiusBeta ε L lam β η) (sampleRadiusFeasReg ε L_f L_J lam)

/-- Definitional formula for `sampleRadiusReg`. -/
theorem sampleRadiusReg_def (ε L_f L_J L lam β η : ℝ) :
    sampleRadiusReg ε L_f L_J L lam β η =
      min (sampleRadiusBeta ε L lam β η) (sampleRadiusFeasReg ε L_f L_J lam) := by
  rfl

/-- Positivity of `sampleRadiusBeta`. -/
theorem sampleRadiusBeta_pos {ε L lam β η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (hgap : 0 < β * (η - L * ε) - L * ε) :
    0 < sampleRadiusBeta ε L lam β η := by
  rw [sampleRadiusBeta_def]
  have hnum : 0 < (β * (η - L * ε) - L * ε) * η := mul_pos hgap hη
  have hden : 0 < 2 * lam * (2 * η + β * (η - L * ε) - L * ε) := by
    have h1 : 0 < 2 * η + β * (η - L * ε) - L * ε := by linarith
    positivity
  exact div_pos hnum hden

/-- Positivity of `sampleRadius`. -/
theorem sampleRadius_pos {ε L_f L lam β η : ℝ} (hε : 0 < ε) (hLf : 0 < L_f) (hlam : 0 < lam)
    (hη : 0 < η) (hgap : 0 < β * (η - L * ε) - L * ε) :
    0 < sampleRadius ε L_f L lam β η := by
  rw [sampleRadius_def]
  refine lt_min (sampleRadiusBeta_pos hlam hη hgap) ?_
  rw [sampleRadiusFeas_def]
  positivity

/-- Positivity of `sampleRadiusReg`. -/
theorem sampleRadiusReg_pos {ε L_f L_J L lam β η : ℝ} (hε : 0 < ε) (hLf : 0 < L_f)
    (hLJ : 0 < L_J) (hlam : L_J < lam) (hη : 0 < η) (hgap : 0 < β * (η - L * ε) - L * ε) :
    0 < sampleRadiusReg ε L_f L_J L lam β η := by
  have hlam_pos : 0 < lam := hLJ.trans hlam
  rw [sampleRadiusReg_def]
  refine lt_min (sampleRadiusBeta_pos hlam_pos hη hgap) ?_
  rw [sampleRadiusFeasReg_def]
  have hsub : 0 < lam - L_J := sub_pos.mpr hlam
  have hadd : 0 < lam + L_J := by linarith
  positivity

end Algorithm1SampleRadii

section DoublingAndSampleComplexity

private lemma real_exp_neg_pow (p : ℝ) (K : ℕ) :
    (Real.exp (-p)) ^ K = Real.exp (-((K : ℝ) * p)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- **Covering-doubling lemma (`main.tex:1079`, draft `eq:180` at `1115`)**: if `C` is an `r`-cover
of `X` and every point `c ∈ C` contains some dataset point `xD i` within its `r`-ball, then
`Set.range xD` is a `(2 * r)`-cover of `X` and every `x ∈ X` has `‖x - xD i‖ ≤ 2 * r` for some
`i`. -/
theorem isCover_two_mul_of_hit {E : Type*} [NormedAddCommGroup E] {X C : Set E} {r : ℝ}
    (hr : 0 ≤ r) (hcov : Metric.IsCover r.toNNReal X C) {K : ℕ} {xD : Fin K → E}
    (hhit : ∀ c ∈ C, ∃ i : Fin K, xD i ∈ Metric.closedBall c r) :
    Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range xD) ∧
      ∀ x ∈ X, ∃ i : Fin K, ‖x - xD i‖ ≤ 2 * r := by
  have hpt : ∀ x ∈ X, ∃ i : Fin K, ‖x - xD i‖ ≤ 2 * r := by
    intro x hx
    obtain ⟨c, hcC, hxc⟩ := hcov hx
    obtain ⟨i, hi⟩ := hhit c hcC
    have hx_c : ‖x - c‖ ≤ r := by
      have h1 : dist x c ≤ (r.toNNReal : ℝ) := by simpa [edist_dist] using hxc
      rw [Real.coe_toNNReal r hr, dist_eq_norm] at h1
      exact h1
    have hxi_c : ‖c - xD i‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hi
      exact hi
    refine ⟨i, ?_⟩
    calc
      ‖x - xD i‖ = ‖(x - c) + (c - xD i)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖c - xD i‖ := norm_add_le _ _
      _ ≤ r + r := add_le_add hx_c hxi_c
      _ = 2 * r := by ring
  refine ⟨fun x hx ↦ ?_, hpt⟩
  obtain ⟨i, hi⟩ := hpt x hx
  refine ⟨xD i, ⟨i, rfl⟩, ?_⟩
  change edist x (xD i) ≤ (Real.toNNReal (2 * r) : ℝ≥0∞)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (by rw [dist_eq_norm]; exact hi)

/-- Algebraic identity relating the conservative tolerance `β' = (β (η - Lε) - Lε) / η` and
`sampleRadiusBeta` (`eq:150`–`eq:160`, `main.tex:1046-1058`). -/
theorem sampleRadiusBeta_bridge {ε L lam β η : ℝ} (hLε : L * ε < η) (hlam : 0 < lam)
    (hη : 0 < η) (hgap : 0 < β * (η - L * ε) - L * ε) :
    let β' := (β * (η - L * ε) - L * ε) / η
    0 < β' ∧ (β' * η + L * ε) / (η - L * ε) = β ∧
      2 * sampleRadiusBeta ε L lam β η = (β' / ((2 + β') * lam)) * η := by
  intro β'
  have hηL : 0 < η - L * ε := sub_pos.mpr hLε
  have hβ' : 0 < β' := div_pos hgap hη
  have h2η : 2 * η + β * (η - L * ε) - L * ε ≠ 0 := by linarith
  have h2β' : 2 + β' ≠ 0 := by linarith
  refine ⟨hβ', ?_, ?_⟩
  · dsimp [β']
    field_simp [hη.ne', hηL.ne']
    ring
  · dsimp [β']
    rw [sampleRadiusBeta_def]
    field_simp [hη.ne', hlam.ne', h2η, h2β']
    ring

/-- Finite-sample covering tail bound via `Measure.pi` (`prop:sample-complexity`,
`main.tex:507-515`, `1061-1097`):
if `X` is compact and nonempty, `0 < r`, `μ` is a probability measure assigning at least
`p_min > 0` to every `r`-ball centered in `X`, and `M = (Metric.coveringNumber r.toNNReal X).toNat`,
then for any `δ > 0` and sample size `K ≥ Real.log (M / δ) / p_min`, an i.i.d. sample
`ω : Fin K → E` under `Measure.pi (fun _ ↦ μ)` produces a `(2 * r)`-cover of `X` with
probability at least `1 - δ`. -/
theorem prob_sample_cover_ge {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {X : Set E} (hX : IsCompact X) (hXne : X.Nonempty)
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {r p_min δ : ℝ}
    (hr : 0 < r) (hp_pos : 0 < p_min)
    (hball : ∀ c ∈ X, ENNReal.ofReal p_min ≤ μ (Metric.closedBall c r)) (hδ₀ : 0 < δ) {K : ℕ}
    (hK : Real.log (((Metric.coveringNumber r.toNNReal X).toNat : ℝ) / δ) / p_min ≤ K) :
    let μK : MeasureTheory.Measure (Fin K → E) := MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    ENNReal.ofReal (1 - δ) ≤
      μK {ω : Fin K → E | Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
        ∀ x ∈ X, ∃ i : Fin K, ‖x - ω i‖ ≤ 2 * r} := by
  intro μK
  have hr_ne0 : r.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hr)
  obtain ⟨C₀, hC₀_sub, hC₀_fin, hC₀_cov⟩ := Metric.exists_finite_isCover_of_isCompact hr_ne0 hX
  have hcov_lt_top : Metric.coveringNumber r.toNNReal X < ⊤ :=
    (hC₀_cov.coveringNumber_le_encard hC₀_sub).trans_lt hC₀_fin.encard_lt_top
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_lt_top.ne
  let C_fin : Finset E := hC_fin.toFinset
  have hC_fin_eq : (C_fin : Set E) = C := hC_fin.coe_toFinset
  let M : ℕ := (Metric.coveringNumber r.toNNReal X).toNat
  have hcard_eq : C_fin.card = M := by
    have henc : (C_fin.card : ℕ∞) = Metric.coveringNumber r.toNNReal X := by
      rw [← hC_card, ← hC_fin_eq, Set.encard_coe_eq_coe_finsetCard]
    have hnat := congrArg ENat.toNat henc
    simpa [M] using hnat
  have hM_pos : 0 < M := by
    rw [← hcard_eq, Finset.card_pos]
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hC_empty : C = ∅ := by simpa [← hC_fin_eq] using h_empty
    rw [hC_empty, Metric.isCover_empty_right] at hC_cov
    exact hXne.ne_empty hC_cov
  let badCell : E → Set (Fin K → E) := fun c ↦
    Set.pi Set.univ (fun _ : Fin K ↦ (Metric.closedBall c r)ᶜ)
  let bad : Set (Fin K → E) := ⋃ c ∈ C_fin, badCell c
  have hbad_meas : MeasurableSet bad := by
    refine Finset.measurableSet_biUnion C_fin fun c _ ↦ ?_
    exact MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet.compl
  have hcell_le : ∀ c ∈ C_fin,
      μK (badCell c) ≤ ENNReal.ofReal (Real.exp (-((K : ℝ) * p_min))) := by
    intro c hc
    have hcX : c ∈ X := hC_sub (by simpa [← hC_fin_eq] using hc)
    rw [MeasureTheory.Measure.pi_pi]
    have hcompl_meas : MeasurableSet (Metric.closedBall c r) :=
      Metric.isClosed_closedBall.measurableSet
    have h1 : μ (Metric.closedBall c r)ᶜ = 1 - μ (Metric.closedBall c r) :=
      MeasureTheory.prob_compl_eq_one_sub hcompl_meas
    have h2 : 1 - μ (Metric.closedBall c r) ≤ ENNReal.ofReal (1 - p_min) := by
      have hsub : 1 - μ (Metric.closedBall c r) ≤ ENNReal.ofReal 1 - ENNReal.ofReal p_min := by
        simpa [ENNReal.ofReal_one] using tsub_le_tsub_left (hball c hcX) 1
      rwa [← ENNReal.ofReal_sub 1 hp_pos.le] at hsub
    have h3 : ENNReal.ofReal (1 - p_min) ≤ ENNReal.ofReal (Real.exp (-p_min)) :=
      ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg p_min)
    have hsingle : μ (Metric.closedBall c r)ᶜ ≤ ENNReal.ofReal (Real.exp (-p_min)) :=
      h1.trans_le (h2.trans h3)
    have hprod : (∏ _ : Fin K, μ (Metric.closedBall c r)ᶜ) ≤
        ∏ _ : Fin K, ENNReal.ofReal (Real.exp (-p_min)) := by
      gcongr
    refine hprod.trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, real_exp_neg_pow]
  have hbad_le : μK bad ≤ ENNReal.ofReal δ := by
    have hunion : μK bad ≤ ∑ c ∈ C_fin, μK (badCell c) :=
      MeasureTheory.measure_biUnion_finset_le C_fin badCell
    have hsum : (∑ c ∈ C_fin, μK (badCell c)) ≤
        ∑ _c ∈ C_fin, ENNReal.ofReal (Real.exp (-((K : ℝ) * p_min))) :=
      Finset.sum_le_sum fun c hc ↦ hcell_le c hc
    have hconst : (∑ _c ∈ C_fin, ENNReal.ofReal (Real.exp (-((K : ℝ) * p_min)))) =
        ENNReal.ofReal ((M : ℝ) * Real.exp (-((K : ℝ) * p_min))) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      simp
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hlog : Real.log ((M : ℝ) / δ) ≤ (K : ℝ) * p_min := (div_le_iff₀ hp_pos).mp hK
    have hexp_le : Real.exp (-((K : ℝ) * p_min)) ≤ δ / M := by
      calc
        Real.exp (-((K : ℝ) * p_min)) ≤ Real.exp (-Real.log ((M : ℝ) / δ)) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog)
        _ = (Real.exp (Real.log ((M : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = ((M : ℝ) / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_real hδ₀)]
        _ = δ / M := inv_div _ _
    have hdelta_le : (M : ℝ) * Real.exp (-((K : ℝ) * p_min)) ≤ δ := by
      calc
        (M : ℝ) * Real.exp (-((K : ℝ) * p_min)) ≤ (M : ℝ) * (δ / M) :=
          mul_le_mul_of_nonneg_left hexp_le hM_real.le
        _ = δ := mul_div_cancel₀ δ hM_real.ne'
    exact hunion.trans (hsum.trans (hconst ▸ ENNReal.ofReal_le_ofReal hdelta_le))
  have hgood_sub : badᶜ ⊆ {ω : Fin K → E |
      Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
        ∀ x ∈ X, ∃ i : Fin K, ‖x - ω i‖ ≤ 2 * r} := by
    intro ω hω
    have hhit : ∀ c ∈ C, ∃ i : Fin K, ω i ∈ Metric.closedBall c r := by
      intro c hc
      have hnc : ω ∉ badCell c := by
        intro hc_mem
        apply hω
        refine Set.mem_biUnion (by simpa [← hC_fin_eq] using hc) hc_mem
      dsimp [badCell] at hnc
      rw [Set.mem_pi] at hnc
      push Not at hnc
      obtain ⟨i, _, hi⟩ := hnc
      exact ⟨i, by simpa using hi⟩
    exact isCover_two_mul_of_hit hr.le hC_cov hhit
  have hcompl_ge : ENNReal.ofReal (1 - δ) ≤ μK badᶜ := by
    calc
      ENNReal.ofReal (1 - δ) = ENNReal.ofReal 1 - ENNReal.ofReal δ := ENNReal.ofReal_sub 1 hδ₀.le
      _ = 1 - ENNReal.ofReal δ := by rw [ENNReal.ofReal_one]
      _ ≤ 1 - μK bad := tsub_le_tsub_left hbad_le 1
      _ = μK badᶜ := (MeasureTheory.prob_compl_eq_one_sub hbad_meas).symm
  exact hcompl_ge.trans (MeasureTheory.measure_mono hgood_sub)

private lemma sample_complexity_bigO_bound {M : ℕ} {c₀ p_min δ : ℝ} (hM : 2 ≤ M) (hc₀ : 0 < c₀)
    (hp : c₀ / M ≤ p_min) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    Real.log ((M : ℝ) / δ) / p_min ≤
      (2 / (c₀ * Real.log 2)) * (M : ℝ) * Real.log (M : ℝ) * Real.log (1 / δ) := by
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlM : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log zero_lt_two hM_real
  have hlδ : Real.log 2 ≤ Real.log (1 / δ) := by
    refine Real.log_le_log zero_lt_two ?_
    rw [le_div_iff₀ hδ₀]
    linarith
  have hlM_pos : 0 < Real.log (M : ℝ) := hl2_pos.trans_le hlM
  have hlδ_pos : 0 < Real.log (1 / δ) := hl2_pos.trans_le hlδ
  have hlog_sum : Real.log ((M : ℝ) / δ) = Real.log (M : ℝ) + Real.log (1 / δ) := by
    rw [div_eq_mul_inv, Real.log_mul hM_pos.ne' (inv_ne_zero hδ₀.ne'), ← one_div]
  have hsum_le : Real.log (M : ℝ) + Real.log (1 / δ) ≤
      (2 / Real.log 2) * Real.log (M : ℝ) * Real.log (1 / δ) := by
    have hmul1 : Real.log (M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_left hlδ hlM_pos.le
    have hmul2 : Real.log 2 * Real.log (1 / δ) ≤ Real.log (M : ℝ) * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_right hlM hlδ_pos.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2_pos]
    linarith
  have hdiv1 : Real.log ((M : ℝ) / δ) / p_min ≤ Real.log ((M : ℝ) / δ) / (c₀ / M) := by
    have hlog_nn : 0 ≤ Real.log ((M : ℝ) / δ) := by
      rw [hlog_sum]
      exact add_nonneg hlM_pos.le hlδ_pos.le
    exact div_le_div_of_nonneg_left hlog_nn (div_pos hc₀ hM_pos) hp
  refine hdiv1.trans ?_
  rw [hlog_sum, div_div_eq_mul_div]
  have hstep : (Real.log (M : ℝ) + Real.log (1 / δ)) * M / c₀ ≤
      ((2 / Real.log 2) * Real.log (M : ℝ) * Real.log (1 / δ)) * M / c₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le hM_pos.le) hc₀.le
  refine hstep.trans_eq ?_
  ring

/-- Explicit ball-measure lower bound on a symmetric hypercube `X = Set.Icc (-H) H` in
`Fin n → ℝ`: for every center `c ∈ X` and `0 < r ≤ H`, the conditional Lebesgue measure
`ProbabilityTheory.cond MeasureTheory.volume X (Metric.closedBall c r)` is at least
`ENNReal.ofReal ((r / (2 * H)) ^ n)`. -/
theorem hypercube_cond_volume_closedBall_ge {n : ℕ} {H r : ℝ} (hH : 0 < H) (hr₀ : 0 < r)
    (hrH : r ≤ H) {c : Fin n → ℝ}
    (hc : c ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) :
    ENNReal.ofReal ((r / (2 * H)) ^ n) ≤
      ProbabilityTheory.cond (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) (Metric.closedBall c r) := by
  let X : Set (Fin n → ℝ) := Set.Icc (fun _ ↦ -H) (fun _ ↦ H)
  let a : Fin n → ℝ := fun i ↦ max (-H) (c i - r)
  let b : Fin n → ℝ := fun i ↦ min H (c i + r)
  have hX_meas : MeasurableSet X := measurableSet_Icc
  have hsub_X : Set.Icc a b ⊆ X := by
    intro y hy
    exact ⟨fun i ↦ (le_max_left _ _).trans (hy.1 i), fun i ↦ (hy.2 i).trans (min_le_left _ _)⟩
  have hsub_ball : Set.Icc a b ⊆ Metric.closedBall c r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr₀.le]
    intro i
    have h1 : c i - r ≤ y i := (le_max_right _ _).trans (hy.1 i)
    have h2 : y i ≤ c i + r := (hy.2 i).trans (min_le_right _ _)
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hlen : ∀ i : Fin n, r ≤ b i - a i := by
    intro i
    have hci : -H ≤ c i ∧ c i ≤ H := ⟨hc.1 i, hc.2 i⟩
    rcases le_total 0 (c i) with hci₀ | hci₀
    · have ha : a i = c i - r := max_eq_right (by linarith)
      have hb : c i ≤ b i := le_min hci.2 (by linarith)
      rw [ha]
      linarith
    · have hb : b i = c i + r := min_eq_right (by linarith)
      have ha : a i ≤ c i := max_le hci.1 (by linarith)
      rw [hb]
      linarith
  have hvol_ab : ENNReal.ofReal (r ^ n) ≤ MeasureTheory.volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi]
    have hprod : (∏ _i : Fin n, ENNReal.ofReal r) ≤ ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
      gcongr with i _
      exact hlen i
    refine le_trans ?_ hprod
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hr₀.le]
  have hvol_X : MeasureTheory.volume X = ENNReal.ofReal ((2 * H) ^ n) := by
    dsimp [X]
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, show H + H = 2 * H by ring, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * H)]
  rw [ProbabilityTheory.cond_apply hX_meas]
  have hmono : MeasureTheory.volume (Set.Icc a b) ≤
      MeasureTheory.volume (X ∩ Metric.closedBall c r) :=
    MeasureTheory.measure_mono (Set.subset_inter hsub_X hsub_ball)
  have hdiv : (MeasureTheory.volume X)⁻¹ * ENNReal.ofReal (r ^ n) ≤
      (MeasureTheory.volume X)⁻¹ * MeasureTheory.volume (X ∩ Metric.closedBall c r) := by
    gcongr
    exact hvol_ab.trans hmono
  refine le_trans ?_ hdiv
  rw [hvol_X, div_pow, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 * H) ^ n),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * H) ^ n)⁻¹), inv_mul_eq_div]

/-- Lower bound comparing the uniform hypercube ball-measure `(r / (2 * H)) ^ n` to
`c₀ / M = (1 / 2 ^ n) / (coveringNumber r.toNNReal X).toNat`: by volume covering,
`(2 * H) ^ n ≤ M * (2 * r) ^ n`, so `(1 / 2 ^ n) / M ≤ (r / (2 * H)) ^ n` (`prop:sample-complexity`,
`main.tex:1082`). -/
theorem hypercube_inv_coveringNumber_le_ball_prob {n : ℕ} {H r : ℝ} (hH : 0 < H) (hr₀ : 0 < r) :
    let X : Set (Fin n → ℝ) := Set.Icc (fun _ ↦ -H) (fun _ ↦ H)
    let M : ℕ := (Metric.coveringNumber r.toNNReal X).toNat
    1 ≤ M ∧ (1 / (2 : ℝ) ^ n) / (M : ℝ) ≤ (r / (2 * H)) ^ n := by
  intro X M
  have hX_pi : X = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-H) H) := by
    ext x
    simp [X]
  have hX_compact : IsCompact X := by
    rw [hX_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hX_ne : X.Nonempty := ⟨0, ⟨fun _ ↦ by simp [hH.le], fun _ ↦ hH.le⟩⟩
  have hr_ne0 : r.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hr₀)
  obtain ⟨C₀, hC₀_sub, hC₀_fin, hC₀_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr_ne0 hX_compact
  have hcov_lt_top : Metric.coveringNumber r.toNNReal X < ⊤ :=
    (hC₀_cov.coveringNumber_le_encard hC₀_sub).trans_lt hC₀_fin.encard_lt_top
  obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_lt_top.ne
  let C_fin : Finset (Fin n → ℝ) := hC_fin.toFinset
  have hC_fin_eq : (C_fin : Set (Fin n → ℝ)) = C := hC_fin.coe_toFinset
  have hcard_eq : C_fin.card = M := by
    have henc : (C_fin.card : ℕ∞) = Metric.coveringNumber r.toNNReal X := by
      rw [← hC_card, ← hC_fin_eq, Set.encard_coe_eq_coe_finsetCard]
    have hnat := congrArg ENat.toNat henc
    simpa [M] using hnat
  have hM_pos : 1 ≤ M := by
    rw [← hcard_eq, Nat.succ_le_iff, Finset.card_pos]
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hC_empty : C = ∅ := by simpa [← hC_fin_eq] using h_empty
    rw [hC_empty, Metric.isCover_empty_right] at hC_cov
    exact hX_ne.ne_empty hC_cov
  have hball_vol : ∀ y : Fin n → ℝ,
      MeasureTheory.volume (Metric.closedBall y r) = ENNReal.ofReal ((2 * r) ^ n) := by
    intro y
    have hcb : Metric.closedBall y r = Set.Icc (fun i ↦ y i - r) (fun i ↦ y i + r) := by
      ext z
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr₀.le, Set.mem_Icc]
      simp only [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
      constructor
      · intro h
        exact ⟨fun i ↦ by linarith [(h i).2], fun i ↦ by linarith [(h i).1]⟩
      · intro ⟨h1, h2⟩ i
        exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
    have heq : ∀ i : Fin n, (y i + r) - (y i - r) = 2 * r := fun _ ↦ by ring
    rw [hcb, Real.volume_Icc_pi]
    simp only [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
  have hX_sub : X ⊆ ⋃ y ∈ C_fin, Metric.closedBall y r := by
    intro x hx
    obtain ⟨y, hyC, hxy⟩ := hC_cov hx
    refine Set.mem_iUnion₂.mpr ⟨y, by simpa [← hC_fin_eq] using hyC, ?_⟩
    have h1 : dist x y ≤ (r.toNNReal : ℝ) := by simpa [edist_dist] using hxy
    rwa [Real.coe_toNNReal r hr₀.le, ← Metric.mem_closedBall] at h1
  have hvol_X : MeasureTheory.volume X = ENNReal.ofReal ((2 * H) ^ n) := by
    dsimp [X]
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, show H + H = 2 * H by ring, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * H)]
  have hvol_le : ENNReal.ofReal ((2 * H) ^ n) ≤ ENNReal.ofReal ((M : ℝ) * (2 * r) ^ n) := by
    calc
      ENNReal.ofReal ((2 * H) ^ n) = MeasureTheory.volume X := hvol_X.symm
      _ ≤ MeasureTheory.volume (⋃ y ∈ C_fin, Metric.closedBall y r) :=
          MeasureTheory.measure_mono hX_sub
      _ ≤ ∑ y ∈ C_fin, MeasureTheory.volume (Metric.closedBall y r) :=
          MeasureTheory.measure_biUnion_finset_le C_fin _
      _ = ∑ _y ∈ C_fin, ENNReal.ofReal ((2 * r) ^ n) := by
          refine Finset.sum_congr rfl fun y _ ↦ hball_vol y
      _ = ENNReal.ofReal ((M : ℝ) * (2 * r) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, ENNReal.ofReal_mul (Nat.cast_nonneg M)]
          simp
  have hreal_le : (2 * H) ^ n ≤ (M : ℝ) * (2 * r) ^ n :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (M : ℝ) * (2 * r) ^ n)).mp hvol_le
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hr_sub : (1 / (2 : ℝ) ^ n) / (M : ℝ) ≤ (r / (2 * H)) ^ n := by
    rw [div_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity : 0 < (2 * H) ^ n)]
    calc
      1 * (2 * H) ^ n = (2 * H) ^ n := one_mul _
      _ ≤ (M : ℝ) * (2 * r) ^ n := hreal_le
      _ = (M : ℝ) * ((2 : ℝ) ^ n * r ^ n) := by rw [mul_pow]
      _ = r ^ n * ((2 : ℝ) ^ n * (M : ℝ)) := by ring
  exact ⟨hM_pos, hr_sub⟩

/-- **Algorithm 1 trajectory-rollout dataset (`alg:1`, `main.tex:465-480`)**:
given `K` sampled initial states `ω : Fin K → E`, rolls out each initial state `ω i` for
`0 ≤ t ≤ T` steps under `(f, u_opt)` and flattens all `K * (T + 1)` visited states via
`finProdFinEquiv.symm`. -/
@[nolint defsWithUnderscore]
def alg1RolloutStates {E U : Type*} (f : E → U → E) (u_opt : E → U) (T : ℕ) {K : ℕ}
    (ω : Fin K → E) : Fin (K * (T + 1)) → E :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    policyRollout f u_opt (ω p.1) p.2.1

/-- Definitional formula for `alg1RolloutStates`. -/
theorem alg1RolloutStates_def {E U : Type*} (f : E → U → E) (u_opt : E → U) (T : ℕ) {K : ℕ}
    (ω : Fin K → E) (idx : Fin (K * (T + 1))) :
    alg1RolloutStates f u_opt T ω idx =
      policyRollout f u_opt (ω (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2.1 := by
  rfl

/-- Nonparametric lookup policy built directly on the Algorithm 1 rollout dataset
`alg1RolloutStates f u_opt T ω` (`alg:1`, `def:npp`, `main.tex:285-289`, `465-480`). -/
@[nolint defsWithUnderscore]
def alg1RolloutPolicy {E U : Type*} [SeminormedAddCommGroup E] (f : E → U → E) (u_opt : E → U)
    (J_ε : E → ℝ) (lam : ℝ) (T : ℕ) {K : ℕ} [NeZero K] (ω : Fin K → E) : E → U :=
  have : NeZero (K * (T + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne K) (Nat.succ_ne_zero T)⟩
  nonparamPolicy (alg1RolloutStates f u_opt T ω)
    (fun idx ↦ u_opt (alg1RolloutStates f u_opt T ω idx))
    (fun idx ↦ J_ε (alg1RolloutStates f u_opt T ω idx)) lam

/-- Definitional unfolding of `alg1RolloutPolicy` in terms of `nonparamPolicy` and
`alg1RolloutStates`. -/
theorem alg1RolloutPolicy_def {E U : Type*} [SeminormedAddCommGroup E] (f : E → U → E)
    (u_opt : E → U) (J_ε : E → ℝ) (lam : ℝ) (T : ℕ) {K : ℕ} [NeZero K] (ω : Fin K → E) :
    have : NeZero (K * (T + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne K) (Nat.succ_ne_zero T)⟩
    alg1RolloutPolicy f u_opt J_ε lam T ω =
      nonparamPolicy (alg1RolloutStates f u_opt T ω)
        (fun idx ↦ u_opt (alg1RolloutStates f u_opt T ω idx))
        (fun idx ↦ J_ε (alg1RolloutStates f u_opt T ω idx)) lam := by
  rfl

/-- Every initial sample `ω i` belongs to `Set.range (alg1RolloutStates f u_opt T ω)` (at step
`t = 0`), and when `(f, u_opt)` is one-step feasible on `X` and stabilizes within `T` steps,
`alg1RolloutStates f u_opt T ω` lies in `X` and is trajectory-closed. -/
theorem alg1RolloutStates_closed {E U : Type*} {f : E → U → E} {X : Set E} {U_set : Set U}
    {u_opt : E → U} (hfeas : ∀ x ∈ X, IsOneStepFeasible f X U_set x (u_opt x)) {T K : ℕ}
    (hclose : ∀ x ∈ X, ∃ s ≤ T, policyRollout f u_opt x (T + 1) = policyRollout f u_opt x s)
    {ω : Fin K → E} (hω : ∀ i : Fin K, ω i ∈ X) :
    Set.range ω ⊆ Set.range (alg1RolloutStates f u_opt T ω) ∧
      (∀ idx : Fin (K * (T + 1)), alg1RolloutStates f u_opt T ω idx ∈ X) ∧
      (∀ idx : Fin (K * (T + 1)), ∃ j : Fin (K * (T + 1)),
        alg1RolloutStates f u_opt T ω j =
          f (alg1RolloutStates f u_opt T ω idx) (u_opt (alg1RolloutStates f u_opt T ω idx))) := by
  have hrec : IsRecursivelyFeasible f X U_set u_opt := isRecursivelyFeasible_iff.mpr hfeas
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨finProdFinEquiv (i, ⟨0, Nat.succ_pos T⟩), ?_⟩
    simp [alg1RolloutStates]
  · intro idx
    exact (hrec.policyRollout_mem (hω _) _).1
  · intro idx
    set p := finProdFinEquiv.symm idx
    by_cases hlt : p.2.1 < T
    · refine ⟨finProdFinEquiv (p.1, ⟨p.2.1 + 1, Nat.succ_lt_succ hlt⟩), ?_⟩
      simp [alg1RolloutStates, p, policyRollout_succ]
    · have heqT : p.2.1 = T := by omega
      obtain ⟨s, hsT, hloop⟩ := hclose (ω p.1) (hω p.1)
      refine ⟨finProdFinEquiv (p.1, ⟨s, Nat.lt_succ_of_le hsT⟩), ?_⟩
      simp only [alg1RolloutStates, finProdFinEquiv.symm_apply_apply]
      rw [← hloop, policyRollout_succ, heqT]

private lemma ae_all_mem_of_compl_null {E : Type*} [MeasurableSpace E] {X : Set E}
    (hX_meas : MeasurableSet X) {μ : MeasureTheory.Measure E}
    [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Xᶜ = 0) (K : ℕ) :
    (MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)) {ω : Fin K → E | ∀ i : Fin K, ω i ∈ X}ᶜ = 0 := by
  let μK : MeasureTheory.Measure (Fin K → E) := MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
  have hpi_eq : {ω : Fin K → E | ∀ i : Fin K, ω i ∈ X} = Set.univ.pi (fun _ : Fin K ↦ X) := by
    ext ω
    simp
  have hmeas_pi : MeasurableSet (Set.univ.pi (fun _ : Fin K ↦ X)) :=
    MeasurableSet.univ_pi fun _ ↦ hX_meas
  have hprob1 : μ X = 1 := by
    have h1 := MeasureTheory.prob_compl_eq_one_sub hX_meas (μ := μ)
    rw [hsupp] at h1
    exact le_antisymm (MeasureTheory.prob_le_one) (tsub_eq_zero_iff_le.mp h1.symm)
  have hpi_one : μK (Set.univ.pi (fun _ : Fin K ↦ X)) = 1 := by
    dsimp [μK]
    rw [MeasureTheory.Measure.pi_pi]
    simp [hprob1]
  rw [hpi_eq, MeasureTheory.prob_compl_eq_one_sub hmeas_pi, hpi_one, tsub_self]

/-- **Combined end-to-end Proposition 4 (`prop:sample-complexity`, `main.tex:507-515`,
trajectory-closed dataset extension form)**:
on compact nonempty `X` with `μ Xᶜ = 0`, at the tightened radius
`r = sampleRadiusReg ε L_f L_J L lam β η` with `K ≥ Real.log (M / δ) / p_min`, with `Measure.pi`
probability at least `1 - δ`, an i.i.d. initial sample `ω : Fin K → E` lies in `X`, forms a
`(2 * r)`-cover of `X`, and guarantees that **every** finite trajectory-closed dataset
`xD : Fin M_D → E` in `X` containing `Set.range ω` yields a `nonparamPolicy` that is recursively
feasible for Problem (1) and achieves original relative optimality gap at most `β`. -/
theorem algorithm1_sample_complexity {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} {U_set : Set U}
    (hX : IsCompact X) (hXne : X.Nonempty) {ε L_f L_u L_J L_c L lam β η : ℝ}
    {J_ε J_0 : E → ℝ} (hε : 0 < ε) (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) (hη : 0 < η)
    (hgap : 0 < β * (η - L * ε) - L * ε) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    (u_opt : E → U) (htraj_opt : ∀ x ∈ X, IsOneStepFeasibleConservative f X U_set ε x (u_opt x) ∧
      J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Xᶜ = 0)
    {p_min δ : ℝ} (hp_pos : 0 < p_min)
    (hball : ∀ y ∈ X,
      ENNReal.ofReal p_min ≤ μ (Metric.closedBall y (sampleRadiusReg ε L_f L_J L lam β η)))
    (hδ₀ : 0 < δ) {K : ℕ}
    (hK : Real.log (((Metric.coveringNumber
      (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) / δ) / p_min ≤ K) :
    let r := sampleRadiusReg ε L_f L_J L lam β η
    let μK : MeasureTheory.Measure (Fin K → E) := MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    ENNReal.ofReal (1 - δ) ≤ μK {ω : Fin K → E |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
      ∀ {M_D : ℕ} [NeZero M_D] (xD : Fin M_D → E),
        Set.range ω ⊆ Set.range xD →
        (∀ idx : Fin M_D, xD idx ∈ X) →
        (∀ idx : Fin M_D, ∃ j : Fin M_D, xD j = f (xD idx) (u_opt (xD idx))) →
        IsRecursivelyFeasible f X U_set
          (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) ∧
          sSup ((fun x ↦ (policyCost f c γ
            (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) x - J_0 x) / (J_0 x + η)) '' X) ≤
            β} := by
  intro r μK
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hr_pos : 0 < r := sampleRadiusReg_pos hε hLf hLJ_pos hlam_lt hη hgap
  have hprob := prob_sample_cover_ge hX hXne hr_pos hp_pos hball hδ₀ hK
  let covSet : Set (Fin K → E) := {ω : Fin K → E |
    Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
      ∀ x ∈ X, ∃ i : Fin K, ‖x - ω i‖ ≤ 2 * r}
  let inXSet : Set (Fin K → E) := {ω : Fin K → E | ∀ i : Fin K, ω i ∈ X}
  have hinX_null : μK inXSetᶜ = 0 :=
    ae_all_mem_of_compl_null hX.isClosed.measurableSet hsupp K
  have hinter_le : μK covSet ≤ μK (covSet ∩ inXSet) := by
    have hsub_u : covSet ⊆ (covSet ∩ inXSet) ∪ inXSetᶜ := fun ω hω ↦
      by_cases (fun h : ω ∈ inXSet ↦ Or.inl ⟨hω, h⟩) Or.inr
    calc
      μK covSet ≤ μK ((covSet ∩ inXSet) ∪ inXSetᶜ) := MeasureTheory.measure_mono hsub_u
      _ ≤ μK (covSet ∩ inXSet) + μK inXSetᶜ := MeasureTheory.measure_union_le _ _
      _ = μK (covSet ∩ inXSet) := by rw [hinX_null, add_zero]
  have hprob' : ENNReal.ofReal (1 - δ) ≤ μK (covSet ∩ inXSet) := by
    have hp : ENNReal.ofReal (1 - δ) ≤ μK covSet := hprob
    exact hp.trans hinter_le
  refine hprob'.trans (MeasureTheory.measure_mono ?_)
  rintro ω ⟨⟨hcov, hpt⟩, hωX⟩
  refine ⟨hωX, hcov, ?_⟩
  intro M_D _ xD hsub hxD htrajD
  let uD := u_opt ∘ xD
  let jD := J_ε ∘ xD
  let π := nonparamPolicy xD uD jD lam
  have hcons : ∀ idx : Fin M_D, IsOneStepFeasibleConservative f X U_set ε (xD idx) (uD idx) :=
    fun idx ↦ (htraj_opt (xD idx) (hxD idx)).1
  have hdata : IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD := by
    rw [isDatasetConsistent_iff]
    intro idx
    have hti := htraj_opt (xD idx) (hxD idx)
    have hci := isOneStepFeasibleConservative_iff.mp hti.1
    exact ⟨hci.1, hci.2.1, hci.2.2, rfl, hti.2⟩
  have hcov_xD : Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range xD) :=
    fun x hx ↦ let ⟨y, hy, hxy⟩ := hcov hx; ⟨y, hsub hy, hxy⟩
  have hcov_feas : Metric.IsCover
      (Real.toNNReal (((lam - L_J) / (lam + L_J)) * (ε / L_f))) X (Set.range xD) := by
    refine hcov_xD.mono_radius (Real.toNNReal_le_toNNReal ?_)
    have hle : r ≤ sampleRadiusFeasReg ε L_f L_J lam := min_le_right _ _
    have heq : ((lam - L_J) / (lam + L_J)) * (ε / L_f) =
        2 * sampleRadiusFeasReg ε L_f L_J lam := by
      rw [sampleRadiusFeasReg_def]
      ring
    rw [heq]
    linarith
  have hrec : IsRecursivelyFeasible f X U_set π :=
    recursivelyFeasible_nonparamPolicy_of_cover hX hε.le hlip hLf hJ hlam_lt hcons
      (fun _ ↦ rfl) hcov_feas
  have hlam_pos : 0 < lam := hLJ_pos.trans hlam_lt
  obtain ⟨hβ'_pos, hβ'_eq, hr_eq⟩ := sampleRadiusBeta_bridge hLε hlam_pos hη hgap
  let β' := (β * (η - L * ε) - L * ε) / η
  have hj_nn : ∀ idx : Fin M_D, 0 ≤ jD idx := fun idx ↦ hJ_nn (xD idx) (hxD idx)
  have hcov_perf : ∀ x ∈ X, ∃ idx : Fin M_D,
      ‖x - xD idx‖ ≤ (β' / ((2 + β') * lam)) * (jD idx + η) := by
    intro x hx
    obtain ⟨i, hi⟩ := hpt x hx
    obtain ⟨idx, hidx_eq⟩ := hsub ⟨i, rfl⟩
    refine ⟨idx, ?_⟩
    rw [hidx_eq]
    refine hi.trans ?_
    have hr_le : 2 * r ≤ 2 * sampleRadiusBeta ε L lam β η :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
    have hr_mul : (β' / ((2 + β') * lam)) * η ≤ (β' / ((2 + β') * lam)) * (jD idx + η) := by
      have hpos : 0 ≤ β' / ((2 + β') * lam) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith [hj_nn idx]) hpos
    exact (hr_le.trans_eq hr_eq).trans hr_mul
  have hperf := performance_guarantees_nonparamPolicy hγ₀ hXne hε.le hc_nn hlip hγLf hJ hLc_nn
    hc_lip hLc_le hJ_nn hdata htrajD hrec hlam_opt hβ'_pos hη hcov_perf hpert hLε
  refine ⟨hrec, ?_⟩
  have horig := hperf.2.2.2
  rwa [hβ'_eq] at horig

/-- **Implication-free Algorithm 1 rollout PAC guarantee (`alg:1`, `prop:sample-complexity`,
`main.tex:465-480`, `507-515`)**:
when optimal conservative rollouts close within `T` steps (`∀ x ∈ X, ∃ s ≤ T, policyRollout ...`),
the explicit Algorithm 1 rollout policy `alg1RolloutPolicy f u_opt J_ε lam T ω` satisfies recursive
feasibility and `β`-optimality unconditionally (as a pure conjunction event with zero implication
arrows) with `Measure.pi` probability at least `1 - δ`. -/
theorem algorithm1_rollout_sample_complexity {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} {U_set : Set U}
    (hX : IsCompact X) (hXne : X.Nonempty) {ε L_f L_u L_J L_c L lam β η : ℝ}
    {J_ε J_0 : E → ℝ} (hε : 0 < ε) (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) (hη : 0 < η)
    (hgap : 0 < β * (η - L * ε) - L * ε) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    (u_opt : E → U) (htraj_opt : ∀ x ∈ X, IsOneStepFeasibleConservative f X U_set ε x (u_opt x) ∧
      J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {T : ℕ} (hclose : ∀ x ∈ X, ∃ s ≤ T, policyRollout f u_opt x (T + 1) = policyRollout f u_opt x s)
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Xᶜ = 0)
    {p_min δ : ℝ} (hp_pos : 0 < p_min)
    (hball : ∀ y ∈ X,
      ENNReal.ofReal p_min ≤ μ (Metric.closedBall y (sampleRadiusReg ε L_f L_J L lam β η)))
    (hδ₀ : 0 < δ) {K : ℕ} [NeZero K]
    (hK : Real.log (((Metric.coveringNumber
      (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) / δ) / p_min ≤ K) :
    let r := sampleRadiusReg ε L_f L_J L lam β η
    let μK : MeasureTheory.Measure (Fin K → E) := MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    ENNReal.ofReal (1 - δ) ≤ μK {ω : Fin K → E |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
      IsRecursivelyFeasible f X U_set (alg1RolloutPolicy f u_opt J_ε lam T ω) ∧
      sSup ((fun x ↦
        (policyCost f c γ (alg1RolloutPolicy f u_opt J_ε lam T ω) x - J_0 x) / (J_0 x + η)) ''
          X) ≤ β} := by
  intro r μK
  have : NeZero (K * (T + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne K) (Nat.succ_ne_zero T)⟩
  have hbase := algorithm1_sample_complexity hγ₀ hX hXne hε hc_nn hlip hLf hγLf hJ hLc_nn hc_lip
    hLc_le hlam_lt hlam_opt hpert hLε hη hgap hJ_nn u_opt htraj_opt hsupp hp_pos hball hδ₀ hK
  have hfeas1 : ∀ x ∈ X, IsOneStepFeasible f X U_set x (u_opt x) := fun x hx ↦
    let hc := isOneStepFeasibleConservative_iff.mp (htraj_opt x hx).1
    isOneStepFeasible_iff.mpr ⟨hc.1, hc.2.1, erodedSet_subset X hε.le hc.2.2⟩
  refine hbase.trans (MeasureTheory.measure_mono ?_)
  rintro ω ⟨hωX, hcov, hall⟩
  obtain ⟨hsub, hxD, htrajD⟩ := alg1RolloutStates_closed hfeas1 hclose hωX
  obtain ⟨hrec, hgap_ω⟩ := hall (alg1RolloutStates f u_opt T ω) hsub hxD htrajD
  exact ⟨hωX, hcov, hrec, hgap_ω⟩

/-- **General-domain Proposition 4 explicit $O(M \log M \log(1/\delta))$ rate
(`prop:sample-complexity`, `main.tex:507-515`, `1082`)**:
for any compact nonempty domain `X` and probability measure `μ` supported on `X` (`μ Xᶜ = 0`)
whose `r`-balls satisfy the proportional mass lower bound `c₀ / M ≤ μ (Metric.closedBall y r)`
(`c₀ > 0`, `M = (Metric.coveringNumber r.toNNReal X).toNat ≥ 2`) and `0 < δ ≤ 1 / 2`, any sample
budget `K ≥ (2 / (c₀ * Real.log 2)) * M * Real.log M * Real.log (1 / δ)` suffices with
probability at least `1 - δ` for every finite trajectory-closed dataset `xD` in `X` extending
`Set.range ω`. -/
theorem algorithm1_sample_complexity_bigO {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} {U_set : Set U}
    (hX : IsCompact X) (hXne : X.Nonempty) {ε L_f L_u L_J L_c L lam β η : ℝ}
    {J_ε J_0 : E → ℝ} (hε : 0 < ε) (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) (hη : 0 < η)
    (hgap : 0 < β * (η - L * ε) - L * ε) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    (u_opt : E → U) (htraj_opt : ∀ x ∈ X, IsOneStepFeasibleConservative f X U_set ε x (u_opt x) ∧
      J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Xᶜ = 0)
    {c₀ δ : ℝ} (hc₀ : 0 < c₀)
    (hball : ∀ y ∈ X,
      ENNReal.ofReal (c₀ / ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ)) ≤
        μ (Metric.closedBall y (sampleRadiusReg ε L_f L_J L lam β η)))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hM2 : 2 ≤ (Metric.coveringNumber
      (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat)
    {K : ℕ}
    (hK : (2 / (c₀ * Real.log 2)) *
      ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) *
      Real.log ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) *
      Real.log (1 / δ) ≤ K) :
    ENNReal.ofReal (1 - δ) ≤ MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ) {ω : Fin K → E |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * sampleRadiusReg ε L_f L_J L lam β η)) X (Set.range ω) ∧
      ∀ {M_D : ℕ} [NeZero M_D] (xD : Fin M_D → E),
        Set.range ω ⊆ Set.range xD →
        (∀ idx : Fin M_D, xD idx ∈ X) →
        (∀ idx : Fin M_D, ∃ j : Fin M_D, xD j = f (xD idx) (u_opt (xD idx))) →
        IsRecursivelyFeasible f X U_set
          (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) ∧
          sSup ((fun x ↦ (policyCost f c γ
            (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) x - J_0 x) / (J_0 x + η)) '' X) ≤
            β} := by
  let M : ℕ := (Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM2
  have hp_pos : 0 < c₀ / (M : ℝ) := div_pos hc₀ (Nat.cast_pos.mpr hM_pos)
  have hbigO := sample_complexity_bigO_bound hM2 hc₀ (le_refl (c₀ / (M : ℝ))) hδ₀ hδ₁
  exact algorithm1_sample_complexity hγ₀ hX hXne hε hc_nn hlip hLf hγLf hJ hLc_nn hc_lip
    hLc_le hlam_lt hlam_opt hpert hLε hη hgap hJ_nn u_opt htraj_opt hsupp hp_pos hball hδ₀
    (hbigO.trans hK)

/-- **General-domain implication-free Algorithm 1 rollout explicit
$O(M \log M \log(1/\delta))$ PAC guarantee (`alg:1`, `prop:sample-complexity`,
`main.tex:465-480`, `507-515`, `1082`)**. -/
theorem algorithm1_rollout_sample_complexity_bigO {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup U]
    {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) {X : Set E} {U_set : Set U}
    (hX : IsCompact X) (hXne : X.Nonempty) {ε L_f L_u L_J L_c L lam β η : ℝ}
    {J_ε J_0 : E → ℝ} (hε : 0 < ε) (hc_nn : ∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε X L_J) (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 X ε L) (hLε : L * ε < η) (hη : 0 < η)
    (hgap : 0 < β * (η - L * ε) - L * ε) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    (u_opt : E → U) (htraj_opt : ∀ x ∈ X, IsOneStepFeasibleConservative f X U_set ε x (u_opt x) ∧
      J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {T : ℕ} (hclose : ∀ x ∈ X, ∃ s ≤ T, policyRollout f u_opt x (T + 1) = policyRollout f u_opt x s)
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Xᶜ = 0)
    {c₀ δ : ℝ} (hc₀ : 0 < c₀)
    (hball : ∀ y ∈ X,
      ENNReal.ofReal (c₀ / ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ)) ≤
        μ (Metric.closedBall y (sampleRadiusReg ε L_f L_J L lam β η)))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hM2 : 2 ≤ (Metric.coveringNumber
      (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat)
    {K : ℕ} [NeZero K]
    (hK : (2 / (c₀ * Real.log 2)) *
      ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) *
      Real.log ((Metric.coveringNumber
        (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat : ℝ) *
      Real.log (1 / δ) ≤ K) :
    ENNReal.ofReal (1 - δ) ≤ MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ) {ω : Fin K → E |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * sampleRadiusReg ε L_f L_J L lam β η)) X (Set.range ω) ∧
      IsRecursivelyFeasible f X U_set (alg1RolloutPolicy f u_opt J_ε lam T ω) ∧
      sSup ((fun x ↦
        (policyCost f c γ (alg1RolloutPolicy f u_opt J_ε lam T ω) x - J_0 x) / (J_0 x + η)) ''
          X) ≤ β} := by
  let M : ℕ := (Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal X).toNat
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM2
  have hp_pos : 0 < c₀ / (M : ℝ) := div_pos hc₀ (Nat.cast_pos.mpr hM_pos)
  have hbigO := sample_complexity_bigO_bound hM2 hc₀ (le_refl (c₀ / (M : ℝ))) hδ₀ hδ₁
  exact algorithm1_rollout_sample_complexity hγ₀ hX hXne hε hc_nn hlip hLf hγLf hJ hLc_nn
    hc_lip hLc_le hlam_lt hlam_opt hpert hLε hη hgap hJ_nn u_opt htraj_opt hclose hsupp hp_pos
    hball hδ₀ (hbigO.trans hK)

private lemma hypercube_radius_lt_of_two_le_coveringNumber {n : ℕ} {H r : ℝ}
    (hH : 0 < H) (hr₀ : 0 < r)
    (hM2 : 2 ≤ (Metric.coveringNumber r.toNNReal
      (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat) :
    r < H := by
  by_contra hle
  push Not at hle
  let X : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)
  have hcov0 : Metric.IsCover r.toNNReal X ({0} : Set (Fin n → ℝ)) := by
    intro x hx
    refine ⟨0, Set.mem_singleton 0, ?_⟩
    change edist x 0 ≤ (r.toNNReal : ℝ≥0∞)
    rw [edist_dist, dist_zero_right]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pi_norm_le_iff_of_nonneg hr₀.le]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1 i], by linarith [hx.2 i]⟩
  have hsub0 : ({0} : Set (Fin n → ℝ)) ⊆ X :=
    Set.singleton_subset_iff.mpr ⟨fun _ ↦ by simp [hH.le], fun _ ↦ hH.le⟩
  have hle1 : Metric.coveringNumber r.toNNReal X ≤ 1 := by
    refine (hcov0.coveringNumber_le_encard hsub0).trans_eq ?_
    simp
  have hm1 : (Metric.coveringNumber r.toNNReal X).toNat ≤ 1 := by
    simpa using ENat.toNat_le_toNat hle1 (by simp)
  dsimp only [X] at hm1
  omega

/-- **End-to-end Proposition 4 on hypercubes (`prop:sample-complexity`, `main.tex:507-515`,
trajectory-closed dataset extension form)**:
on a symmetric hypercube `X = Set.Icc (-H) H` in `Fin n → ℝ` (`[NeZero n]`, `0 < H`) under the
uniform probability measure `ProbabilityTheory.cond MeasureTheory.volume X`, with covering number
`M = (Metric.coveringNumber r.toNNReal X).toNat` (`2 ≤ M`) at radius `r = sampleRadiusReg ...`
and `0 < δ ≤ 1 / 2`, any sample budget
`K ≥ (2 ^ (n + 1) / Real.log 2) * M * Real.log M * Real.log (1 / δ)` suffices with probability at
least `1 - δ` for the i.i.d. sample `ω` to lie in `X`, form a `(2 * r)`-cover of `X`, and certify
recursive feasibility and `β`-optimality for every finite trajectory-closed dataset `xD` in `X`
containing `Set.range ω`. -/
theorem algorithm1_sample_complexity_hypercube {n : ℕ} [NeZero n] {U : Type*}
    [NormedAddCommGroup U] {f : (Fin n → ℝ) → U → (Fin n → ℝ)} {c : (Fin n → ℝ) → U → ℝ}
    {γ H : ℝ} (hγ₀ : 0 ≤ γ) (hH : 0 < H) {U_set : Set U}
    {ε L_f L_u L_J L_c L lam β η : ℝ} {J_ε J_0 : (Fin n → ℝ) → ℝ} (hε : 0 < ε)
    (hc_nn : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))
      U_set L_f L_u)
    (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) L_J)
    (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H),
      ∀ x' ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), ∀ u ∈ U_set,
      |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) ε L)
    (hLε : L * ε < η) (hη : 0 < η) (hgap : 0 < β * (η - L * ε) - L * ε)
    (hJ_nn : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), 0 ≤ J_ε x)
    (u_opt : (Fin n → ℝ) → U)
    (htraj_opt : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H),
      IsOneStepFeasibleConservative f (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))
        U_set ε x (u_opt x) ∧ J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hM2 : 2 ≤ (Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
      (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat)
    {K : ℕ}
    (hK : ((2 : ℝ) ^ (n + 1) / Real.log 2) *
      ((Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
        (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat : ℝ) *
      Real.log ((Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
        (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat : ℝ) *
      Real.log (1 / δ) ≤ K) :
    let X : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)
    let r := sampleRadiusReg ε L_f L_J L lam β η
    let μ : MeasureTheory.Measure (Fin n → ℝ) := ProbabilityTheory.cond MeasureTheory.volume X
    let μK : MeasureTheory.Measure (Fin K → Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    ENNReal.ofReal (1 - δ) ≤ μK {ω : Fin K → (Fin n → ℝ) |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
      ∀ {M_D : ℕ} [NeZero M_D] (xD : Fin M_D → (Fin n → ℝ)),
        Set.range ω ⊆ Set.range xD →
        (∀ idx : Fin M_D, xD idx ∈ X) →
        (∀ idx : Fin M_D, ∃ j : Fin M_D, xD j = f (xD idx) (u_opt (xD idx))) →
        IsRecursivelyFeasible f X U_set
          (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) ∧
          sSup ((fun x ↦ (policyCost f c γ
            (nonparamPolicy xD (u_opt ∘ xD) (J_ε ∘ xD) lam) x - J_0 x) / (J_0 x + η)) '' X) ≤
            β} := by
  intro X r μ μK
  have hX_pi : X = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-H) H) := by
    ext x
    simp [X]
  have hX : IsCompact X := by
    rw [hX_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hXne : X.Nonempty := ⟨0, ⟨fun _ ↦ by simp [hH.le], fun _ ↦ hH.le⟩⟩
  have hvol_X : (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) X =
      ENNReal.ofReal ((2 * H) ^ n) := by
    dsimp [X]
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, show H + H = 2 * H by ring, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * H)]
  have hvol_ne0 : (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) X ≠ 0 := by
    rw [hvol_X]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol_top : (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) X ≠ ⊤ := by
    rw [hvol_X]
    exact ENNReal.ofReal_ne_top
  have : MeasureTheory.IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hvol_ne0 hvol_top
  have hsupp : μ Xᶜ = 0 := by
    dsimp [μ, X]
    rw [ProbabilityTheory.cond_apply measurableSet_Icc]
    simp
  have hLJ_pos : 0 < L_J := (isValueLipschitz_iff.mp hJ).1
  have hr_pos : 0 < r := sampleRadiusReg_pos hε hLf hLJ_pos hlam_lt hη hgap
  have hr_le_H : r ≤ H := (hypercube_radius_lt_of_two_le_coveringNumber hH hr_pos hM2).le
  let M : ℕ := (Metric.coveringNumber r.toNNReal X).toNat
  have hp_inv := (hypercube_inv_coveringNumber_le_ball_prob (n := n) hH hr_pos).2
  have hball : ∀ y ∈ X, ENNReal.ofReal ((1 / (2 : ℝ) ^ n) / (M : ℝ)) ≤ μ (Metric.closedBall y r) :=
    fun y hy ↦ (ENNReal.ofReal_le_ofReal hp_inv).trans
      (hypercube_cond_volume_closedBall_ge hH hr_pos hr_le_H hy)
  have hconst : 2 / ((1 / (2 : ℝ) ^ n) * Real.log 2) = (2 : ℝ) ^ (n + 1) / Real.log 2 := by
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hl2, hpow]
  have hK' : (2 / ((1 / (2 : ℝ) ^ n) * Real.log 2)) * (M : ℝ) * Real.log M * Real.log (1 / δ) ≤
      K := by
    rw [hconst]
    exact hK
  exact algorithm1_sample_complexity_bigO hγ₀ hX hXne hε hc_nn hlip hLf hγLf hJ hLc_nn hc_lip
    hLc_le hlam_lt hlam_opt hpert hLε hη hgap hJ_nn u_opt htraj_opt hsupp
    (by positivity : 0 < 1 / (2 : ℝ) ^ n) hball hδ₀ hδ₁ hM2 hK'

/-- **Implication-free Algorithm 1 rollout PAC guarantee on hypercubes (`alg:1`,
`prop:sample-complexity`, `main.tex:465-480`, `507-515`)**:
under the hypotheses of `algorithm1_sample_complexity_hypercube` and `T`-step rollout closure,
`alg1RolloutPolicy f u_opt J_ε lam T ω` is recursively feasible and `β`-optimal unconditionally
(with zero implication arrows inside the measured event) with probability at least `1 - δ`. -/
theorem algorithm1_rollout_sample_complexity_hypercube {n : ℕ} [NeZero n] {U : Type*}
    [NormedAddCommGroup U] {f : (Fin n → ℝ) → U → (Fin n → ℝ)} {c : (Fin n → ℝ) → U → ℝ}
    {γ H : ℝ} (hγ₀ : 0 ≤ γ) (hH : 0 < H) {U_set : Set U}
    {ε L_f L_u L_J L_c L lam β η : ℝ} {J_ε J_0 : (Fin n → ℝ) → ℝ} (hε : 0 < ε)
    (hc_nn : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), ∀ u ∈ U_set, 0 ≤ c x u)
    (hlip : IsLipschitzDynamics f (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))
      U_set L_f L_u)
    (hLf : 0 < L_f) (hγLf : γ * L_f < 1)
    (hJ : IsValueLipschitz J_ε (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) L_J)
    (hLc_nn : 0 ≤ L_c)
    (hc_lip : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H),
      ∀ x' ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), ∀ u ∈ U_set,
      |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hLc_le : L_c + γ * L_J * L_f ≤ L_J) (hlam_lt : L_J < lam)
    (hlam_opt : ((1 + γ * L_f) / (1 - γ * L_f)) * L_J ≤ lam)
    (hpert : IsPerturbLipschitz J_ε J_0 (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)) ε L)
    (hLε : L * ε < η) (hη : 0 < η) (hgap : 0 < β * (η - L * ε) - L * ε)
    (hJ_nn : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H), 0 ≤ J_ε x)
    (u_opt : (Fin n → ℝ) → U)
    (htraj_opt : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H),
      IsOneStepFeasibleConservative f (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))
        U_set ε x (u_opt x) ∧ J_ε x = c x (u_opt x) + γ * J_ε (f x (u_opt x)))
    {T : ℕ} (hclose : ∀ x ∈ Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H),
      ∃ s ≤ T, policyRollout f u_opt x (T + 1) = policyRollout f u_opt x s)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hM2 : 2 ≤ (Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
      (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat)
    {K : ℕ} [NeZero K]
    (hK : ((2 : ℝ) ^ (n + 1) / Real.log 2) *
      ((Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
        (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat : ℝ) *
      Real.log ((Metric.coveringNumber (sampleRadiusReg ε L_f L_J L lam β η).toNNReal
        (Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H))).toNat : ℝ) *
      Real.log (1 / δ) ≤ K) :
    let X : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n ↦ -H) (fun _ : Fin n ↦ H)
    let r := sampleRadiusReg ε L_f L_J L lam β η
    let μ : MeasureTheory.Measure (Fin n → ℝ) := ProbabilityTheory.cond MeasureTheory.volume X
    let μK : MeasureTheory.Measure (Fin K → Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin K ↦ μ)
    ENNReal.ofReal (1 - δ) ≤ μK {ω : Fin K → (Fin n → ℝ) |
      (∀ i : Fin K, ω i ∈ X) ∧
      Metric.IsCover (Real.toNNReal (2 * r)) X (Set.range ω) ∧
      IsRecursivelyFeasible f X U_set (alg1RolloutPolicy f u_opt J_ε lam T ω) ∧
      sSup ((fun x ↦
        (policyCost f c γ (alg1RolloutPolicy f u_opt J_ε lam T ω) x - J_0 x) / (J_0 x + η)) ''
          X) ≤ β} := by
  intro X r μ μK
  have : NeZero (K * (T + 1)) := ⟨Nat.mul_ne_zero (NeZero.ne K) (Nat.succ_ne_zero T)⟩
  have hbase := algorithm1_sample_complexity_hypercube hγ₀ hH hε hc_nn hlip hLf hγLf hJ hLc_nn
    hc_lip hLc_le hlam_lt hlam_opt hpert hLε hη hgap hJ_nn u_opt htraj_opt hδ₀ hδ₁ hM2 hK
  have hfeas1 : ∀ x ∈ X, IsOneStepFeasible f X U_set x (u_opt x) := fun x hx ↦
    let hc := isOneStepFeasibleConservative_iff.mp (htraj_opt x hx).1
    isOneStepFeasible_iff.mpr ⟨hc.1, hc.2.1, erodedSet_subset X hε.le hc.2.2⟩
  refine hbase.trans (MeasureTheory.measure_mono ?_)
  rintro ω ⟨hωX, hcov, hall⟩
  obtain ⟨hsub, hxD, htrajD⟩ := alg1RolloutStates_closed hfeas1 hclose hωX
  obtain ⟨hrec, hgap_ω⟩ := hall (alg1RolloutStates f u_opt T ω) hsub hxD htrajD
  exact ⟨hωX, hcov, hrec, hgap_ω⟩

end DoublingAndSampleComplexity

end Papers.arxiv_2511_13588
