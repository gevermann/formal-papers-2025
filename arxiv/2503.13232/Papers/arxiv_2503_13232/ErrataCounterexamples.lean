module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.ThresholdCrossing

/-!
# Counterexamples and Boundary Witnesses for `arXiv:2503.13232v1`

Provides machine-checked counterexamples, universal refutations, and boundary witnesses on
genuine valid parameter tuples and strategies for the five source discrepancies documented in
`Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`):
1. Lemma 1 `(i)` (`lem:monoPandE`, `PriceofInfo.tex:205–213`): strict monotonicity of
   `ℙ(Q ≥ x)` in `(P_I, P_J)` for all `x ∈ ℕ` fails at `x = 0` (`ℙ(Q ≥ 0) = 1`) and at
   `x > n_e` when `P_J = 0` (`ρ_U = 0`, `ℙ(Q ≥ x) = 0`), refuted in universal form by
   `lemma1_part_i_unrestricted_false`.
2. Corollary 3 `(b)` (`corol:mono_diff`, `PriceofInfo.tex:259–270`): strict monotonicity of
   `U_{J-I}(P_I, P_J)` in `P_I` fails when `P_J = 0` and `R * μ = (n_e + 1) * c_w`, refuted in
   universal form by `corollary3_part_b_unrestricted_false`.
3. Proposition 10 (`prop:pI,0:class`, `\eqref{eqn:defn_CJO}`, `PriceofInfo.tex:509–547`):
   omits `c_w` in the denominator of `C_{J,0}^3(R)`, printing
   `(R μ - c_w)(2 c_w - R μ) / μ` instead of `(R μ - c_w)(2 c_w - R μ) / (c_w μ)`, refuted
   in universal form by `proposition10_printed_threshold_false`.
4. Appendix C.2 (`append:proof:prop:inc_rew_no_thres_cross`, `PriceofInfo.tex:787–790`):
   omits `n_e` in the display definition of `\widehat{g}(R)` compared to
   `\eqref{eqn:proof_final_exp}`, witnessed on valid parameters with `n_e = 2` by
   `appendix_c2_ghat_missing_ne_valid_counterexample`.
5. Appendix C.3 (`append:proof:prop:equil_prob_cross_threshold`, `PriceofInfo.tex:804–807`):
   applies the Cyan quadratic `g(y) = 0` at `R = x c_w / μ + ε` assuming `P_B = 0` persists
   across the threshold, whereas for `x = 2` at `λ = 1/2, μ = 4/5, c_w = 1, C_I = 57/100`,
   the equilibrium at `R = 5/2` is Cyan (`P_B = 0`, `P_I, P_J < 1`) yet for every
   `ε ∈ (0, 1/100)` the equilibrium at `5/2 + ε` enters Brown (`0 < P_I^*`, `0 < P_J^*`,
   `0 < P_B^*`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Boundary counterexample for Lemma 1 `(i)` (`lem:monoPandE`, `PriceofInfo.tex:205–213`;
see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`): for valid parameters
`λ = 1/2, μ = 1, R = 3/2, c_w = 1` (`n_e = 1`) and valid strategies `(0, 0)` and `(1/2, 0)`,
`ℙ(Q ≥ 0) = 1` and `ℙ(Q ≥ 2) = 0` are equal rather than strictly increasing. -/
theorem erratum1_lemma1_part_i_boundary_counterexample :
    let lam : ℝ := 1 / 2
    let mu : ℝ := 1
    let R : ℝ := 3 / 2
    let c_w : ℝ := 1
    IsValidBaseParams lam mu R c_w ∧
    IsValidStrategy 0 0 ∧
    IsValidStrategy (1 / 2) 0 ∧
    probQueueGe lam mu R c_w 0 0 0 = probQueueGe lam mu R c_w (1 / 2) 0 0 ∧
    probQueueGe lam mu R c_w 0 0 2 = probQueueGe lam mu R c_w (1 / 2) 0 2 := by
  dsimp only
  have hb : IsValidBaseParams (1 / 2) 1 (3 / 2) 1 :=
    isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hs0 : IsValidStrategy 0 0 := isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hs1 : IsValidStrategy (1 / 2) 0 :=
    isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hn : naorThreshold 1 (3 / 2) 1 = 1 :=
    (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  refine ⟨hb, hs0, hs1, ?_, ?_⟩
  · have h0 : probQueueGe (1 / 2) 1 (3 / 2) 1 0 0 0 = 1 := by
      have hsum := probQueueLt_add_probQueueGe_all hb hs0 0
      rw [probQueueLt_def, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
      exact hsum
    have h1 : probQueueGe (1 / 2) 1 (3 / 2) 1 (1 / 2) 0 0 = 1 := by
      have hsum := probQueueLt_add_probQueueGe_all hb hs1 0
      rw [probQueueLt_def, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
      exact hsum
    linarith
  · have h2_0 : probQueueGe (1 / 2) 1 (3 / 2) 1 0 0 2 = 0 := by
      rw [probQueueGe_def]
      have hterm : ∀ i : ℕ,
          (if 2 ≤ i then steadyStateProb (1 / 2) 1 (3 / 2) 1 0 0 i else 0) = 0 := by
        intro i
        split_ifs with hi
        · rw [steadyStateProb_def, hn]
          dsimp only
          have hnot : ¬ i < 1 := by omega
          rw [ite_eq_right hnot, aboveTrafficIntensity_apply]
          simp [zero_pow (by omega : i - 1 ≠ 0)]
        · rfl
      simp only [hterm, tsum_zero]
    have h2_1 : probQueueGe (1 / 2) 1 (3 / 2) 1 (1 / 2) 0 2 = 0 := by
      rw [probQueueGe_def]
      have hterm : ∀ i : ℕ,
          (if 2 ≤ i then steadyStateProb (1 / 2) 1 (3 / 2) 1 (1 / 2) 0 i else 0) = 0 := by
        intro i
        split_ifs with hi
        · rw [steadyStateProb_def, hn]
          dsimp only
          have hnot : ¬ i < 1 := by omega
          rw [ite_eq_right hnot, aboveTrafficIntensity_apply]
          simp [zero_pow (by omega : i - 1 ≠ 0)]
        · rfl
      simp only [hterm, tsum_zero]
    linarith

/-- Universal refutation of unrestricted strict monotonicity in Lemma 1 `(i)` (`lem:monoPandE`,
`PriceofInfo.tex:205–213`; see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`),
derived directly from `erratum1_lemma1_part_i_boundary_counterexample`. -/
theorem lemma1_part_i_unrestricted_false :
    ¬ ∀ (lam mu R c_w P_I P_J P_I' P_J' : ℝ) (x : ℕ),
      IsValidBaseParams lam mu R c_w →
      IsValidStrategy P_I P_J →
      IsValidStrategy P_I' P_J' →
      belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J' →
      aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J' →
      (belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I' P_J' ∨
        aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu P_J') →
      probQueueGe lam mu R c_w P_I P_J x < probQueueGe lam mu R c_w P_I' P_J' x := by
  intro h
  obtain ⟨hb, hs0, hs1, h0, _⟩ := erratum1_lemma1_part_i_boundary_counterexample
  have hL : belowTrafficIntensity (1 / 2) 1 0 0 <
      belowTrafficIntensity (1 / 2) 1 (1 / 2) 0 := by
    simp only [belowTrafficIntensity_apply]
    norm_num
  have hlt := h (1 / 2) 1 (3 / 2) 1 0 0 (1 / 2) 0 0 hb hs0 hs1 hL.le le_rfl (Or.inl hL)
  linarith only [h0, hlt]

/-- Boundary counterexample for Corollary 3 `(b)` (`corol:mono_diff`, `PriceofInfo.tex:259–270`;
see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`): for valid parameters
`λ = 1/2, μ = 1, R = 2, c_w = 1, C_I = 1/4` (`n_e = 1`, `R μ = (n_e + 1) c_w`),
`U_{J-I}(0, 0) = U_{J-I}(1/2, 0) = 1/4`, so `U_{J-I}` is not strictly increasing in `P_I`. -/
theorem erratum2_corollary3_part_b_boundary_counterexample :
    let lam : ℝ := 1 / 2
    let mu : ℝ := 1
    let R : ℝ := 2
    let c_w : ℝ := 1
    let C_I : ℝ := 1 / 4
    IsValidParams lam mu R c_w C_I ∧
    IsValidStrategy 0 0 ∧
    IsValidStrategy (1 / 2) 0 ∧
    utilityDiff lam mu R c_w C_I 0 0 = utilityDiff lam mu R c_w C_I (1 / 2) 0 := by
  dsimp only
  have hb : IsValidBaseParams (1 / 2) 1 2 1 :=
    isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp : IsValidParams (1 / 2) 1 2 1 (1 / 4) := isValidParams_iff.mpr ⟨hb, by norm_num⟩
  have hs0 : IsValidStrategy 0 0 := isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hs1 : IsValidStrategy (1 / 2) 0 :=
    isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hn : naorThreshold 1 2 1 = 1 :=
    (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  refine ⟨hp, hs0, hs1, ?_⟩
  rw [utilityDiff_eq hb hs0, utilityDiff_eq hb hs1, hn]
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, Nat.cast_one]
  norm_num

/-- Universal refutation of unrestricted strict monotonicity in Corollary 3 `(b)`
(`corol:mono_diff`, `PriceofInfo.tex:259–270`; see `Papers/arxiv_2503_13232/README.md`,
`## Formalization Notes`), derived directly from
`erratum2_corollary3_part_b_boundary_counterexample`. -/
theorem corollary3_part_b_unrestricted_false :
    ¬ ∀ (lam mu R c_w C_I P_I P_J x : ℝ),
      IsValidParams lam mu R c_w C_I →
      IsValidStrategy P_I P_J →
      0 < x →
      IsValidStrategy (P_I + x) P_J →
      utilityDiff lam mu R c_w C_I (P_I + x) P_J < utilityDiff lam mu R c_w C_I P_I P_J := by
  intro h
  obtain ⟨hp, hs0, hs1, heq⟩ := erratum2_corollary3_part_b_boundary_counterexample
  have hs1' : IsValidStrategy ((0 : ℝ) + 1 / 2) 0 := by
    rw [zero_add]
    exact hs1
  have hlt := h (1 / 2) 1 2 1 (1 / 4) 0 0 (1 / 2) hp hs0 (by norm_num) hs1'
  rw [zero_add] at hlt
  linarith only [heq, hlt]

/-- Threshold counterexample for Proposition 10 (`prop:pI,0:class`, `\eqref{eqn:defn_CJO}`,
`PriceofInfo.tex:509–547`; see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`):
for valid Scenario 3 parameters `λ = 3/10, μ = 4/5, c_w = 2, R = 125/44`, taking `C_I = 297/1000`
satisfies `C_{I,1}^3(R) < C_I < (R μ - c_w)(2 c_w - R μ) / μ` (the printed formula), yet
`C_{J,0}^3(R) = 285/968 < C_I < 3/10 = C_{I,0}^{2,3}(R)`, so no Nash equilibrium has `P_J = 0`. -/
theorem erratum3_proposition10_costNoBlindJoin3_counterexample :
    let lam : ℝ := 3 / 10
    let mu : ℝ := 4 / 5
    let R : ℝ := 125 / 44
    let c_w : ℝ := 2
    let C_I : ℝ := 297 / 1000
    IsValidParams lam mu R c_w C_I ∧
    Scenario3 lam mu R c_w ∧
    costAllInspect3 lam mu R c_w < C_I ∧
    C_I < (R * mu - c_w) * (2 * c_w - R * mu) / mu ∧
    costNoBlindJoin3 mu R c_w < C_I ∧
    C_I < costNoInspect23 mu R c_w ∧
    ¬ ∃ P_I : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I 0 := by
  dsimp only
  have hb : IsValidBaseParams (3 / 10) (4 / 5) (125 / 44) 2 :=
    isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp : IsValidParams (3 / 10) (4 / 5) (125 / 44) 2 (297 / 1000) :=
    isValidParams_iff.mpr ⟨hb, by norm_num⟩
  have hS3 : Scenario3 (3 / 10) (4 / 5) (125 / 44) 2 :=
    scenario3_iff.mpr ⟨by norm_num, by norm_num⟩
  have hn1 : naorThreshold (4 / 5) (125 / 44) 2 = 1 :=
    (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  refine ⟨hp, hS3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [costAllInspect3_apply]; norm_num
  · norm_num
  · rw [costNoBlindJoin3_apply]; norm_num
  · rw [costNoInspect23_def, hn1]; norm_num
  · rintro ⟨P_I, heq⟩
    have heq_raw :=
      (isNashEquilibrium_def (3 / 10) (4 / 5) (125 / 44) 2 (297 / 1000) P_I 0).mp heq
    have hs := isValidStrategy_iff.mp heq_raw.1
    rcases eq_or_lt_of_le hs.1 with hPI0 | hPI_pos
    · rw [← hPI0] at heq
      have hle := (proposition7_no_inspect_equilibrium hp).1.2 ⟨0, heq⟩
      rw [costNoInspect_def,
        ite_eq_left (by norm_num : (125 / 44 : ℝ) ≤ 2 / (4 / 5 - 3 / 10)),
        costNoInspect23_def, hn1] at hle
      norm_num at hle
    · rcases eq_or_lt_of_le (show P_I ≤ 1 by linarith [hs.2.2]) with hPI1 | hPI_lt1
      · rw [hPI1] at heq
        have hle := (proposition8_all_inspect_equilibrium hp).1.2 heq
        rw [costAllInspect_def,
          ite_eq_left (by norm_num : (125 / 44 : ℝ) ≤ 2 * (2 / (4 / 5) - 1 / (4 / 5 + 3 / 10))),
          costAllInspect3_apply] at hle
        norm_num at hle
      · have hCJO :=
          (((proposition10_scenario3_no_blind_join hp hS3).2.2 P_I hPI_pos hPI_lt1).1 heq).2.1
        rw [costNoBlindJoin3_apply] at hCJO
        norm_num at hCJO

/-- Universal refutation of Proposition 10 (`prop:pI,0:class`, `\eqref{eqn:defn_CJO}`,
`PriceofInfo.tex:509–547`; see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`)
under the printed threshold `costNoBlindJoin3Paper` omitting `c_w` in the denominator, derived
directly from `erratum3_proposition10_costNoBlindJoin3_counterexample`. -/
theorem proposition10_printed_threshold_false :
    ¬ ∀ (lam mu R c_w C_I : ℝ),
      IsValidParams lam mu R c_w C_I →
      Scenario3 lam mu R c_w →
      costAllInspect3 lam mu R c_w ≤ C_I →
      C_I ≤ costNoBlindJoin3Paper mu R c_w →
      ∃ P_I : ℝ, IsNashEquilibrium lam mu R c_w C_I P_I 0 := by
  intro h
  obtain ⟨hp, hS3, hall, hpaper, _, _, hno_eq⟩ :=
    erratum3_proposition10_costNoBlindJoin3_counterexample
  have hle_paper : (297 / 1000 : ℝ) ≤ costNoBlindJoin3Paper (4 / 5) (125 / 44) 2 := by
    rw [costNoBlindJoin3Paper_def]
    exact hpaper.le
  exact hno_eq (h (3 / 10) (4 / 5) (125 / 44) 2 (297 / 1000) hp hS3 hall.le hle_paper)

/-- Formula discrepancy witness for Appendix C.2 (`append:proof:prop:inc_rew_no_thres_cross`,
`PriceofInfo.tex:787–790`; see `Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`):
for `n_e = 2`, `R = 3, c_w = 1, μ = 1, C_I = 1/10`, the radicand `(R + d)^2 + 4 C_I c_w / μ` in the
displayed definition of `\widehat{g}(R)` omits the factor `n_e = 2` used in
`\eqref{eqn:proof_final_exp}`. -/
theorem erratum4_appendix_c2_ghat_missing_ne_counterexample :
    let R : ℝ := 3
    let c_w : ℝ := 1
    let mu : ℝ := 1
    let C_I : ℝ := 1 / 10
    let n_e : ℕ := 2
    let d : ℝ := C_I - c_w * (n_e : ℝ) / mu
    (R + d) ^ 2 + 4 * C_I * c_w / mu ≠ (R + d) ^ 2 + 4 * C_I * c_w * (n_e : ℝ) / mu := by
  dsimp only
  norm_num

/-- Valid-parameter witness for the Appendix C.2 radicand discrepancy
(`append:proof:prop:inc_rew_no_thres_cross`, `PriceofInfo.tex:787–790`; see
`Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`), extending
`erratum4_appendix_c2_ghat_missing_ne_counterexample` with `λ = 1/2`, `IsValidParams`, and
`naorThreshold mu R c_w = 2`. -/
theorem appendix_c2_ghat_missing_ne_valid_counterexample :
    let lam : ℝ := 1 / 2
    let mu : ℝ := 1
    let R : ℝ := 3
    let c_w : ℝ := 1
    let C_I : ℝ := 1 / 10
    let n_e : ℕ := 2
    let d : ℝ := C_I - c_w * (n_e : ℝ) / mu
    IsValidParams lam mu R c_w C_I ∧
    naorThreshold mu R c_w = n_e ∧
    (R + d) ^ 2 + 4 * C_I * c_w / mu ≠ (R + d) ^ 2 + 4 * C_I * c_w * (n_e : ℝ) / mu := by
  dsimp only
  have hb : IsValidBaseParams (1 / 2) 1 3 1 :=
    isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp : IsValidParams (1 / 2) 1 3 1 (1 / 10) :=
    isValidParams_iff.mpr ⟨hb, by norm_num⟩
  have hn : naorThreshold 1 3 1 = 2 :=
    (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  exact ⟨hp, hn, erratum4_appendix_c2_ghat_missing_ne_counterexample⟩

/-- Regime-transition counterexample for Appendix C.3
(`append:proof:prop:equil_prob_cross_threshold`, `PriceofInfo.tex:804–807`; see
`Papers/arxiv_2503_13232/README.md`, `## Formalization Notes`): for
`λ = 1/2, μ = 4/5, c_w = 1, x = 2` (`R = 5/2`) and `C_I = 57/100`, the equilibrium at `R` lies in
the Cyan region (`P_B = 0`, `P_I < 1`, `P_J < 1`), yet for every `ε ∈ (0, 1/100)` the equilibrium at
`R' = 5/2 + ε` (Scenario 2, `n_e = 2`, with `s(2) < C_I < C_{I,0}^{2,3}(R') < C_{I,0}^1(R')`)
jumps into the Brown region (`0 < P_I^*`, `0 < P_J^*`, `0 < P_B^*`), refuting Appendix C.3's
assumption that `P_B = 0` and the Cyan quadratic `g(y) = 0` persist for small `ε > 0`. -/
theorem erratum5_appendix_c3_no_balk_persistence_counterexample :
    let lam : ℝ := 1 / 2
    let mu : ℝ := 4 / 5
    let c_w : ℝ := 1
    let R : ℝ := 5 / 2
    let C_I : ℝ := 57 / 100
    let q := equilStrategy lam mu R c_w C_I
    IsValidParams lam mu R c_w C_I ∧
    balkProb q.1 q.2 = 0 ∧ q.1 < 1 ∧ q.2 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
      let R' := R + ε
      let q' := equilStrategy lam mu R' c_w C_I
      IsValidParams lam mu R' c_w C_I ∧
      Scenario2 lam mu R' c_w ∧
      naorThreshold mu R' c_w = 2 ∧
      sawtoothHeight lam mu c_w 2 < C_I ∧
      C_I < costNoInspect23 mu R' c_w ∧
      costNoInspect23 mu R' c_w < costNoInspect1 lam mu R' c_w ∧
      0 < q'.1 ∧ 0 < q'.2 ∧ 0 < balkProb q'.1 q'.2 := by
  dsimp only
  have hb : IsValidBaseParams (1 / 2) (4 / 5) (5 / 2) 1 :=
    isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp : IsValidParams (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100) :=
    isValidParams_iff.mpr ⟨hb, by norm_num⟩
  have hn0 : naorThreshold (4 / 5) (5 / 2) 1 = 1 :=
    (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hall12_0 : costAllInspect12 (1 / 2) (4 / 5) (5 / 2) 1 < 57 / 100 := by
    rw [costAllInspect12_def, hn0, trafficIntensity_apply]; norm_num
  have hno1_0 : 57 / 100 < costNoInspect1 (1 / 2) (4 / 5) (5 / 2) 1 := by
    rw [costNoInspect1_def, hn0, trafficIntensity_apply]; norm_num
  set y0 := noBalkQuadY (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100)
  set P_J0 := noBalkEquilJoinProb (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100)
  obtain ⟨_, _, hy0_pos, hy0_root, _⟩ := noBalkQuadY_props hp
  have ha0 : noBalkQuadCoeffA (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100) = 114 / 125 := by
    rw [noBalkQuadCoeffA_def, hn0, trafficIntensity_apply]; norm_num
  have hb0 : noBalkQuadCoeffB (4 / 5) (5 / 2) 1 (57 / 100) = 91 / 50 := by
    rw [noBalkQuadCoeffB_def, hn0]; norm_num
  rw [ha0, hb0] at hy0_root
  have hy0_gt : (54 / 100 : ℝ) < y0 := by
    by_contra hle
    have hy0_le := not_lt.mp hle
    have : 114 / 125 * y0 ^ 2 + 91 / 50 * y0 - 1 / (4 / 5) < 0 := by
      nlinarith only [hy0_pos, hy0_le]
    linarith only [hy0_root, this]
  have hPJ0_lt : P_J0 < 92 / 125 := by
    dsimp only [P_J0]
    rw [noBalkEquilJoinProb_def, trafficIntensity_apply, show noBalkQuadY (1 / 2) (4 / 5)
      (5 / 2) 1 (57 / 100) = y0 from rfl, show (1 / 2 : ℝ) / (4 / 5) = 5 / 8 by norm_num]
    linarith only [hy0_gt]
  obtain ⟨_, _, hPJ0_pos, hPJ0_lt1⟩ := noBalkEquilJoinProb_bounds hp
  have hpos0 := hPJ0_pos hall12_0
  have hlt1_0 := hPJ0_lt1 hno1_0
  have hs0 : IsValidStrategy (1 - P_J0) P_J0 :=
    isValidStrategy_iff.mpr ⟨sub_nonneg.mpr hlt1_0.le, hpos0.le, by linarith only⟩
  have hs_test0 : IsValidStrategy (33 / 125) (92 / 125) :=
    isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hUI_test0 :
      0 < utilityInspect (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100) (33 / 125) (92 / 125) := by
    rw [utilityInspect_eq hb hs_test0, hn0]
    simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, Nat.cast_one]
    norm_num
  have hm0 := (lemma2_utilityInspect_mono hb hs0 (sub_pos.mpr hPJ0_lt) (C_I := 57 / 100)).2.2
    (isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩)
  rw [show 1 - P_J0 - (92 / 125 - P_J0) = 33 / 125 by ring,
    show P_J0 + (92 / 125 - P_J0) = 92 / 125 by ring] at hm0
  have hUI0_nn : 0 ≤ utilityInspect (1 / 2) (4 / 5) (5 / 2) 1 (57 / 100) (1 - P_J0) P_J0 := by
    linarith only [hUI_test0, hm0]
  obtain ⟨_, _, heq0⟩ := noBalk_interior_isNashEquilibrium hp hall12_0 hno1_0 hUI0_nn
  have hq0_eq := equilStrategy_eq_of_isNashEquilibrium hp heq0
  refine ⟨hp, ?_, ?_, ?_, fun ε hε0 hε1 ↦ ?_⟩
  · rw [hq0_eq, balkProb_apply]; ring
  · rw [hq0_eq]; linarith only [hpos0]
  · rw [hq0_eq]; exact hlt1_0
  · set R' := (5 / 2 : ℝ) + ε
    have hb' : IsValidBaseParams (1 / 2) (4 / 5) R' 1 :=
      isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by
        dsimp only [R']; linarith only [hε0]⟩
    have hp' : IsValidParams (1 / 2) (4 / 5) R' 1 (57 / 100) :=
      isValidParams_iff.mpr ⟨hb', by norm_num⟩
    have hS2' : Scenario2 (1 / 2) (4 / 5) R' 1 :=
      scenario2_iff.mpr ⟨by dsimp only [R']; linarith only [hε0],
        by dsimp only [R']; linarith only [hε1]⟩
    have hn' : naorThreshold (4 / 5) R' 1 = 2 :=
      (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by
        dsimp only [R']; linarith only [hε0], by dsimp only [R']; linarith only [hε1]⟩
    have hsaw : sawtoothHeight (1 / 2) (4 / 5) 1 2 < 57 / 100 := by
      rw [sawtoothHeight_def, trafficIntensity_apply]; norm_num
    have hno23_52 : costNoInspect23 (4 / 5) (5 / 2) 1 = 5 / 8 := by
      rw [costNoInspect23_def, hn0]; norm_num
    have hR'_mem : R' ∈ Set.Ioi ((1 : ℝ) / (4 / 5)) :=
      Set.mem_Ioi.mpr (by dsimp only [R']; linarith only [hε0])
    have hb_mem : (1 / (4 / 5 - 1 / 2) : ℝ) ∈ Set.Ioi ((1 : ℝ) / (4 / 5)) :=
      Set.mem_Ioi.mpr (by norm_num)
    have hno23_gt : 57 / 100 < costNoInspect23 (4 / 5) R' 1 := by
      have hmono := costNoInspect23_strictMonoOn (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (0 : ℝ) < 1) (Set.mem_Ioi.mpr (by norm_num : (1 : ℝ) / (4 / 5) < 5 / 2))
        hR'_mem (by dsimp only [R']; linarith only [hε0])
      change costNoInspect23 (4 / 5) (5 / 2) 1 < costNoInspect23 (4 / 5) R' 1 at hmono
      linarith only [hno23_52, hmono]
    have hR'_lt_b : R' < 1 / (4 / 5 - 1 / 2) := by
      dsimp only [R']; linarith only [hε1]
    have hno1_gt : costNoInspect23 (4 / 5) R' 1 < costNoInspect1 (1 / 2) (4 / 5) R' 1 := by
      have h23_b := costNoInspect23_strictMonoOn (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (0 : ℝ) < 1) hR'_mem hb_mem hR'_lt_b
      have h1_b := costNoInspect1_strictAntiOn (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1)
        hR'_mem hb_mem hR'_lt_b
      have hag := costNoInspect1_eq_costNoInspect23_at_boundary (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1)
      change costNoInspect23 (4 / 5) R' 1 < costNoInspect23 (4 / 5) (1 / (4 / 5 - 1 / 2)) 1 at h23_b
      change costNoInspect1 (1 / 2) (4 / 5) (1 / (4 / 5 - 1 / 2)) 1 <
        costNoInspect1 (1 / 2) (4 / 5) R' 1 at h1_b
      linarith only [h23_b, h1_b, hag]
    have hno_gt : 57 / 100 < costNoInspect (1 / 2) (4 / 5) R' 1 := by
      rw [costNoInspect_def, ite_eq_left hR'_lt_b.le]; exact hno23_gt
    have hall_lt : costAllInspect (1 / 2) (4 / 5) R' 1 < 57 / 100 := by
      rw [costAllInspect_def, ite_eq_right (by dsimp only [R']; linarith only [hε0]),
        costAllInspect12_def, hn', trafficIntensity_apply]
      norm_num; dsimp only [R']; nlinarith only [hε0]
    set q' := equilStrategy (1 / 2) (4 / 5) R' 1 (57 / 100)
    have heq' := equilStrategy_spec hp'
    have heq'_raw := (isNashEquilibrium_def (1 / 2) (4 / 5) R' 1 (57 / 100) q'.1 q'.2).mp heq'
    have hs' := isValidStrategy_iff.mp heq'_raw.1
    have hq'1_pos : 0 < q'.1 := by
      by_contra hle
      have hq'1_0 : q'.1 = 0 := le_antisymm (not_lt.mp hle) hs'.1
      have hno_le := (proposition7_no_inspect_equilibrium hp').1.2 ⟨q'.2, by rwa [← hq'1_0]⟩
      linarith only [hno_gt, hno_le]
    have hq'2_pos : 0 < q'.2 := by
      by_contra hle
      have hq'2_0 : q'.2 = 0 := le_antisymm (not_lt.mp hle) hs'.2.1
      have hq'1_lt1 : q'.1 < 1 := by
        refine lt_of_le_of_ne (by linarith only [hs'.2.2, hq'2_0]) fun h1 ↦ ?_
        have heq10 : IsNashEquilibrium (1 / 2) (4 / 5) R' 1 (57 / 100) 1 0 := by
          have h := heq'; rwa [h1, hq'2_0] at h
        have hall_le := (proposition8_all_inspect_equilibrium hp').1.2 heq10
        linarith only [hall_lt, hall_le]
      have hB_pos0 : 0 < balkProb q'.1 q'.2 := by
        rw [hq'2_0, balkProb_apply]; linarith only [hq'1_lt1]
      have hUI_le0 : utilityInspect (1 / 2) (4 / 5) R' 1 (57 / 100) q'.1 0 ≤ 0 := by
        have h := (heq'_raw.2.2.2 hB_pos0).1; rwa [hq'2_0] at h
      have hs'0 : IsValidStrategy q'.1 0 :=
        isValidStrategy_iff.mpr ⟨hs'.1, le_rfl, by linarith only [hq'1_lt1]⟩
      have hm := (lemma2_utilityInspect_mono hb' hs'0 (sub_pos.mpr hq'1_lt1)
        (C_I := 57 / 100)).2.1 (isValidStrategy_iff.mpr ⟨by linarith only, le_rfl, by norm_num⟩)
      rw [show q'.1 + (1 - q'.1) = 1 by ring] at hm
      have hUI_10_pos : 0 < utilityInspect (1 / 2) (4 / 5) R' 1 (57 / 100) 1 0 := by
        rw [utilityInspect_one_zero hb', hn', trafficIntensity_apply]
        norm_num; dsimp only [R']; linarith only [hε0]
      linarith only [hUI_le0, hm, hUI_10_pos]
    have hB'_pos : 0 < balkProb q'.1 q'.2 := by
      by_contra hle
      have hB'0 : balkProb q'.1 q'.2 = 0 :=
        le_antisymm (not_lt.mp hle) (by rw [balkProb_apply]; linarith only [hs'.2.2])
      have hsum'1 : q'.1 + q'.2 = 1 := by rw [balkProb_apply] at hB'0; linarith only [hB'0]
      have hq'1_eq : q'.1 = 1 - q'.2 := by linarith only [hsum'1]
      have hUD'0 : utilityDiff (1 / 2) (4 / 5) R' 1 (57 / 100) (1 - q'.2) q'.2 = 0 := by
        rw [← hq'1_eq, utilityDiff_def]
        exact sub_eq_zero.mpr
          (le_antisymm (heq'_raw.2.1 hq'1_pos).1 (heq'_raw.2.2.1 hq'2_pos).1)
      have hq'2_eq :=
        (utilityDiff_noBalk_eq_zero_iff hp' hs'.2.1 (by linarith only [hs'.1, hsum'1])).1 hUD'0
      have hCI_lt_no1 : 57 / 100 < costNoInspect1 (1 / 2) (4 / 5) R' 1 :=
        lt_trans hno23_gt hno1_gt
      have hq'2_lt1 : q'.2 < 1 := by
        rw [hq'2_eq]; exact (noBalkEquilJoinProb_bounds hp').2.2.2 hCI_lt_no1
      set y1 := noBalkQuadY (1 / 2) (4 / 5) R' 1 (57 / 100)
      obtain ⟨_, _, hy1_pos, hy1_root, _⟩ := noBalkQuadY_props hp'
      have ha1 : noBalkQuadCoeffA (1 / 2) (4 / 5) R' 1 (57 / 100) = 1482 / 625 := by
        rw [noBalkQuadCoeffA_def, hn', trafficIntensity_apply]; norm_num
      have hb1 : noBalkQuadCoeffB (4 / 5) R' 1 (57 / 100) = 57 / 100 + ε := by
        rw [noBalkQuadCoeffB_def, hn']; dsimp only [R']; ring
      rw [ha1, hb1] at hy1_root
      have hy1_lt : y1 < 62 / 100 := by
        by_contra hle_y
        have hy1_ge := not_lt.mp hle_y
        have hpos_val : 0 < 1482 / 625 * y1 ^ 2 + (57 / 100 + ε) * y1 - 1 / (4 / 5) := by
          nlinarith only [hy1_ge, hε0]
        linarith only [hy1_root, hpos_val]
      have hq'2_gt : 76 / 125 < q'.2 := by
        rw [hq'2_eq, noBalkEquilJoinProb_def, trafficIntensity_apply,
          show noBalkQuadY (1 / 2) (4 / 5) R' 1 (57 / 100) = y1 from rfl,
          show (1 / 2 : ℝ) / (4 / 5) = 5 / 8 by norm_num]
        linarith only [hy1_lt]
      have hs_test1 : IsValidStrategy (49 / 125) (76 / 125) :=
        isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
      have hm1 := (lemma2_utilityInspect_mono hb' hs_test1 (sub_pos.mpr hq'2_gt)
        (C_I := 57 / 100)).2.2 (isValidStrategy_iff.mpr
          ⟨by linarith only [hq'2_lt1], by linarith only [hq'2_gt], by linarith only⟩)
      rw [show 49 / 125 - (q'.2 - 76 / 125) = 1 - q'.2 by ring,
        show 76 / 125 + (q'.2 - 76 / 125) = q'.2 by ring] at hm1
      have hUI_test1 :
          utilityInspect (1 / 2) (4 / 5) R' 1 (57 / 100) (49 / 125) (76 / 125) < 0 := by
        rw [utilityInspect_eq hb' hs_test1, hn']
        simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, Nat.cast_ofNat]
        norm_num; dsimp only [R']; linarith only [hε1]
      have hUI_q'_nn : 0 ≤ utilityInspect (1 / 2) (4 / 5) R' 1 (57 / 100) (1 - q'.2) q'.2 := by
        rw [← hq'1_eq]; exact (heq'_raw.2.1 hq'1_pos).2
      linarith only [hm1, hUI_test1, hUI_q'_nn]
    exact ⟨hp', hS2', hn', hsaw, hno23_gt, hno1_gt, hq'1_pos, hq'2_pos, hB'_pos⟩


end

end Papers.arxiv_2503_13232
