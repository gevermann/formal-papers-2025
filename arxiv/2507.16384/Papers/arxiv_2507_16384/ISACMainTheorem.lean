module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.ISACSubsequenceLimit
import Papers.arxiv_2507_16384.FeedbackTypicality

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# ISAC Feedback Converse Theorem and Tightness Counterexample

Formalization of Theorem 1 and Remark 2 from Section 3
of *Typicality with Feedback* (`arXiv:2507.16384v1`), under standard Lean axioms:

- **Theorem 1 (`\label{theoISAC}`, `main.tex:414-424, 433-554`)**: `isac_converse` and
  `isac_converse_eq` proving that for $\varepsilon + \delta < 1$, any $(\varepsilon, \delta)$-
  achievable rate-distortion pair $(R, D)$ over a state-dependent discrete memoryless channel with
  causal feedback satisfies $R = I_{P_X P_S P_{Y \mid X, S}}(X; Y)$ and
  $\mathbb{E}[d(\hat{s}(X, Y), S)] \le D$ for the symbol-by-symbol Bayes optimal estimator
  `optimalStateEstimator` ($\hat{s}(x, y)$).
- **Remark 2 (`\label{rem:range}`, `main.tex:426-428`)**:
  `isac_converse_fails_when_eps_add_delta_ge_one` exhibiting an explicit binary state-reveal
  channel where $(R, D) = (1, 0)$ is $(1, 0)$-achievable ($\varepsilon + \delta = 1$) while the
  marginal channel $P_{Y \mid X}$ has zero mutual information for every input law $P_X$.

## Main declarations

- `isac_converse`, `isac_converse_eq`.
- `isac_converse_fails_when_eps_add_delta_ge_one`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Theorem 1 (`\label{theoISAC}`, `main.tex:414-424, 433-554`): `isac_converse`,
  `isac_converse_eq`.
- Remark 2 (`\label{rem:range}`, `main.tex:426-428`):
  `isac_converse_fails_when_eps_add_delta_ge_one`.

## Formalization Notes

None for Theorem 1 or Remark 2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2507_16384

section MainTheorem

private lemma toReal_marginalStateChannel_apply {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (a : X) (b : Y) :
    (marginalStateChannel pS W a b).toReal = ∑ c : S, (pS c).toReal * (W c a b).toReal := by
  rw [marginalStateChannel_apply_fintype,
    ENNReal.toReal_sum fun c _ ↦ ENNReal.mul_ne_top (pS.apply_ne_top c) ((W c a).apply_ne_top b)]
  exact Finset.sum_congr rfl fun c _ ↦ ENNReal.toReal_mul

private lemma limsup_nonneg_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n : ℕ, 0 ≤ u n)
    (h1 : ∀ n : ℕ, u n ≤ 1) : 0 ≤ Filter.limsup u atTop :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall h0)
    ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun (n : ℕ) ↦
      show u n ≤ 1 from h1 n)⟩

private lemma real_le_two_mul_floor {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (Nat.floor x : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by exact_mod_cast hx))
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {c : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds (c x))) :
    Tendsto (fun i : ℕ ↦ ∑ x ∈ s, f x i) atTop (nhds (∑ x ∈ s, c x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma continuousOn_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ x ∈ s, ContinuousOn (f x) t) :
    ContinuousOn (fun z : ℝ ↦ ∑ x ∈ s, f x z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_pmfShannonEntropyReal_of_pointwise {Y : Type*} [Fintype Y]
    (pSeq : ℕ → PMF Y) (p : PMF Y)
    (hpt : ∀ y : Y, Tendsto (fun i : ℕ ↦ (pSeq i y).toReal) atTop (nhds (p y).toReal)) :
    Tendsto (fun i : ℕ ↦ pmfShannonEntropyReal (pSeq i)) atTop
      (nhds (pmfShannonEntropyReal p)) := by
  simp_rw [pmfShannonEntropyReal_def]
  refine tendsto_finset_sum_local Finset.univ fun y _ ↦ ?_
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hpt y)

/-- **Theorem 1 (`\label{theoISAC}`, `main.tex:414-424, 433-554`)**: for any `ε + δ < 1`, if a
rate-distortion pair `(R, D)` is `(ε, δ)`-achievable over SDMC `(pS, W)` with distortion measure
`d`, then there exists an input PMF `pX : PMF X` satisfying
`R ≤ channelMutualInfo pX (marginalStateChannel pS W)` and
`\mathbb{E}_{P_X P_S P_{Y|XS}}[d(\hat{s}(X, Y), S)] \le D`, where `\hat{s}(x, y)` is the
symbol-by-symbol Bayes optimal state estimator `optimalStateEstimator pS W d`. -/
theorem isac_converse {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ)
    {ε δ R D : ℝ} (hεδ : ε + δ < 1)
    (hach : IsISACAchievable pS W d ε δ R D) :
    ∃ pX : PMF X,
      R ≤ channelMutualInfo pX (marginalStateChannel pS W) ∧
        (∑ x : X, ∑ s : S, ∑ y : Y,
          (pX x).toReal * (pS s).toReal * (W s x y).toReal *
            d (optimalStateEstimator pS W d x y) s) ≤ D := by
  classical
  rw [isISACAchievable_iff] at hach
  rcases hach with ⟨hR, C, herr_lim, hdist_lim⟩
  have hε0 : 0 ≤ ε :=
    (limsup_nonneg_of_nonneg (fun n ↦ isacAvgError_nonneg pS W (C n))
      (fun n ↦ isacAvgError_le_one pS W (C n))).trans herr_lim
  have hδ0 : 0 ≤ δ :=
    (limsup_nonneg_of_nonneg (fun n ↦ isacExcessDistProb_nonneg pS W d (C n) D)
      (fun n ↦ isacExcessDistProb_le_one pS W d (C n) D)).trans hdist_lim
  have hX_ne : Nonempty X := by
    refine ⟨(C 1).encoder ⟨0, msgCount_pos hR⟩ ⟨0, Nat.zero_lt_one⟩ Fin.elim0⟩
  have hY_ne : Nonempty Y := by
    rcases ‹Nonempty S› with ⟨s₀⟩
    rcases hX_ne with ⟨x₀⟩
    exact (W s₀ x₀).support_nonempty.nonempty
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let η : ℝ := (1 - ε - δ) / 2
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
  let α : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))
  let μ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) ^ (-(1 / 4 : ℝ))
  let D' : ℕ → ℝ := fun n ↦ D + 2 * α n
  let C_opt : ∀ n : ℕ, ISACCode X Y S n (msgCount n R) := fun n ↦
    { encoder := (C n).encoder
      decoder := (C n).decoder
      estimator := fun x y i ↦ optimalStateEstimator pS W d (x i) (y i) }
  have hα_pos : ∀ {n : ℕ}, 0 < n → 0 < α n := fun {n} hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hμ_pos : ∀ n : ℕ, 0 < μ n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [μ]
    · simp only [μ, hn.ne', ↓reduceIte]
      exact hα_pos hn
  have hμ_zero : Tendsto μ atTop (nhds 0) := by
    have hα_zero : Tendsto α atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine hα_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [μ, α, hn.ne']
  have hnμ2_eq : ∀ {n : ℕ}, 0 < n → (n : ℝ) * (μ n) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := fun {n} hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [μ, hn.ne', ↓reduceIte]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_one_add' hn_pos.le (by norm_num : (1 : ℝ) + -(1 / 4 : ℝ) * (2 : ℕ) ≠ 0)]
    norm_num
  have hnμ2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (μ n) ^ 2) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hnμ2_eq hn).symm
  let M_d : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ |d p.1 p.2|)
  have herr_ev : ∀ᶠ n in atTop, isacAvgError pS W (C_opt n) < ε + η / 4 := by
    have hev := Filter.eventually_lt_of_limsup_lt
      (herr_lim.trans_lt (lt_add_of_pos_right ε (show (0 : ℝ) < η / 4 by linarith)))
      ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun (n : ℕ) ↦
        show isacAvgError pS W (C n) ≤ 1 from isacAvgError_le_one pS W (C n))⟩
    filter_upwards [hev] with n hn
    exact hn
  have hdist_ev : ∀ᶠ n in atTop, isacExcessDistProb pS W d (C_opt n) (D' n) < δ + η / 2 := by
    have hev := Filter.eventually_lt_of_limsup_lt
      (hdist_lim.trans_lt (lt_add_of_pos_right δ (show (0 : ℝ) < η / 4 by linarith)))
      ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun (n : ℕ) ↦
        show isacExcessDistProb pS W d (C n) D ≤ 1 from isacExcessDistProb_le_one pS W d (C n) D)⟩
    have hslack : Tendsto (fun n : ℕ ↦ 2 * M_d ^ 2 / ((n : ℝ) * (α n) ^ 2)) atTop (nhds 0) := by
      have hμ_sl : Tendsto (fun n : ℕ ↦ 2 * M_d ^ 2 / ((n : ℝ) * (μ n) ^ 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnμ2).const_mul (2 * M_d ^ 2)
      refine hμ_sl.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [α, μ, hn.ne']
    filter_upwards [eventually_gt_atTop 0, hev,
      hslack.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith))] with n hn0 hd_lt hs_lt
    have htr := isacExcessDistProb_optimalStateEstimator_le pS W d hn0 (msgCount_pos hR) (C n)
      (hα_pos hn0) (D := D)
    dsimp only [C_opt, D', M_d] at *
    linarith
  let γ₀ : ℝ := (η / 4) / (1 - η)
  have hγ₀_pos : 0 < γ₀ := div_pos (by linarith) h1m_pos
  have hγ_ev : ∀ᶠ n in atTop,
      γ₀ ≤ ((goodMessages pS W d (C_opt n) (D' n) η).card : ℝ) / (msgCount n R : ℝ) := by
    filter_upwards [herr_ev, hdist_ev] with n he hd
    have hcard := card_goodMessages_ge pS W d (msgCount_pos hR) (C_opt n) (D' n) hη1
    have hnum : isacAvgError pS W (C_opt n) + isacExcessDistProb pS W d (C_opt n) (D' n) ≤
        1 - 5 * η / 4 := by
      dsimp [η] at *; linarith
    have hdiv :
        (isacAvgError pS W (C_opt n) + isacExcessDistProb pS W d (C_opt n) (D' n)) / (1 - η) ≤
          (1 - 5 * η / 4) / (1 - η) :=
      div_le_div_of_nonneg_right hnum h1m_pos.le
    have hsub : γ₀ = 1 - (1 - 5 * η / 4) / (1 - η) := by
      dsimp [γ₀]
      field_simp [h1m_pos.ne']
      ring
    linarith
  have hG_ev : ∀ᶠ n in atTop, (goodMessages pS W d (C_opt n) (D' n) η).Nonempty := by
    filter_upwards [hγ_ev] with n hγ
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hγ
    linarith
  have hΔ_ev : ∀ᶠ n in atTop, ∀ m ∈ goodMessages pS W d (C_opt n) (D' n) η,
      0 < isacTypicalProb pS W d (C_opt n) (D' n) (μ n) m := by
    let K : ℝ := (Fintype.card X * Fintype.card Y * Fintype.card S : ℝ)
    have h4 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) * (μ n) ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hnμ2
    have hinv : Tendsto (fun n : ℕ ↦ K * (4 * ((n : ℝ) * (μ n) ^ 2))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h4).const_mul K
    filter_upwards [eventually_gt_atTop 0,
      hinv.eventually (gt_mem_nhds (half_pos hη0))] with n hn0 hn_lt m hm
    have hdl := delta_lower_bound pS W d (C_opt n) hm
      (fun a b c ↦ sdmc_triple_type_concentrate pS W hn0 (C_opt n) m (hμ_pos n) a b c)
    have hmul_eq : K * (1 / (4 * (n : ℝ) * (μ n) ^ 2)) = K * (4 * ((n : ℝ) * (μ n) ^ 2))⁻¹ := by
      ring
    linarith
  obtain ⟨φ, pX, hG_sub, hΔ_sub, hφ_mono, hφ_pos, htriple_lim, hcond_liminf⟩ :=
    lemma3_subsequence_limit pS W d (fun n ↦ msgCount n R) C_opt D' μ hη0 hμ_pos hμ_zero
      hnμ2 hG_ev hΔ_ev
  have hφ_cast_top : Tendsto (fun i : ℕ ↦ (φ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  refine ⟨pX, ?_, ?_⟩
  · -- Rate bound `R ≤ channelMutualInfo pX (marginalStateChannel pS W)`
    let W_Y := marginalStateChannel pS W
    let pY_seq : ℕ → PMF Y := fun i ↦
      tildeYAvgPMF pS W d (hφ_pos i) (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
        (hG_sub i) (hΔ_sub i)
    have hpY_pt : ∀ b : Y,
        Tendsto (fun i : ℕ ↦ (pY_seq i b).toReal) atTop
          (nhds (channelOutputPMF pX W_Y b).toReal) := fun b ↦ by
      have hid : ∀ i : ℕ,
          (pY_seq i b).toReal =
            ∑ a : X, ∑ c : S,
              expurgatedAvgTripleType pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i) (a, b, c) := fun i ↦ by
        let n_i := φ i
        let pExp := expurgatedJointPMF pS W d (C_opt n_i) (D' n_i) η (μ n_i) (hG_sub i) (hΔ_sub i)
        dsimp [pY_seq]
        rw [toReal_tildeYAvgPMF_apply]
        have hswap :
            (∑ j : Fin n_i, (n_i : ℝ)⁻¹ *
              ∑ m : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η),
                ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
                  if y' j = b then (pExp (m, s, y')).toReal else 0) =
            ∑ m : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η),
              ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
                (pExp (m, s, y')).toReal *
                  ((∑ j : Fin n_i, if y' j = b then (1 : ℝ) else 0) / (n_i : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        rw [hswap]
        simp_rw [expurgatedAvgTripleType_def]
        conv_rhs => enter [2, a]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        conv_rhs => enter [2, a]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        conv_rhs => enter [2, a]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        dsimp only [pExp, n_i]
        simp_rw [← Finset.mul_sum]
        congr 1
        simp_rw [tripleEmpType_eq_div_sum_ite, ← Finset.sum_div]
        congr 1
        conv_rhs => enter [2, x]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hyb : y' j = b
        · simp only [hyb, ↓reduceIte]
          rw [Finset.sum_eq_single (isacInputSeq (C_opt (φ i)) m.1 y' j)]
          · rw [Finset.sum_eq_single (s j)]
            · simp
            · intro c _ hc; simp [hc.symm]
            · intro hc; exact False.elim (hc (Finset.mem_univ (s j)))
          · intro a _ ha
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            simp [ha.symm]
          · intro ha; exact False.elim (ha (Finset.mem_univ (isacInputSeq (C_opt (φ i)) m.1 y' j)))
        · simp only [hyb, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          simp
      simp_rw [hid]
      have hlim_sum :
          Tendsto
            (fun i : ℕ ↦
              ∑ a : X, ∑ c : S,
                expurgatedAvgTripleType pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i) (a, b, c))
            atTop
            (nhds (∑ a : X, ∑ c : S, (pX a).toReal * (pS c).toReal * (W c a b).toReal)) :=
        tendsto_finset_sum_local Finset.univ fun a _ ↦
          tendsto_finset_sum_local Finset.univ fun c _ ↦ htriple_lim a b c
      have heq_out :
          (∑ a : X, ∑ c : S, (pX a).toReal * (pS c).toReal * (W c a b).toReal) =
            (channelOutputPMF pX W_Y b).toReal := by
        rw [toReal_channelOutputPMF_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [W_Y]
        rw [toReal_marginalStateChannel_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rwa [heq_out] at hlim_sum
    have hHY_lim :
        Tendsto (fun i : ℕ ↦ pmfShannonEntropyReal (pY_seq i)) atTop
          (nhds (pmfShannonEntropyReal (channelOutputPMF pX W_Y))) :=
      tendsto_pmfShannonEntropyReal_of_pointwise pY_seq (channelOutputPMF pX W_Y) hpY_pt
    have hsum_ent :
        (∑ a : X, (pX a).toReal * pmfShannonEntropyReal (W_Y a)) ≤
          Filter.liminf
            (fun i : ℕ ↦
              ((φ i : ℝ))⁻¹ *
                condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                  (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                    (hG_sub i) (hΔ_sub i)).toMeasure)
            atTop := hcond_liminf
    let γ_seq : ℕ → ℝ := fun i ↦
      ((goodMessages pS W d (C_opt (φ i)) (D' (φ i)) η).card : ℝ) / (msgCount (φ i) R : ℝ)
    have hγ_sub_ev : ∀ᶠ i in atTop, γ₀ ≤ γ_seq i ∧ γ_seq i ≤ 1 := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually hγ_ev] with i hγ_lo
      refine ⟨hγ_lo, ?_⟩
      dsimp [γ_seq]
      rw [div_le_one (Nat.cast_pos.mpr (msgCount_pos hR))]
      have hcard_le : (goodMessages pS W d (C_opt (φ i)) (D' (φ i)) η).card ≤ msgCount (φ i) R := by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (goodMessages pS W d (C_opt (φ i)) (D' (φ i)) η)
      exact_mod_cast hcard_le
    have hlogγ_lim : Tendsto (fun i : ℕ ↦ ((φ i : ℝ))⁻¹ * Real.log (γ_seq i)) atTop (nhds 0) := by
      have hlo : Tendsto (fun i : ℕ ↦ ((φ i : ℝ))⁻¹ * Real.log γ₀) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hφ_cast_top).mul_const (Real.log γ₀)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hγ_sub_ev] with i ⟨hlo_i, _⟩
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hγ₀_pos hlo_i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      · filter_upwards [hγ_sub_ev] with i ⟨hlo_i, hhi_i⟩
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Real.log_nonpos (hγ₀_pos.trans_le hlo_i).le hhi_i)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hR_bound_ev : ∀ᶠ i in atTop,
        R ≤ (φ i : ℝ)⁻¹ +
          (pmfShannonEntropyReal (pY_seq i) -
            ((φ i : ℝ))⁻¹ *
              condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i)).toMeasure -
            ((φ i : ℝ))⁻¹ * Real.log (γ_seq i)) / Real.log 2 := by
      filter_upwards [eventually_gt_atTop 0] with i hi0
      have hn_pos : (0 : ℝ) < φ i := Nat.cast_pos.mpr (hφ_pos i)
      have hM_pos : (0 : ℝ) < msgCount (φ i) R := Nat.cast_pos.mpr (msgCount_pos hR)
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((φ i : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le hR)
      have hM_eq : msgCount (φ i) R = ⌊(2 : ℝ) ^ ((φ i : ℝ) * R)⌋₊ := by
        rw [msgCount_def]
      have hfloor : (2 : ℝ) ^ ((φ i : ℝ) * R) ≤ 2 * (msgCount (φ i) R : ℝ) := by
        rw [hM_eq]
        exact real_le_two_mul_floor hpow_ge
      have hlog_M : (φ i : ℝ) * R * Real.log 2 ≤ Real.log 2 + Real.log (msgCount (φ i) R : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hfloor
        rw [Real.log_rpow (by norm_num), Real.log_mul (by norm_num) hM_pos.ne'] at h1
        exact h1
      have hfano := rate_fano_upper_bound pS W d (hφ_pos i) (msgCount_pos hR) (C_opt (φ i))
        (D' (φ i)) η (μ (φ i)) (hG_sub i) (hΔ_sub i)
      dsimp only at hfano
      have hcomb :
          (φ i : ℝ) * R * Real.log 2 ≤
            Real.log 2 +
              ((φ i : ℝ) * pmfShannonEntropyReal (pY_seq i) -
                condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                  (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                    (hG_sub i) (hΔ_sub i)).toMeasure -
                Real.log (γ_seq i)) := by
        linarith
      rw [← le_div_iff₀ hlog2_pos] at hcomb
      have hdiv_n :
          R ≤ (Real.log 2 +
            ((φ i : ℝ) * pmfShannonEntropyReal (pY_seq i) -
              condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i)).toMeasure -
              Real.log (γ_seq i))) / Real.log 2 / (φ i : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith
      refine hdiv_n.trans_eq ?_
      field_simp [hn_pos.ne', hlog2_pos.ne']
    rw [channelMutualInfo_def]
    refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
    have hε4 : 0 < ε₀ / 4 := by linarith
    have h1 := hHY_lim.eventually (gt_mem_nhds
      (lt_add_of_pos_right (pmfShannonEntropyReal (channelOutputPMF pX W_Y))
        (mul_pos hε4 hlog2_pos)))
    have hR_lb :
        IsBoundedUnder (· ≥ ·) atTop
          (fun i : ℕ ↦
            ((φ i : ℝ))⁻¹ *
              condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i)).toMeasure) :=
      ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun (i : ℕ) ↦
        show ((φ i : ℝ))⁻¹ *
            condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
              (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i)).toMeasure ≥ 0 from
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (condEntropyRVReal_nonneg _ _ _))⟩
    have h2 : ∀ᶠ i in atTop,
        (∑ a : X, (pX a).toReal * pmfShannonEntropyReal (W_Y a)) - (ε₀ / 4) * Real.log 2 <
          ((φ i : ℝ))⁻¹ *
            condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
              (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i)).toMeasure :=
      Filter.eventually_lt_of_lt_liminf
        (by linarith [hsum_ent, mul_pos hε4 hlog2_pos]) hR_lb
    have h3 := hlogγ_lim.eventually
      (lt_mem_nhds (show -((ε₀ / 4) * Real.log 2) < 0 by linarith [mul_pos hε4 hlog2_pos]))
    have h4 := (tendsto_inv_atTop_zero.comp hφ_cast_top).eventually (gt_mem_nhds hε4)
    obtain ⟨i, hR_i, h1_i, h2_i, h3_i, h4_i⟩ :=
      (hR_bound_ev.and (h1.and (h2.and (h3.and h4)))).exists
    dsimp at h4_i
    have hnum_le :
        pmfShannonEntropyReal (pY_seq i) -
            ((φ i : ℝ))⁻¹ *
              condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                (expurgatedJointPMF pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i)).toMeasure -
            ((φ i : ℝ))⁻¹ * Real.log (γ_seq i) ≤
          (pmfShannonEntropyReal (channelOutputPMF pX W_Y) -
            ∑ a : X, (pX a).toReal * pmfShannonEntropyReal (W_Y a)) +
              3 * ((ε₀ / 4) * Real.log 2) := by
      linarith
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hlog2_pos.le
    have hrhs_eq :
        ((pmfShannonEntropyReal (channelOutputPMF pX W_Y) -
          ∑ a : X, (pX a).toReal * pmfShannonEntropyReal (W_Y a)) +
            3 * ((ε₀ / 4) * Real.log 2)) / Real.log 2 =
          (pmfShannonEntropyReal (channelOutputPMF pX W_Y) -
            ∑ a : X, (pX a).toReal * pmfShannonEntropyReal (W_Y a)) / Real.log 2 +
              3 * (ε₀ / 4) := by
      field_simp [hlog2_pos.ne']
    dsimp only [W_Y] at *
    rw [hrhs_eq] at hdiv_le
    linarith [hR_i, hdiv_le, h4_i]
  · -- Distortion bound `\mathbb{E}[d(\hat{s}(X, Y), S)] \le D`
    have hstep_le : ∀ i : ℕ,
        (∑ a : X, ∑ b : Y, ∑ c : S,
          expurgatedAvgTripleType pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
            (hG_sub i) (hΔ_sub i) (a, b, c) *
            d (optimalStateEstimator pS W d a b) c) ≤ D' (φ i) := fun i ↦ by
      let n_i := φ i
      let pExp := expurgatedJointPMF pS W d (C_opt n_i) (D' n_i) η (μ n_i) (hG_sub i) (hΔ_sub i)
      have hn_pos : (0 : ℝ) < n_i := Nat.cast_pos.mpr (hφ_pos i)
      have hrew :
          (∑ a : X, ∑ b : Y, ∑ c : S,
            expurgatedAvgTripleType pS W d (C_opt n_i) (D' n_i) η (μ n_i)
              (hG_sub i) (hΔ_sub i) (a, b, c) *
              d (optimalStateEstimator pS W d a b) c) =
          ∑ m : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η),
            ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
              (pExp (m, s, y')).toReal *
                avgDistortion d
                  (fun j ↦ optimalStateEstimator pS W d (isacInputSeq (C_opt n_i) m.1 y' j) (y' j))
                  s := by
        let G_idx := goodMessages pS W d (C_opt n_i) (D' n_i) η
        have hprod_abc :
            (∑ a : X, ∑ b : Y, ∑ c : S,
              expurgatedAvgTripleType pS W d (C_opt n_i) (D' n_i) η (μ n_i)
                (hG_sub i) (hΔ_sub i) (a, b, c) *
                d (optimalStateEstimator pS W d a b) c) =
            ∑ abc : X × Y × S,
              expurgatedAvgTripleType pS W d (C_opt n_i) (D' n_i) η (μ n_i)
                (hG_sub i) (hΔ_sub i) abc *
                d (optimalStateEstimator pS W d abc.1 abc.2.1) abc.2.2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type]
        have hprod_msy :
            (∑ m : ↥G_idx, ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
              (pExp (m, s, y')).toReal *
                avgDistortion d
                  (fun j ↦ optimalStateEstimator pS W d (isacInputSeq (C_opt n_i) m.1 y' j) (y' j))
                  s) =
            ∑ msy : ↥G_idx × (Fin n_i → S) × (Fin n_i → Y),
              (pExp msy).toReal *
                avgDistortion d
                  (fun j ↦ optimalStateEstimator pS W d
                    (isacInputSeq (C_opt n_i) msy.1.1 msy.2.2 j) (msy.2.2 j))
                  msy.2.1 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Fintype.sum_prod_type]
        rw [hprod_abc, hprod_msy]
        simp_rw [expurgatedAvgTripleType_def, Finset.sum_mul]
        have hinner_msy : ∀ abc : X × Y × S,
            (∑ m : ↥G_idx, ∑ s' : Fin n_i → S, ∑ y' : Fin n_i → Y,
              (pExp (m, s', y')).toReal *
                tripleEmpType (isacInputSeq (C_opt n_i) m.1 y') y' s' abc.1 abc.2.1 abc.2.2 *
                d (optimalStateEstimator pS W d abc.1 abc.2.1) abc.2.2) =
            ∑ msy : ↥G_idx × (Fin n_i → S) × (Fin n_i → Y),
              (pExp msy).toReal *
                tripleEmpType (isacInputSeq (C_opt n_i) msy.1.1 msy.2.2) msy.2.2 msy.2.1
                  abc.1 abc.2.1 abc.2.2 *
                d (optimalStateEstimator pS W d abc.1 abc.2.1) abc.2.2 := fun abc ↦ by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Fintype.sum_prod_type]
        dsimp only [pExp, G_idx] at hinner_msy
        simp_rw [hinner_msy]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun msy _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [avgDistortion_def, div_eq_inv_mul, Finset.mul_sum]
        simp_rw [tripleEmpType_eq_div_sum_ite, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single
          (isacInputSeq (C_opt n_i) msy.1.1 msy.2.2 j, msy.2.2 j, msy.2.1 j)]
        · simp
        · intro abc _ habc
          split_ifs with h
          · exact False.elim (habc (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).symm)
          · simp
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hrew]
      calc ∑ m : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η),
            ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
              (pExp (m, s, y')).toReal *
                avgDistortion d
                  (fun j ↦ optimalStateEstimator pS W d (isacInputSeq (C_opt n_i) m.1 y' j) (y' j))
                  s
          ≤ ∑ m : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η),
              ∑ s : Fin n_i → S, ∑ y' : Fin n_i → Y,
                (pExp (m, s, y')).toReal * D' n_i := by
            refine Finset.sum_le_sum fun m _ ↦
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun y' _ ↦ ?_
            by_cases hp0 : pExp (m, s, y') = 0
            · simp [hp0]
            · exact mul_le_mul_of_nonneg_left
                (expurgatedJointPMF_decoder_eq pS W d (C_opt n_i) (D' n_i) η (μ n_i)
                  (hG_sub i) (hΔ_sub i) hp0).2.1
                ENNReal.toReal_nonneg
        _ = (∑ z : ↥(goodMessages pS W d (C_opt n_i) (D' n_i) η) × (Fin n_i → S) × (Fin n_i → Y),
              (pExp z).toReal) * D' n_i := by
            rw [Finset.sum_mul, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Fintype.sum_prod_type]
        _ = D' n_i := by rw [PMF.sum_toReal_eq_one pExp, one_mul]
    have hlhs_lim :
        Tendsto
          (fun i : ℕ ↦
            ∑ a : X, ∑ b : Y, ∑ c : S,
              expurgatedAvgTripleType pS W d (C_opt (φ i)) (D' (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i) (a, b, c) *
                d (optimalStateEstimator pS W d a b) c)
          atTop
          (nhds (∑ a : X, ∑ b : Y, ∑ c : S,
            (pX a).toReal * (pS c).toReal * (W c a b).toReal *
              d (optimalStateEstimator pS W d a b) c)) :=
      tendsto_finset_sum_local Finset.univ fun a _ ↦
        tendsto_finset_sum_local Finset.univ fun b _ ↦
          tendsto_finset_sum_local Finset.univ fun c _ ↦
            (htriple_lim a b c).mul_const _
    have hrhs_lim : Tendsto (fun i : ℕ ↦ D' (φ i)) atTop (nhds D) := by
      have hα_lim : Tendsto (fun i : ℕ ↦ α (φ i)) atTop (nhds 0) :=
        (hμ_zero.comp hφ_mono.tendsto_atTop).congr fun i ↦ by simp [α, μ, (hφ_pos i).ne']
      simpa [D'] using tendsto_const_nhds.add (hα_lim.const_mul 2)
    have hlim := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep_le)
    calc ∑ x : X, ∑ s : S, ∑ y : Y,
          (pX x).toReal * (pS s).toReal * (W s x y).toReal *
            d (optimalStateEstimator pS W d x y) s
        = ∑ x : X, ∑ y : Y, ∑ s : S,
            (pX x).toReal * (pS s).toReal * (W s x y).toReal *
              d (optimalStateEstimator pS W d x y) s := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ ≤ D := hlim

/-- **Theorem 1 (verbatim rate equality, `main.tex:417-419`)**:
under the hypotheses of `isac_converse`, there exists an input PMF `pX : PMF X` attaining exact
rate equality `R = channelMutualInfo pX (marginalStateChannel pS W)` and expected distortion `≤ D`
via intermediate value continuity along a convex mixture with a minimum-distortion Dirac input. -/
theorem isac_converse_eq {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ)
    {ε δ R D : ℝ} (hεδ : ε + δ < 1)
    (hach : IsISACAchievable pS W d ε δ R D) :
    ∃ pX : PMF X,
      R = channelMutualInfo pX (marginalStateChannel pS W) ∧
        (∑ x : X, ∑ s : S, ∑ y : Y,
          (pX x).toReal * (pS s).toReal * (W s x y).toReal *
            d (optimalStateEstimator pS W d x y) s) ≤ D := by
  classical
  have hR0 : 0 ≤ R := hach.1
  obtain ⟨pX₀, hR_le, hD_le⟩ := isac_converse pS W d hεδ hach
  have : Nonempty X := pX₀.support_nonempty.nonempty
  let g : X → ℝ := fun x ↦
    ∑ s : S, ∑ y : Y,
      (pS s).toReal * (W s x y).toReal * d (optimalStateEstimator pS W d x y) s
  obtain ⟨x_min, _, hx_min⟩ :=
    Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hg_min_le : g x_min ≤ D := by
    calc g x_min = (∑ x : X, (pX₀ x).toReal) * g x_min := by
          rw [PMF.sum_toReal_eq_one pX₀, one_mul]
      _ = ∑ x : X, (pX₀ x).toReal * g x_min := Finset.sum_mul _ _ _
      _ ≤ ∑ x : X, (pX₀ x).toReal * g x :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hx_min x (Finset.mem_univ x)) ENNReal.toReal_nonneg
      _ = ∑ x : X, ∑ s : S, ∑ y : Y,
            (pX₀ x).toReal * (pS s).toReal * (W s x y).toReal *
              d (optimalStateEstimator pS W d x y) s := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [g]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ D := hD_le
  let W_Y := marginalStateChannel pS W
  let mixPMF : ℝ → PMF X := fun t ↦
    if ht : 0 ≤ t ∧ t ≤ 1 then
      (PMF.pure x_min).mix (a := Real.toNNReal (1 - t)) (b := Real.toNNReal t)
        (by ext; simp [sub_nonneg.mpr ht.2, ht.1]) pX₀
    else pX₀
  let f : ℝ → ℝ := fun t ↦ channelMutualInfo (mixPMF t) W_Y
  have hmix_toReal : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X),
      (mixPMF t x).toReal = (1 - t) * (PMF.pure x_min x).toReal + t * (pX₀ x).toReal := by
    intro t ht x
    have ht' : 0 ≤ t ∧ t ≤ 1 := Set.mem_Icc.mp ht
    dsimp [mixPMF]
    rw [dite_eq_left ht', PMF.mix_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x_min).apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (pX₀.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht'.2), Real.coe_toNNReal _ ht'.1]
    simp [PMF.pure_apply]
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hpt_cont : ∀ x : X,
        ContinuousOn (fun t : ℝ ↦ (mixPMF t x).toReal) (Set.Icc 0 1) := fun x ↦ by
      have hlin :
          ContinuousOn (fun t : ℝ ↦ (1 - t) * (PMF.pure x_min x).toReal + t * (pX₀ x).toReal)
            (Set.Icc 0 1) := by fun_prop
      exact hlin.congr fun t ht ↦ hmix_toReal ht x
    have hout_cont : ∀ y : Y, ContinuousOn (fun t : ℝ ↦ (channelOutputPMF (mixPMF t) W_Y y).toReal)
        (Set.Icc 0 1) := fun y ↦ by
      simp_rw [toReal_channelOutputPMF_apply]
      exact continuousOn_finset_sum_local Finset.univ fun x _ ↦ (hpt_cont x).mul continuousOn_const
    have hH1 : ContinuousOn (fun t : ℝ ↦ pmfShannonEntropyReal (channelOutputPMF (mixPMF t) W_Y))
        (Set.Icc 0 1) := by
      simp_rw [pmfShannonEntropyReal_def]
      exact continuousOn_finset_sum_local Finset.univ fun y _ ↦
        Real.continuous_negMulLog.continuousOn.comp (hout_cont y) (Set.mapsTo_univ _ _)
    have hH2 : ContinuousOn
        (fun t : ℝ ↦ ∑ x : X, (mixPMF t x).toReal * pmfShannonEntropyReal (W_Y x))
        (Set.Icc 0 1) :=
      continuousOn_finset_sum_local Finset.univ fun x _ ↦ (hpt_cont x).mul continuousOn_const
    have hdef : ∀ t : ℝ, f t =
        (pmfShannonEntropyReal (channelOutputPMF (mixPMF t) W_Y) -
          ∑ x : X, (mixPMF t x).toReal * pmfShannonEntropyReal (W_Y x)) / Real.log 2 := fun t ↦
      channelMutualInfo_def (mixPMF t) W_Y
    change ContinuousOn (fun t ↦ f t) (Set.Icc 0 1)
    simp_rw [hdef]
    exact (hH1.sub hH2).div_const _
  have hf0 : f 0 = 0 := by
    have h0 : mixPMF 0 = PMF.pure x_min := by
      ext x
      have h0mem : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
      dsimp [mixPMF]
      rw [dite_eq_left h0mem, PMF.mix_apply]
      simp
    dsimp [f]
    rw [h0, channelMutualInfo_pure]
  have hf1 : f 1 = channelMutualInfo pX₀ W_Y := by
    have h1 : mixPMF 1 = pX₀ := by
      ext x
      have h1mem : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
      dsimp [mixPMF]
      rw [dite_eq_left h1mem, PMF.mix_apply]
      simp
    dsimp [f]
    rw [h1]
  have hR_mem : R ∈ Set.Icc (f 0) (f 1) := ⟨by linarith [hf0], by linarith [hf1]⟩
  obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc zero_le_one hf_cont hR_mem
  refine ⟨mixPMF t₀, hft₀.symm, ?_⟩
  have hdist_mix :
      (∑ x : X, ∑ s : S, ∑ y : Y,
        (mixPMF t₀ x).toReal * (pS s).toReal * (W s x y).toReal *
          d (optimalStateEstimator pS W d x y) s) =
      (1 - t₀) * g x_min +
        t₀ * ∑ x : X, ∑ s : S, ∑ y : Y,
          (pX₀ x).toReal * (pS s).toReal * (W s x y).toReal *
            d (optimalStateEstimator pS W d x y) s := by
    have hrew : ∀ x : X,
        (∑ s : S, ∑ y : Y,
          (mixPMF t₀ x).toReal * (pS s).toReal * (W s x y).toReal *
            d (optimalStateEstimator pS W d x y) s) =
        (1 - t₀) * ((PMF.pure x_min x).toReal * g x) +
          t₀ * ∑ s : S, ∑ y : Y,
            (pX₀ x).toReal * (pS s).toReal * (W s x y).toReal *
              d (optimalStateEstimator pS W d x y) s := fun x ↦ by
      rw [hmix_toReal ht₀ x]
      dsimp [g]
      simp_rw [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_eq_single x_min]
    · simp [PMF.pure_apply]
    · intro x _ hx; simp [PMF.pure_apply, hx]
    · intro hx; exact False.elim (hx (Finset.mem_univ x_min))
  rw [hdist_mix]
  nlinarith [ht₀.1, ht₀.2]

/-- **Remark 2 (`\label{rem:range}`, `main.tex:426-428`)**: Theorem 1 fails when
`\varepsilon + \delta \ge 1`. On `X = Y = S = Bool` with uniform state
`pS = PMF.uniformFintype Bool`, deterministic state-revealing
channel `W s _ = PMF.pure s`, Hamming distortion `d s' s = if s' = s then 0 else 1`, and
`(\varepsilon, \delta) = (1, 0)`, the rate-distortion pair `(R, D) = (1, 0)` is `(1, 0)`-achievable
whereas `channelMutualInfo pX (marginalStateChannel pS W) = 0 < 1` for every `pX : PMF Bool`. -/
theorem isac_converse_fails_when_eps_add_delta_ge_one :
    let pS : PMF Bool := PMF.uniformFintype Bool
    let W : Bool → DiscreteChannel Bool Bool := fun s _ ↦ PMF.pure s
    let d : Bool → Bool → ℝ := fun s' s ↦ if s' = s then (0 : ℝ) else 1
    IsISACAchievable pS W d 1 0 1 0 ∧
      ¬ ∃ pX : PMF Bool, 1 ≤ channelMutualInfo pX (marginalStateChannel pS W) := by
  intro pS W d
  let C : ∀ n : ℕ, ISACCode Bool Bool Bool n (msgCount n 1) := fun n ↦
    { encoder := fun _ _ _ ↦ true
      decoder := fun _ ↦ ⟨0, msgCount_pos zero_le_one⟩
      estimator := fun _ y ↦ y }
  refine ⟨?_, ?_⟩
  · rw [isISACAchievable_iff]
    refine ⟨zero_le_one, C, ?_, ?_⟩
    · have herr_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ isacAvgError pS W (C n)) :=
        ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun (n : ℕ) ↦
          show isacAvgError pS W (C n) ≥ 0 from isacAvgError_nonneg pS W (C n))⟩
      exact Filter.limsup_le_of_le
        herr_bdd.isCoboundedUnder_le
        (Eventually.of_forall fun n ↦ isacAvgError_le_one pS W (C n))
    · have hex_zero : ∀ n : ℕ, isacExcessDistProb pS W d (C n) 0 = 0 := fun n ↦ by
        rw [isacExcessDistProb_def]
        have hcw0 : ∀ m : Fin (msgCount n 1), isacCodewordExcessDist pS W d (C n) 0 m = 0 :=
          fun m ↦ by
            rw [isacCodewordExcessDist_def]
            refine Finset.sum_eq_zero fun ⟨s, y⟩ _ ↦ ?_
            by_cases hsy : s = y
            · subst hsy
              have hdist0 : avgDistortion d s s = 0 := by
                rw [avgDistortion_def]
                have hsum0 : (∑ i : Fin n, d (s i) (s i)) = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by simp [d]
                rw [hsum0, zero_div]
              simp [C, hdist0]
            · have hne_i : ∃ i : Fin n, s i ≠ y i := by
                by_contra hall
                push Not at hall
                exact hsy (funext hall)
              obtain ⟨i₀, hi₀⟩ := hne_i
              have hcond0 : (isacCondPMF pS W (C n) m (s, y)).toReal = 0 := by
                rw [toReal_isacCondPMF_apply]
                have hprod0 :
                    (∏ i : Fin n, (W (s i) (isacInputSeq (C n) m y i) (y i)).toReal) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
                  simp [W, PMF.pure_apply, hi₀.symm]
                rw [hprod0, mul_zero]
              split_ifs <;> [exact hcond0; exact rfl]
        simp [hcw0]
      simp_rw [hex_zero]
      rw [Filter.limsup_const]
  · rintro ⟨pX, hge⟩
    have hmarg : marginalStateChannel pS W = fun _ : Bool ↦ pS := by
      funext x
      rw [marginalStateChannel_def]
      exact pS.bind_pure
    have hout : channelOutputPMF pX (marginalStateChannel pS W) = pS := by
      rw [hmarg, channelOutputPMF_def]
      exact pX.bind_const pS
    have hmi0 : channelMutualInfo pX (marginalStateChannel pS W) = 0 := by
      rw [channelMutualInfo_def, hout, hmarg, ← Finset.sum_mul, PMF.sum_toReal_eq_one pX,
        one_mul, sub_self, zero_div]
    linarith

end MainTheorem

end Papers.arxiv_2507_16384

end
