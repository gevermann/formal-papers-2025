module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.WeaklyDenseMain
public import Papers.arxiv_2503_15723.OnionPolyTime
public import Papers.arxiv_2503_15723.MonotoneMinimax

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Onion Corollaries, Weak Recovery Threshold, and Minimax Theorem (`arxiv-2503.15723`)

Formalizes balanced-graph and expectation-threshold identities (`onionLength_eq_one_of_balanced`,
`phiThresh_zero_eq_onionLayer1`, `phiThresh_zero_eq_iSup`), fine MMSE plateau bounds
(`onionCutUpperThresh`, `onionCutLowerThresh`, `cor_wek_dense_improved*`), the uniform-in-`(i, p)`
main theorem (`thm_inf_main`) and jump remarks (`interval_nonempty_of_cut_gap`,
`cut_gap_ge_four_div_sq`, `cut_gap_of_edges_le_sqrt_log`), sharp weak recovery for delocalized
graphs (`cor_inf_main` and helpers), and `thm_gen` / `thm_gen_fin` under standard Lean axioms.

## Source correspondence

- `non-sparse_iz.tex:173-174`, `208-228`, `236-241`, `413-428`;
  `intro3_iz.tex:75, 91-100, 188-190`; `appendix_iz.tex:667-674`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Computability
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Balanced Graphs and Subgraph Expectation Threshold -/

section BalancedAndZeroThresh

private lemma two_le_of_edgeSet_ncard_pos {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) : 2 ≤ n := by
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hH
  induction e using Sym2.ind with | _ u v =>
  have : u.1 ≠ v.1 := fun h ↦ H.ne_of_adj (H.mem_edgeSet.mp he) (Fin.ext h); omega

private lemma ne_bot_of_edgeSet_ncard_pos {V' : Type*} {H : SimpleGraph V'}
    (hH : 0 < H.edgeSet.ncard) : H ≠ ⊥ := fun h ↦ by simp [h] at hH

private lemma iSup_edge_rpow_le {n : ℕ} {H : SimpleGraph (Fin n)} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ J : SimpleGraph (Fin n), ⊥ < J → J ≤ H →
      (n : ℝ) ^ (- ((J.support.ncard : ℝ) / (J.edgeSet.ncard : ℝ))) ≤ b) :
    (⨆ (J : SimpleGraph (Fin n)) (_ : ⊥ < J) (_ : J ≤ H),
      (n : ℝ) ^ (- ((J.support.ncard : ℝ) / (J.edgeSet.ncard : ℝ)))) ≤ b := by
  refine ciSup_le fun J ↦ ?_
  by_cases hbot : ⊥ < J; swap; · have : IsEmpty (⊥ < J) := ⟨hbot⟩; rwa [Real.iSup_of_isEmpty]
  have : Nonempty (⊥ < J) := ⟨hbot⟩; refine ciSup_le fun _ ↦ ?_
  by_cases hJH : J ≤ H; swap; · have : IsEmpty (J ≤ H) := ⟨hJH⟩; rwa [Real.iSup_of_isEmpty]
  have : Nonempty (J ≤ H) := ⟨hJH⟩; exact ciSup_le fun _ ↦ h J hbot hJH

/-- A balanced nonempty graph `H` has onion length `1` with `onionLayer H 1 = H`
(`non-sparse_iz.tex:173-174`). -/
theorem onionLength_eq_one_of_balanced {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    (hH : 0 < H.edgeSet.ncard)
    (hbal : ∀ J : SimpleGraph V', J ≤ H → ⊥ < J → rhoCut J ⊥ ≤ rhoCut H ⊥) :
    onionLength H = 1 ∧ onionLayer H 1 = H := by
  have huniq := onionLayer_unique (H := H) (J := fun t ↦ if t = 0 then ⊥ else H) (M := 1)
    rfl rfl fun t _ ↦ by
      obtain rfl : t = 0 := (by omega)
      exact ⟨⟨bot_lt_iff_ne_bot.mpr (ne_bot_of_edgeSet_ncard_pos hH), le_rfl,
        fun J' hbot hJH ↦ hbal J' hJH hbot⟩, fun _ hJ' ↦ hJ'.2.1⟩
  exact ⟨huniq.1.symm, (huniq.2 1 le_rfl).symm⟩

/-- Characterization of `φ_0(H)` via the first onion layer `J^(1)` (`non-sparse_iz.tex:189`,
`240`): `φ_0(H) = n ^ (- v(J^(1)) / |J^(1)|)`. -/
theorem phiThresh_zero_eq_onionLayer1 {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) : phiThresh n H 0 = (n : ℝ) ^
      (- (((onionLayer H 1).support.ncard : ℝ) / ((onionLayer H 1).edgeSet.ncard : ℝ))) := by
  have hM := onionLength_pos_iff.mpr (ne_bot_of_edgeSet_ncard_pos hH)
  have h1 : 0 < (onionLayer H 1).edgeSet.ncard := by
    simpa [onionLayer_zero] using edgeSet_ncard_lt_of_lt (onionLayer_strictMono_le hM)
  simpa [onionLayer_zero, SimpleGraph.support_bot, sdiff_bot] using (phiThresh_eq_onionLayer hH
    zero_lt_one hM (by simp) (by simpa using (Nat.cast_pos.mpr h1 : (0 : ℝ) < _))).2

/-- Subgraph expectation threshold identity (`intro3_iz.tex:75, 189`, `non-sparse_iz.tex:240`):
for any nonempty graph `H` on `Fin n`, `φ_0(H) = max_{⊥ < J ≤ H} n ^ (- v(J) / |J|)`. -/
theorem phiThresh_zero_eq_iSup {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard) :
    phiThresh n H 0 = ⨆ (J : SimpleGraph (Fin n)) (_ : ⊥ < J) (_ : J ≤ H),
      (n : ℝ) ^ (- ((J.support.ncard : ℝ) / (J.edgeSet.ncard : ℝ))) := by
  have hn1 : 1 ≤ n := by have := two_le_of_edgeSet_ncard_pos hH; omega
  have hM := onionLength_pos_iff.mpr (ne_bot_of_edgeSet_ncard_pos hH)
  have hJ₁ : ⊥ < onionLayer H 1 := by simpa [onionLayer_zero] using onionLayer_strictMono_le hM
  have h1 : 0 < (onionLayer H 1).edgeSet.ncard := by simpa using edgeSet_ncard_lt_of_lt hJ₁
  refine le_antisymm ?_ (iSup_edge_rpow_le (phiThresh_nonneg n H 0) fun J hbot hJH ↦ ?_)
  · rw [phiThresh_zero_eq_onionLayer1 hH]
    exact le_ciSup_of_le (Finite.bddAbove_range _) _ <| le_ciSup_of_le (Finite.bddAbove_range _)
      hJ₁ <| le_ciSup_of_le (Finite.bddAbove_range _) (onionLayer_le H 1) le_rfl
  · obtain ⟨e, hm⟩ := (Set.ncard_pos (Set.toFinite _)).mp <|
      by simpa using edgeSet_ncard_lt_of_lt hbot
    have hv : 0 < J.support.ncard := by induction e using Sym2.ind with
      | _ u v => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, v, J.mem_edgeSet.mp hm⟩
    rw [show (n : ℝ) ^ (- ((J.support.ncard : ℝ) / (J.edgeSet.ncard : ℝ))) = edgeThresh n
        (rhoCut J ⊥) by rw [edgeThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h
          (rhoCut_pos_of_lt hbot).ne', rhoCut_def, sdiff_bot, SimpleGraph.support_bot,
          Set.sdiff_empty, ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (by exact_mod_cast hv.ne')), ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast], (phiThresh_eq_onionLayer hH zero_lt_one hM (by simp)
          (by simpa using (Nat.cast_pos.mpr h1 : (0 : ℝ) < _))).1]
    exact edgeThresh_mono hn1 (by simpa [onionLayer_zero] using
      (onionLayer_isMaximalRhoMaximizer hM).1.2.2 J hbot hJH)

end BalancedAndZeroThresh

/-! ### 2. Local Small-Clique Splicing and Guarded Sequence Helpers -/

section SmallCliqueSplicing

private noncomputable def smallCliqueSize (n : ℕ) : ℕ :=
  min n (max 2 (Nat.floor (Real.sqrt (Real.log (n : ℝ)))))

private def cliqueSubgraph (n m : ℕ) : SimpleGraph (Fin n) :=
  if h : m ≤ n then (⊤ : SimpleGraph (Fin m)).map (Fin.castLEEmb h) else ⊥

private lemma two_mul_edgeSet_ncard_le_support {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeSet.ncard ≤ G.support.ncard * (G.support.ncard - 1) := by
  classical
  have h2 := (SimpleGraph.card_edgeFinset_induce_support (G := G)).symm.le.trans
    (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G.induce G.support))
  rw [show G.edgeFinset.card = G.edgeSet.ncard by rw [← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset], show Fintype.card G.support = G.support.ncard by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq], Nat.choose_two_right] at h2
  have := Nat.mul_div_cancel' (Nat.even_mul_pred_self G.support.ncard).two_dvd; omega

private lemma support_ncard_cliqueSubgraph {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (cliqueSubgraph n m).support.ncard = m := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm2
  simp only [cliqueSubgraph, hmn, ↓reduceDIte, SimpleGraph.support_map, Set.ncard_image_of_injective
    _ (Fin.castLEEmb hmn).injective, SimpleGraph.support_top_of_nontrivial, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma edgeSet_ncard_cliqueSubgraph {n m : ℕ} (hmn : m ≤ n) :
    (cliqueSubgraph n m).edgeSet.ncard = m.choose 2 := by
  classical
  simp only [cliqueSubgraph, hmn, ↓reduceDIte, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ (Fin.castLEEmb hmn).sym2Map.injective]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma smallCliqueSize_tendsto :
    Filter.Tendsto smallCliqueSize Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (B + 1 : ℝ)
  exact ⟨max N₁ B, fun n hn ↦ le_min ((le_max_right N₁ B).trans hn) <| (Nat.le_floor <| by
    have h := hN₁ n ((le_max_left N₁ B).trans hn)
    change (B + 1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) at h; linarith).trans
    (le_max_right _ _)⟩

private lemma auxSmallClique_isWeaklyDense :
    IsWeaklyDense (fun n ↦ cliqueSubgraph n (smallCliqueSize n)) := by
  rw [isWeaklyDense_def]; refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
      smallCliqueSize_tendsto).atTop_div_const (by norm_num : (0 : ℝ) < 8))
  filter_upwards [smallCliqueSize_tendsto.eventually_ge_atTop 4] with n hm4
  let m := smallCliqueSize n; have hmn : m ≤ n := min_le_left _ _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h2 := congrArg Real.log (Real.mul_self_sqrt hm0.le)
    rw [Real.log_mul hs0.ne' hs0.ne'] at h2; linarith [Real.log_le_sub_one_of_pos hs0]
  rw [edgeSet_ncard_cliqueSubgraph hmn, support_ncard_cliqueSubgraph (by omega) hmn,
    Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num)]
  push_cast [show 1 ≤ m by omega]; simp only [Function.comp_apply]
  have hsq := Real.mul_self_sqrt hm0.le; have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  rw [show ((m : ℝ) * ((m : ℝ) - 1) / 2) / ((m : ℝ) * Real.log (m : ℝ)) =
    ((m : ℝ) - 1) / (2 * Real.log (m : ℝ)) by field_simp [hm0.ne'],
    show Real.sqrt (m : ℝ) / 8 = ((m : ℝ) / 2) / (4 * Real.sqrt (m : ℝ)) by
      field_simp [hs0.ne']; nlinarith]
  exact div_le_div₀ (by linarith) (by linarith)
    (mul_pos two_pos (Real.log_pos (by linarith))) (by linarith)

private lemma phiThresh_auxSmallClique_zero_tendsto :
    Filter.Tendsto (fun n ↦ phiThresh n (cliqueSubgraph n (smallCliqueSize n)) 0)
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsq))
    (Filter.Eventually.of_forall fun n ↦ phiThresh_nonneg n _ 0) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    (hsq.eventually_ge_atTop 2).mono fun _ h ↦ Nat.le_floor h] with n hn hf2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let m := smallCliqueSize n
  have hm_eq : m = Nat.floor (Real.sqrt (Real.log (n : ℝ))) := by
    have hsn : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr
      ⟨by positivity, by have := Real.log_le_sub_one_of_pos hn0; nlinarith⟩
    dsimp only [m, smallCliqueSize]; rw [max_eq_right hf2, min_eq_right (Nat.floor_le_of_le hsn)]
  have hm2 : 2 ≤ m := hm_eq ▸ hf2; have hmn : m ≤ n := min_le_left _ _
  have hH : 0 < (cliqueSubgraph n m).edgeSet.ncard := by
    rw [edgeSet_ncard_cliqueSubgraph hmn, Nat.choose_two_right]
    exact Nat.div_pos (Nat.mul_le_mul hm2 (by omega : 1 ≤ m - 1)) zero_lt_two
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hm2)
  have hphi_le : phiThresh n (cliqueSubgraph n m) 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / ((m : ℝ) - 1)) := by
    rw [phiThresh_zero_eq_iSup hH]; refine iSup_edge_rpow_le (by positivity) fun J hbot hJH ↦ ?_
    have he : 0 < J.edgeSet.ncard := by simpa using edgeSet_ncard_lt_of_lt hbot
    have hv : J.support.ncard ≤ m := by
      rw [← support_ncard_cliqueSubgraph hm2 hmn]
      exact Set.ncard_le_ncard (SimpleGraph.support_mono hJH) (Set.toFinite _)
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hm1 (Nat.cast_pos.mpr he),
      ← (by rw [Nat.cast_sub (by omega), Nat.cast_one] : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1)]
    exact_mod_cast (two_mul_edgeSet_ncard_le_support J).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hv 1))
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine hphi_le.trans ?_
  rw [Real.rpow_def_of_pos hn0, show Real.log (n : ℝ) * (-(2 : ℝ) / ((m : ℝ) - 1)) =
    -((2 : ℝ) * Real.log (n : ℝ) / ((m : ℝ) - 1)) by ring]
  refine Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hm1).mpr ?_))
  have hml : (m : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := hm_eq ▸ Nat.floor_le (Real.sqrt_nonneg _)
  dsimp only; nlinarith [Real.mul_self_sqrt hlog.le, Real.sqrt_nonneg (Real.log (n : ℝ))]

private lemma isWeaklyDense_if_splice {H₁ H₂ : (n : ℕ) → SimpleGraph (Fin n)}
    (h1 : IsWeaklyDense H₁) (h2 : IsWeaklyDense H₂) (P : ℕ → Prop) :
    IsWeaklyDense (fun n ↦ by classical exact if P n then H₁ n else H₂ n) := by
  rw [isWeaklyDense_def, Filter.tendsto_atTop] at h1 h2 ⊢
  intro C; filter_upwards [h1 C, h2 C] with n hn1 hn2
  by_cases hPn : P n <;> simp [hPn, hn1, hn2]

private lemma not_frequently_difficulty {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    (P : ℕ → Prop) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hP : ∀ n, P n → ∃ q ∈ Set.Ico (0 : ℝ) 1, ∃ p : unitInterval,
      (1 + δ) * phiThresh n (H n) q ≤ (p : ℝ) ∧ plantedSubgraphMMSE n (H n) p < 1 - q - η) :
    ¬ ∃ᶠ n in Filter.atTop, P n := by
  classical
  intro hfreq
  let qS (n : ℕ) : ℝ := if h : P n then (hP n h).choose else 0
  let pS (n : ℕ) : unitInterval := if h : P n then (hP n h).choose_spec.2.choose else 1
  have hsm := (phiThresh_auxSmallClique_zero_tendsto.eventually_le_const
    (by positivity : (0 : ℝ) < (1 + δ)⁻¹)).mono fun n hn ↦
    (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (mul_inv_cancel₀ (by linarith))
  have hdiff := thm_lem_difficulty_seq (isWeaklyDense_if_splice hH auxSmallClique_isWeaklyDense P)
    (q := qS) (p := pS) (Filter.Eventually.of_forall fun n ↦ by
      dsimp only [qS]; split_ifs with h; exacts [(hP n h).choose_spec.1, ⟨le_rfl, zero_lt_one⟩])
    hδ (hsm.mono fun n hs ↦ by
      dsimp only [qS, pS]; split_ifs with h
      exacts [(hP n h).choose_spec.2.choose_spec.1, hs]) η hη
  obtain ⟨n, hn, hd⟩ := (hfreq.and_eventually hdiff).exists
  simp only [qS, pS, hn, ↓reduceDIte, ↓reduceIte] at hd
  linarith [(hP n hn).choose_spec.2.choose_spec.2]

private lemma not_frequently_ease {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    (P : ℕ → Prop) {δ η : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hP : ∀ n, P n → ∃ q ∈ Set.Ico (0 : ℝ) 1, ∃ p : unitInterval,
      (p : ℝ) ≤ (1 - δ) * phiTildeThresh n (H n) q ∧ 1 - q + η < plantedSubgraphMMSE n (H n) p) :
    ¬ ∃ᶠ n in Filter.atTop, P n := by
  classical
  intro hfreq
  let qS (n : ℕ) : ℝ := if h : P n then (hP n h).choose else 0
  let pS (n : ℕ) : unitInterval := if h : P n then (hP n h).choose_spec.2.choose else 0
  have hease := thm_lem_ease_seq hH (q := qS) (p := pS) (Filter.Eventually.of_forall fun n ↦ by
    dsimp only [qS]; split_ifs with h; exacts [(hP n h).choose_spec.1, ⟨le_rfl, zero_lt_one⟩])
    hδ (Filter.Eventually.of_forall fun n ↦ by
      dsimp only [pS, qS]; split_ifs with h
      · exact (hP n h).choose_spec.2.choose_spec.1
      · rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, phiTildeThresh_eq_phiThresh _ le_rfl]
        exact mul_nonneg (by linarith [hδ.2]) (phiThresh_nonneg n (H n) 0)) η hη
  obtain ⟨n, hn, he⟩ := (hfreq.and_eventually hease).exists
  simp only [qS, pS, hn, ↓reduceDIte] at he
  linarith [(hP n hn).choose_spec.2.choose_spec.2]

end SmallCliqueSplicing

/-! ### 3. Fine MMSE Plateau Characterization (`cor:wek-dense-improved`) & `thm:inf_main` -/

section WeaklyDenseImprovedAndMain

/-- Upper threshold endpoint `n^{-|V(J^(t)) \ V(J^(t-1))| / |J^(t) \ J^(t-1)|}` for `t ≥ 1`,
and `1` for `t = 0` (`non-sparse_iz.tex:215, 217`). -/
noncomputable def onionCutUpperThresh (n : ℕ) (H : SimpleGraph (Fin n)) (t : ℕ) : ℝ :=
  if t = 0 then 1 else (n : ℝ) ^ (- ((((onionLayer H t).support \
    (onionLayer H (t - 1)).support).ncard : ℝ) /
      (((onionLayer H t) \ (onionLayer H (t - 1))).edgeSet.ncard : ℝ)))

lemma onionCutUpperThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) (t : ℕ) :
    onionCutUpperThresh n H t = if t = 0 then 1 else (n : ℝ) ^ (- ((((onionLayer H t).support \
      (onionLayer H (t - 1)).support).ncard : ℝ) /
        (((onionLayer H t) \ (onionLayer H (t - 1))).edgeSet.ncard : ℝ))) := by rfl

@[simp] lemma onionCutUpperThresh_zero (n : ℕ) (H : SimpleGraph (Fin n)) :
    onionCutUpperThresh n H 0 = 1 := by simp [onionCutUpperThresh_def]

@[simp] lemma onionCutUpperThresh_succ (n : ℕ) (H : SimpleGraph (Fin n)) (t : ℕ) :
    onionCutUpperThresh n H (t + 1) = (n : ℝ) ^ (- ((((onionLayer H (t + 1)).support \
      (onionLayer H t).support).ncard : ℝ) /
        (((onionLayer H (t + 1)) \ (onionLayer H t)).edgeSet.ncard : ℝ))) := by
  simp [onionCutUpperThresh_def]

/-- Lower threshold endpoint `onionCutUpperThresh n H (t + 1)` when `t < onionLength H`,
and `0` otherwise (`non-sparse_iz.tex:215, 221`). -/
noncomputable def onionCutLowerThresh (n : ℕ) (H : SimpleGraph (Fin n)) (t : ℕ) : ℝ :=
  if t < onionLength H then onionCutUpperThresh n H (t + 1) else 0

lemma onionCutLowerThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) (t : ℕ) :
    onionCutLowerThresh n H t = if t < onionLength H then onionCutUpperThresh n H (t + 1)
      else 0 := by rfl

lemma onionCutLowerThresh_of_lt {n : ℕ} {H : SimpleGraph (Fin n)} {t : ℕ}
    (ht : t < onionLength H) : onionCutLowerThresh n H t = onionCutUpperThresh n H (t + 1) := by
  simp [onionCutLowerThresh_def, ht]

lemma onionCutLowerThresh_of_le {n : ℕ} {H : SimpleGraph (Fin n)} {t : ℕ}
    (ht : onionLength H ≤ t) : onionCutLowerThresh n H t = 0 := by
  simp [onionCutLowerThresh_def, Nat.not_lt.mpr ht]

@[simp] lemma onionCutLowerThresh_onionLength (n : ℕ) (H : SimpleGraph (Fin n)) :
    onionCutLowerThresh n H (onionLength H) = 0 := onionCutLowerThresh_of_le le_rfl

private lemma onionLayer_ratio_lt_succ {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {t : ℕ} (ht : t < onionLength H) :
    ((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard <
      ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) / H.edgeSet.ncard :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (edgeSet_ncard_lt_of_lt (onionLayer_strictMono_le ht)))
    (Nat.cast_pos.mpr hH)

private lemma onionLayer_ratio_lt_one {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {t : ℕ} (ht : t < onionLength H) :
    ((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard < 1 := by
  rw [div_lt_one (Nat.cast_pos.mpr hH)]; conv_rhs => rw [← onionLayer_onionLength H]
  exact_mod_cast edgeSet_ncard_lt_of_lt (onionLayer_strictMono ht le_rfl)

private lemma onionLayer_ratio_le_one {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) (t : ℕ) :
    ((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hH)).mpr <| Nat.cast_le.mpr <|
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (onionLayer_le H t)) (Set.toFinite _)

private lemma phiThresh_at_onionLayer_eq {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {t : ℕ} (ht : t < onionLength H) : phiThresh n H
      (((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard) =
        onionCutUpperThresh n H (t + 1) := by
  have hk : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr hH
  have hmul : ((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard * H.edgeSet.ncard =
      (onionLayer H t).edgeSet.ncard := div_mul_cancel₀ _ hk.ne'
  rw [(phiThresh_eq_onionLayer hH (onionLayer_ratio_lt_one hH ht) ht hmul.symm.le
    (hmul.symm ▸ Nat.cast_lt.mpr (edgeSet_ncard_lt_of_lt (onionLayer_strictMono_le ht)))).2,
    onionCutUpperThresh_succ]

private lemma phiThresh_on_onionCut_eq {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {t : ℕ} (ht : t < onionLength H) {q : ℝ}
    (hq : q ∈ Set.Ico (((onionLayer H t).edgeSet.ncard : ℝ) / H.edgeSet.ncard)
      (((onionLayer H (t + 1)).edgeSet.ncard : ℝ) / H.edgeSet.ncard)) :
    phiThresh n H q = onionCutUpperThresh n H (t + 1) := by
  rw [phiThresh_const_on_onionInterval hH ht hq, ← phiThresh_const_on_onionInterval hH ht
    ⟨le_rfl, onionLayer_ratio_lt_succ hH ht⟩, phiThresh_at_onionLayer_eq hH ht]

private lemma phiThresh_pos_of_lt {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < phiThresh n H q := by
  rw [← phiTildeThresh_eq_phiThresh _ hq0]; exact phiTildeThresh_pos hH hq0 hq1

private lemma uniform_onion_plateau {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    let M (n : ℕ) := onionLength (H n)
    let q (n i : ℕ) : ℝ := ((onionLayer (H n) i).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)
    ∀ᶠ n in Filter.atTop, (∀ i < M n, ∀ p : unitInterval,
      (1 + ε) * phiThresh n (H n) (q n (i + 1)) ≤ (p : ℝ) →
      (p : ℝ) ≤ (1 - ε) * phiThresh n (H n) (q n i) →
      |plantedSubgraphMMSE n (H n) p - (1 - q n (i + 1))| ≤ η) ∧
      (∀ p : unitInterval, (1 + ε) * phiThresh n (H n) 0 ≤ (p : ℝ) →
        |plantedSubgraphMMSE n (H n) p - 1| ≤ η) := by
  classical
  let M (n : ℕ) := onionLength (H n)
  let q (n i : ℕ) : ℝ := ((onionLayer (H n) i).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)
  refine Filter.Eventually.and ?_ ?_
  · by_cases hε1 : 1 ≤ ε
    · filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk i hi p _ hhi
      have hp0 : p = 0 := Subtype.ext (le_antisymm (hhi.trans (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (phiThresh_nonneg n (H n) (q n i)))) p.2.1)
      have hiM : i + 1 = M n := by_contra fun hne ↦ by
        linarith [mul_pos (by linarith : 0 < 1 + ε) (phiThresh_pos_of_lt hk (by positivity)
          (onionLayer_ratio_lt_one hk (lt_of_le_of_ne hi hne))), mul_nonpos_of_nonpos_of_nonneg
          (by linarith : 1 - ε ≤ 0) (phiThresh_nonneg n (H n) (q n i))]
      have hq1 : ((onionLayer (H n) (i + 1)).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ) = 1 :=
        by rw [hiM, onionLayer_onionLength, div_self (Nat.cast_pos.mpr hk).ne']
      rw [hp0, plantedSubgraphMMSE_zero_prob, hq1]; simpa using hη.le
    · push Not at hε1
      let bad (R : ℕ → ℕ → unitInterval → Prop) (n : ℕ) : Prop :=
        0 < (H n).edgeSet.ncard ∧ ∃ i < M n, ∃ p : unitInterval,
          (1 + ε) * phiThresh n (H n) (q n (i + 1)) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ (1 - ε) * phiThresh n (H n) (q n i) ∧ R n i p
      have hno_up := not_frequently_ease hH
        (bad fun n i p ↦ 1 - q n (i + 1) + η < plantedSubgraphMMSE n (H n) p)
        ⟨hε, hε1⟩ (by linarith : 0 < η / 4) fun n ⟨hk, i, hi, p, _, _, _⟩ ↦ by
        let q' := max (q n i) (q n (i + 1) - η / 2)
        have hIco : q' ∈ Set.Ico (q n i) (q n (i + 1)) :=
          ⟨le_max_left _ _, max_lt (onionLayer_ratio_lt_succ hk hi) (by linarith)⟩
        have hq'0 : 0 ≤ q' := le_trans (by dsimp only [q]; positivity) hIco.1
        refine ⟨q', ⟨hq'0, hIco.2.trans_le (onionLayer_ratio_le_one hk _)⟩, p,
          by rwa [phiTildeThresh_eq_phiThresh _ hq'0, phiThresh_on_onionCut_eq hk hi hIco,
            ← phiThresh_at_onionLayer_eq hk hi],
          by linarith [le_max_right (q n i) (q n (i + 1) - η / 2)]⟩
      have hno_lo := not_frequently_difficulty hH
        (bad fun n i p ↦ plantedSubgraphMMSE n (H n) p < 1 - q n (i + 1) - η)
        hε (half_pos hη) fun n ⟨hk, i, hi, p, hp_lo, _, _⟩ ↦ by
        have hilt : i + 1 < M n := lt_of_le_of_ne hi fun hne ↦ by
          have hq1 : q n (i + 1) = 1 := by dsimp only [q]; rw [hne, onionLayer_onionLength,
            div_self (Nat.cast_pos.mpr hk).ne']
          linarith [plantedSubgraphMMSE_nonneg n (H n) p]
        exact ⟨q n (i + 1), ⟨by dsimp only [q]; positivity, onionLayer_ratio_lt_one hk hilt⟩, p,
          hp_lo, by linarith⟩
      rw [Filter.not_frequently] at hno_up hno_lo
      filter_upwards [hH.eventually_edgeSet_ncard_pos, hno_up, hno_lo]
        with n hk hup hlo i hi p hp_lo hp_hi
      rw [abs_le]; exact ⟨not_lt.mp fun h ↦ hlo ⟨hk, i, hi, p, hp_lo, hp_hi, by linarith⟩,
        not_lt.mp fun h ↦ hup ⟨hk, i, hi, p, hp_lo, hp_hi, by linarith⟩⟩
  · have hno_z := not_frequently_difficulty hH (fun n ↦ ∃ p : unitInterval,
        (1 + ε) * phiThresh n (H n) 0 ≤ (p : ℝ) ∧ plantedSubgraphMMSE n (H n) p < 1 - η)
      hε (half_pos hη) fun _ ⟨p, hp0, _⟩ ↦ ⟨0, ⟨le_rfl, zero_lt_one⟩, p, hp0, by linarith⟩
    rw [Filter.not_frequently] at hno_z; filter_upwards [hno_z] with n hnz p hp0
    rw [abs_le]; exact ⟨not_lt.mp fun h ↦ hnz ⟨p, hp0, by linarith⟩,
      by linarith [plantedSubgraphMMSE_le_one n (H n) p]⟩

/-- Unified version of `cor:wek-dense-improved` (`non-sparse_iz.tex:208-222`,
`appendix_iz.tex:667-674`), covering any sequence `t n ≤ onionLength (H n)`. -/
theorem cor_wek_dense_improved_any {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {t : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, t n ≤ onionLength (H n)) {δ : ℝ} (hδ : 0 < δ)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n in Filter.atTop, (1 + δ) * onionCutLowerThresh n (H n) (t n)
      ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ (1 - δ) * onionCutUpperThresh n (H n) (t n)) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n) -
      (1 - ((onionLayer (H n) (t n)).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro η hη; refine Filter.eventually_atTop.mp ?_
  filter_upwards [hH.eventually_edgeSet_ncard_pos, ht, hp,
    uniform_onion_plateau hH hδ (half_pos hη)] with n hk htn hpn ⟨hu1, hu2⟩
  rw [Real.dist_eq, sub_zero]; refine lt_of_le_of_lt ?_ (half_lt_self hη)
  by_cases ht0 : t n = 0
  · have hM := onionLength_pos_iff.mpr (ne_bot_of_edgeSet_ncard_pos hk)
    rw [ht0, onionCutLowerThresh_of_lt hM, ← phiThresh_at_onionLayer_eq hk hM,
      onionLayer_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, Nat.cast_zero, zero_div] at hpn
    simpa [ht0, onionLayer_zero] using hu2 (p n) hpn.1
  · have hiM : t n - 1 < onionLength (H n) := by omega
    have hsucc : t n - 1 + 1 = t n := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
    have hhi := phiThresh_at_onionLayer_eq hk hiM; rw [hsucc] at hhi; rw [← hhi] at hpn
    have hlo : onionCutLowerThresh n (H n) (t n) = phiThresh n (H n)
        (((onionLayer (H n) (t n)).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) := by
      by_cases hlt : t n < onionLength (H n)
      · rw [onionCutLowerThresh_of_lt hlt, phiThresh_at_onionLayer_eq hk hlt]
      · rw [onionCutLowerThresh_of_le (by omega), show t n = onionLength (H n) by omega,
          onionLayer_onionLength, div_self (Nat.cast_pos.mpr hk).ne', phiThresh_one]
    nth_rw 2 [← hsucc] at hlo; simpa [hsucc] using hu1 (t n - 1) hiM (p n) (hlo ▸ hpn.1) hpn.2

/-- Part (a) of `cor:wek-dense-improved` (`non-sparse_iz.tex:209-220`): `t n < onionLength`. -/
theorem cor_wek_dense_improved_lt {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {t : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, t n < onionLength (H n)) {δ : ℝ} (hδ : 0 < δ)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n in Filter.atTop,
      (1 + δ) * onionCutUpperThresh n (H n) (t n + 1) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (1 - δ) * onionCutUpperThresh n (H n) (t n)) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n) -
      (1 - ((onionLayer (H n) (t n)).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)))
      Filter.atTop (nhds 0) :=
  cor_wek_dense_improved_any hH (ht.mono fun _ h ↦ h.le) hδ <|
    (ht.and hp).mono fun _ ⟨htn, hpn⟩ ↦ by simpa [onionCutLowerThresh_of_lt htn] using hpn

/-- Part (b) ("Moreover") of `cor:wek-dense-improved` (`non-sparse_iz.tex:221`):
below `(1 - δ) * onionCutUpperThresh n (H n) (onionLength (H n))`, `MMSE_n(p_n) → 0`. -/
theorem cor_wek_dense_improved_full {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {δ : ℝ} (hδ : 0 < δ) {p : ℕ → unitInterval} (hp : ∀ᶠ n in Filter.atTop,
      (p n : ℝ) ≤ (1 - δ) * onionCutUpperThresh n (H n) (onionLength (H n))) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 0) := by
  refine (cor_wek_dense_improved_any hH (t := fun n ↦ onionLength (H n))
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) hδ (hp.mono fun n hpn ↦ by
      rw [onionCutLowerThresh_onionLength, mul_zero]; exact ⟨(p n).2.1, hpn⟩)).congr' ?_
  filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk
  rw [onionLayer_onionLength, div_self (Nat.cast_pos.mpr hk).ne', sub_self, sub_zero]

/-- Corollary `cor:wek-dense-improved` (`non-sparse_iz.tex:208-222`, `appendix_iz.tex:667-674`):
fine MMSE plateau bounds across onion intervals and full recovery below the last cut. -/
theorem cor_wek_dense_improved {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H) :
    (∀ (t : ℕ → ℕ), (∀ᶠ n in Filter.atTop, t n < onionLength (H n)) →
      ∀ {δ : ℝ}, 0 < δ → ∀ (p : ℕ → unitInterval),
        (∀ᶠ n in Filter.atTop, (1 + δ) * onionCutUpperThresh n (H n) (t n + 1) ≤ (p n : ℝ) ∧
          (p n : ℝ) ≤ (1 - δ) * onionCutUpperThresh n (H n) (t n)) →
        Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n) -
          (1 - ((onionLayer (H n) (t n)).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)))
          Filter.atTop (nhds 0)) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ (p : ℕ → unitInterval),
      (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - δ) * onionCutUpperThresh n (H n) (onionLength (H n)))
      → Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 0)) :=
  ⟨fun _ ht {_} hδ _ hp ↦ cor_wek_dense_improved_lt hH ht hδ hp,
   fun {_} hδ _ hp ↦ cor_wek_dense_improved_full hH hδ hp⟩

/-- Main theorem `thm:inf_main` (`intro3_iz.tex:91-100`): onion breakpoints `0 = q_0 < ⋯ < q_M = 1`
govern uniform MMSE plateaus and are computable in `poly(n)` time via `onionDecomp`. -/
theorem thm_inf_main {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {ε : ℝ} (hε : 0 < ε) :
    let M : ℕ → ℕ := fun n ↦ onionLength (H n)
    let q : ℕ → ℕ → ℝ := fun n i ↦
      ((onionLayer (H n) i).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)
    (∀ᶠ n in Filter.atTop, 1 ≤ M n ∧ M n ≤ (H n).edgeSet.ncard ∧ q n 0 = 0 ∧ q n (M n) = 1 ∧
      StrictMonoOn (q n) (Finset.range (M n + 1))) ∧
    (∀ η > 0, ∀ᶠ n in Filter.atTop,
      (∀ i < M n, ∀ p : unitInterval, (1 + ε) * phiThresh n (H n) (q n (i + 1)) ≤ (p : ℝ) →
        (p : ℝ) ≤ (1 - ε) * phiThresh n (H n) (q n i) →
        |plantedSubgraphMMSE n (H n) p - (1 - q n (i + 1))| ≤ η) ∧
      (∀ p : unitInterval, (1 + ε) * phiThresh n (H n) 0 ≤ (p : ℝ) →
        |plantedSubgraphMMSE n (H n) p - 1| ≤ η)) ∧
    (ComputableInPolyTime SimpleGraph.encodeFinGraph encodeOnionDecomp onionDecomp ∧
      (∀ n, (SimpleGraph.encodeFinGraph ⟨n, H n⟩).length = n * n) ∧
      ∀ᶠ n in Filter.atTop, (onionDecomp ⟨n, H n⟩).discontinuities.length = M n ∧
        ∀ (i : ℕ) (hi : i < (onionDecomp ⟨n, H n⟩).discontinuities.length),
          let d := (onionDecomp ⟨n, H n⟩).discontinuities[i]
          q n i = (d.layerEdges : ℝ) / (d.totalEdges : ℝ) ∧
          q n (i + 1) = ((d.layerEdges + d.cutEdges : ℕ) : ℝ) / (d.totalEdges : ℝ) ∧
          phiThresh n (H n) (q n i) = ((onionDecomp ⟨n, H n⟩).ambientN : ℝ) ^
            (- ((d.cutVertices : ℝ) / (d.cutEdges : ℝ)))) := by
  refine ⟨?_, fun _ hη ↦ uniform_onion_plateau hH hε hη, computableInPolyTime_onionDecomp,
    fun n ↦ SimpleGraph.length_encodeFinGraph ⟨n, H n⟩, ?_⟩
  · filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk
    refine ⟨onionLength_pos_iff.mpr (ne_bot_of_edgeSet_ncard_pos hk),
      onionLength_le_edgeSet_ncard (H n), by simp [onionLayer_zero],
      by rw [onionLayer_onionLength, div_self (Nat.cast_pos.mpr hk).ne'], fun _ _ _ hb hab ↦
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (edgeSet_ncard_lt_of_lt (onionLayer_strictMono
          hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))))) (Nat.cast_pos.mpr hk)⟩
  · filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk
    refine ⟨by simp [onionDecomp_def], fun i hi ↦ ?_⟩
    have hiM : i < onionLength (H n) := by simpa [onionDecomp_def] using hi
    have hadd := (edgeSet_sdiff_ncard_add (bot_le : ⊥ ≤ onionLayer (H n) i)
      (onionLayer_mono (H n) (Nat.le_add_right i 1))).symm
    simp only [sdiff_bot, onionDecomp_def, List.getElem_map, List.getElem_range, true_and] at hadd ⊢
    exact ⟨by rw [hadd],
      by simpa [onionCutUpperThresh_succ] using phiThresh_at_onionLayer_eq hk hiM⟩

/-- Jump non-vacuity helper (`rem:jump`, `non-sparse_iz.tex:211-228`): an `Ω(1 / log n)` gap in
reciprocal cut densities implies a nonempty `(1 ± δ)` interval for small `δ > 0`. -/
theorem interval_nonempty_of_cut_gap {n : ℕ} (hn : 2 ≤ n) {c v₁ v₂ e₁ e₂ δ : ℝ}
    (hc : 0 < c) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hgap : c / Real.log (n : ℝ) ≤ v₂ / e₂ - v₁ / e₁)
    (hδ0 : 0 < δ) (hδ : δ < (1 - Real.exp (-c)) / (1 + Real.exp (-c))) :
    (1 + δ) * (n : ℝ) ^ (-(v₂ / e₂)) ≤ (1 - δ) * (n : ℝ) ^ (-(v₁ / e₁)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiff : v₂ / e₂ - v₁ / e₁ = (v₂ * e₁ - v₁ * e₂) / (e₁ * e₂) := by
    field_simp [he₁.ne', he₂.ne']
  have hc_le : c ≤ Real.log (n : ℝ) * (v₂ / e₂) - Real.log (n : ℝ) * (v₁ / e₁) := by
    rw [← mul_sub, hdiff]; exact ((div_le_iff₀ hlog).mp (hdiff ▸ hgap)).trans_eq (mul_comm _ _)
  have hexp1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hexp : (n : ℝ) ^ (-(v₂ / e₂)) ≤ Real.exp (-c) * (n : ℝ) ^ (-(v₁ / e₁)) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hδ_mul := (le_div_iff₀ (by positivity : 0 < 1 + Real.exp (-c))).mp hδ.le
  exact (mul_le_mul_of_nonneg_left hexp (by linarith)).trans <| by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn0.le _)

/-- Reciprocal cut-density gap lower bound `4 / |H|^2` for consecutive onion steps `1 ≤ t < M`
(`rem:jump`, `non-sparse_iz.tex:224`). -/
theorem cut_gap_ge_four_div_sq {n : ℕ} {H : SimpleGraph (Fin n)} {t : ℕ}
    (ht1 : 1 ≤ t) (htM : t < onionLength H) : 4 / (H.edgeSet.ncard : ℝ) ^ 2 ≤
      (((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard : ℝ) /
          (((onionLayer H (t + 1)) \ (onionLayer H t)).edgeSet.ncard : ℝ) -
        (((onionLayer H t).support \ (onionLayer H (t - 1)).support).ncard : ℝ) /
          (((onionLayer H t) \ (onionLayer H (t - 1))).edgeSet.ncard : ℝ) := by
  let e₁ := ((onionLayer H t) \ (onionLayer H (t - 1))).edgeSet.ncard
  let v₁ := ((onionLayer H t).support \ (onionLayer H (t - 1)).support).ncard
  let e₂ := ((onionLayer H (t + 1)) \ (onionLayer H t)).edgeSet.ncard
  let v₂ := ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard
  have ht_prev : t - 1 < onionLength H := by omega
  have hts : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  have hlt1 : onionLayer H (t - 1) < onionLayer H t := by
    simpa [hts] using onionLayer_strictMono_le ht_prev
  have hlt2 := onionLayer_strictMono_le htM
  have he₁ : (0 : ℝ) < e₁ := Nat.cast_pos.mpr (edgeSet_sdiff_pos_of_lt hlt1)
  have he₂ : (0 : ℝ) < e₂ := Nat.cast_pos.mpr (edgeSet_sdiff_pos_of_lt hlt2)
  have hv₁ : (0 : ℝ) < v₁ := Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr <| by
    simpa [hts] using onionLayer_support_sdiff_nonempty ht_prev)
  have hv₂ : (0 : ℝ) < v₂ := Nat.cast_pos.mpr
    ((Set.ncard_pos (Set.toFinite _)).mpr (onionLayer_support_sdiff_nonempty htM))
  have htoR := ENNReal.toReal_strict_mono (rhoCut_onionLayer_lt_top (H := H) ht_prev).ne
    (onionLayer_rhoCut_strictAnti (H := H) (t := t - 1) (by omega))
  simp only [hts, show t - 1 + 2 = t + 1 by omega, rhoCut_def, ENNReal.toReal_div,
    ENNReal.toReal_natCast] at htoR
  have hdiff1 : (1 : ℝ) ≤ (v₂ : ℝ) * e₁ - v₁ * e₂ := by
    have hR : ((e₂ * v₁ + 1 : ℕ) : ℝ) ≤ (e₁ * v₂ : ℕ) :=
      Nat.cast_le.mpr (by exact_mod_cast (div_lt_div_iff₀ hv₂ hv₁).mp htoR)
    push_cast at hR; linarith
  have hprod : (e₁ : ℝ) * e₂ ≤ (H.edgeSet.ncard : ℝ) ^ 2 / 4 := by
    have hsum : (e₁ : ℝ) + e₂ ≤ H.edgeSet.ncard := by
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr <|
        (edgeSet_sdiff_ncard_add hlt1.le hlt2.le).symm ▸ Set.ncard_le_ncard
          (SimpleGraph.edgeSet_mono (sdiff_le.trans (onionLayer_le H _))) (Set.toFinite _)
    nlinarith [sq_nonneg ((e₁ : ℝ) - e₂)]
  rw [show (v₂ : ℝ) / e₂ - v₁ / e₁ = ((v₂ : ℝ) * e₁ - v₁ * e₂) / (e₁ * e₂) by
    field_simp [he₁.ne', he₂.ne'],
    show (4 : ℝ) / (H.edgeSet.ncard : ℝ) ^ 2 = 1 / ((H.edgeSet.ncard : ℝ) ^ 2 / 4) by ring]
  exact (div_le_div_of_nonneg_left zero_le_one (mul_pos he₁ he₂) hprod).trans
    (div_le_div_of_nonneg_right hdiff1 (mul_pos he₁ he₂).le)

/-- `|H_n| ≤ C √(log n)` gives the `Ω(1 / log n)` cut gap (`rem:jump`, `non-sparse_iz.tex:224`). -/
theorem cut_gap_of_edges_le_sqrt_log {H : (n : ℕ) → SimpleGraph (Fin n)} {C : ℝ} (hC : 0 < C)
    (hEdge : ∀ᶠ n in Filter.atTop,
      ((H n).edgeSet.ncard : ℝ) ≤ C * Real.sqrt (Real.log (n : ℝ))) :
    let c : ℝ := 4 / C ^ 2; 0 < c ∧
    ∀ᶠ n in Filter.atTop, ∀ t : ℕ, 1 ≤ t → t < onionLength (H n) →
      c / Real.log (n : ℝ) ≤
        (((onionLayer (H n) (t + 1)).support \ (onionLayer (H n) t).support).ncard : ℝ) /
            (((onionLayer (H n) (t + 1)) \ (onionLayer (H n) t)).edgeSet.ncard : ℝ) -
          (((onionLayer (H n) t).support \ (onionLayer (H n) (t - 1)).support).ncard : ℝ) /
            (((onionLayer (H n) t) \ (onionLayer (H n) (t - 1))).edgeSet.ncard : ℝ) ∧
      ∀ δ ∈ Set.Ioo 0 ((1 - Real.exp (-c)) / (1 + Real.exp (-c))),
        (1 + δ) * onionCutLowerThresh n (H n) t ≤ (1 - δ) * onionCutUpperThresh n (H n) t := by
  let c : ℝ := 4 / C ^ 2; refine ⟨by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hEdge] with n hn2 hEn t ht1 htM
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt1 : onionLayer (H n) (t - 1) < onionLayer (H n) t := by
    simpa [Nat.sub_add_cancel ht1] using onionLayer_strictMono_le (by omega : t - 1 < onionLength _)
  have hlt2 := onionLayer_strictMono_le htM
  have hH_pos : (0 : ℝ) < (H n).edgeSet.ncard := Nat.cast_pos.mpr <|
    lt_of_lt_of_le (edgeSet_sdiff_pos_of_lt hlt2) (Set.ncard_le_ncard
      (SimpleGraph.edgeSet_mono (sdiff_le.trans (onionLayer_le (H n) _))) (Set.toFinite _))
  have hsq : ((H n).edgeSet.ncard : ℝ) ^ 2 ≤ C ^ 2 * Real.log (n : ℝ) := by
    have h := pow_le_pow_left₀ hH_pos.le hEn 2; rwa [mul_pow, Real.sq_sqrt hlog.le] at h
  have hgap := (div_le_div_of_nonneg_left (by norm_num) (pow_pos hH_pos 2) hsq).trans
    (cut_gap_ge_four_div_sq ht1 htM)
  rw [← div_div] at hgap
  refine ⟨hgap, fun δ hδ ↦ ?_⟩
  rw [onionCutLowerThresh_of_lt htM, onionCutUpperThresh_succ, onionCutUpperThresh_def,
    ite_eq_right (by omega)]
  exact interval_nonempty_of_cut_gap hn2 (by positivity) (Nat.cast_pos.mpr
    (edgeSet_sdiff_pos_of_lt hlt1)) (Nat.cast_pos.mpr (edgeSet_sdiff_pos_of_lt hlt2))
    hgap hδ.1 hδ.2

end WeaklyDenseImprovedAndMain

/-! ### 4. Sharp Weak Recovery Threshold for Delocalized Graphs (`cor:inf_main`) -/

section WeakRecoveryCor

/-- For any weakly dense graph `H_n` satisfying `0 < c ≤ |J^(1)| / |H_n|` eventually and any
`ε ∈ (0, min c 1)`, the `ε`-recovery threshold satisfies `p_ε(H_n) / φ_0(H_n) → 1`. -/
theorem epsRecoveryThresh_div_phiThresh_zero_tendsto {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ᶠ n in Filter.atTop,
      c ≤ ((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (min c 1)) : Filter.Tendsto
      (fun n ↦ epsRecoveryThresh n (H n) ε / phiThresh n (H n) 0) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro η hη
  let δ := min (η / 2) (1 / 2); let q' := (ε + min c 1) / 2
  have hδ0 : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hq'_mem : q' ∈ Set.Ico (0 : ℝ) 1 := ⟨(div_pos (add_pos hε.1 (lt_min hc_pos one_pos))
    two_pos).le, (by dsimp only [q']; linarith [hε.2] : q' < min c 1).trans_le (min_le_right _ _)⟩
  have hphi_mem : ∀ n, 1 ≤ n → (1 - δ) * phiThresh n (H n) 0 ∈ Set.Icc (0 : ℝ) 1 := fun n hn1 ↦
    ⟨mul_nonneg (by linarith) (phiThresh_nonneg n (H n) 0), (mul_le_of_le_one_left
      (phiThresh_nonneg n (H n) 0) (by linarith)).trans (phiThresh_le_one hn1 (H n) 0)⟩
  let p_lo (n : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one ((1 - δ) * phiThresh n (H n) 0)
  have hp_lo_ev : ∀ᶠ n in Filter.atTop, (p_lo n : ℝ) ≤ (1 - δ) * phiTildeThresh n (H n) q' := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hH.eventually_edgeSet_ncard_pos, hc]
      with n hn1 hk hcn
    have hM := onionLength_pos_iff.mpr (ne_bot_of_edgeSet_ncard_pos hk)
    have hq'Ico : q' ∈ Set.Ico (((onionLayer (H n) 0).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard :
        ℝ)) (((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) := by
      rw [onionLayer_zero]; exact ⟨by simp; linarith [hq'_mem.1],
        (by dsimp only [q']; linarith [hε.2] : q' < min c 1).trans_le ((min_le_left _ _).trans hcn)⟩
    rw [phiTildeThresh_eq_phiThresh _ hq'_mem.1, phiThresh_on_onionCut_eq hk hM hq'Ico,
      ← phiThresh_at_onionLayer_eq hk hM]
    simp only [p_lo, Set.projIcc_of_mem zero_le_one (hphi_mem n hn1), onionLayer_zero,
      SimpleGraph.edgeSet_bot, Set.ncard_empty, Nat.cast_zero, zero_div, le_rfl]
  have hease := thm_lem_ease_seq hH (Filter.Eventually.of_forall fun _ ↦ hq'_mem) ⟨hδ0, hδ1⟩
    hp_lo_ev ((q' - ε) / 2) (half_pos (sub_pos.mpr (by dsimp only [q']; linarith [hε.2])))
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hH.eventually_edgeSet_ncard_pos, hc, hease,
    uniform_onion_plateau hH (half_pos hδ0) (half_pos hε.1)] with n hn1 hk _ hup ⟨_, hlow⟩
  have hphi_pos := phiThresh_pos_of_lt hk le_rfl zero_lt_one
  let S : Set ℝ :=
    {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, plantedSubgraphMMSE n (H n) ⟨p, hp⟩ ≤ 1 - ε}
  have hSne : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
    change plantedSubgraphMMSE n (H n) 0 ≤ 1 - ε
    rw [plantedSubgraphMMSE_zero_prob]; linarith [hε.2.trans_le (min_le_right _ _)]⟩⟩
  have hlo_le : 1 - δ ≤ epsRecoveryThresh n (H n) ε / phiThresh n (H n) 0 :=
    (le_div_iff₀ hphi_pos).mpr <| le_csSup ⟨1, fun _ ⟨hp, _⟩ ↦ hp.2⟩ ⟨hphi_mem n hn1, by
      rw [← (Set.projIcc_of_mem zero_le_one (hphi_mem n hn1) :
        p_lo n = ⟨(1 - δ) * phiThresh n (H n) 0, hphi_mem n hn1⟩)]
      dsimp only [q'] at hup; linarith [hε.2]⟩
  have hhi_le : epsRecoveryThresh n (H n) ε / phiThresh n (H n) 0 ≤ 1 + δ := by
    rw [div_le_iff₀ hphi_pos]
    by_cases hgood : (1 + δ / 2) * phiThresh n (H n) 0 ≤ 1
    · let p_hi : unitInterval := ⟨(1 + δ / 2) * phiThresh n (H n) 0,
        mul_nonneg (by positivity) hphi_pos.le, hgood⟩
      have hcs : epsRecoveryThresh n (H n) ε ≤ (1 + δ / 2) * phiThresh n (H n) 0 :=
        csSup_le hSne fun r ⟨hr, _⟩ ↦ not_lt.mp fun hlt ↦ by
          linarith [hε.1, (abs_le.mp (hlow p_hi le_rfl)).1,
            plantedSubgraphMMSE_mono n (H n) (show p_hi ≤ ⟨r, hr⟩ from hlt.le)]
      exact hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hphi_pos.le)
    · exact (csSup_le hSne fun _ ⟨hr, _⟩ ↦ hr.2).trans
        ((lt_of_not_ge hgood).le.trans (mul_le_mul_of_nonneg_right (by linarith) hphi_pos.le))
  rw [Real.dist_eq, abs_lt]; have hδ_le : δ ≤ η / 2 := min_le_left _ _; constructor <;> linarith

/-- Every `ε₀ ∈ (0, min c 1)` is a sharp weak recovery threshold level for `H_n` when
`0 < c ≤ |J^(1)| / |H_n|` eventually (`cor:inf_main`, `intro3_iz.tex:180-190`). -/
theorem isWeakRecoveryThresholdAt_of_delocalized {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ᶠ n in Filter.atTop,
      c ≤ ((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 (min c 1)) : IsWeakRecoveryThresholdAt H ε₀ := by
  refine ⟨⟨hε₀.1, hε₀.2.trans_le (min_le_right _ _)⟩, fun ε hε ↦ ?_⟩
  refine (((epsRecoveryThresh_div_phiThresh_zero_tendsto hH hc_pos hc
    ⟨hε.1, hε.2.trans hε₀.2⟩).div (epsRecoveryThresh_div_phiThresh_zero_tendsto hH hc_pos hc hε₀)
    one_ne_zero).congr' ?_).trans_eq (by rw [div_one])
  filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk
  exact div_div_div_cancel_right₀ (phiThresh_pos_of_lt hk le_rfl zero_lt_one).ne' _ _

/-- Any weakly dense graph sequence satisfying `0 < c ≤ |J^(1)| / |H_n|` eventually has a sharp
weak recovery threshold (`cor:inf_main`, `intro3_iz.tex:188-190`). -/
theorem hasWeakRecoveryThreshold_of_delocalized {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {c : ℝ} (hc_pos : 0 < c) (hc : ∀ᶠ n in Filter.atTop,
      c ≤ ((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) :
    HasWeakRecoveryThreshold H :=
  ⟨(min c 1) / 2, isWeakRecoveryThresholdAt_of_delocalized hH hc_pos hc
    ⟨half_pos (lt_min hc_pos one_pos), half_lt_self (lt_min hc_pos one_pos)⟩⟩

/-- Ratio asymptotic `p_WR(H) / φ_0(H) → 1` (`cor:inf_main`), holding for any witness
`h.choose` of `HasWeakRecoveryThreshold H`. -/
theorem tendsto_weakRecoveryThresh_div_phiThresh_zero {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {c : ℝ} (hc_pos : 0 < c) (hc : ∀ᶠ n in Filter.atTop,
      c ≤ ((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) :
    Filter.Tendsto (fun n ↦ weakRecoveryThresh H n / phiThresh n (H n) 0)
      Filter.atTop (nhds 1) := by
  classical
  have hWR := hasWeakRecoveryThreshold_of_delocalized hH hc_pos hc
  let ε₀ := hWR.choose; have hε₀ := hWR.choose_spec; let ε₂ := min ((min c 1) / 2) (ε₀ / 2)
  have hε₂ : 0 < ε₂ := lt_min (half_pos (lt_min hc_pos one_pos)) (half_pos hε₀.1.1)
  have ht1 := epsRecoveryThresh_div_phiThresh_zero_tendsto hH hc_pos hc
    ⟨hε₂, (min_le_left _ _).trans_lt (half_lt_self (lt_min hc_pos one_pos))⟩
  have ht2 := hε₀.2 ε₂ ⟨hε₂, (min_le_right _ _).trans_lt (half_lt_self hε₀.1.1)⟩
  refine ((ht1.div ht2 one_ne_zero).congr' ?_).trans_eq (by rw [div_one])
  filter_upwards [ht1.eventually_mem (Ioi_mem_nhds zero_lt_one)] with n hpos1
  have hne : epsRecoveryThresh n (H n) ε₂ ≠ 0 := fun h0 ↦ by simp [h0] at hpos1
  dsimp only [Pi.div_apply, ε₀]; rw [weakRecoveryThresh_def]; split_ifs
  rw [div_eq_mul_inv (epsRecoveryThresh n (H n) ε₂ / phiThresh n (H n) 0), inv_div,
    div_mul_div_comm, mul_comm (epsRecoveryThresh n (H n) ε₂) _, mul_div_mul_right _ _ hne]

/-- Corollary `cor:inf_main` (`intro3_iz.tex:188-190`, `non-sparse_iz.tex:236-241`):
for delocalized weakly dense `H_n`, `p_WR(H_n) / max_{⊥ < J ≤ H_n} n^{-v(J)/|J|} → 1`. -/
theorem cor_inf_main {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ᶠ n in Filter.atTop,
      c ≤ ((onionLayer (H n) 1).edgeSet.ncard : ℝ) / ((H n).edgeSet.ncard : ℝ)) :
    Filter.Tendsto (fun n ↦ weakRecoveryThresh H n /
      ⨆ (J : SimpleGraph (Fin n)) (_ : ⊥ < J) (_ : J ≤ H n),
        (n : ℝ) ^ (- ((J.support.ncard : ℝ) / (J.edgeSet.ncard : ℝ))))
      Filter.atTop (nhds 1) := by
  refine (tendsto_weakRecoveryThresh_div_phiThresh_zero hH hc_pos hc).congr' ?_
  filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk; rw [phiThresh_zero_eq_iSup hk]

end WeakRecoveryCor

/-! ### 5. Combined General Minimax Theorem (`thm:gen`) -/

section GeneralMinimax

/-- Theorem `thm:gen` (`non-sparse_iz.tex:413-428`): general minimax rate characterization via
`psiThresh` for arbitrary sequences of nonempty `k_N`-uniform set families. -/
theorem thm_gen {X : ℕ → Type*} [∀ N, Fintype (X N)] [∀ N, DecidableEq (X N)]
    (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N) (𝒜 : ∀ N, Set (Finset (X N)))
    (hAne : ∀ N, (𝒜 N).Nonempty) (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (p : ℕ → unitInterval) :
    (Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q) Filter.atTop Filter.atTop →
      1 - q ≤ Filter.liminf (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop) ∧
    (Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q) Filter.atTop (nhds 0) →
      Filter.limsup (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop ≤ 1 - q) :=
  ⟨thm_gen_lower k hk 𝒜 hAne hunif hq p, thm_gen_upper k hk 𝒜 hAne hunif hq p⟩

/-- Theorem `thm:gen` (`non-sparse_iz.tex:413-428`) specialized to `Fin N`. -/
theorem thm_gen_fin (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N)
    (𝒜 : ∀ N, Set (Finset (Fin N))) (hAne : ∀ N, (𝒜 N).Nonempty)
    (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (p : ℕ → unitInterval) :
    (Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q) Filter.atTop Filter.atTop →
      1 - q ≤ Filter.liminf (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop) ∧
    (Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q) Filter.atTop (nhds 0) →
      Filter.limsup (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop ≤ 1 - q) :=
  ⟨thm_gen_lower_fin k hk 𝒜 hAne hunif hq p, thm_gen_upper_fin k hk 𝒜 hAne hunif hq p⟩

end GeneralMinimax

end Papers.arxiv_2503_15723
