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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Subsequence Lifting, All-or-Nothing, and Limit-Point Inversion (`arxiv-2503.15723`)

Formalizes subsequence lifting (`thm_wek_dense_subseq_{lower,upper}`), All-or-Nothing recovery
(`HasAllOrNothing`, `hasAllOrNothing_iff`, `not_hasAllOrNothing_completeGraph`), limit-point
inversion Erratum #3 and sharp repairs (`invPhiAlpha`, `erratum_limitPointInversion_counterexample`,
`cor_limitPointInversion_of_alpha_tendsto`, `cor_limitPointInversion_of_mmse_tendsto`), and Erratum
#4 on `rem:jump` (`erratum_rem_jump_counterexample`).

## Main declarations

- `Papers.«arxiv-2503.15723».thm_wek_dense_subseq_lower`, `thm_wek_dense_subseq_upper`
- `Papers.«arxiv-2503.15723».HasAllOrNothing`, `hasAllOrNothing_def`, `hasAllOrNothing_iff`,
  `hasAllOrNothing_iff_of_limsup_lt_one`, `not_hasAllOrNothing_completeGraph`
- `Papers.«arxiv-2503.15723».invPhiAlpha`, `invPhiAlpha_def`, `invPhiAlpha_mem_Icc`,
  `erratum_limitPointInversion_counterexample`, `cor_limitPointInversion_of_alpha_tendsto`,
  `cor_limitPointInversion_of_mmse_tendsto`
- `Papers.«arxiv-2503.15723».erratum_rem_jump_counterexample`

## Source correspondence

- `non-sparse_iz.tex:224` (`rem:jump`), `244-250` (AoN remark), `313-322`
  (`cor:limit-point-inversion`); `appendix_iz.tex:676-692` (`sec:limit-point-inversion`).

## Formalization notes

- `non-sparse_iz.tex:244-250`: AoN remark omits `limsup_n φ_{1/2}(H_n) < 1`; `H_n = K_n` has
  `φ_q / φ_{q'} → 1` while `¬ HasAllOrNothing (fun n ↦ ⊤)`.
- `non-sparse_iz.tex:313-322` (`cor:limit-point-inversion`): fails on balanced cliques
  `r_n ≈ 2 log₂ n` where `MMSE → 1/2` while `α_n ∈ {0, 1}`; repaired under strict
  separation from `1`.
- `non-sparse_iz.tex:224` (`rem:jump`): `|H| = o(log n)` does not imply `eq:jump`; fails on
  `K_r ⊔ (K_r \ {1 edge})` with `r = ⌊(log n)^{2/5}⌋`.
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset

/-! ### 0. Local Clique, Degree-Sum, and Asymptotic Helpers -/

section Helpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma edgeSet_ncard_top (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).edgeSet.ncard = m.choose 2 := by
  classical rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma support_top {m : ℕ} (hm : 2 ≤ m) : (⊤ : SimpleGraph (Fin m)).support = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ ⟨⟨if u.1 = 0 then 1 else 0, by split_ifs <;> omega⟩,
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩

private def localClique (n m : ℕ) : SimpleGraph (Fin n) :=
  if h : m ≤ n then (⊤ : SimpleGraph (Fin m)).map (Fin.castLEEmb h) else ⊥

private lemma localClique_eq {n m : ℕ} (hmn : m ≤ n) :
    localClique n m = (⊤ : SimpleGraph (Fin m)).map (Fin.castLEEmb hmn) := by
  simp [localClique, hmn]

private lemma mem_support_localClique {n m : ℕ} (hmn : m ≤ n) {u : Fin n}
    (hu : u ∈ (localClique n m).support) : u.1 < m := by
  rw [localClique_eq hmn, SimpleGraph.support_map] at hu; obtain ⟨a, _, rfl⟩ := hu; exact a.2

private lemma support_ncard_localClique {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (localClique n m).support.ncard = m := by
  rw [localClique_eq hmn, SimpleGraph.support_map, support_top hm,
    Set.ncard_image_of_injective _ (Fin.castLEEmb hmn).injective, Set.ncard_univ, Nat.card_fin]

private lemma edgeSet_ncard_localClique {n m : ℕ} (hmn : m ≤ n) :
    (localClique n m).edgeSet.ncard = m.choose 2 := by
  rw [localClique_eq hmn, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ (Fin.castLEEmb hmn).sym2Map.injective, edgeSet_ncard_top]

private lemma two_mul_edgeSet_ncard_le_support {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeSet.ncard ≤ G.support.ncard * (G.support.ncard - 1) := by
  classical
  let hfin := Set.toFinite G.support; let s : Finset (Fin n) := hfin.toFinset
  have hs : s.card = G.support.ncard := (Set.ncard_eq_toFinset_card G.support hfin).symm
  have hdeg : ∀ v ∈ s, G.degree v ≤ s.card - 1 := fun v hv ↦ (Finset.card_le_card fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', hfin.mem_toFinset.mpr
      ⟨v, ((G.mem_neighborFinset v w).mp hw).symm⟩⟩).trans_eq (Finset.card_erase_of_mem hv)
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero fun v hv ↦
    (G.degree_eq_zero_iff_notMem_support v).mpr fun h ↦
      Finset.mem_compl.mp hv (hfin.mem_toFinset.mpr h), add_zero] at hsum
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← hsum, ← hs]
  exact (Finset.sum_le_sum hdeg).trans_eq (by simp only [Finset.sum_const, smul_eq_mul])

private lemma two_mul_edgeSet_ncard_le_pred {n m : ℕ} {J H : SimpleGraph (Fin n)}
    (hJH : J ≤ H) (hH : H.support.ncard ≤ m) :
    2 * J.edgeSet.ncard ≤ (m - 1) * J.support.ncard := by
  have hs := (Set.ncard_le_ncard (SimpleGraph.support_mono hJH) (Set.toFinite _)).trans hH
  have := two_mul_edgeSet_ncard_le_support J
  have := Nat.mul_le_mul_left J.support.ncard (Nat.sub_le_sub_right hs 1); nlinarith

private lemma rhoCut_bot {V' : Type*} (J : SimpleGraph V') :
    rhoCut J (⊥ : SimpleGraph V') = (J.edgeSet.ncard : ℝ≥0∞) / (J.support.ncard : ℝ≥0∞) := by
  rw [rhoCut_def, show J \ (⊥ : SimpleGraph V') = J by ext a b; simp,
    SimpleGraph.support_bot, Set.sdiff_empty]

private lemma ennreal_nat_div_le_div {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ * b₂ ≤ a₂ * b₁)
    (hb : b₂ = 0 → a₂ = 0 → a₁ = 0) :
    (a₁ : ℝ≥0∞) / (b₁ : ℝ≥0∞) ≤ (a₂ : ℝ≥0∞) / (b₂ : ℝ≥0∞) := by
  by_cases ha1 : a₁ = 0; · simp [ha1]
  by_cases hb2 : b₂ = 0
  · simp [hb2, ENNReal.div_zero (Nat.cast_ne_zero.mpr fun h ↦ ha1 (hb hb2 h))]
  have hb1 : b₁ ≠ 0 := fun h1 ↦ by simp [h1, ha1, hb2] at ha
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb1) (ENNReal.natCast_ne_top _),
    ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr hb2)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast ha

private lemma ennreal_nat_div_mul_le {a b c d : ℕ}
    (hle : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞)) : a * d ≤ c * b := by
  by_cases ha : a = 0; · simp [ha]
  by_cases hd : d = 0; · simp [hd]
  by_cases hb : b = 0
  · rw [hb, Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr ha), top_le_iff] at hle
    exact absurd hle (ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr hd)).ne
  have hm := mul_le_mul' hle (le_rfl : ((b : ℝ≥0∞) * (d : ℝ≥0∞)) ≤ _)
  rw [← mul_assoc, ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top _),
    mul_comm (b : ℝ≥0∞), ← mul_assoc,
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top _)] at hm
  exact_mod_cast hm

private lemma phiThresh_pos_of_mem_Ico {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : 0 < phiThresh n H q :=
  phiTildeThresh_eq_phiThresh H hq.1 ▸ phiTildeThresh_pos hH hq.1 hq.2

private lemma phiThresh_localClique_eq {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    phiThresh n (localClique n m) q = (n : ℝ) ^ (-(2 : ℝ) / ((m : ℝ) - 1)) := by
  have hrho : rhoThresh (localClique n m) q = ((m - 1 : ℕ) : ℝ≥0∞) / 2 := by
    refine le_antisymm ?_ ?_
    · rw [rhoThresh_def]
      refine (iInf_le_of_le (⊥ : SimpleGraph (Fin n)) <| iInf_le_of_le bot_le <| iInf_le_of_le
        (by simpa using mul_nonneg hq.1 (Nat.cast_nonneg _)) le_rfl).trans
        (iSup₂_le fun J _ ↦ iSup_le fun hJH ↦ ?_)
      rw [rhoCut_bot]
      have hdeg := two_mul_edgeSet_ncard_le_pred hJH (support_ncard_localClique hm hmn).le
      exact ennreal_nat_div_le_div (by nlinarith) fun h _ ↦ by norm_num at h
    · refine le_iInf₂ fun S hSH ↦ le_iInf fun hScard ↦ ?_
      have h2 := two_mul_choose_two m
      have hk2 : 2 ≤ m * (m - 1) := (by norm_num : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hm (by omega))
      have hS_lt : S < localClique n m := lt_of_le_of_ne hSH fun hEq ↦ by
        rw [hEq, edgeSet_ncard_localClique hmn] at hScard
        have : (0 : ℝ) < m.choose 2 := by exact_mod_cast (by omega : 0 < m.choose 2)
        nlinarith [hq.2]
      refine le_trans ?_ (le_iSup₂_of_le (localClique n m) hS_lt (le_iSup_of_le le_rfl le_rfl))
      rw [rhoCut_def, edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hSH)
        (Set.toFinite _), edgeSet_ncard_localClique hmn, Set.ncard_sdiff
        (SimpleGraph.support_mono hSH) (Set.toFinite _), support_ncard_localClique hm hmn]
      set s := S.support.ncard
      have hs_le : s ≤ m := support_ncard_localClique hm hmn ▸
        Set.ncard_le_ncard (SimpleGraph.support_mono hSH) (Set.toFinite _)
      have hS_deg : 2 * S.edgeSet.ncard ≤ s * (s - 1) := two_mul_edgeSet_ncard_le_support S
      have hS_lt_e := edgeSet_ncard_localClique hmn ▸ edgeSet_ncard_lt_of_lt hS_lt
      have h1 : (m - 1) * (m - s) + s * (s - 1) ≤ m * (m - 1) := by
        have := Nat.mul_le_mul_left s (by omega : s - 1 ≤ m - 1)
        have : (m - 1) * (m - s) + s * (m - 1) = m * (m - 1) := by
          rw [mul_comm s _, ← mul_add, Nat.sub_add_cancel hs_le, mul_comm]
        omega
      exact ennreal_nat_div_le_div (by rw [mul_comm (m.choose 2 - S.edgeSet.ncard) 2]; omega)
        fun h _ ↦ by omega
  rw [phiThresh_of_lt_one _ hq.2, hrho, edgeThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h
    (ENNReal.div_pos (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)).ne',
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
  simp [neg_div]

private lemma eventually_log_le_mul (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop one_pos).bound hc), Filter.eventually_ge_atTop (1 : ℕ)] with n hn h1
  simpa [Real.rpow_one, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h1 : (1 : ℝ) ≤ n)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn

private lemma tendsto_nat_pred_div_two_log :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1) / (2 * Real.log (m : ℝ)))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 8))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with m hm
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos hs
    have h2 := Real.log_mul hs.ne' hs.ne'; rw [Real.mul_self_sqrt (by linarith)] at h2; linarith
  dsimp only [Function.comp_def]
  rw [div_le_div_iff₀ (by norm_num) (mul_pos two_pos (Real.log_pos (by linarith)))]
  nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ m)]

private lemma tendsto_min_max_floor {x : ℕ → ℝ} (hx : Filter.Tendsto x Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ min n (max 2 (Nat.floor (x n)))) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop] at hx ⊢; intro B; obtain ⟨N, hN⟩ := hx (B + 1 : ℝ)
  exact ⟨max N B, fun n hn ↦ le_min ((le_max_right _ _).trans hn)
    ((Nat.le_floor (by linarith [hN n ((le_max_left _ _).trans hn)])).trans (le_max_right _ _))⟩

private noncomputable def smallCliqueSize (n : ℕ) : ℕ :=
  min n (max 2 (Nat.floor (Real.sqrt (Real.log (n : ℝ)))))

private lemma isWeaklyDense_localClique_of_tendsto {r : ℕ → ℕ}
    (hr_le : ∀ᶠ n in Filter.atTop, r n ≤ n)
    (hr_top : Filter.Tendsto r Filter.atTop Filter.atTop) :
    IsWeaklyDense (fun n ↦ localClique n (r n)) := by
  rw [isWeaklyDense_def]; refine (tendsto_nat_pred_div_two_log.comp hr_top).congr' ?_
  filter_upwards [hr_top.eventually_ge_atTop 2, hr_le] with n hm2 hmn
  rw [edgeSet_ncard_localClique hmn, support_ncard_localClique hm2 hmn, Nat.choose_two_right,
    Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num)]
  push_cast [show 1 ≤ r n by omega]; dsimp only [Function.comp_def]
  field_simp [(by exact_mod_cast (by omega : r n ≠ 0) : (r n : ℝ) ≠ 0)]

private lemma auxSmallClique_isWeaklyDense :
    IsWeaklyDense (fun n ↦ localClique n (smallCliqueSize n)) :=
  isWeaklyDense_localClique_of_tendsto (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _)
    (tendsto_min_max_floor (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

private lemma phiThresh_auxSmallClique_zero_tendsto :
    Filter.Tendsto (fun n ↦ phiThresh n (localClique n (smallCliqueSize n)) 0)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    (Filter.Eventually.of_forall fun n ↦ phiThresh_nonneg n _ 0) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4] with n hn2 h4
  dsimp only [Function.comp_def] at h4 ⊢
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsn : Real.sqrt (Real.log (n : ℝ)) ≤ n := le_of_sq_le_sq (by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]) (by linarith)
  have hf2 : 2 ≤ Nat.floor (Real.sqrt (Real.log (n : ℝ))) :=
    Nat.le_floor ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith))
  have hm_eq : smallCliqueSize n = Nat.floor (Real.sqrt (Real.log (n : ℝ))) := by
    dsimp only [smallCliqueSize]; rw [max_eq_right hf2, min_eq_right (Nat.floor_le_of_le hsn)]
  have hm2 : 2 ≤ smallCliqueSize n := hm_eq ▸ hf2
  rw [phiThresh_localClique_eq hm2 (min_le_left _ _) ⟨le_rfl, zero_lt_one⟩,
    Real.rpow_def_of_pos (by linarith), show Real.log (n : ℝ) * (-(2 : ℝ) /
      ((smallCliqueSize n : ℝ) - 1)) =
      -((2 : ℝ) * Real.log (n : ℝ) / ((smallCliqueSize n : ℝ) - 1)) by ring]
  have hm2R : (2 : ℝ) ≤ smallCliqueSize n := by exact_mod_cast hm2
  have hm1 : (smallCliqueSize n : ℝ) - 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    linarith [hm_eq ▸ Nat.floor_le (Real.sqrt_nonneg (Real.log (n : ℝ)))]
  refine Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by linarith)).mpr ?_))
  nlinarith [mul_le_mul_of_nonneg_left hm1 (Real.sqrt_nonneg (Real.log (n : ℝ))),
    Real.mul_self_sqrt (by linarith : 0 ≤ Real.log (n : ℝ))]

end Helpers

/-! ### 1. Subsequence Lifting of `thm:wek_dense` (`appendix_iz.tex:686`) -/

section SubsequenceLifting

private noncomputable def spliceProb (f : ℕ → ℕ) (p : ℕ → unitInterval) (p₀ : unitInterval)
    (n : ℕ) : unitInterval :=
  by classical exact if h : ∃ k, f k = n then p h.choose else p₀

private lemma spliceProb_apply {f : ℕ → ℕ} (hf : StrictMono f) (p : ℕ → unitInterval)
    (p₀ : unitInterval) (k : ℕ) : spliceProb f p p₀ (f k) = p k := by
  classical dsimp only [spliceProb]; split_ifs with h
  · exact congrArg p (hf.injective h.choose_spec)
  · exact absurd ⟨k, rfl⟩ h

private lemma spliceProb_not_mem {f : ℕ → ℕ} (p : ℕ → unitInterval) (p₀ : unitInterval)
    {n : ℕ} (hn : n ∉ Set.range f) : spliceProb f p p₀ n = p₀ := by
  classical exact dite_eq_right_iff.mpr fun h ↦ absurd h hn

private noncomputable def spliceGraph (H : (n : ℕ) → SimpleGraph (Fin n)) (f : ℕ → ℕ) (n : ℕ) :
    SimpleGraph (Fin n) :=
  by classical exact if n ∈ Set.range f then H n else localClique n (smallCliqueSize n)

private lemma isWeaklyDense_spliceGraph {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) (f : ℕ → ℕ) : IsWeaklyDense (spliceGraph H f) := by
  classical
  have h1 := (isWeaklyDense_def H).mp hH
  have h2 := (isWeaklyDense_def _).mp auxSmallClique_isWeaklyDense
  rw [Filter.tendsto_atTop] at h1 h2; rw [isWeaklyDense_def, Filter.tendsto_atTop]; intro C
  filter_upwards [h1 C, h2 C] with n hn1 hn2; dsimp only [spliceGraph]; split_ifs <;> assumption

private noncomputable def spliceQ (f : ℕ → ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  by classical exact if n ∈ Set.range f then q else 0

private lemma eventually_spliceQ_mem {f : ℕ → ℕ} {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᶠ n in Filter.atTop, spliceQ f q n ∈ Set.Ico (0 : ℝ) 1 := by
  classical
  exact Filter.Eventually.of_forall fun n ↦ by
    dsimp only [spliceQ]; split_ifs <;> [exact hq; exact ⟨le_rfl, one_pos⟩]

/-- Subsequence lower bound of `thm:wek_dense` (`appendix_iz.tex:686`): for any weakly dense `H`,
strictly increasing subsequence `f : ℕ → ℕ`, and `q ∈ [0, 1)`, if
`1 < liminf_k (p_k / φ_q(H_{f k}))` in `EReal`, then `1 - q ≤ liminf_k MMSE_{f k}(p_k)`. -/
theorem thm_wek_dense_subseq_lower {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {f : ℕ → ℕ} (hf : StrictMono f) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    {p : ℕ → unitInterval}
    (hp : 1 < Filter.liminf (fun k ↦ (((p k : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
      Filter.atTop) :
    1 - q ≤ Filter.liminf (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p k)) Filter.atTop := by
  classical
  let u : ℕ → EReal := fun k ↦ (((p k : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal)
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > (0 : ℝ), ((1 + ε : ℝ) : EReal) < Filter.liminf u Filter.atTop := by
    by_cases htop : Filter.liminf u Filter.atTop = ⊤
    · exact ⟨1, one_pos, htop ▸ EReal.coe_lt_top _⟩
    · let L := (Filter.liminf u Filter.atTop).toReal
      have hL : (L : EReal) = Filter.liminf u Filter.atTop :=
        EReal.coe_toReal htop (lt_trans (EReal.bot_lt_coe 1) hp).ne'
      have h1L : 1 < L := by rw [← EReal.coe_lt_coe_iff, hL]; exact hp
      exact ⟨(L - 1) / 2, by linarith, by rw [← hL, EReal.coe_lt_coe_iff]; linarith⟩
  have hk_ev : ∀ᶠ k in Filter.atTop, (1 + ε) * phiThresh (f k) (H (f k)) q ≤ (p k : ℝ) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt,
      hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos] with k hk hpos
    exact ((lt_div_iff₀ (phiThresh_pos_of_mem_Ico hpos hq)).mp (EReal.coe_lt_coe_iff.mp hk)).le
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hk_ev
  let p' := spliceProb f p 1
  have hp' : ∀ᶠ n in Filter.atTop,
      (1 + ε) * phiThresh n (spliceGraph H f n) (spliceQ f q n) ≤ (p' n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (f K₀),
      phiThresh_auxSmallClique_zero_tendsto.eventually_le_const
        (by positivity : (0 : ℝ) < (1 + ε)⁻¹)] with n hn hsm
    by_cases hmem : n ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hmem
      simpa [spliceGraph, spliceQ, p', spliceProb_apply hf] using hK₀ k (hf.le_iff_le.mp hn)
    · simp only [spliceGraph, spliceQ, p', hmem, ↓reduceIte, spliceProb_not_mem p 1 hmem]
      exact (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (mul_inv_cancel₀ (by linarith))
  have hseq := thm_lem_difficulty_seq (isWeaklyDense_spliceGraph hH f)
    (eventually_spliceQ_mem hq) hε hp'
  refine le_of_forall_pos_le_add fun δ hδ ↦ sub_le_iff_le_add.mp (Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_eventually_le _ (Filter.Eventually.of_forall fun k ↦
      plantedSubgraphMMSE_le_one (f k) (H (f k)) (p k))) ?_)
  filter_upwards [hf.tendsto_atTop.eventually (hseq δ hδ)] with k hk
  simpa [spliceGraph, spliceQ, p', spliceProb_apply hf] using hk

/-- Subsequence upper bound of `thm:wek_dense` (`appendix_iz.tex:686`): for any weakly dense `H`,
strictly increasing subsequence `f : ℕ → ℕ`, and `q ∈ [0, 1)`, if
`limsup_k (p_k / φ_q(H_{f k})) < 1` in `EReal`, then `limsup_k MMSE_{f k}(p_k) ≤ 1 - q`. -/
theorem thm_wek_dense_subseq_upper {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {f : ℕ → ℕ} (hf : StrictMono f) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    {p : ℕ → unitInterval}
    (hp : Filter.limsup (fun k ↦ (((p k : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
      Filter.atTop < 1) :
    Filter.limsup (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p k)) Filter.atTop ≤ 1 - q := by
  classical
  let u : ℕ → EReal := fun k ↦ (((p k : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal)
  have hL_nn : (0 : EReal) ≤ Filter.limsup u Filter.atTop := Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr
      (div_nonneg (p k).2.1 (phiThresh_nonneg _ _ _))).frequently
  let L := (Filter.limsup u Filter.atTop).toReal
  have hL_coe : (L : EReal) = Filter.limsup u Filter.atTop :=
    EReal.coe_toReal hp.ne_top (lt_of_lt_of_le (by simp) hL_nn).ne'
  have hL1 : L < 1 := by rw [← EReal.coe_lt_coe_iff, hL_coe]; exact hp
  let ε := (1 - L) / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [ε]; linarith,
    by have := EReal.toReal_nonneg hL_nn; dsimp only [ε]; linarith⟩
  have hk_ev : ∀ᶠ k in Filter.atTop,
      (p k : ℝ) ≤ (1 - ε) * phiTildeThresh (f k) (H (f k)) q := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt (show Filter.limsup u Filter.atTop <
        ((1 - ε : ℝ) : EReal) by rw [← hL_coe, EReal.coe_lt_coe_iff]; dsimp only [ε]; linarith),
      hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos] with k hk hpos
    rw [phiTildeThresh_eq_phiThresh (H (f k)) hq.1]
    exact ((div_lt_iff₀ (phiThresh_pos_of_mem_Ico hpos hq)).mp (EReal.coe_lt_coe_iff.mp hk)).le
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hk_ev
  let p' := spliceProb f p 0
  have hp' : ∀ᶠ n in Filter.atTop,
      (p' n : ℝ) ≤ (1 - ε) * phiTildeThresh n (spliceGraph H f n) (spliceQ f q n) := by
    filter_upwards [Filter.eventually_ge_atTop (f K₀)] with n hn
    by_cases hmem : n ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hmem
      simpa [spliceGraph, spliceQ, p', spliceProb_apply hf] using hK₀ k (hf.le_iff_le.mp hn)
    · simp only [spliceGraph, spliceQ, p', hmem, ↓reduceIte, spliceProb_not_mem p 0 hmem,
        phiTildeThresh_eq_phiThresh _ le_rfl]
      exact mul_nonneg (sub_nonneg.mpr hε.2.le) (phiThresh_nonneg _ _ _)
  have hseq := thm_lem_ease_seq (isWeaklyDense_spliceGraph hH f)
    (eventually_spliceQ_mem hq) hε hp'
  refine le_of_forall_pos_le_add fun δ hδ ↦ Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall fun k ↦
      plantedSubgraphMMSE_nonneg (f k) (H (f k)) (p k))) ?_
  filter_upwards [hf.tendsto_atTop.eventually (hseq δ hδ)] with k hk
  simpa [spliceGraph, spliceQ, p', spliceProb_apply hf] using hk

end SubsequenceLifting

/-! ### 2. All-or-Nothing Characterization (`non-sparse_iz.tex:244-250`) -/

section AllOrNothing

/-- A graph sequence `H_n` exhibits the *All-or-Nothing* (AoN) phenomenon (`non-sparse_iz.tex:244`)
if there exists a bounded nonnegative sequence `pc` with `limsup_n pc n < 1` separating
asymptotically exact recovery from asymptotically trivial recovery. (The explicit `IsBoundedUnder`
bound guards against Mathlib's totalized `sInf ∅ = 0` for unbounded sequences.) -/
def HasAllOrNothing (H : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∃ pc : ℕ → ℝ, (∀ n, 0 ≤ pc n) ∧ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop pc ∧
    Filter.limsup pc Filter.atTop < 1 ∧
    (∀ ε > 0, ∀ p : ℕ → unitInterval, (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - ε) * pc n) →
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 0)) ∧
    (∀ ε > 0, ∀ p : ℕ → unitInterval, (∀ᶠ n in Filter.atTop, (1 + ε) * pc n ≤ (p n : ℝ)) →
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 1))

lemma hasAllOrNothing_def (H : (n : ℕ) → SimpleGraph (Fin n)) :
    HasAllOrNothing H ↔
      ∃ pc : ℕ → ℝ, (∀ n, 0 ≤ pc n) ∧ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop pc ∧
        Filter.limsup pc Filter.atTop < 1 ∧
        (∀ ε > 0, ∀ p : ℕ → unitInterval, (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - ε) * pc n) →
          Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 0)) ∧
        (∀ ε > 0, ∀ p : ℕ → unitInterval, (∀ᶠ n in Filter.atTop, (1 + ε) * pc n ≤ (p n : ℝ)) →
          Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 1)) :=
  Iff.rfl

/-- Characterization of All-or-Nothing recovery for weakly dense graph sequences
(`non-sparse_iz.tex:244-250`): `HasAllOrNothing H` holds if and only if
`limsup_n φ_{1/2}(H_n) < 1` and `φ_q(H_n) / φ_{q'}(H_n) → 1` for all `q, q' ∈ (0, 1)`. -/
theorem hasAllOrNothing_iff {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H) :
    HasAllOrNothing H ↔
      Filter.limsup (fun n ↦ phiThresh n (H n) (1 / 2)) Filter.atTop < 1 ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ q' ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n ↦ phiThresh n (H n) q / phiThresh n (H n) q')
          Filter.atTop (nhds 1) := by
  constructor
  · rintro ⟨pc, hpc0, hpc_bdd, hpc_lim, hsub, hsup⟩
    have hL_nn := Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hpc0).frequently
      hpc_bdd
    let M := (Filter.limsup pc Filter.atTop + 1) / 2
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    have hM_lt1 : M < 1 := by dsimp only [M]; linarith
    have hpc_lt_M : ∀ᶠ n in Filter.atTop, pc n < M :=
      Filter.eventually_lt_of_limsup_lt (by dsimp only [M]; linarith) hpc_bdd
    have hproj : ∀ c ≥ 0, c * M ≤ 1 → ∀ᶠ n in Filter.atTop,
        (Set.projIcc 0 1 zero_le_one (c * pc n) : ℝ) = c * pc n := fun c hc hcM ↦
      hpc_lt_M.mono fun n hn ↦ congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨mul_nonneg hc (hpc0 n), (mul_le_mul_of_nonneg_left hn.le hc).trans hcM⟩)
    have hlb : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᶠ n in Filter.atTop, (1 - ε) * pc n ≤ phiThresh n (H n) q := fun q hq ε hε ↦ by
      by_contra hnot
      obtain ⟨f, hf, hfk⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
      let p : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((1 - ε / 2) * pc n)
      have hp_eq := hproj (1 - ε / 2) (by linarith [hε.2])
        ((mul_le_of_le_one_left hM_pos.le (by linarith [hε.1])).trans hM_lt1.le)
      have h0 := (hsub (ε / 2) (half_pos hε.1) p (hp_eq.mono fun _ h ↦ h.le)).comp
        hf.tendsto_atTop
      have hlow := thm_wek_dense_subseq_lower hH hf ⟨hq.1.le, hq.2⟩ ((EReal.coe_lt_coe_iff.mpr
        (by rw [one_lt_div (by linarith [hε.2])]; linarith [hε.1] :
          1 < (1 - ε / 2) / (1 - ε))).trans_le
        (Filter.le_liminf_of_le (by isBoundedDefault) (by
          filter_upwards [hf.tendsto_atTop.eventually hp_eq,
            hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos] with k hpk hpos
          rw [EReal.coe_le_coe_iff, hpk,
            le_div_iff₀ (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)]
          exact (mul_le_mul_of_nonneg_left (lt_of_not_ge (hfk k)).le
            (div_nonneg (by linarith [hε.2]) (by linarith [hε.2]))).trans_eq
            (by field_simp [(by linarith [hε.2] : 1 - ε ≠ 0)]))))
      have h0_eq := h0.liminf_eq; dsimp only [Function.comp_def] at h0_eq
      rw [h0_eq] at hlow; linarith [hq.2]
    have hub : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
        ∀ᶠ n in Filter.atTop, phiThresh n (H n) q ≤ (1 + ε) * pc n := fun q hq ε hε ↦ by
      by_contra hnot
      obtain ⟨f, hf, hfk⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
      let ε₁ := min (ε / 2) ((1 - M) / (2 * M))
      have hε₁ : 0 < ε₁ ∧ (1 + ε₁) * M < 1 := ⟨lt_min (half_pos hε) (div_pos (sub_pos.mpr hM_lt1)
        (by positivity)), by have : ε₁ * M ≤ (1 - M) / 2 := (mul_le_mul_of_nonneg_right
          (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne']); linarith⟩
      let p : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((1 + ε₁) * pc n)
      have hp_eq := hproj (1 + ε₁) (by positivity) hε₁.2.le
      have h1 := (hsup ε₁ hε₁.1 p (hp_eq.mono fun _ h ↦ h.ge)).comp hf.tendsto_atTop
      have hup := thm_wek_dense_subseq_upper hH hf ⟨hq.1.le, hq.2⟩
        ((Filter.limsup_le_of_le (by isBoundedDefault) (by
          filter_upwards [hf.tendsto_atTop.eventually hp_eq,
            hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos] with k hpk hpos
          rw [EReal.coe_le_coe_iff, hpk,
            div_le_iff₀ (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)]
          exact ((by field_simp [(by linarith : 1 + ε ≠ 0)] :
            (1 + ε₁) * pc (f k) = (1 + ε₁) / (1 + ε) * ((1 + ε) * pc (f k)))).trans_le
            (mul_le_mul_of_nonneg_left (lt_of_not_ge (hfk k)).le (by positivity)))).trans_lt
          (EReal.coe_lt_coe_iff.mpr (by
            rw [div_lt_one (by linarith)]
            linarith [(min_le_left (ε / 2) ((1 - M) / (2 * M))).trans_lt (half_lt_self hε)])))
      have h1_eq := h1.limsup_eq; dsimp only [Function.comp_def] at h1_eq
      rw [h1_eq] at hup; linarith [hq.1]
    refine ⟨?_, ?_⟩
    · have hev : ∀ᶠ n in Filter.atTop, phiThresh n (H n) (1 / 2) ≤ (1 + M) / 2 := by
        filter_upwards [hub (1 / 2) ⟨by norm_num, by norm_num⟩ ((1 - M) / (2 * M))
          (div_pos (sub_pos.mpr hM_lt1) (by positivity)), hpc_lt_M] with n h1 h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans_eq
          (by field_simp [hM_pos.ne']; ring))
      exact (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Filter.Eventually.of_forall fun n ↦ phiThresh_nonneg n (H n) (1 / 2))) hev).trans_lt
        (by linarith)
    · intro q hq q' hq'; rw [Metric.tendsto_atTop]; intro δ hδ
      let ε := min (1 / 2) (δ / 5)
      have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by linarith),
        (min_le_left _ _).trans_lt (by norm_num)⟩
      have hlo : 1 - δ < (1 - ε) / (1 + ε) := by
        rw [lt_div_iff₀ (by linarith [hε.1])]; nlinarith [min_le_right (1 / 2) (δ / 5), hε.1, hε.2]
      have hhi : (1 + ε) / (1 - ε) < 1 + δ := by
        rw [div_lt_iff₀ (by linarith [hε.2])]
        nlinarith [min_le_left (1 / 2) (δ / 5), min_le_right (1 / 2) (δ / 5), hε.1, hε.2]
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [hlb q hq ε hε, hub q hq ε hε.1, hlb q' hq' ε hε, hub q' hq' ε hε.1,
        hH.eventually_edgeSet_ncard_pos] with n hq1 hq2 hq'1 hq'2 hpos
      have hp' := phiThresh_pos_of_mem_Ico hpos ⟨hq'.1.le, hq'.2⟩ (n := n)
      have h1 : (1 - ε) / (1 + ε) ≤ phiThresh n (H n) q / phiThresh n (H n) q' :=
        (div_le_div_iff₀ (by linarith [hε.1]) hp').mpr (by nlinarith [hε.1, hε.2])
      have h2 : phiThresh n (H n) q / phiThresh n (H n) q' ≤ (1 + ε) / (1 - ε) :=
        (div_le_div_iff₀ hp' (by linarith [hε.2])).mpr (by nlinarith [hε.1, hε.2])
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlim, hratio⟩
    refine ⟨fun n ↦ phiThresh n (H n) (1 / 2), fun n ↦ phiThresh_nonneg n (H n) (1 / 2),
      ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ phiThresh_le_one hn _ _⟩⟩, hlim, ?_, ?_⟩
    · intro ε hε p hp; rw [Metric.tendsto_atTop]; intro η hη
      let ε' := min ε (1 / 2); let q := 1 - min (η / 2) (1 / 4)
      have hε' : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp only [q]; linarith [min_le_right (η / 2) (1 / 4)],
         by dsimp only [q]; linarith [lt_min (half_pos hη) (by norm_num : (0 : ℝ) < 1 / 4)]⟩
      have hpq : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - ε' / 2) * phiTildeThresh n (H n) q := by
        filter_upwards [hp, (hratio (1 / 2) ⟨by norm_num, by norm_num⟩ q hq).eventually_le_const
            (by rw [one_lt_div (by linarith [hε'.2])]; linarith [hε'.1] :
              1 < (1 - ε' / 2) / (1 - ε')), hH.eventually_edgeSet_ncard_pos] with n hpn hrn hpos
        rw [phiTildeThresh_eq_phiThresh _ hq.1.le]
        have hmul := (div_le_iff₀ (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)).mp hrn
        have hle1 : (p n : ℝ) ≤ (1 - ε') * phiThresh n (H n) (1 / 2) := hpn.trans
          (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2)])
            (phiThresh_nonneg _ _ _))
        exact hle1.trans ((mul_le_mul_of_nonneg_left hmul (by linarith [hε'.2])).trans_eq
          (by field_simp [(by linarith [hε'.2] : 1 - ε' ≠ 0)]))
      refine Filter.eventually_atTop.mp ((thm_lem_ease_seq hH
        (Filter.Eventually.of_forall fun _ ↦ ⟨hq.1.le, hq.2⟩) ⟨half_pos hε'.1, by linarith [hε'.2]⟩
        hpq (η / 4) (by linarith)).mono fun n hn ↦ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (plantedSubgraphMMSE_nonneg _ _ _)]
      linarith [min_le_left (η / 2) (1 / 4)]
    · intro ε hε p hp; rw [Metric.tendsto_atTop]; intro η hη
      let q := min (η / 2) (1 / 2)
      have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hη) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have hpq : ∀ᶠ n in Filter.atTop, (1 + ε / 2) * phiThresh n (H n) q ≤ (p n : ℝ) := by
        filter_upwards [hp, (hratio (1 / 2) ⟨by norm_num, by norm_num⟩ q hq).eventually_const_le
          (by rw [div_lt_one (by linarith)]; linarith : (1 + ε / 2) / (1 + ε) < 1),
          hH.eventually_edgeSet_ncard_pos] with n hpn hrn hpos
        have hmul := (le_div_iff₀ (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)).mp hrn
        exact ((by field_simp [(by linarith : 1 + ε ≠ 0)] :
          (1 + ε / 2) * phiThresh n (H n) q =
          (1 + ε) * (((1 + ε / 2) / (1 + ε)) * phiThresh n (H n) q)).trans_le
          (mul_le_mul_of_nonneg_left hmul (by linarith))).trans hpn
      refine Filter.eventually_atTop.mp ((thm_lem_difficulty_seq hH
        (Filter.Eventually.of_forall fun _ ↦ ⟨hq.1.le, hq.2⟩) (half_pos hε) hpq (η / 4)
        (by linarith)).mono fun n hn ↦ ?_)
      have hle1 := plantedSubgraphMMSE_le_one n (H n) (p n)
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left (η / 2) (1 / 2)], by linarith⟩

/-- Paper statement of the All-or-Nothing characterization (`non-sparse_iz.tex:244-250`) under the
hypothesis `limsup_n φ_{1/2}(H_n) < 1`. -/
theorem hasAllOrNothing_iff_of_limsup_lt_one {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H)
    (hlim : Filter.limsup (fun n ↦ phiThresh n (H n) (1 / 2)) Filter.atTop < 1) :
    HasAllOrNothing H ↔
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ q' ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n ↦ phiThresh n (H n) q / phiThresh n (H n) q')
          Filter.atTop (nhds 1) := by
  rw [hasAllOrNothing_iff hH, and_iff_right hlim]

/-- Counterexample showing the `limsup_n φ_{1/2} < 1` condition is essential in
`hasAllOrNothing_iff_of_limsup_lt_one`: for `H_n = K_n`, `φ_q / φ_{q'} → 1` for all
`q, q' ∈ (0, 1)`, yet `¬ HasAllOrNothing (fun n ↦ ⊤)`. -/
theorem not_hasAllOrNothing_completeGraph :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ q' ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ phiThresh n (⊤ : SimpleGraph (Fin n)) q /
        phiThresh n (⊤ : SimpleGraph (Fin n)) q') Filter.atTop (nhds 1)) ∧
    ¬ HasAllOrNothing (fun n ↦ (⊤ : SimpleGraph (Fin n))) := by
  refine ⟨fun q hq q' hq' ↦ ?_, fun haon ↦ ?_⟩
  · simpa only [Pi.div_def, div_one] using
      (tendsto_phiThresh_completeGraph_one ⟨hq.1.le, hq.2⟩).div
        (tendsto_phiThresh_completeGraph_one ⟨hq'.1.le, hq'.2⟩) one_ne_zero
  · obtain ⟨hlim, _⟩ := (hasAllOrNothing_iff isWeaklyDense_completeGraph).mp haon
    rw [(tendsto_phiThresh_completeGraph_one (q := 1 / 2) ⟨by norm_num, by norm_num⟩).limsup_eq]
      at hlim
    norm_num at hlim

end AllOrNothing

/-! ### 3. Limit-Point Inversion Erratum #3 and Sharp Repair -/

section LimitPointInversion

/-- Generalized inverse `α_n(p) = inf {q ∈ (0, 1] : φ_q(H) ≤ p}` (`non-sparse_iz.tex:315`). -/
noncomputable def invPhiAlpha (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) : ℝ :=
  sInf {q : ℝ | q ∈ Set.Ioc (0 : ℝ) 1 ∧ phiThresh n H q ≤ (p : ℝ)}

lemma invPhiAlpha_def (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    invPhiAlpha n H p = sInf {q : ℝ | q ∈ Set.Ioc (0 : ℝ) 1 ∧ phiThresh n H q ≤ (p : ℝ)} := by
  unfold invPhiAlpha; rfl

/-- For every finite graph `H` and noise `p ∈ [0, 1]`, `invPhiAlpha n H p` lies in `[0, 1]`. -/
lemma invPhiAlpha_mem_Icc (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    invPhiAlpha n H p ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ∈ {q : ℝ | q ∈ Set.Ioc (0 : ℝ) 1 ∧ phiThresh n H q ≤ (p : ℝ)} :=
    ⟨⟨zero_lt_one, le_rfl⟩, by rw [phiThresh_one]; exact p.2.1⟩
  exact ⟨le_csInf ⟨1, h1⟩ fun _ hq ↦ hq.1.1.le, csInf_le ⟨0, fun _ hq ↦ hq.1.1.le⟩ h1⟩

/-- Confirmed Erratum #3 (`non-sparse_iz.tex:313-322`): there exist a weakly dense graph sequence
`H_n` with `φ_q(H_n)` constant in `q ∈ [0, 1)` and converging to `1 / 2`, and a sequence
`p_n ∈ (0, 1)` with `MMSE_n(p_n) → 1 / 2`, such that `invPhiAlpha n (H n) (p n) ∈ {0, 1}` for
all `n`, no subsequence of `invPhiAlpha` converges to `1 / 2`, and some subsequence converges to
`a ∈ {0, 1}` while `MMSE → 1 / 2 ≠ 1 - a`. -/
theorem erratum_limitPointInversion_counterexample :
    ∃ (H : (n : ℕ) → SimpleGraph (Fin n)) (p : ℕ → unitInterval),
      IsWeaklyDense H ∧
      (∀ q ∈ Set.Ico (0 : ℝ) 1,
        Filter.Tendsto (fun n ↦ phiThresh n (H n) q) Filter.atTop (nhds (1 / 2))) ∧
      (∀ n (q q' : ℝ), q ∈ Set.Ico (0 : ℝ) 1 → q' ∈ Set.Ico (0 : ℝ) 1 →
        phiThresh n (H n) q = phiThresh n (H n) q') ∧
      (∀ᶠ n in Filter.atTop, (p n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds (1 / 2)) ∧
      (∀ n, invPhiAlpha n (H n) (p n) = 0 ∨ invPhiAlpha n (H n) (p n) = 1) ∧
      (∀ f : ℕ → ℕ, StrictMono f →
        ¬ Filter.Tendsto (fun k ↦ invPhiAlpha (f k) (H (f k)) (p (f k)))
            Filter.atTop (nhds (1 / 2))) ∧
      (∃ a ∈ ({0, 1} : Set ℝ), ∃ f : ℕ → ℕ, StrictMono f ∧
        Filter.Tendsto (fun k ↦ invPhiAlpha (f k) (H (f k)) (p (f k))) Filter.atTop (nhds a) ∧
        Filter.Tendsto (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p (f k)))
          Filter.atTop (nhds (1 / 2))) := by
  let x : ℕ → ℝ := fun n ↦ 2 * Real.log (n : ℝ) / Real.log 2
  let r : ℕ → ℕ := fun n ↦ min n (max 2 (Nat.floor (x n)))
  let H : (n : ℕ) → SimpleGraph (Fin n) := fun n ↦ localClique n (r n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_top : Filter.Tendsto x Filter.atTop Filter.atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      two_pos).atTop_div_const hlog2
  have hr_top := tendsto_min_max_floor hlog_top
  have hH := isWeaklyDense_localClique_of_tendsto
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) hr_top
  have hconst : ∀ n (q q' : ℝ), q ∈ Set.Ico (0 : ℝ) 1 → q' ∈ Set.Ico (0 : ℝ) 1 →
      phiThresh n (H n) q = phiThresh n (H n) q' := fun n q q' hq hq' ↦ by
    by_cases hn2 : 2 ≤ r n
    · rw [phiThresh_localClique_eq hn2 (min_le_left _ _) hq,
        phiThresh_localClique_eq hn2 (min_le_left _ _) hq']
    · have hbot : H n = ⊥ := by
        ext u v; simp only [H, localClique, SimpleGraph.bot_adj, iff_false]; split_ifs with h
        · rw [SimpleGraph.map_adj]; rintro ⟨a, b, hab, _⟩; exact hab (Fin.ext (by omega))
        · simp
      rw [hbot, phiThresh_of_lt_one _ hq.2, phiThresh_of_lt_one _ hq'.2]
      simp [rhoThresh_def, SimpleGraph.edgeSet_bot]
  have hr_asymp : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / ((r n : ℝ) - 1))
      Filter.atTop (nhds (Real.log 2)) := by
    have hrx : ∀ᶠ n : ℕ in Filter.atTop, r n = Nat.floor (x n) ∧ 4 ≤ x n := by
      filter_upwards [eventually_log_le_mul (Real.log 2 / 4) (by positivity),
        hlog_top.eventually_ge_atTop 4] with n hn hx4
      have hxn : x n ≤ n := by dsimp only [x]; rw [div_le_iff₀ hlog2]; nlinarith
      exact ⟨by dsimp only [r]; rw [max_eq_right (Nat.le_floor (by norm_num; linarith)),
        min_eq_right (Nat.floor_le_of_le hxn)], hx4⟩
    have hlo : Filter.Tendsto (fun n ↦ (1 : ℝ) - 2 / x n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlog_top)
    have hrat : Filter.Tendsto (fun n ↦ ((r n : ℝ) - 1) / x n) Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_ <;>
        filter_upwards [hrx] with n ⟨hreq, hx4⟩
      · have hx0 : 0 < x n := by linarith
        rw [show (1 : ℝ) - 2 / x n = (x n - 2) / x n by field_simp [hx0.ne'],
          div_le_div_iff_of_pos_right hx0, hreq]; linarith [Nat.sub_one_lt_floor (x n)]
      · rw [div_le_one (by linarith : 0 < x n), hreq]
        linarith [Nat.floor_le (by linarith : 0 ≤ x n)]
    have hdiv : Filter.Tendsto (fun n ↦ Real.log 2 / (((r n : ℝ) - 1) / x n))
        Filter.atTop (nhds (Real.log 2)) := by
      simpa only [Pi.div_def, div_one] using
        (tendsto_const_nhds (x := Real.log 2)).div hrat one_ne_zero
    refine hdiv.congr' ?_; filter_upwards [hrx] with n ⟨hreq, hx4⟩
    have hr1 : (r n : ℝ) - 1 ≠ 0 := by rw [hreq]; linarith [Nat.sub_one_lt_floor (x n)]
    dsimp only [x]; field_simp [hlog2.ne', hr1]
  have hphi_lim : ∀ q ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ phiThresh n (H n) q) Filter.atTop (nhds (1 / 2)) := fun q hq ↦ by
    have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(2 * Real.log (n : ℝ) / ((r n : ℝ) - 1))))
        Filter.atTop (nhds (1 / 2)) := by
      simpa only [Function.comp_def, Real.exp_neg, Real.exp_log two_pos, one_div] using
        (Real.continuous_exp.tendsto (-Real.log 2)).comp hr_asymp.neg
    refine hexp.congr' ?_; filter_upwards [hr_top.eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hn2.trans (min_le_left _ _)))
    rw [phiThresh_localClique_eq hn2 (min_le_left _ _) hq, Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  have hlim_half : Filter.limsup (fun n ↦ phiThresh n (H n) (1 / 2)) Filter.atTop < 1 := by
    rw [(hphi_lim (1 / 2) ⟨by norm_num, by norm_num⟩).limsup_eq]; norm_num
  obtain ⟨p, hp_ratio, hp_mmse⟩ :=
    thm_wek_dense_diagonalization hH ⟨by norm_num, by norm_num⟩ hlim_half
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hp_mmse
  have hp_Ioo : ∀ᶠ n in Filter.atTop, (p n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hp_lim : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (nhds (1 / 2)) := by
      have hmul := hp_ratio.mul (hphi_lim (1 / 2) ⟨by norm_num, by norm_num⟩)
      simp only [one_mul] at hmul; refine hmul.congr' ?_
      filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hpos
      exact div_mul_cancel₀ _
        (phiThresh_pos_of_mem_Ico hpos ⟨by norm_num, by norm_num⟩ (n := n)).ne'
    exact (hp_lim.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2)).and
      (hp_lim.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1))
  have halpha01 : ∀ n, invPhiAlpha n (H n) (p n) = 0 ∨ invPhiAlpha n (H n) (p n) = 1 := fun n ↦ by
    by_cases hle : phiThresh n (H n) 0 ≤ (p n : ℝ)
    · left; rw [invPhiAlpha_def, show {q : ℝ | q ∈ Set.Ioc (0 : ℝ) 1 ∧ phiThresh n (H n) q ≤
        (p n : ℝ)} = Set.Ioc 0 1 from Set.ext fun q ↦ ⟨fun h ↦ h.1, fun hq ↦ ⟨hq,
        (lt_or_eq_of_le hq.2).elim
          (fun hlt ↦ by rwa [hconst n q 0 ⟨hq.1.le, hlt⟩ ⟨le_rfl, one_pos⟩])
          fun h ↦ h ▸ phiThresh_one _ _ ▸ (p n).2.1⟩⟩, csInf_Ioc zero_lt_one]
    · right; push Not at hle
      rw [invPhiAlpha_def, show {q : ℝ | q ∈ Set.Ioc (0 : ℝ) 1 ∧ phiThresh n (H n) q ≤
        (p n : ℝ)} = {1} from Set.ext fun q ↦ ⟨fun ⟨hq, hp⟩ ↦ by_contra fun h1 ↦ by
          rw [hconst n q 0 ⟨hq.1.le, lt_of_le_of_ne hq.2 h1⟩ ⟨le_rfl, one_pos⟩] at hp; linarith,
        by rintro rfl; exact ⟨⟨zero_lt_one, le_rfl⟩, phiThresh_one _ _ ▸ (p n).2.1⟩⟩,
        csInf_singleton]
  have hno_half : ∀ f : ℕ → ℕ, StrictMono f →
      ¬ Filter.Tendsto (fun k ↦ invPhiAlpha (f k) (H (f k)) (p (f k)))
          Filter.atTop (nhds (1 / 2)) := fun f _ hfl ↦ by
    obtain ⟨k, hk⟩ := (hfl.eventually_mem
      (Metric.ball_mem_nhds (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))).exists
    rw [Metric.mem_ball, Real.dist_eq] at hk
    rcases halpha01 (f k) with h | h <;> rw [h] at hk <;> norm_num at hk
  obtain ⟨a, ha, f, hf, hfk⟩ : ∃ a ∈ ({0, 1} : Set ℝ), ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ k, invPhiAlpha (f k) (H (f k)) (p (f k)) = a := by
    by_cases h0 : ∃ᶠ n in Filter.atTop, invPhiAlpha n (H n) (p n) = 0
    · exact ⟨0, Set.mem_insert _ _, Filter.extraction_of_frequently_atTop h0⟩
    · exact ⟨1, Set.mem_insert_of_mem _ rfl, Filter.extraction_of_frequently_atTop
        ((Filter.not_frequently.mp h0).mono fun n hn ↦ (halpha01 n).resolve_left hn).frequently⟩
  exact ⟨H, p, hH, hphi_lim, hconst, hp_Ioo, hp_mmse, halpha01, hno_half,
    ⟨a, ha, f, hf, tendsto_const_nhds.congr (fun k ↦ (hfk k).symm), hp_mmse.comp hf.tendsto_atTop⟩⟩

/-- Sharp forward limit-point inversion (`appendix_iz.tex:676-692`): if `α(f k) → x ∈ [0, 1]` and
`p(f k) / φ_q(f k)` avoids `1` on either side for every `q ∈ (0, 1) \ {x}`, then
`MMSE_{f k}(p_{f k}) → 1 - x`. -/
theorem cor_limitPointInversion_of_alpha_tendsto {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {f : ℕ → ℕ} (hf : StrictMono f) {p : ℕ → unitInterval}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hα : Filter.Tendsto (fun k ↦ invPhiAlpha (f k) (H (f k)) (p (f k))) Filter.atTop (nhds x))
    (hsep : ∀ q ∈ Set.Ioo (0 : ℝ) 1, q ≠ x →
      Filter.limsup (fun k ↦ (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
          Filter.atTop < 1 ∨
      1 < Filter.liminf (fun k ↦ (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
          Filter.atTop) :
    Filter.Tendsto (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p (f k)))
      Filter.atTop (nhds (1 - x)) := by
  have hm_bddU : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p (f k))) :=
    Filter.isBoundedUnder_of ⟨1, fun _ ↦ plantedSubgraphMMSE_le_one _ _ _⟩
  have hm_bddL : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p (f k))) :=
    Filter.isBoundedUnder_of ⟨0, fun _ ↦ plantedSubgraphMMSE_nonneg _ _ _⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ hm_bddU hm_bddL
  · by_cases hx1 : x = 1
    · subst hx1; simpa using Filter.le_liminf_of_le hm_bddU.isCoboundedUnder_ge
        (Filter.Eventually.of_forall fun _ ↦ plantedSubgraphMMSE_nonneg _ _ _)
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      let ε := min ((1 - x) / 2) (δ / 2)
      have hε : ε ∈ Set.Ioo (0 : ℝ) (1 - x) := ⟨lt_min (half_pos (sub_pos.mpr hx_lt)) (half_pos hδ),
        (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hx_lt))⟩
      have hq : x + ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hε.1], by linarith [hε.2]⟩
      have hhi : 1 < Filter.liminf (fun k ↦
          (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) (x + ε) : ℝ) : EReal)) Filter.atTop := by
        rcases hsep (x + ε) hq (by linarith [hε.1]) with hup | hlow
        · exfalso
          obtain ⟨k, hk, hpos, hk1, hαk⟩ := ((Filter.eventually_lt_of_limsup_lt hup).and
            ((hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos).and
              ((hf.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)).and
                (hα.eventually_lt_const (lt_add_of_pos_right x hε.1))))).exists
          have hp_lt := (div_lt_one (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)).mp
            (EReal.coe_lt_coe_iff.mp hk)
          have hq_le : x + ε ≤ invPhiAlpha (f k) (H (f k)) (p (f k)) :=
            le_csInf ⟨1, ⟨zero_lt_one, le_rfl⟩, by rw [phiThresh_one]; exact (p (f k)).2.1⟩
              fun q' ⟨_, hq'p⟩ ↦ by_contra fun hlt ↦ by
                push Not at hlt; linarith [phiThresh_anti hk1 (H (f k)) hlt.le]
          linarith
        · exact hlow
      linarith [thm_wek_dense_subseq_lower hH hf ⟨hq.1.le, hq.2⟩ hhi,
        min_le_right ((1 - x) / 2) (δ / 2)]
  · by_cases hx0 : x = 0
    · subst hx0; simpa using Filter.limsup_le_of_le hm_bddL.isCoboundedUnder_le
        (Filter.Eventually.of_forall fun _ ↦ plantedSubgraphMMSE_le_one _ _ _)
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      let ε := min (x / 2) (δ / 2)
      have hε : ε ∈ Set.Ioo (0 : ℝ) x := ⟨lt_min (half_pos hx_pos) (half_pos hδ),
        (min_le_left _ _).trans_lt (half_lt_self hx_pos)⟩
      have hq : x - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1, hx.2]⟩
      have hlo : Filter.limsup (fun k ↦
          (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) (x - ε) : ℝ) : EReal)) Filter.atTop < 1 := by
        rcases hsep (x - ε) hq (by linarith [hε.1]) with hup | hlow
        · exact hup
        · exfalso
          obtain ⟨k, hk, hαk⟩ := ((Filter.eventually_lt_of_lt_liminf hlow).and
            (hα.eventually_const_lt (sub_lt_self x hε.1))).exists
          have hp_ge : phiThresh (f k) (H (f k)) (x - ε) ≤ (p (f k) : ℝ) := by
            by_cases hphi0 : phiThresh (f k) (H (f k)) (x - ε) = 0
            · rw [hphi0]; exact (p (f k)).2.1
            · simpa only [one_mul] using ((lt_div_iff₀ (lt_of_le_of_ne (phiThresh_nonneg _ _ _)
                (Ne.symm hphi0))).mp (EReal.coe_lt_coe_iff.mp hk)).le
          have hα_le : invPhiAlpha (f k) (H (f k)) (p (f k)) ≤ x - ε :=
            (invPhiAlpha_def _ _ _).symm ▸
              csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨hq.1, hq.2.le⟩, hp_ge⟩
          linarith
      linarith [thm_wek_dense_subseq_upper hH hf ⟨hq.1.le, hq.2⟩ hlo, min_le_right (x / 2) (δ / 2)]

/-- Sharp reverse limit-point inversion (`appendix_iz.tex:676-692`): if `MMSE_{f k}(p_{f k}) → L`
and `p(f k) / φ_q(f k)` avoids `1` on either side for every `q ∈ (0, 1) \ {1 - L}`, then
`α(f k) → 1 - L`. -/
theorem cor_limitPointInversion_of_mmse_tendsto {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {f : ℕ → ℕ} (hf : StrictMono f) {p : ℕ → unitInterval}
    {L : ℝ} (hL : L ∈ Set.Icc (0 : ℝ) 1)
    (hm : Filter.Tendsto (fun k ↦ plantedSubgraphMMSE (f k) (H (f k)) (p (f k)))
      Filter.atTop (nhds L))
    (hsep : ∀ q ∈ Set.Ioo (0 : ℝ) 1, q ≠ 1 - L →
      Filter.limsup (fun k ↦ (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
          Filter.atTop < 1 ∨
      1 < Filter.liminf (fun k ↦ (((p (f k) : ℝ) / phiThresh (f k) (H (f k)) q : ℝ) : EReal))
          Filter.atTop) :
    Filter.Tendsto (fun k ↦ invPhiAlpha (f k) (H (f k)) (p (f k))) Filter.atTop (nhds (1 - L)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let x := 1 - L; have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hL.2, sub_le_self _ hL.1⟩
  have hlow_ev : ∀ᶠ k in Filter.atTop, x - ε / 2 ≤ invPhiAlpha (f k) (H (f k)) (p (f k)) := by
    by_cases hx0 : x = 0
    · exact Filter.Eventually.of_forall fun k ↦ by
        linarith [(invPhiAlpha_mem_Icc (f k) (H (f k)) (p (f k))).1]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      let ε' := min (ε / 2) (x / 2); let q := x - ε'
      have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hx_pos)
      have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp only [q, ε']; linarith [min_le_right (ε / 2) (x / 2)],
          by dsimp only [q]; linarith [hx.2]⟩
      rcases hsep q hq (by dsimp only [q, x]; linarith) with hup | hlow
      · filter_upwards [Filter.eventually_lt_of_limsup_lt hup,
          hf.tendsto_atTop.eventually hH.eventually_edgeSet_ncard_pos,
          hf.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)] with k hk hpos hk1
        have hp_lt := (div_lt_one (phiThresh_pos_of_mem_Ico hpos ⟨hq.1.le, hq.2⟩)).mp
          (EReal.coe_lt_coe_iff.mp hk)
        have hq_le : q ≤ invPhiAlpha (f k) (H (f k)) (p (f k)) :=
          le_csInf ⟨1, ⟨zero_lt_one, le_rfl⟩, by rw [phiThresh_one]; exact (p (f k)).2.1⟩
            fun q' ⟨_, hq'p⟩ ↦ by_contra fun hlt ↦ by
              push Not at hlt; linarith [phiThresh_anti hk1 (H (f k)) hlt.le]
        dsimp only [q] at hq_le; linarith [min_le_left (ε / 2) (x / 2)]
      · have := thm_wek_dense_subseq_lower hH hf ⟨hq.1.le, hq.2⟩ hlow
        rw [hm.liminf_eq] at this; dsimp only [q, x] at this; linarith
  have hhi_ev : ∀ᶠ k in Filter.atTop, invPhiAlpha (f k) (H (f k)) (p (f k)) ≤ x + ε / 2 := by
    by_cases hx1 : x = 1
    · exact Filter.Eventually.of_forall fun k ↦ by
        linarith [(invPhiAlpha_mem_Icc (f k) (H (f k)) (p (f k))).2]
    · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      let ε' := min (ε / 2) ((1 - x) / 2); let q := x + ε'
      have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx_lt))
      have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [q]; linarith [hx.1],
        by dsimp only [q, ε']; linarith [min_le_right (ε / 2) ((1 - x) / 2)]⟩
      rcases hsep q hq (by dsimp only [q, x]; linarith) with hup | hlow
      · have := thm_wek_dense_subseq_upper hH hf ⟨hq.1.le, hq.2⟩ hup
        rw [hm.limsup_eq] at this; dsimp only [q, x] at this; linarith
      · filter_upwards [Filter.eventually_lt_of_lt_liminf hlow] with k hk
        have hp_ge : phiThresh (f k) (H (f k)) q ≤ (p (f k) : ℝ) := by
          by_cases hphi0 : phiThresh (f k) (H (f k)) q = 0
          · rw [hphi0]; exact (p (f k)).2.1
          · simpa only [one_mul] using ((lt_div_iff₀ (lt_of_le_of_ne (phiThresh_nonneg _ _ _)
              (Ne.symm hphi0))).mp (EReal.coe_lt_coe_iff.mp hk)).le
        have hle : invPhiAlpha (f k) (H (f k)) (p (f k)) ≤ x + ε' :=
          (invPhiAlpha_def _ _ _).symm ▸
            csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨hq.1, hq.2.le⟩, hp_ge⟩
        linarith [min_le_left (ε / 2) ((1 - x) / 2)]
  refine Filter.eventually_atTop.mp ?_; filter_upwards [hlow_ev, hhi_ev] with k hk1 hk2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end LimitPointInversion

/-! ### 4. Confirmed Erratum #4 Counterexample on `rem:jump` (`non-sparse_iz.tex:224`) -/

section RemarkJumpErratum

private def brokenTop (r : ℕ) : SimpleGraph (Fin r) where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ≠ s(0, 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma support_brokenTop {r : ℕ} (hr : 3 ≤ r) : (brokenTop r).support = Set.univ := by
  refine Set.eq_univ_of_forall fun u ↦
    if hu : u.1 ≤ 1 then ⟨⟨2, by omega⟩, ?_⟩ else ⟨⟨0, by omega⟩, ?_⟩
  all_goals refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ ?_⟩
  all_goals rw [Sym2.eq_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega

private lemma edgeSet_ncard_brokenTop {r : ℕ} (hr : 3 ≤ r) :
    (brokenTop r).edgeSet.ncard = r.choose 2 - 1 := by
  let e₀ : Sym2 (Fin r) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := by simp [e₀, Fin.ext_iff]
  have heq : (brokenTop r).edgeSet = (⊤ : SimpleGraph (Fin r)).edgeSet \ {e₀} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, brokenTop, Set.mem_sdiff, SimpleGraph.top_adj,
      Set.mem_singleton_iff, e₀, Sym2.eq_iff, Fin.ext_iff]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun h1 ↦ h (by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [*])⟩,
      fun ⟨hne, h⟩ ↦ ⟨hne, fun h1 ↦ h (by rw [Sym2.eq_iff] at h1; exact h1)⟩⟩
  rw [heq, Set.ncard_sdiff_singleton_of_mem he₀, edgeSet_ncard_top]

private def shiftEmb {n r : ℕ} (hrn : 2 * r ≤ n) : Fin r ↪ Fin n :=
  ⟨fun i ↦ ⟨r + i.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def rightBrokenClique (n r : ℕ) : SimpleGraph (Fin n) :=
  if h : 2 * r ≤ n then (brokenTop r).map (shiftEmb h) else ⊥

private lemma rightBrokenClique_props {n r : ℕ} (hr : 3 ≤ r) (hrn : 2 * r ≤ n) :
    (∀ u ∈ (rightBrokenClique n r).support, r ≤ u.1 ∧ u.1 < 2 * r) ∧
    (rightBrokenClique n r).support.ncard = r ∧
    (rightBrokenClique n r).edgeSet.ncard = r.choose 2 - 1 := by
  have heq : rightBrokenClique n r = (brokenTop r).map (shiftEmb hrn) := by
    simp [rightBrokenClique, hrn]
  refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
  · rw [heq, SimpleGraph.support_map] at hu; obtain ⟨a, _, rfl⟩ := hu
    exact ⟨Nat.le_add_right _ _, by have := a.2; change r + a.1 < 2 * r; omega⟩
  · rw [heq, SimpleGraph.support_map, support_brokenTop hr,
      Set.ncard_image_of_injective _ (shiftEmb hrn).injective, Set.ncard_univ, Nat.card_fin]
  · rw [heq, SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ (shiftEmb hrn).sym2Map.injective, edgeSet_ncard_brokenTop hr]

private lemma remJumpBase_disj {n r : ℕ} (hr : 3 ≤ r) (hrn : 2 * r ≤ n) :
    let G₁ := localClique n r; let C₂ := rightBrokenClique n r; let G₂ := G₁ ⊔ C₂
    Disjoint G₁.support C₂.support ∧ Disjoint G₁.edgeSet C₂.edgeSet ∧
    G₂.edgeSet.ncard = 2 * r.choose 2 - 1 ∧ G₂.support.ncard = 2 * r ∧
    (G₂ \ G₁).edgeSet = C₂.edgeSet ∧ G₂.support \ G₁.support = C₂.support := by
  intro G₁ C₂ G₂; obtain ⟨hC_mem, hC_s, hC_e⟩ := rightBrokenClique_props hr hrn
  have hds : Disjoint G₁.support C₂.support := Set.disjoint_left.mpr fun u hu1 hu2 ↦
    absurd (mem_support_localClique (by omega) hu1) (not_lt.mpr (hC_mem u hu2).1)
  have hde : Disjoint G₁.edgeSet C₂.edgeSet := Set.disjoint_left.mpr fun e he1 he2 ↦ by
    induction e using Sym2.ind with | _ u v => exact hds.notMem_of_mem_left ⟨v, he1⟩ ⟨v, he2⟩
  have he_un := SimpleGraph.edgeSet_sup G₁ C₂ ▸
    Set.ncard_union_eq hde (Set.toFinite _) (Set.toFinite _)
  have hs_un := support_sup_eq G₁ C₂ ▸ Set.ncard_union_eq hds (Set.toFinite _) (Set.toFinite _)
  rw [edgeSet_ncard_localClique (by omega), hC_e] at he_un
  rw [support_ncard_localClique (by omega) (by omega), hC_s] at hs_un
  have : 1 ≤ r.choose 2 := by
    rw [Nat.choose_two_right]
    exact Nat.div_pos ((by norm_num : 2 ≤ 3 * 1).trans (Nat.mul_le_mul hr (by omega))) (by norm_num)
  refine ⟨hds, hde, by change (G₁ ⊔ C₂).edgeSet.ncard = _; omega,
    by change (G₁ ⊔ C₂).support.ncard = _; omega, ?_, ?_⟩
  · ext e; induction e using Sym2.ind with | _ u v =>
    simp only [G₂, edgeSet_sdiff_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
      fun h ↦ ⟨Or.inr h, fun h1 ↦ hde.notMem_of_mem_left (a := s(u, v)) h1 h⟩⟩
  · simp only [G₂, support_sup_eq, Set.union_sdiff_distrib, Set.sdiff_self, Set.empty_union,
      hds.symm.sdiff_eq_left]

private lemma onion_remJumpGraph {n r : ℕ} (hr : 3 ≤ r) (hrn : 2 * r ≤ n) :
    let G₁ := localClique n r; let C₂ := rightBrokenClique n r; let G₂ := G₁ ⊔ C₂
    onionLength G₂ = 2 ∧ onionLayer G₂ 1 = G₁ ∧ onionLayer G₂ 2 = G₂ := by
  intro G₁ C₂ G₂; obtain ⟨_, hC_s, hC_e⟩ := rightBrokenClique_props hr hrn
  obtain ⟨hds, hde, _, _, hG₂diff_e, hG₂diff_s⟩ := remJumpBase_disj hr hrn
  have hsplit : ∀ {J' : SimpleGraph (Fin n)}, J' ≤ G₂ →
      (J' ⊓ G₁).edgeSet.ncard + (J' ⊓ C₂).edgeSet.ncard = J'.edgeSet.ncard ∧
      J'.support = (J' ⊓ G₁).support ∪ (J' ⊓ C₂).support ∧
      (J' ⊓ G₁).support.ncard + (J' ⊓ C₂).support.ncard = J'.support.ncard := fun {J'} hJ' ↦ by
    have he : J'.edgeSet = (J' ⊓ G₁).edgeSet ∪ (J' ⊓ C₂).edgeSet := by
      ext e; induction e using Sym2.ind with | _ u v =>
      exact ⟨fun h ↦ (hJ' h).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hs : J'.support = (J' ⊓ G₁).support ∪ (J' ⊓ C₂).support := by
      ext u; exact ⟨fun ⟨v, hv⟩ ↦ (hJ' hv).elim (fun h1 ↦ Or.inl ⟨v, hv, h1⟩)
        (fun h2 ↦ Or.inr ⟨v, hv, h2⟩), fun h ↦ h.elim (fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩)
        (fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩)⟩
    exact ⟨(he ▸ Set.ncard_union_eq (hde.mono (SimpleGraph.edgeSet_mono inf_le_right)
        (SimpleGraph.edgeSet_mono inf_le_right)) (Set.toFinite _) (Set.toFinite _)).symm, hs,
      (hs ▸ Set.ncard_union_eq (hds.mono (SimpleGraph.support_mono inf_le_right)
        (SimpleGraph.support_mono inf_le_right)) (Set.toFinite _) (Set.toFinite _)).symm⟩
  have hG₁_e : G₁.edgeSet.ncard = r.choose 2 := edgeSet_ncard_localClique (by omega)
  have hG₁_s : G₁.support.ncard = r := support_ncard_localClique (by omega) (by omega)
  have htop_r := two_mul_choose_two r
  have h6 : 6 ≤ r * (r - 1) := (by norm_num : 6 ≤ 3 * 2).trans (Nat.mul_le_mul hr (by omega))
  have hJ₂_bnd : ∀ {J₂ : SimpleGraph (Fin n)}, J₂ ≤ C₂ →
      J₂.edgeSet.ncard * r ≤ (r.choose 2 - 1) * J₂.support.ncard := fun {J₂} hJ₂ ↦ by
    have hv_le := hC_s ▸ Set.ncard_le_ncard (SimpleGraph.support_mono hJ₂) (Set.toFinite _)
    by_cases hvr : J₂.support.ncard = r
    · rw [hvr]; exact Nat.mul_le_mul_right r
        (hC_e ▸ Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hJ₂) (Set.toFinite _))
    · have h1 := (two_mul_edgeSet_ncard_le_support J₂).trans
        (Nat.mul_le_mul_left _ (by omega : J₂.support.ncard - 1 ≤ r - 2))
      have h2 : r * (r - 2) ≤ 2 * (r.choose 2 - 1) := by
        have : r * (r - 1) = r * (r - 2) + r := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, show r - 2 + 1 = r - 1 by omega]
        omega
      have := Nat.mul_le_mul_right r h1; have := Nat.mul_le_mul_left J₂.support.ncard h2
      nlinarith
  have hJ₂_lt : ∀ {J₂ : SimpleGraph (Fin n)}, J₂ ≤ C₂ →
      ⊥ < J₂ → 2 * J₂.edgeSet.ncard < (r - 1) * J₂.support.ncard := fun {J₂} hJ₂ hpos ↦ by
    have he_pos : 0 < J₂.edgeSet.ncard := by simpa using edgeSet_ncard_lt_of_lt hpos
    have hv_pos : 0 < J₂.support.ncard := by
      by_contra hv0; have := two_mul_edgeSet_ncard_le_support J₂
      have hz : J₂.support.ncard = 0 := by omega
      rw [hz, zero_mul] at this; omega
    have h1 : 2 * J₂.edgeSet.ncard * r ≤ 2 * (r.choose 2 - 1) * J₂.support.ncard := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left 2 (hJ₂_bnd hJ₂)
    have h2 := Nat.mul_lt_mul_of_pos_right (by omega : 2 * (r.choose 2 - 1) < r * (r - 1)) hv_pos
    exact Nat.lt_of_mul_lt_mul_right ((h1.trans_lt h2).trans_eq (by ring))
  have hJ'_deg : ∀ {J' : SimpleGraph (Fin n)}, J' ≤ G₂ →
      2 * J'.edgeSet.ncard ≤ (r - 1) * J'.support.ncard ∧
      (⊥ < J' ⊓ C₂ → 2 * J'.edgeSet.ncard < (r - 1) * J'.support.ncard) := fun {J'} hJ' ↦ by
    rcases hsplit hJ' with ⟨he_eq, _, hs_eq⟩; set J₂ := J' ⊓ C₂
    have he_eq' : (J' ⊓ G₁).edgeSet.ncard + J₂.edgeSet.ncard = J'.edgeSet.ncard := he_eq
    have hmul_s : (r - 1) * (J' ⊓ G₁).support.ncard + (r - 1) * J₂.support.ncard =
        (r - 1) * J'.support.ncard := by rw [← Nat.mul_add, hs_eq]
    have h1 := two_mul_edgeSet_ncard_le_pred (inf_le_right : J' ⊓ G₁ ≤ G₁) hG₁_s.le
    constructor
    · have h2 : 2 * J₂.edgeSet.ncard ≤ (r - 1) * J₂.support.ncard :=
        (bot_le : ⊥ ≤ J₂).eq_or_lt.elim (fun h ↦ by rw [← h]; simp)
          fun h ↦ (hJ₂_lt inf_le_right h).le
      omega
    · intro hpos
      have h2 : 2 * J₂.edgeSet.ncard < (r - 1) * J₂.support.ncard := hJ₂_lt inf_le_right hpos
      omega
  have hG₁_pos : ⊥ < G₁ := bot_lt_iff_ne_bot.mpr fun h ↦ by
    rw [h, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hG₁_e; omega
  have hG₁_lt_G₂ : G₁ < G₂ := lt_of_le_of_ne le_sup_left fun hEq ↦ by
    have hbot := hds.symm.eq_bot_of_le
      (SimpleGraph.support_mono ((le_sup_right : C₂ ≤ G₂).trans hEq.symm.le))
    rw [Set.bot_eq_empty] at hbot
    obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite C₂.edgeSet)).mp (by rw [hC_e]; omega)
    induction e using Sym2.ind with | _ u v =>
    exact Set.eq_empty_iff_forall_notMem.mp hbot u ⟨v, he⟩
  have hmax1 : IsMaximalRhoMaximizer G₂ ⊥ G₁ := by
    have hrho1 : IsRhoMaximizer G₂ ⊥ G₁ := by
      refine ⟨hG₁_pos, le_sup_left, fun J' _ hJ'le ↦ ?_⟩
      have hdeg := (hJ'_deg hJ'le).1
      rw [rhoCut_bot, rhoCut_bot, hG₁_s]
      exact ennreal_nat_div_le_div (by nlinarith) fun h _ ↦ absurd h (by omega)
    refine ⟨hrho1, fun J' hJ' ↦ ?_⟩
    have hJ₂_bot : J' ⊓ C₂ = ⊥ := by
      by_contra hne
      have hlt := (hJ'_deg hJ'.2.1).2 (lt_of_le_of_ne bot_le (Ne.symm hne))
      have heq_rho := le_antisymm (hJ'.2.2 G₁ hG₁_pos le_sup_left) (hrho1.2.2 J' hJ'.1 hJ'.2.1)
      rw [rhoCut_bot, rhoCut_bot, hG₁_s] at heq_rho
      have hcross := ennreal_nat_div_mul_le heq_rho.le
      have hG₁_2 : 2 * G₁.edgeSet.ncard = r * (r - 1) := by rw [hG₁_e, htop_r]
      nlinarith
    exact fun u v huv ↦ (hJ'.2.1 huv).elim id fun h2 ↦
      False.elim (by have : (J' ⊓ C₂).Adj u v := ⟨huv, h2⟩; rwa [hJ₂_bot] at this)
  have hmax2 : IsMaximalRhoMaximizer G₂ G₁ G₂ := by
    refine ⟨⟨hG₁_lt_G₂, le_rfl, fun J' _ hJ'le ↦ ?_⟩, fun _ hJ' ↦ hJ'.2.1⟩
    rcases hsplit hJ'le with ⟨_, hs_eq, _⟩; set J₂ := J' ⊓ C₂
    have hJ'diff_eq : J' \ G₁ = J₂ := by
      ext u v; simp only [J₂, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, (hJ'le h).resolve_left hn⟩,
        fun ⟨h, hC⟩ ↦ ⟨h, fun h1 ↦ hde.notMem_of_mem_left (a := s(u, v)) h1 hC⟩⟩
    have hJ'diff_v : J'.support \ G₁.support = J₂.support := by
      rw [hs_eq, Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr (SimpleGraph.support_mono
        inf_le_right), Set.empty_union,
        (hds.symm.mono_left (SimpleGraph.support_mono inf_le_right)).sdiff_eq_left]
    rw [rhoCut_def, rhoCut_def, hJ'diff_eq, hJ'diff_v, hG₂diff_e, hG₂diff_s, hC_e, hC_s]
    exact ennreal_nat_div_le_div (hJ₂_bnd inf_le_right) fun h _ ↦ absurd h (by omega)
  let J : ℕ → SimpleGraph (Fin n) := fun t ↦ match t with | 0 => ⊥ | 1 => G₁ | _ => G₂
  have huniq := onionLayer_unique (V' := Fin n) (H := G₂) (J := J) (M := 2) rfl rfl fun t ht ↦ by
    interval_cases t <;> [exact hmax1; exact hmax2]
  exact ⟨huniq.1.symm, (huniq.2 1 (by omega)).symm, (huniq.2 2 le_rfl).symm⟩

private noncomputable def remJumpR (n : ℕ) : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 5))

private noncomputable def remJumpH (n : ℕ) : SimpleGraph (Fin n) :=
  if 2 * remJumpR n ≤ n ∧ 4 ≤ remJumpR n then
    localClique n (remJumpR n) ⊔ rightBrokenClique n (remJumpR n)
  else localClique n (smallCliqueSize n)

private lemma tendsto_remJumpR : Filter.Tendsto remJumpR Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun B ↦ (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (B : ℝ)).mono
    fun _ hn ↦ Nat.le_floor hn

private lemma eventually_remJump_cond :
    ∀ᶠ n in Filter.atTop, 2 * remJumpR n ≤ n ∧ 4 ≤ remJumpR n := by
  filter_upwards [eventually_log_le_mul (1 / 2) (by norm_num),
    tendsto_remJumpR.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with
    n hlog_le hr4 h1
  have h1' : (1 : ℝ) ≤ Real.log (n : ℝ) := h1
  have hrpow : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 5) ≤ Real.log (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1' (by norm_num : (2 : ℝ) / 5 ≤ 1)
  have hr_le : (remJumpR n : ℝ) ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 5) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  exact ⟨by exact_mod_cast (by push_cast; linarith : ((2 * remJumpR n : ℕ) : ℝ) ≤ n), hr4⟩

private lemma remJumpH_eq {n : ℕ} (h : 2 * remJumpR n ≤ n ∧ 4 ≤ remJumpR n) :
    remJumpH n = localClique n (remJumpR n) ⊔ rightBrokenClique n (remJumpR n) := by
  simp [remJumpH, h]

private lemma isWeaklyDense_remJumpH : IsWeaklyDense remJumpH := by
  rw [isWeaklyDense_def]
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_nat_pred_div_two_log.comp tendsto_remJumpR).atTop_div_const
      (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_remJump_cond] with n ⟨hrn, hr4⟩
  obtain ⟨_, _, he, hs, _, _⟩ := remJumpBase_disj (by omega : 3 ≤ remJumpR n) hrn
  rw [remJumpH_eq ⟨hrn, hr4⟩, he, hs]; push_cast
  have hm4 : (4 : ℝ) ≤ remJumpR n := by exact_mod_cast hr4
  have hlog_pos := Real.log_pos (by linarith : (1 : ℝ) < remJumpR n)
  have hlog2p := Real.log_pos (by linarith : (1 : ℝ) < 2 * remJumpR n)
  have hlog2 : Real.log (2 * (remJumpR n : ℝ)) ≤ 2 * Real.log (remJumpR n : ℝ) :=
    (Real.log_le_log (by positivity) (show 2 * (remJumpR n : ℝ) ≤ (remJumpR n : ℝ) ^ 2 by
      nlinarith)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hc2 := two_mul_choose_two (remJumpR n)
  have he_lb : (remJumpR n : ℝ) * ((remJumpR n : ℝ) - 1) ≤
      2 * ((2 * (remJumpR n).choose 2 - 1 : ℕ) : ℝ) := by
    have h12 : 12 ≤ remJumpR n * (remJumpR n - 1) :=
      (by norm_num : 12 ≤ 4 * 3).trans (Nat.mul_le_mul hr4 (by omega))
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ remJumpR n)]
    exact_mod_cast (by omega : remJumpR n * (remJumpR n - 1) ≤ 2 * (2 * (remJumpR n).choose 2 - 1))
  have hmul : ((remJumpR n : ℝ) - 1) * (2 * remJumpR n) * Real.log (2 * remJumpR n) ≤
      ((remJumpR n : ℝ) - 1) * (2 * remJumpR n) * (2 * Real.log (remJumpR n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (by linarith) (by positivity))
  dsimp only [Function.comp_def]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private noncomputable def remJumpGap (n : ℕ) : ℝ :=
  let G₁ := onionLayer (remJumpH n) 1
  (((remJumpH n).support \ G₁.support).ncard : ℝ) / ((remJumpH n \ G₁).edgeSet.ncard : ℝ) -
    (G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ)

private lemma remJump_onion_props :
    ∀ᶠ n in Filter.atTop,
      let G₁ := onionLayer (remJumpH n) 1
      let v₁ := G₁.support.ncard; let e₁ := G₁.edgeSet.ncard
      let v₂ := ((remJumpH n).support \ G₁.support).ncard
      let e₂ := (remJumpH n \ G₁).edgeSet.ncard
      onionLength (remJumpH n) = 2 ∧ onionLayer (remJumpH n) 2 = remJumpH n ∧
      0 < e₂ ∧ v₁ = v₂ ∧ e₁ = e₂ + 1 ∧ 0 < remJumpGap n ∧
      remJumpGap n * Real.log n ≤ 128 * (Real.log n) ^ (-(1 / 5 : ℝ)) := by
  filter_upwards [eventually_remJump_cond,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with
    n ⟨hrn, hr4⟩ hlog1
  obtain ⟨_, hC_s, hC_e⟩ := rightBrokenClique_props (by omega : 3 ≤ remJumpR n) hrn
  obtain ⟨_, _, _, _, hdiff_e, hdiff_s⟩ := remJumpBase_disj (by omega : 3 ≤ remJumpR n) hrn
  obtain ⟨hlen, hl1, hl2⟩ := onion_remJumpGraph (by omega : 3 ≤ remJumpR n) hrn
  rw [← remJumpH_eq ⟨hrn, hr4⟩] at hlen hl1 hl2 hdiff_e hdiff_s
  set G₁ := onionLayer (remJumpH n) 1
  set v₁ := G₁.support.ncard; set e₁ := G₁.edgeSet.ncard
  set v₂ := ((remJumpH n).support \ G₁.support).ncard; set e₂ := (remJumpH n \ G₁).edgeSet.ncard
  have hv1 : v₁ = remJumpR n := by
    dsimp only [v₁]; rw [hl1, support_ncard_localClique (by omega) (by omega)]
  have he1 : e₁ = (remJumpR n).choose 2 := by
    dsimp only [e₁]; rw [hl1, edgeSet_ncard_localClique (by omega)]
  have hv2 : v₂ = remJumpR n := by dsimp only [v₂]; rw [hl1, hdiff_s, hC_s]
  have he2 : e₂ = (remJumpR n).choose 2 - 1 := by dsimp only [e₂]; rw [hl1, hdiff_e, hC_e]
  have h2c := two_mul_choose_two (remJumpR n)
  have h12 : 12 ≤ remJumpR n * (remJumpR n - 1) :=
    (by norm_num : 12 ≤ 4 * 3).trans (Nat.mul_le_mul hr4 (by omega))
  have he2_pos : 0 < e₂ := by omega
  have he2R_pos : (0 : ℝ) < e₂ := by exact_mod_cast he2_pos
  have hgap_eq : remJumpGap n = (v₂ : ℝ) / e₂ - (v₁ : ℝ) / e₁ := rfl
  have hpos_gap : 0 < remJumpGap n := by
    rw [hgap_eq, hv1, hv2, he1, he2]; exact sub_pos.mpr (div_lt_div_of_pos_left
      (by exact_mod_cast (by omega : 0 < remJumpR n))
      (by exact_mod_cast (by omega : 0 < (remJumpR n).choose 2 - 1))
      (by exact_mod_cast (by omega : (remJumpR n).choose 2 - 1 < _)))
  refine ⟨hlen, hl2, he2_pos, by omega, by omega, hpos_gap, ?_⟩
  have h2cR : (remJumpR n : ℝ) * ((remJumpR n : ℝ) - 1) = 2 * e₁ := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ remJumpR n), ← Nat.cast_mul,
      show remJumpR n * (remJumpR n - 1) = 2 * e₁ by omega]; push_cast; ring
  have hr4R : (4 : ℝ) ≤ remJumpR n := by exact_mod_cast hr4
  have he1R : (e₁ : ℝ) = (e₂ : ℝ) + 1 := by exact_mod_cast (by omega : e₁ = e₂ + 1)
  have he1R_pos : (0 : ℝ) < e₁ := by linarith
  have he1_lb : (remJumpR n : ℝ) ^ 2 / 4 ≤ e₁ := by nlinarith
  have he2_lb : (remJumpR n : ℝ) ^ 2 / 4 ≤ e₂ := by nlinarith
  have hgap_ub : remJumpGap n ≤ 16 / (remJumpR n : ℝ) ^ 3 := by
    have hdiff_eq : remJumpGap n = (remJumpR n : ℝ) / ((e₁ : ℝ) * e₂) := by
      rw [hgap_eq, hv2, hv1, he1R]; field_simp [he2R_pos.ne', he1R_pos.ne']; ring
    have hprod : (remJumpR n : ℝ) ^ 4 / 16 ≤ (e₁ : ℝ) * e₂ := by nlinarith
    rw [hdiff_eq, div_le_div_iff₀ (mul_pos he1R_pos he2R_pos) (by positivity)]; nlinarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by change 1 ≤ Real.log (n : ℝ) at hlog1; linarith
  have hr_lb : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 5) / 2 ≤ remJumpR n := by
    have := Nat.lt_floor_add_one ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 5))
    have : (Nat.floor ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 5)) : ℝ) = remJumpR n := rfl; linarith
  have hpow_lb : (Real.log (n : ℝ)) ^ ((6 : ℝ) / 5) / 8 ≤ (remJumpR n : ℝ) ^ 3 :=
    (show (Real.log (n : ℝ)) ^ ((6 : ℝ) / 5) / 8 = ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 5) / 2) ^ 3 by
      rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num).trans_le
      (pow_le_pow_left₀ (by positivity) hr_lb 3)
  calc remJumpGap n * Real.log n
      ≤ (16 / ((Real.log n) ^ ((6 : ℝ) / 5) / 8)) * Real.log n :=
        mul_le_mul_of_nonneg_right (hgap_ub.trans (div_le_div_of_nonneg_left (by norm_num)
          (by positivity) hpow_lb)) hlog_pos.le
    _ = 128 * (Real.log n) ^ (-(1 / 5 : ℝ)) := by
        rw [show (-(1 / 5 : ℝ)) = 1 - (6 : ℝ) / 5 by norm_num, Real.rpow_sub hlog_pos,
          Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne']; ring

/-- Confirmed Erratum #4 (`non-sparse_iz.tex:224`, `rem:jump`): there exists a weakly dense graph
sequence `H_n` satisfying `|H_n| = o(log n)` whose onion decomposition has two nontrivial layers
`⊥ < G₁ < H_n` with `|V(G₁)| = |V(H_n) \ V(G₁)|`, `|G₁| = |H_n \ G₁| + 1`, step-1
reciprocal-density gap `gap n = v₂ / e₂ - v₁ / e₁ > 0` satisfying `gap n * log n → 0`, and
`(1 - δ) * n ^ (-v₁ / e₁) < (1 + δ) * n ^ (-v₂ / e₂)` eventually for every `δ > 0` (so the
step-1 recovery interval in `eq:interval` is empty). -/
theorem erratum_rem_jump_counterexample :
    ∃ H : (n : ℕ) → SimpleGraph (Fin n),
      IsWeaklyDense H ∧
      Filter.Tendsto (fun n ↦ ((H n).edgeSet.ncard : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ᶠ n in Filter.atTop,
        let G₁ := onionLayer (H n) 1
        let v₁ := G₁.support.ncard; let e₁ := G₁.edgeSet.ncard
        let v₂ := ((H n).support \ G₁.support).ncard; let e₂ := (H n \ G₁).edgeSet.ncard
        onionLength (H n) = 2 ∧ onionLayer (H n) 2 = H n ∧
        0 < e₂ ∧ v₁ = v₂ ∧ e₁ = e₂ + 1 ∧ 0 < (v₂ : ℝ) / (e₂ : ℝ) - (v₁ : ℝ) / (e₁ : ℝ)) ∧
      Filter.Tendsto (fun n ↦
        let G₁ := onionLayer (H n) 1
        (((H n).support \ G₁.support).ncard : ℝ) / ((H n \ G₁).edgeSet.ncard : ℝ) *
          Real.log (n : ℝ) -
        ((G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ)) * Real.log (n : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ δ > 0, ∀ᶠ n in Filter.atTop,
        let G₁ := onionLayer (H n) 1
        (1 - δ) * (n : ℝ) ^ (-((G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ))) <
        (1 + δ) * (n : ℝ) ^
          (-(((H n).support \ G₁.support).ncard : ℝ) / ((H n \ G₁).edgeSet.ncard : ℝ))) := by
  have hsmall_edges : Filter.Tendsto
      (fun n ↦ ((remJumpH n).edgeSet.ncard : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      (Filter.Eventually.mono (Filter.eventually_ge_atTop (1 : ℕ)) fun n hn1 ↦
        div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))) ?_
    filter_upwards [eventually_remJump_cond,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1] with
      n ⟨hrn, hr4⟩ hlog1
    obtain ⟨_, _, he, _, _, _⟩ := remJumpBase_disj (by omega : 3 ≤ remJumpR n) hrn
    rw [remJumpH_eq ⟨hrn, hr4⟩, he]
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hlog1 : 1 < Real.log (n : ℝ))
    have hc2 := two_mul_choose_two (remJumpR n)
    have he_le : ((2 * (remJumpR n).choose 2 - 1 : ℕ) : ℝ) ≤ (remJumpR n : ℝ) ^ 2 := by
      exact_mod_cast (show 2 * (remJumpR n).choose 2 - 1 ≤ remJumpR n * remJumpR n by
        rw [hc2]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_eq
        (sq _).symm
    have hsq_le : (remJumpR n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ ((4 : ℝ) / 5) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
          (Real.rpow_nonneg hlog_pos.le _)) 2).trans_eq
        (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num)
    dsimp only [Function.comp_def]
    rw [div_le_iff₀ hlog_pos, show (-(1 / 5 : ℝ)) = (4 : ℝ) / 5 - 1 by norm_num,
      Real.rpow_sub hlog_pos, Real.rpow_one, div_mul_cancel₀ _ hlog_pos.ne']
    exact he_le.trans hsq_le
  have hgap_prod :
      Filter.Tendsto (fun n ↦ remJumpGap n * Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 128) ?_
      (remJump_onion_props.mono fun _ hn ↦ hn.2.2.2.2.2.2)
    filter_upwards [remJump_onion_props,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0] with
      n hn hlog0
    exact mul_nonneg hn.2.2.2.2.2.1.le hlog0
  have hgap_lim : Filter.Tendsto (fun n ↦
      let G₁ := onionLayer (remJumpH n) 1
      (((remJumpH n).support \ G₁.support).ncard : ℝ) /
          ((remJumpH n \ G₁).edgeSet.ncard : ℝ) * Real.log (n : ℝ) -
        ((G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ)) * Real.log (n : ℝ))
      Filter.atTop (nhds 0) := hgap_prod.congr fun n ↦ sub_mul _ _ _
  have hinterval_empty : ∀ δ > 0, ∀ᶠ n in Filter.atTop,
      let G₁ := onionLayer (remJumpH n) 1
      (1 - δ) * (n : ℝ) ^ (-((G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ))) <
      (1 + δ) * (n : ℝ) ^
        (-(((remJumpH n).support \ G₁.support).ncard : ℝ) /
          ((remJumpH n \ G₁).edgeSet.ncard : ℝ)) := by
    intro δ hδ; by_cases hδ1 : 1 ≤ δ
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hn_pos.le _)).trans_lt
        (mul_pos (by linarith) (Real.rpow_pos_of_pos hn_pos _))
    · push Not at hδ1
      have hexp : Filter.Tendsto (fun n ↦ Real.exp (remJumpGap n * Real.log (n : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp hgap_prod
      filter_upwards [hexp.eventually_lt_const (by rw [one_lt_div (by linarith)]; linarith :
          1 < (1 + δ) / (1 - δ)), Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      set G₁ := onionLayer (remJumpH n) 1
      have hr2_pos : 0 < (n : ℝ) ^ (-(((remJumpH n).support \ G₁.support).ncard : ℝ) /
          ((remJumpH n \ G₁).edgeSet.ncard : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      rw [← show (n : ℝ) ^ (-((G₁.support.ncard : ℝ) / (G₁.edgeSet.ncard : ℝ))) /
          (n : ℝ) ^ (-(((remJumpH n).support \ G₁.support).ncard : ℝ) /
            ((remJumpH n \ G₁).edgeSet.ncard : ℝ)) =
          Real.exp (remJumpGap n * Real.log (n : ℝ)) by
        rw [← Real.rpow_sub hn_pos, Real.rpow_def_of_pos hn_pos, remJumpGap]; congr 1; ring] at hn
      rw [div_lt_div_iff₀ hr2_pos (sub_pos.mpr hδ1)] at hn; linarith
  exact ⟨remJumpH, isWeaklyDense_remJumpH, hsmall_edges,
    remJump_onion_props.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    hgap_lim, hinterval_empty⟩

end RemarkJumpErratum

end Papers.arxiv_2503_15723
