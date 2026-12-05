module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.InfoTheory
public import Papers.arxiv_2509_02730.RandomProcess
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large Average Min-Entropy (`prop:El2`, `prop:Tl2`, `lem:l2S`)

This module formalizes Propositions `prop:El2` and `prop:Tl2`, the good conditioning event `E`,
and Lemma `lem:l2S` (`main_proof.tex:115-197`) of *Lower Bounds for Linear Operators*
(`arXiv:2509.02730`). It also includes `prop_El2_counterexample_small_beta`, witnessing that
`prop:El2` requires a lower bound on `β` (inherited from `lem:l2S`'s `β > 2` and `cl:lowL2`'s
`t > 1`).

## Main definitions

* `goodEventPred`, `eventE`: the deterministic event `E(Z_Alice, M_{ρ_j})`.

## Main results

* `prop_El2`, `prop_El2_counterexample_small_beta`: high min-entropy event extraction and small-`β`
  boundary counterexample.
* `eventE_prob_given_zAlice_ge`, `eventE_prob_ge`, `filter_basePMF_prod_indep`, `prop_Tl2`:
  event probability and independence of `X` from `(Z_Alice, M_{ρ_j}, E)`.
* `lemma_l2S` (`lem:l2S`): combined average min-entropy lower bound
  `H̃_∞(M_{ρ_j} | Z_{ρ_j}, B_{ρ_j}, z_Alice, E = 1) + H̃_∞(X | Z_{ρ_j}, B_{ρ_j}, z_Alice, E = 1) ≥
  n + log₂ |S| - 10 β`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

section Process

variable {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
variable {U_ty Msg : Type}

/-! ### Propositions `prop:El2`, `prop:Tl2`, and Lemma `lem:l2S` (`main_proof.tex:115-197`) -/

/-- **Proposition (`prop:El2`, `main_proof.tex:130-155`)**:
For any supported `z_Alice` whose conditional `M_{ρ_j}` distribution has KL-divergence at most `β`
from uniform on `S` (with `1 < β`, inherited from `lem:l2S`'s `β > 2` and `cl:lowL2`'s `t > 1`),
there exists a deterministic predicate `E_z : S → Bool` with `Pr[E_z = true | z_Alice] ≥ 3/4` and
`H_∞(M_{ρ_j} | z_Alice, E_z = true) ≥ log₂ |S| - 8 β`. -/
public theorem prop_El2
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg)
    (z : ZAliceTy n m ℓ S Msg)
    (_hz : z ∈ ((basePMF hℓ_pos hℓ_lt hG).map (zAlice P)).support)
    {beta : ℝ} (hbeta : 1 < beta)
    (hkl : klDivBits ((conditionalSnd ((basePMF hℓ_pos hℓ_lt hG).map
        fun ω ↦ (zAlice P ω, ω)) z).map targetM) (uniformOfFinset S hS) ≤ beta) :
    let μz := (conditionalSnd ((basePMF hℓ_pos hℓ_lt hG).map fun ω ↦ (zAlice P ω, ω)) z).map targetM
    ∃ (E : Finset (Fin n → ZMod 2)) (hE : ∃ a ∈ (E : Set (Fin n → ZMod 2)), a ∈ μz.support),
      E ⊆ S ∧
      (3 / 4 : ℝ) ≤ (μz.toOuterMeasure (E : Set (Fin n → ZMod 2))).toReal ∧
      Real.logb 2 S.card - 8 * beta ≤ minEntropy (μz.filter (E : Set (Fin n → ZMod 2)) hE) := by
  classical
  set μz := (conditionalSnd ((basePMF hℓ_pos hℓ_lt hG).map fun ω ↦ (zAlice P ω, ω)) z).map targetM
  have hsupp : μz.support ⊆ (S : Set (Fin n → ZMod 2)) := by
    intro a ha
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact (targetMS ω).2
  obtain ⟨E, hE, hES, hprob, hmin⟩ :=
    exists_event_high_minEntropy_of_klDivBits_le μz hS hsupp hbeta (by norm_num : (2 : ℝ) < 4) hkl
  refine ⟨E, hE, hES, ?_, ?_⟩
  · linarith
  · linarith

/-- Counterexample witnessing that Proposition `prop:El2` (`main_proof.tex:130-140`) requires a
lower bound on `β` (as inherited from `lem:l2S`'s `β > 2` and `cl:lowL2`'s `t > 1`): for a small
`β > 0`, a biased coin `p` on `𝔽₂¹` satisfies `D(p ‖ U) ≤ β`, yet every event `E` with
`p(E) ≥ 3/4` has `H_∞(p|_E) < log₂ 2 - 8 β`. -/
public theorem prop_El2_counterexample_small_beta :
    let S : Finset (Fin 1 → ZMod 2) := Finset.univ
    have hS : S.Nonempty := Finset.univ_nonempty
    ∃ (p : PMF (Fin 1 → ZMod 2)) (beta : ℝ),
      0 < beta ∧
      klDivBits p (uniformOfFinset S hS) ≤ beta ∧
      ∀ (E : Finset (Fin 1 → ZMod 2))
        (hE : ∃ a ∈ (E : Set (Fin 1 → ZMod 2)), a ∈ p.support),
        (3 / 4 : ℝ) ≤ (p.toOuterMeasure (E : Set (Fin 1 → ZMod 2))).toReal →
        minEntropy (p.filter (E : Set (Fin 1 → ZMod 2)) hE) < Real.logb 2 S.card - 8 * beta := by
  classical
  intro S hS
  let x0 : Fin 1 → ZMod 2 := fun _ ↦ 0
  let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hx01 : x0 ≠ x1 := fun h ↦ zero_ne_one (congrFun h 0)
  have hall (x : Fin 1 → ZMod 2) : x = x0 ∨ x = x1 := by
    generalize h : x 0 = z
    fin_cases z
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {x0, x1} := by
    ext x; simp [hall x]
  let w : (Fin 1 → ZMod 2) → ℝ≥0∞ :=
    fun x ↦ if x = x0 then ENNReal.ofReal (21 / 40) else ENNReal.ofReal (19 / 40)
  have hw_sum : ∑ x : Fin 1 → ZMod 2, w x = 1 := by
    rw [huniv, Finset.sum_pair hx01]
    simp only [w, ite_true, ite_eq_right hx01.symm]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let p : PMF (Fin 1 → ZMod 2) := PMF.ofFintype w hw_sum
  have hp0 : (p x0).toReal = 21 / 40 := by
    simp [p, w, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 21 / 40)]
  have hp1 : (p x1).toReal = 19 / 40 := by
    simp [p, w, hx01.symm, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 19 / 40)]
  have hScard : S.card = 2 := by simp [S, ZMod.card]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkl : klDivBits p (uniformOfFinset S hS) ≤ 1 / 200 := by
    rw [klDivBits_eq_sum_log_div_log_two, huniv, Finset.sum_pair hx01, hp0, hp1]
    have hu0 : ((uniformOfFinset S hS) x0).toReal = 1 / 2 := by
      simp [uniformOfFinset_apply, S, hScard]
    have hu1 : ((uniformOfFinset S hS) x1).toReal = 1 / 2 := by
      simp [uniformOfFinset_apply, S, hScard]
    rw [hu0, hu1]
    have hlog1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (21 / 40) / (1 / 2))
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (19 / 40) / (1 / 2))
    have hnum_le :
        (21 / 40 : ℝ) * Real.log ((21 / 40) / (1 / 2)) +
          (19 / 40 : ℝ) * Real.log ((19 / 40) / (1 / 2)) ≤ 1 / 400 := by
      have hm1 := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 21 / 40)
      have hm2 := mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 19 / 40)
      linarith
    rw [div_le_iff₀ hlog2_pos]
    linarith
  refine ⟨p, 1 / 200, by norm_num, hkl, ?_⟩
  intro E hE hE_mass
  have hx0_mem : x0 ∈ E := by
    by_contra hx0_not
    have hsub : (E : Set (Fin 1 → ZMod 2)) ⊆ {x1} := by
      intro x hx
      rcases hall x with rfl | rfl
      · exact absurd hx hx0_not
      · rfl
    have hle : p.toOuterMeasure (E : Set (Fin 1 → ZMod 2)) ≤ p.toOuterMeasure ({x1} : Set _) :=
      p.toOuterMeasure.mono hsub
    have hle_real : (p.toOuterMeasure (E : Set (Fin 1 → ZMod 2))).toReal ≤ (p x1).toReal := by
      have hsing : p.toOuterMeasure ({x1} : Set _) = p x1 := by simp
      rw [← hsing]
      exact ENNReal.toReal_mono (by rw [hsing]; exact PMF.apply_ne_top _ _) hle
    linarith [hp1, hE_mass, hle_real]
  -- Now `(p.filter E hE) x0 ≥ p x0 = 21/40`, giving `minEntropy < 1 - 1/25`.
  by_contra hge
  push Not at hge
  have hmass_le : ((p.filter (E : Set (Fin 1 → ZMod 2)) hE) x0).toReal ≤
      (2 : ℝ) ^ (-(Real.logb 2 S.card - 8 * (1 / 200 : ℝ))) :=
    (le_minEntropy_iff _).mp hge x0
  have hp_le_filt : (p x0).toReal ≤ ((p.filter (E : Set (Fin 1 → ZMod 2)) hE) x0).toReal := by
    rw [PMF.filter_apply, Set.indicator_of_mem hx0_mem, ← PMF.toOuterMeasure_apply]
    have hE_le_one : (p.toOuterMeasure (E : Set (Fin 1 → ZMod 2))).toReal ≤ 1 := by
      have hle1 : p.toOuterMeasure (E : Set (Fin 1 → ZMod 2)) ≤ 1 := by
        calc p.toOuterMeasure (E : Set (Fin 1 → ZMod 2))
            ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, p.tsum_coe]
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
        ENNReal.one_ne_top).mpr hle1
    have hE_pos : 0 < (p.toOuterMeasure (E : Set (Fin 1 → ZMod 2))).toReal := by linarith
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv, le_div_iff₀ hE_pos]
    nlinarith [ENNReal.toReal_nonneg (a := p x0)]
  have hlogS : Real.logb 2 (S.card : ℝ) = 1 := by
    rw [hScard]; norm_num
  rw [hlogS] at hmass_le
  have h21_le : (21 / 40 : ℝ) ≤ (2 : ℝ) ^ (1 / 25 - 1 : ℝ) := by
    have h1 : -(1 - 8 * (1 / 200 : ℝ)) = 1 / 25 - 1 := by norm_num
    rw [h1] at hmass_le
    linarith [hp0, hp_le_filt, hmass_le]
  have h21_20 : (21 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 / 25 : ℝ) := by
    have hpow : (2 : ℝ) ^ (1 / 25 - 1 : ℝ) = (2 : ℝ) ^ (1 / 25 : ℝ) / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hpow] at h21_le
    linarith
  have hlog_cmp : Real.log (21 / 20 : ℝ) ≤ (1 / 25 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 21 / 20) h21_20
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
  have hlog_lb : (1 / 21 : ℝ) ≤ Real.log (21 / 20 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 21)
    have hinv : Real.log (20 / 21 : ℝ) = -Real.log (21 / 20 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  linarith

/-- Global deterministic event predicate `E(z_Alice, M_{ρ_j})`:
if `z_Alice` is supported and `D(M_{ρ_j}|_{z_Alice} ‖ U_S) ≤ β` (with `β > 1`), use the
high-min-entropy event from `prop:El2`; otherwise set `E = true`. -/
@[expose] public noncomputable def goodEventPred
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) (beta : ℝ) (hbeta : 1 < beta) :
    ZAliceTy n m ℓ S Msg → S → Bool :=
  fun z s ↦ by
    classical
    let ν := basePMF hℓ_pos hℓ_lt hG
    let μz := (conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).map targetM
    exact if h : z ∈ (ν.map (zAlice P)).support ∧ klDivBits μz (uniformOfFinset S hS) ≤ beta then
      decide (s.1 ∈ (prop_El2 hℓ_pos hℓ_lt hS hG P z h.1 hbeta h.2).choose)
    else true

/-- The global conditioning event `E` on `Sample n m ℓ S G`, completely determined by
`(Z_Alice, M_{ρ_j})`. -/
@[expose] public noncomputable def eventE
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) (beta : ℝ) (hbeta : 1 < beta)
    (ω : Sample n m ℓ S G) : Bool :=
  goodEventPred hℓ_pos hℓ_lt hS hG P beta hbeta (zAlice P ω) (targetMS ω)

/-- Factorization of `eventE` through `goodEventPred (zAlice P ω) (targetMS ω)`. -/
public theorem eventE_eq_goodEventPred
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) (beta : ℝ) (hbeta : 1 < beta)
    (ω : Sample n m ℓ S G) :
    eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω =
      goodEventPred hℓ_pos hℓ_lt hS hG P beta hbeta (zAlice P ω) (targetMS ω) := rfl

/-- `eventE` has probability at least `3/4` conditioned on EVERY supported `z_Alice`. -/
public theorem eventE_prob_given_zAlice_ge
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 1 < beta)
    (z : ZAliceTy n m ℓ S Msg)
    (hz : z ∈ ((basePMF hℓ_pos hℓ_lt hG).map (zAlice P)).support) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    let μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
    (3 / 4 : ℝ) ≤ (μz.toOuterMeasure {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω =
      true}).toReal := by
  classical
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  set μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
  have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
  by_cases hkl : klDivBits (μz.map targetM) (uniformOfFinset S hS) ≤ beta
  · have hspec := (prop_El2 hℓ_pos hℓ_lt hS hG P z hz hbeta hkl).choose_spec
    set E_set := (prop_El2 hℓ_pos hℓ_lt hS hG P z hz hbeta hkl).choose
    have hprob := hspec.choose_spec.2.1
    refine hprob.trans_eq ?_
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
      ((sum_map_mul μz targetM (fun a ↦ if a ∈ E_set then (1 : ℝ) else 0)).trans
        (Finset.sum_congr rfl fun ω _ ↦ ?_))
    · by_cases ha : a ∈ E_set <;> simp [ha, μz, ν]
    · by_cases hω : ω ∈ μz.support
      · have hzω : zAlice P ω = z := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hω
        have hev : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = decide (targetM ω ∈ E_set) := by
          simp only [eventE, goodEventPred, hzω]
          exact dite_eq_left (And.intro hz hkl)
        by_cases hm : targetM ω ∈ E_set <;> simp [hev, hm, μz]
      · have h0 : μz ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
        simp [h0, μz]
  · have hone : (μz.toOuterMeasure {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}).toReal =
    1 := by
      rw [toOuterMeasure_apply_toReal, ← sum_toReal μz]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω ∈ μz.support
      · have hzω : zAlice P ω = z := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hω
        have hnot : ¬ (z ∈ (ν.map (zAlice P)).support ∧
            klDivBits (μz.map targetM) (uniformOfFinset S hS) ≤ beta) := fun h ↦ hkl h.2
        have hev : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true := by
          simp only [eventE, goodEventPred, hzω]
          exact dite_eq_right hnot
        simp [hev]
      · have h0 : μz ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
        simp [h0]
    linarith

/-- Global probability of `eventE = true` is at least `3/4`. -/
public theorem eventE_prob_ge [Finite Msg]
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 1 < beta) :
    (3 / 4 : ℝ) ≤
      ((basePMF hℓ_pos hℓ_lt hG).toOuterMeasure
        {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}).toReal := by
  classical
  let _ : Fintype Msg := Fintype.ofFinite Msg
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  set ev : Set (Sample n m ℓ S G) := {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
  have hlaw := sum_conditionalSnd_map ν (zAlice P)
    (fun _ ω ↦ if ω ∈ ev then (1 : ℝ) else 0)
  have hlhs :
      (ν.toOuterMeasure ev).toReal =
        ∑ z, ((ν.map (zAlice P)) z).toReal *
          ((conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).toOuterMeasure ev).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite, ← hlaw,
      ← sum_map_mul ν (zAlice P) (fun z ↦
        ∑ ω, (conditionalSnd (ν.map fun ω' ↦ (zAlice P ω', ω')) z ω).toReal *
          if ω ∈ ev then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [toOuterMeasure_toReal_eq_sum_ite]
  rw [hlhs]
  calc (3 / 4 : ℝ)
      = ∑ z, ((ν.map (zAlice P)) z).toReal * (3 / 4 : ℝ) := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hz : z ∈ (ν.map (zAlice P)).support
        · exact mul_le_mul_of_nonneg_left
            (eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta z hz) ENNReal.toReal_nonneg
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]

/-- `eventE` has zero conditional entropy given `(Z_Alice, M_{ρ_j})`:
`H(E | Z_Alice, M_{ρ_j}) = 0` (`main_proof.tex:123, 137`). -/
public theorem condEntropy_eventE_given_zAlice_targetM
    [Finite Msg]
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 1 < beta) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    condEntropy (ν.map fun ω ↦ ((zAlice P ω, targetM ω),
      eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω)) = 0 := by
  classical
  dsimp only
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  let k : ZAliceTy n m ℓ S Msg × (Fin n → ZMod 2) → Bool := fun p ↦
    if hs : p.2 ∈ S then goodEventPred hℓ_pos hℓ_lt hS hG P beta hbeta p.1 ⟨p.2, hs⟩ else true
  have hk (ω : Sample n m ℓ S G) :
      eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = k (zAlice P ω, targetM ω) := by
    rw [eventE_eq_goodEventPred, targetM_eq_val]
    simp [k, (targetMS ω).2]
  have heq :
      entropy (ν.map fun ω ↦ ((zAlice P ω, targetM ω),
          eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω)) =
        entropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) :=
    entropy_map_eq_of_comp ν (F := fun ω ↦ (zAlice P ω, targetM ω))
      (e := fun p ↦ (p, k p)) (fun _ _ h ↦ congrArg Prod.fst h) fun ω _ ↦ Prod.ext rfl (hk ω)
  rw [condEntropy_eq_sub, PMF.map_comp]
  change entropy (ν.map fun ω ↦ ((zAlice P ω, targetM ω), _)) -
    entropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) = 0
  linarith

/-- On any event depending ONLY on `(M, ρ, j)` (independent of `(X, r)`), conditioning `basePMF`
on that event keeps `(X, r)` uniform and independent of `(M, ρ, j)`. -/
public theorem filter_basePMF_prod_indep
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (_hS : S.Nonempty) (hG : G.Nonempty)
    (pred : G × (Fin ℓ ↪ Fin m) × Fin ℓ → Prop)
    (hpred : ∃ a, pred a) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    let ev : Set (Sample n m ℓ S G) := {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)}
    have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
      let _ := sampleNonempty hℓ_pos hℓ_lt hG
      obtain ⟨⟨M0, r0, j0⟩, hp0⟩ := hpred
      exact ⟨(M0, fun _ ↦ 0, r0, j0, false), hp0, mem_support_uniformOfFintype _⟩
    let μ := ν.filter ev hev
    μ.map (fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω))) =
      (μ.map fun ω ↦ (sampleM ω, sampleRho ω, sampleJ ω)).bind fun a ↦
        (uniformOfFintype ((Fin n → ZMod 2) × Bool)).map (a, ·) := by
  classical
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  let _ : Nonempty G := hG.to_subtype
  let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
  set ν := basePMF hℓ_pos hℓ_lt hG
  set ev : Set (Sample n m ℓ S G) := {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)}
  have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
    obtain ⟨⟨M0, r0, j0⟩, hp0⟩ := hpred
    exact ⟨(M0, fun _ ↦ 0, r0, j0, false), hp0, mem_support_uniformOfFintype _⟩
  set μ := ν.filter ev hev
  -- Count card of `ev`: `card(pred) * card((Fin n → ZMod 2) × Bool)`.
  let A := G × (Fin ℓ ↪ Fin m) × Fin ℓ
  let B := (Fin n → ZMod 2) × Bool
  let e : Sample n m ℓ S G ≃ A × B :=
    { toFun := fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω))
      invFun := fun p ↦ (p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hS_ev : (Finset.univ.filter fun a : A ↦ pred a).Nonempty := by
    obtain ⟨a, ha⟩ := hpred
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hmeas : ν.toOuterMeasure ev =
      ((Finset.univ.filter fun a : A ↦ pred a).card : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [show ν = uniformOfFintype (Sample n m ℓ S G) from rfl, toOuterMeasure_uniformOfFintype]
    have hcard_ev : (Finset.univ.filter fun ω : Sample n m ℓ S G ↦ ω ∈ ev).card =
        (Finset.univ.filter fun a : A ↦ pred a).card * Fintype.card B := by
      have h1 : (Finset.univ.filter fun ω : Sample n m ℓ S G ↦ ω ∈ ev).card =
          (Finset.univ.filter fun ab : A × B ↦ pred ab.1).card := by
        refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
          (fun ab hab ↦ ⟨e.symm ab, ?_, e.apply_symm_apply ab⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, ev, sampleM_mk, sampleRho_mk,
            sampleJ_mk] using (Finset.mem_filter.mp hab).2⟩
      rw [h1, show (Finset.univ.filter fun ab : A × B ↦ pred ab.1) =
          (Finset.univ.filter fun a : A ↦ pred a) ×ˢ (Finset.univ : Finset B) by
        ext ⟨a, b⟩; simp]
      rw [Finset.card_product, Finset.card_univ]
    have hcard_tot : Fintype.card (Sample n m ℓ S G) = Fintype.card A * Fintype.card B := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [hcard_ev, hcard_tot, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
    have hB_ne : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hB_top : (Fintype.card B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((Finset.univ.filter fun a : A ↦ pred a).card : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) *
          ((Fintype.card A : ℝ≥0∞)⁻¹ * (Fintype.card B : ℝ≥0∞)⁻¹)
        = ((Finset.univ.filter fun a : A ↦ pred a).card : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ *
            ((Fintype.card B : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hB_ne hB_top, mul_one]
  -- Now compare PMFs at every `(a, b) : A × B`.
  have hμ_map_e (a : A) (b : B) :
      (μ.map e) (a, b) =
        if pred a then
          ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ * (Fintype.card B : ℝ≥0∞)⁻¹
        else 0 := by
    rw [map_equiv_apply, PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmeas,
      show ν = uniformOfFintype (Sample n m ℓ S G) from rfl]
    have hA_ne : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hA_top : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hP_ne : ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hS_ev.card_pos.ne'
    have hP_top : ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    by_cases ha : pred a
    · have hmem : e.symm (a, b) ∈ ev := by
        simpa [e, ev, sampleM_mk, sampleRho_mk, sampleJ_mk] using ha
      rw [ite_eq_left ha, Set.indicator_of_mem hmem, uniformOfFintype_apply,
        Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl hA_ne) (Or.inl hA_top),
        ENNReal.mul_inv (Or.inl hP_ne) (Or.inl hP_top), inv_inv]
      calc ((Fintype.card A : ℝ≥0∞)⁻¹ * (Fintype.card B : ℝ≥0∞)⁻¹) *
            (((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ * (Fintype.card A : ℝ≥0∞))
          = ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ *
              (Fintype.card B : ℝ≥0∞)⁻¹ *
              ((Fintype.card A : ℝ≥0∞)⁻¹ * (Fintype.card A : ℝ≥0∞)) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hA_ne hA_top, mul_one]
    · have hnot : e.symm (a, b) ∉ ev := by
        simpa [e, ev, sampleM_mk, sampleRho_mk, sampleJ_mk] using ha
      rw [ite_eq_right ha, Set.indicator_of_notMem hnot, zero_mul]
  ext ⟨a, b⟩
  rw [bind_map_prodMk_apply]
  have hfst : (μ.map fun ω ↦ (sampleM ω, sampleRho ω, sampleJ ω)) a =
      if pred a then ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ else 0 := by
    have h1 : (μ.map fun ω ↦ (sampleM ω, sampleRho ω, sampleJ ω)) = (μ.map e).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [h1, map_fst_apply, tsum_fintype]
    simp_rw [hμ_map_e]
    by_cases ha : pred a
    · simp only [ite_eq_left ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hB_ne : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hB_top : (Fintype.card B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      calc (Fintype.card B : ℝ≥0∞) *
            (((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ *
              (Fintype.card B : ℝ≥0∞)⁻¹)
          = ((Finset.univ.filter fun a' : A ↦ pred a').card : ℝ≥0∞)⁻¹ *
              ((Fintype.card B : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hB_ne hB_top, mul_one]
    · simp [ha]
  rw [hfst, uniformOfFintype_apply]
  change (μ.map e) (a, b) = _
  rw [hμ_map_e]
  have hB_card : Fintype.card B = 2 ^ n * 2 := by simp [B, ZMod.card]
  rw [hB_card]
  by_cases ha : pred a <;> simp [ha]

/-- Conditioning `basePMF` on any `(zAlice = z ∧ E = true)` (for supported `z`) gives a distribution
whose `X`-marginal is uniform on `𝔽₂ⁿ`. -/
public theorem prop_Tl2
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 1 < beta)
    (z : ZAliceTy n m ℓ S Msg)
    (hz : z ∈ ((basePMF hℓ_pos hℓ_lt hG).map (zAlice P)).support) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    let ev : Set (Sample n m ℓ S G) :=
      {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
    have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
      classical
      have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta z hz
      obtain ⟨ω, hωE, hωsupp⟩ :=
        (toOuterMeasure_toReal_pos_iff _ _).mp (lt_of_lt_of_le (by norm_num) hpos)
      have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
      have hωz := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hωsupp
      have hω_base : ω ∈ ν.support := by
        rw [PMF.mem_support_iff]
        intro h0
        have := conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω
        rw [h0, ite_self, ENNReal.zero_div] at this
        exact (PMF.mem_support_iff _ _).mp hωsupp this
      exact ⟨ω, ⟨hωz, hωE⟩, hω_base⟩
    minEntropy ((ν.filter ev hev).map sampleX) = (n : ℝ) := by
  classical
  dsimp only
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  set ev : Set (Sample n m ℓ S G) :=
    {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
  -- Express `ev` as a predicate solely on `(M, ρ, j)`.
  let pred : G × (Fin ℓ ↪ Fin m) × Fin ℓ → Prop := fun a ↦
    let ω₀ : Sample n m ℓ S G := (a.1, fun _ ↦ 0, a.2.1, a.2.2, false)
    zAlice P ω₀ = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω₀ = true
  have hev_eq : ∀ ω : Sample n m ℓ S G,
      (ω ∈ ev) ↔ pred (sampleM ω, sampleRho ω, sampleJ ω) := fun _ ↦ Iff.rfl
  have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta z hz
  obtain ⟨ω₀, hωE, hωsupp⟩ :=
    (toOuterMeasure_toReal_pos_iff _ _).mp (lt_of_lt_of_le (by norm_num) hpos)
  have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
  have hωz := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hωsupp
  have hpred : ∃ a, pred a := ⟨(sampleM ω₀, sampleRho ω₀, sampleJ ω₀), ⟨hωz, hωE⟩⟩
  have hindep := filter_basePMF_prod_indep hℓ_pos hℓ_lt hS hG pred hpred
  have hpred_supp : ∃ ω ∈ {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)}, ω ∈ ν.support := by
    obtain ⟨⟨M0, r0, j0⟩, hp0⟩ := hpred
    exact ⟨(M0, fun _ ↦ 0, r0, j0, false), hp0, mem_support_uniformOfFintype _⟩
  have hX_unif :
      (ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp).map
        sampleX = uniformOfFintype (Fin n → ZMod 2) := by
    have h1 : (ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp).map sampleX =
        ((ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp).map
          fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω))).map
          (Prod.fst ∘ Prod.snd) := by rw [PMF.map_comp]; rfl
    rw [h1, hindep, PMF.map_bind]
    have hconst : ∀ a : G × (Fin ℓ ↪ Fin m) × Fin ℓ,
        (((uniformOfFintype ((Fin n → ZMod 2) × Bool)).map (a, ·)).map
          (Prod.fst ∘ Prod.snd)) = uniformOfFintype (Fin n → ZMod 2) := fun a ↦ by
      rw [PMF.map_comp]
      exact uniformOfFintype_prod_map_fst
    simp_rw [hconst, PMF.bind_const]
  have hev_set : ev = {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} := Set.ext hev_eq
  have hfilter_eq :
      (ν.filter ev (by
        have hω_base : ω₀ ∈ ν.support := by
          rw [PMF.mem_support_iff]; intro h0
          have := conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω₀
          rw [h0, ite_self, ENNReal.zero_div] at this
          exact (PMF.mem_support_iff _ _).mp hωsupp this
        exact ⟨ω₀, ⟨hωz, hωE⟩, hω_base⟩)) =
      ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp := by
    ext ω; simp [PMF.filter_apply, hev_set]
  rw [hfilter_eq, hX_unif, minEntropy_uniformOfFintype_eq, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Lemma (`lem:l2S`, Large Average Min-Entropy, `main_proof.tex:115-197`)**:
For any supported `z_Alice` with `D(M_{ρ_j}|_{z_Alice} ‖ U_S) ≤ β` and `β > 2`, conditioned on
`(Z_Alice = z_Alice, E = true)`:
`H̃_∞(M_{ρ_j} | Z_{ρ_j}, B_{ρ_j}, z_Alice, E = 1) + H̃_∞(X | Z_{ρ_j}, B_{ρ_j}, z_Alice, E =
  1) ≥ n + log₂ |S| - 10 β`. -/
public theorem lemma_l2S
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 2 < beta)
    (z : ZAliceTy n m ℓ S Msg)
    (hz : z ∈ ((basePMF hℓ_pos hℓ_lt hG).map (zAlice P)).support)
    (hkl : klDivBits ((conditionalSnd ((basePMF hℓ_pos hℓ_lt hG).map
        fun ω ↦ (zAlice P ω, ω)) z).map targetM) (uniformOfFinset S hS) ≤ beta) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    have hbeta1 : 1 < beta := by linarith
    let ev : Set (Sample n m ℓ S G) :=
      {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω = true}
    have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
      classical
      have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta1 z hz
      obtain ⟨ω, hωE, hωsupp⟩ :=
        (toOuterMeasure_toReal_pos_iff _ _).mp (lt_of_lt_of_le (by norm_num) hpos)
      have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
      have hωz := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hωsupp
      have hω_base : ω ∈ ν.support := by
        rw [PMF.mem_support_iff]; intro h0
        have := conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω
        rw [h0, ite_self, ENNReal.zero_div] at this
        exact (PMF.mem_support_iff _ _).mp hωsupp this
      exact ⟨ω, ⟨hωz, hωE⟩, hω_base⟩
    let μ := ν.filter ev hev
    (n : ℝ) + Real.logb 2 S.card - 10 * beta ≤
      avgMinEntropy (μ.map fun ω ↦ (bobPair P ω, targetM ω)) +
        avgMinEntropy (μ.map fun ω ↦ (bobPair P ω, sampleX ω)) := by
  classical
  dsimp only
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  have hbeta1 : 1 < beta := by linarith
  set ev : Set (Sample n m ℓ S G) :=
    {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω = true}
  have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
    have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta1 z hz
    obtain ⟨ω, hωE, hωsupp⟩ :=
      (toOuterMeasure_toReal_pos_iff _ _).mp (lt_of_lt_of_le (by norm_num) hpos)
    have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
    have hωz := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hωsupp
    have hω_base : ω ∈ ν.support := by
      rw [PMF.mem_support_iff]; intro h0
      have := conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω
      rw [h0, ite_self, ENNReal.zero_div] at this
      exact (PMF.mem_support_iff _ _).mp hωsupp this
    exact ⟨ω, ⟨hωz, hωE⟩, hω_base⟩
  set μ := ν.filter ev hev
  -- Step 1: Show `μ.map targetM = μz_M.filter E_set hE` to apply `prop:El2`.
  set μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
  set E_set := (prop_El2 hℓ_pos hℓ_lt hS hG P z hz hbeta1 hkl).choose
  have hspec := (prop_El2 hℓ_pos hℓ_lt hS hG P z hz hbeta1 hkl).choose_spec
  have hE_supp := hspec.choose
  have hmin_M_raw : Real.logb 2 S.card - 8 * beta ≤
      minEntropy ((μz.map targetM).filter (E_set : Set (Fin n → ZMod 2)) hE_supp) :=
    hspec.choose_spec.2.2
  have hM_eq : μ.map targetM = (μz.map targetM).filter (E_set : Set (Fin n → ZMod 2)) hE_supp := by
    have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
    have hZ_top : (ν.map (zAlice P)) z ≠ ⊤ := PMF.apply_ne_top _ _
    have hmeas_eq : ν.toOuterMeasure ev =
        (ν.map (zAlice P)) z * (μz.map targetM).toOuterMeasure (E_set : Set (Fin n → ZMod 2)) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
        Finset.mul_sum]
      have hrhs :
          ∑ a : Fin n → ZMod 2,
              (ν.map (zAlice P)) z * (E_set : Set (Fin n → ZMod 2)).indicator (μz.map targetM) a =
            ∑ ω : Sample n m ℓ S G,
              if targetM ω ∈ E_set then (ν.map (zAlice P)) z * μz ω else 0 := by
        have hstep (a : Fin n → ZMod 2) :
            (ν.map (zAlice P)) z * (E_set : Set (Fin n → ZMod 2)).indicator (μz.map targetM) a =
              ∑ ω : Sample n m ℓ S G,
                if a = targetM ω ∧ targetM ω ∈ E_set then (ν.map (zAlice P)) z * μz ω else 0 := by
          by_cases ha : a ∈ E_set
          · rw [Set.indicator_of_mem ha, PMF.map_apply targetM μz a, tsum_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hEq : a = targetM ω
            · subst hEq; simp [ha]
            · simp [hEq]
          · rw [Set.indicator_of_notMem ha, mul_zero]
            symm; refine Finset.sum_eq_zero fun ω _ ↦ ite_eq_right fun ⟨hEq, hmem⟩ ↦ ha (hEq ▸ hmem)
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Finset.sum_eq_single (targetM ω)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrhs]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hmul : (ν.map (zAlice P)) z * μz ω = if zAlice P ω = z then ν ω else 0 := by
        rw [conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω,
          ENNReal.mul_div_cancel hz_ne hZ_top]
      rw [hmul]
      by_cases hωz : zAlice P ω = z
      · have hev_iff : eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω = decide (targetM ω ∈ E_set) := by
          simp only [eventE, goodEventPred, hωz]
          exact dite_eq_left (And.intro hz hkl)
        by_cases hm : targetM ω ∈ E_set
        · have hmem : ω ∈ ev := ⟨hωz, by simp [hev_iff, hm]⟩
          simp [hmem, hm, hωz]
        · have hnot : ω ∉ ev := fun ⟨_, hE⟩ ↦ hm (by simpa [hev_iff] using hE)
          simp [hnot, hm]
      · have hnot : ω ∉ ev := fun ⟨h, _⟩ ↦ hωz h
        simp [hnot, hωz]
    ext a
    rw [PMF.map_apply, tsum_fintype, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
    simp_rw [μ, PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmeas_eq]
    have hE_ne : (μz.map targetM).toOuterMeasure (E_set : Set (Fin n → ZMod 2)) ≠ 0 := by
      have hpos : 0 < ((μz.map targetM).toOuterMeasure (E_set : Set (Fin n → ZMod 2))).toReal :=
        lt_of_lt_of_le (by norm_num) hspec.choose_spec.2.1
      exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    have hE_top : (μz.map targetM).toOuterMeasure (E_set : Set (Fin n → ZMod 2)) ≠ ⊤ :=
      toOuterMeasure_ne_top _ _
    by_cases ha : a ∈ E_set
    · rw [Set.indicator_of_mem ha, PMF.map_apply targetM μz a, tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hEq : a = targetM ω
      · subst hEq
        by_cases hωz : zAlice P ω = z
        · have hev_iff : eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω =
              decide (targetM ω ∈ E_set) := by
            simp only [eventE, goodEventPred, hωz]
            exact dite_eq_left (And.intro hz hkl)
          have hmem : ω ∈ ev := ⟨hωz, by simp [hev_iff, ha]⟩
          rw [ite_eq_left rfl, ite_eq_left rfl, Set.indicator_of_mem hmem,
            conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_left hωz,
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hz_ne) (Or.inl hZ_top)]
          ring
        · have hnot : ω ∉ ev := fun ⟨h, _⟩ ↦ hωz h
          rw [ite_eq_left rfl, ite_eq_left rfl, Set.indicator_of_notMem hnot,
            conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_right hωz,
            ENNReal.zero_div, zero_mul, zero_mul]
      · simp [hEq]
    · rw [Set.indicator_of_notMem ha, zero_mul]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hEq : a = targetM ω
      · subst hEq
        have hnot : ω ∉ ev := by
          rintro ⟨hωz, hE⟩
          have hev_iff : eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω =
              decide (targetM ω ∈ E_set) := by
            simp only [eventE, goodEventPred, hωz]
            exact dite_eq_left (And.intro hz hkl)
          exact ha (by simpa [hev_iff] using hE)
        simp [hnot]
      · simp [hEq]
  -- Step 2: Apply `lem:dors` (`avgMinEntropy_ge_minEntropy_sub`) with `|Bool × Bool| = 4 = 2^2`.
  have hcard4 : (Fintype.card (Bool × Bool) : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hM_avg := avgMinEntropy_ge_minEntropy_sub (μ.map fun ω ↦ (bobPair P ω, targetM ω)) hcard4
  have hX_avg := avgMinEntropy_ge_minEntropy_sub (μ.map fun ω ↦ (bobPair P ω, sampleX ω)) hcard4
  have hM_snd : (μ.map fun ω ↦ (bobPair P ω, targetM ω)).map Prod.snd = μ.map targetM := by
    rw [PMF.map_comp]; rfl
  have hX_snd : (μ.map fun ω ↦ (bobPair P ω, sampleX ω)).map Prod.snd = μ.map sampleX := by
    rw [PMF.map_comp]; rfl
  rw [hM_snd, hM_eq] at hM_avg
  rw [hX_snd] at hX_avg
  have hX_min : minEntropy (μ.map sampleX) = (n : ℝ) :=
    prop_Tl2 hℓ_pos hℓ_lt hS hG P hbeta1 z hz
  linarith [hM_avg.1, hM_avg.2, hX_avg.1, hX_avg.2, hmin_M_raw, hX_min]


end Process

end Papers.arxiv_2509_02730
