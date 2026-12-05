module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.ZeroXorBasic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized 0-XOR Hardness and Dynamic Lower Bound (`arxiv-2510.17717`, Section 5.2.4)

Formalizes the inductive prefix-probability bound `lem_min_main` (`lem:min_main`,
`main.tex:1617-1648`), the quantitative one-way discrepancy bound `oneWayDiscBound_zeroXorEpoch_le`,
the main hardness theorem `thm_min_main` (`thm:min_main`, `main.tex:1356-1358, 1652-1720`), and the
resulting dynamic cell-probe lower bound `cor_zero_xor_lower_bound`.

## Main results

* `Papers.arxiv_2510_17717.lem_min_main` (`lem:min_main`): inductive prefix-probability
  concentration across all `D` columns via unconditional full-column hypercontractivity.
* `Papers.arxiv_2510_17717.oneWayDiscBound_zeroXorEpoch_le`: explicit single-epoch one-way
  discrepancy bound combining `lem_good_MB` and `lem_min_main`.
* `Papers.arxiv_2510_17717.thm_min_main` (`thm:min_main`): `IsHardAtEpoch zeroXorGMP`.
* `Papers.arxiv_2510_17717.cor_zero_xor_lower_bound`: dynamic cell-probe lower bound for
  `zeroXorGMP`.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset MeasureTheory
open scoped BigOperators ENNReal

/-! ### Inductive Prefix Concentration (`lem:min_main`, `main.tex:1617-1648`) -/

/-- Prefix event `O_k(ς, T)`: the first `k` columns (`0 ≤ j < k`) all satisfy 0-XOR parity. -/
@[expose] def zeroXorPrefixEvent {D R M : ℕ} (k : ℕ) (hk : k ≤ D)
    (ς : ZeroXorQuery D R M) (T : ZeroXorTable D R M) : Prop :=
  ∀ j : Fin k, zeroXorColParity (ς ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
    (T ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = true

/-- Probability `Pr_{T ~ μ}[O_k(ς, T)]` of the `k`-column prefix event. -/
@[expose] noncomputable def zeroXorPrefixProb {D R M : ℕ} (μ : PMF (ZeroXorTable D R M))
    (k : ℕ) (hk : k ≤ D) (ς : ZeroXorQuery D R M) : ℝ :=
  (μ.toOuterMeasure {T | zeroXorPrefixEvent k hk ς T}).toReal

/-- Good prefix predicate for `lem_min_main`: every column `j < k` has positive prefix probability
and conditional 0-XOR bias strictly below `ε`. -/
private def ZeroXorGoodPrefix {D R M : ℕ} (μ : PMF (ZeroXorTable D R M)) (ε : ℝ)
    (k : ℕ) (hk : k ≤ D) (ς : ZeroXorQuery D R M) : Prop :=
  ∀ j : Fin k,
    let hj : j.1 ≤ D := le_of_lt (lt_of_lt_of_le j.2 hk)
    let hj1 : j.1 + 1 ≤ D := lt_of_lt_of_le j.2 hk
    0 < zeroXorPrefixProb μ j.1 hj ς ∧
    |2 * (zeroXorPrefixProb μ (j.1 + 1) hj1 ς / zeroXorPrefixProb μ j.1 hj ς) - 1| < ε

private theorem zeroXorGoodPrefix_bounds {D R M : ℕ} (μ : PMF (ZeroXorTable D R M))
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∀ (k : ℕ) (hk : k ≤ D) (ς : ZeroXorQuery D R M),
      ZeroXorGoodPrefix μ ε k hk ς →
        ((1 - ε) / 2) ^ k ≤ zeroXorPrefixProb μ k hk ς ∧
        zeroXorPrefixProb μ k hk ς ≤ ((1 + ε) / 2) ^ k
  | 0, hk, ς, _ => by
      have huniv : {T : ZeroXorTable D R M | zeroXorPrefixEvent 0 hk ς T} = Set.univ := by
        ext T; simp [zeroXorPrefixEvent]
      have h1 : zeroXorPrefixProb μ 0 hk ς = 1 := by
        dsimp only [zeroXorPrefixProb]; rw [huniv, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
      rw [h1, pow_zero, pow_zero]; exact ⟨le_rfl, le_rfl⟩
  | k + 1, hk, ς, hG => by
      have hk_le : k ≤ D := Nat.le_of_succ_le hk
      have hGk : ZeroXorGoodPrefix μ ε k hk_le ς := fun j => hG ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      obtain ⟨hlb, hub⟩ := zeroXorGoodPrefix_bounds μ hε0 hε_half k hk_le ς hGk
      obtain ⟨hpk_pos, hstep⟩ := hG ⟨k, Nat.lt_succ_self k⟩
      have habs := abs_lt.mp hstep
      have hrat_lo : (1 - ε) / 2 ≤
          zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς := by linarith
      have hrat_hi : zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς ≤
          (1 + ε) / 2 := by linarith
      have hmul_lo := (le_div_iff₀ hpk_pos).mp hrat_lo
      have hmul_hi := (div_le_iff₀ hpk_pos).mp hrat_hi
      rw [pow_succ, pow_succ]
      exact ⟨(mul_le_mul_of_nonneg_right hlb (by linarith)).trans (by linarith),
        (by linarith : zeroXorPrefixProb μ (k + 1) hk ς ≤ _).trans
          (mul_le_mul_of_nonneg_right hub (by linarith))⟩

private def insertCol {D R M : ℕ} (dK : Fin D)
    (rest : {d : Fin D // d ≠ dK} → (Fin R → Fin M)) (σ : Fin R → Fin M) : ZeroXorQuery D R M :=
  fun d => if h : d = dK then σ else rest ⟨d, h⟩

private theorem sum_uniform_split {D R M : ℕ} [NeZero M] (dK : Fin D)
    (S : Finset (ZeroXorQuery D R M)) :
    ∑ ς ∈ S, ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal =
    ∑ rest : {d : Fin D // d ≠ dK} → (Fin R → Fin M),
      ((PMF.uniformOfFintype ({d : Fin D // d ≠ dK} → (Fin R → Fin M))) rest).toReal *
        ∑ σ : Fin R → Fin M,
          ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
            (if insertCol dK rest σ ∈ S then (1 : ℝ) else 0) := by
  let splitQ : ZeroXorQuery D R M ≃
      (({d : Fin D // d ≠ dK} → (Fin R → Fin M)) × (Fin R → Fin M)) :=
    { toFun := fun ς => (fun d => ς d.1, ς dK)
      invFun := fun p => insertCol dK p.1 p.2
      left_inv := fun ς => by
        funext d; dsimp only [insertCol]; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun p => by
        apply Prod.ext
        · funext d r; dsimp only [insertCol]; rw [dite_eq_right d.2]
        · funext r; dsimp only [insertCol]; rw [dite_eq_left rfl] }
  have hfilt :
      ∑ ς ∈ S, ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal =
      ∑ ς : ZeroXorQuery D R M,
        if ς ∈ S then ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext ς; simp
  rw [hfilt]
  have hrew := Fintype.sum_equiv splitQ
    (fun ς => if ς ∈ S then ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal else 0)
    (fun p =>
      ((PMF.uniformOfFintype ({d : Fin D // d ≠ dK} → (Fin R → Fin M))) p.1).toReal *
      (((PMF.uniformOfFintype (Fin R → Fin M)) p.2).toReal *
        (if insertCol dK p.1 p.2 ∈ S then (1 : ℝ) else 0)))
    (fun ς => by
      have hinj : insertCol dK (fun d : {d : Fin D // d ≠ dK} => ς d.1) (ς dK) = ς :=
        splitQ.left_inv ς
      simp only [splitQ, Equiv.coe_fn_mk, hinj, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      have hcard_eq : (Fintype.card (ZeroXorQuery D R M) : ℝ) =
          (Fintype.card ({d : Fin D // d ≠ dK} → (Fin R → Fin M)) : ℝ) *
            (Fintype.card (Fin R → Fin M) : ℝ) := by
        have hc := Fintype.card_congr splitQ
        rw [Fintype.card_prod] at hc
        exact_mod_cast hc
      rw [hcard_eq, mul_inv]
      split_ifs <;> ring)
  rw [hrew, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rest _ => ?_
  rw [Finset.mul_sum]

private theorem lem_min_main_step {D R M : ℕ} (hR : 0 < R) [NeZero M]
    (μ : PMF (ZeroXorTable D R M)) {L_col ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hcol : ∀ d : Fin D,
      (R * M : ℝ) -
        avgMinEntropy (μ.map fun T => (takePrefix d.1 d.2.le T, Function.uncurry (T d))) ≤
      L_col)
    (k : ℕ) (hk : k + 1 ≤ D) :
    let hk_le : k ≤ D := Nat.le_of_succ_le hk
    let L_eff := max (R : ℝ) (L_col + 2 * (D : ℝ))
    ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
      {ς | ZeroXorGoodPrefix μ ε k hk_le ς ∧
        ¬(0 < zeroXorPrefixProb μ k hk_le ς ∧
          |2 * (zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς) - 1| < ε)}).toReal
      ≤ (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by
  classical
  dsimp only
  have hk_le : k ≤ D := Nat.le_of_succ_le hk
  set L_eff : ℝ := max (R : ℝ) (L_col + 2 * (D : ℝ))
  have hR_le : (R : ℝ) ≤ L_eff := le_max_left _ _
  have hcol_le : L_col + 2 * (D : ℝ) ≤ L_eff := le_max_right _ _
  set η : ℝ := (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2
  have hη_nn : 0 ≤ η := by
    have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hLeff_nn : 0 ≤ L_eff := le_trans hRpos.le hR_le
    dsimp only [η]; positivity
  let dK : Fin D := ⟨k, hk⟩
  let badStep : Finset (ZeroXorQuery D R M) := Finset.univ.filter fun ς =>
    ZeroXorGoodPrefix μ ε k hk_le ς ∧
      ¬(0 < zeroXorPrefixProb μ k hk_le ς ∧
        |2 * (zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς) - 1| < ε)
  have hset_eq : {ς : ZeroXorQuery D R M | ZeroXorGoodPrefix μ ε k hk_le ς ∧
      ¬(0 < zeroXorPrefixProb μ k hk_le ς ∧
        |2 * (zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς) - 1| < ε)} =
      (badStep : Set _) := by ext ς; simp [badStep]
  rw [hset_eq, PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  rw [sum_uniform_split dK badStep]
  have hper_rest (rest : {d : Fin D // d ≠ dK} → (Fin R → Fin M)) :
      ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
        (if insertCol dK rest σ ∈ badStep then (1 : ℝ) else 0) ≤ η := by
    by_cases hex : ∃ σ₀ : Fin R → Fin M, insertCol dK rest σ₀ ∈ badStep
    · obtain ⟨σ₀, hσ₀⟩ := hex
      set ς₀ := insertCol dK rest σ₀
      have hGk₀ : ZeroXorGoodPrefix μ ε k hk_le ς₀ := (Finset.mem_filter.mp hσ₀).2.1
      have hpref_indep (σ : Fin R → Fin M) (T : ZeroXorTable D R M) :
          zeroXorPrefixEvent k hk_le (insertCol dK rest σ) T ↔
            zeroXorPrefixEvent k hk_le ς₀ T := by
        refine forall_congr' fun j => ?_
        have hne : (⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ : Fin D) ≠ dK := by
          intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.2 this
        have h1 : insertCol dK rest σ ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ =
            rest ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩, hne⟩ := by
          dsimp only [insertCol]; exact dite_eq_right hne
        have h2 : ς₀ ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ =
            rest ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩, hne⟩ := by
          dsimp only [ς₀, insertCol]; exact dite_eq_right hne
        rw [h1, h2]
      have hprob_indep (σ : Fin R → Fin M) :
          zeroXorPrefixProb μ k hk_le (insertCol dK rest σ) =
            zeroXorPrefixProb μ k hk_le ς₀ := by
        dsimp only [zeroXorPrefixProb]
        congr 2; ext T; exact hpref_indep σ T
      have hlb₀ := (zeroXorGoodPrefix_bounds μ hε0 hε_half k hk_le ς₀ hGk₀).1
      have h2k_le : (2 : ℝ) ^ (-(2 * (D : ℝ))) ≤ zeroXorPrefixProb μ k hk_le ς₀ := by
        have h14 : (1 / 4 : ℝ) ≤ (1 - ε) / 2 := by linarith
        calc (2 : ℝ) ^ (-(2 * (D : ℝ)))
            = ((2 : ℝ) ^ (-2 : ℝ)) ^ D := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
          _ = (1 / 4 : ℝ) ^ D := by norm_num
          _ ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
          _ ≤ ((1 - ε) / 2) ^ k := pow_le_pow_left₀ (by norm_num) h14 k
          _ ≤ zeroXorPrefixProb μ k hk_le ς₀ := hlb₀
      have hpk_pos : 0 < zeroXorPrefixProb μ k hk_le ς₀ :=
        lt_of_lt_of_le (by positivity) h2k_le
      let Ok : Set (Fin k → (Fin R → Fin M → Bool)) :=
        {pref | ∀ j : Fin k,
          zeroXorColParity (ς₀ ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩) (pref j) = true}
      set Jk := μ.map fun T => (takePrefix k hk_le T, T dK)
      have hOk_prob : ((Jk.map Prod.fst).toOuterMeasure Ok).toReal =
          zeroXorPrefixProb μ k hk_le ς₀ := by
        have hfst : Jk.map Prod.fst = μ.map (takePrefix k hk_le) := by
          dsimp only [Jk]; rw [PMF.map_comp]; rfl
        rw [hfst, PMF.toOuterMeasure_map_apply]
        rfl
      have hOk_supp : ∃ p ∈ Prod.fst ⁻¹' Ok, p ∈ Jk.support := by
        rw [← toOuterMeasure_toReal_pos_iff]
        have : (Jk.toOuterMeasure (Prod.fst ⁻¹' Ok)).toReal =
            ((Jk.map Prod.fst).toOuterMeasure Ok).toReal := by
          congr 1; exact (PMF.toOuterMeasure_map_apply Prod.fst Jk Ok).symm
        rwa [this, hOk_prob]
      set Jkf := Jk.filter (Prod.fst ⁻¹' Ok) hOk_supp
      have hdef_filt :
          (R * M : ℝ) - avgMinEntropy (Jkf.map (Prod.map id Function.uncurry)) ≤ L_eff := by
        set Jku := μ.map fun T => (takePrefix k hk_le T, Function.uncurry (T dK))
        have hmap_u : Jk.map (Prod.map id Function.uncurry) = Jku := by
          dsimp only [Jk, Jku]; rw [PMF.map_comp]; rfl
        have hOk_u : ∃ p ∈ Prod.fst ⁻¹' Ok, p ∈ Jku.support := by
          obtain ⟨p, hp1, hp2⟩ := hOk_supp
          exact ⟨Prod.map id Function.uncurry p, hp1, by
            rw [← hmap_u, PMF.support_map]; exact ⟨p, hp2, rfl⟩⟩
        have hfilt_eq : Jkf.map (Prod.map id Function.uncurry) =
            Jku.filter (Prod.fst ⁻¹' Ok) hOk_u := by
          ext ⟨pref, col⟩
          have hmeas : Jk.toOuterMeasure (Prod.fst ⁻¹' Ok) =
              Jku.toOuterMeasure (Prod.fst ⁻¹' Ok) := by
            symm
            rw [← hmap_u, PMF.toOuterMeasure_map_apply]
            rfl
          have hpair : Prod.map id Function.uncurry (pref, Function.curry col) = (pref, col) := by
            apply Prod.ext
            · rfl
            · exact Function.uncurry_curry col
          have huniq (q : (Fin k → Fin R → Fin M → Bool) × (Fin R → Fin M → Bool))
              (hq : q ≠ (pref, Function.curry col)) :
              (pref, col) ≠ Prod.map id Function.uncurry q := by
            intro h
            apply hq
            have h1 : pref = q.1 := congrArg Prod.fst h
            have h2 : col = Function.uncurry q.2 := congrArg Prod.snd h
            apply Prod.ext h1.symm
            rw [h2, Function.curry_uncurry]
          rw [PMF.map_apply, tsum_eq_single (pref, Function.curry col)]
          · rw [ite_eq_left hpair.symm, PMF.filter_apply, PMF.filter_apply,
              ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply, hmeas]
            have hJku : Jku (pref, col) = Jk (pref, Function.curry col) := by
              rw [← hmap_u, PMF.map_apply, tsum_eq_single (pref, Function.curry col)]
              · rw [ite_eq_left hpair.symm]
              · intro q hq; simp [huniq q hq]
            by_cases hmem : pref ∈ Ok
            · have hm1 : (pref, Function.curry col) ∈ Prod.fst ⁻¹' Ok := hmem
              have hm2 : (pref, col) ∈ Prod.fst ⁻¹' Ok := hmem
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hJku]
            · have hm1 : (pref, Function.curry col) ∉ Prod.fst ⁻¹' Ok := hmem
              have hm2 : (pref, col) ∉ Prod.fst ⁻¹' Ok := hmem
              rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
          · intro q hq; simp [huniq q hq]
        rw [hfilt_eq]
        have hge := avgMinEntropy_filter_fst_ge Jku Ok hOk_u
        have hOk_u_prob : ((Jku.map Prod.fst).toOuterMeasure Ok).toReal =
            zeroXorPrefixProb μ k hk_le ς₀ := by
          have hfst : Jku.map Prod.fst = μ.map (takePrefix k hk_le) := by
            dsimp only [Jku]; rw [PMF.map_comp]; rfl
          rw [hfst, PMF.toOuterMeasure_map_apply]
          rfl
        rw [hOk_u_prob] at hge
        have hlog_ge : -(2 * (D : ℝ)) ≤ Real.logb 2 (zeroXorPrefixProb μ k hk_le ς₀) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity) h2k_le
          rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
          exact h1
        have hcol_k := hcol dK
        linarith
      have hpos_eq (σ : Fin R → Fin M) :
          posProb zeroXorColParity (Jkf.map Prod.snd) σ =
            zeroXorPrefixProb μ (k + 1) hk (insertCol dK rest σ) /
              zeroXorPrefixProb μ k hk_le ς₀ := by
        rw [posProb_eq_sum, sum_map_mul]
        have hmeas_eq : (Jk.toOuterMeasure (Prod.fst ⁻¹' Ok)).toReal =
            zeroXorPrefixProb μ k hk_le ς₀ := by
          rw [← hOk_prob]
          congr 1
          exact (PMF.toOuterMeasure_map_apply Prod.fst Jk Ok).symm
        have hsum_num :
            ∑ p : (Fin k → Fin R → Fin M → Bool) × (Fin R → Fin M → Bool),
              (Jkf p).toReal * (if zeroXorColParity σ p.2 then (1 : ℝ) else 0) =
            (∑ p : (Fin k → Fin R → Fin M → Bool) × (Fin R → Fin M → Bool),
              (Jk p).toReal *
                (if p.1 ∈ Ok ∧ zeroXorColParity σ p.2 = true then (1 : ℝ) else 0)) /
              zeroXorPrefixProb μ k hk_le ς₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [filter_apply_toReal, hmeas_eq]
          by_cases hp1 : p.1 ∈ Ok <;> by_cases hp2 : zeroXorColParity σ p.2 = true <;>
            simp [hp1, hp2]
        rw [hsum_num]
        congr 1
        rw [sum_map_mul]
        dsimp only [zeroXorPrefixProb]
        have hfin_set : {T : ZeroXorTable D R M |
            zeroXorPrefixEvent (k + 1) hk (insertCol dK rest σ) T} =
          ((Finset.univ.filter fun T : ZeroXorTable D R M =>
            zeroXorPrefixEvent (k + 1) hk (insertCol dK rest σ) T) : Set _) := by
          ext T; simp
        rw [hfin_set, PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hiff : (takePrefix k hk_le T ∈ Ok ∧ zeroXorColParity σ (T dK) = true) ↔
            zeroXorPrefixEvent (k + 1) hk (insertCol dK rest σ) T := by
          constructor
          · rintro ⟨h1, h2⟩ j
            by_cases hjk : j.1 < k
            · have hne : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin D) ≠ dK := by
                intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt hjk this
              have hς : insertCol dK rest σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =
                  ς₀ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
                dsimp only [ς₀, insertCol]; rw [dite_eq_right hne, dite_eq_right hne]
              rw [hς]
              exact h1 ⟨j.1, hjk⟩
            · have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin D) = dK := by
                ext; dsimp only [dK]; omega
              rw [hjeq]
              have hς : insertCol dK rest σ dK = σ := by
                dsimp only [insertCol]; exact dite_eq_left rfl
              rw [hς]; exact h2
          · intro h
            refine ⟨fun j => ?_, ?_⟩
            · have hne : (⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ : Fin D) ≠ dK := by
                intro h'; have := congrArg Fin.val h'; exact Nat.ne_of_lt j.2 this
              have hς : ς₀ ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ =
                  insertCol dK rest σ ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ := by
                dsimp only [ς₀, insertCol]; rw [dite_eq_right hne, dite_eq_right hne]
              rw [hς]
              exact h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            · have hς : σ = insertCol dK rest σ dK := by
                dsimp only [insertCol]; rw [dite_eq_left rfl]
              rw [hς]
              exact h ⟨k, Nat.lt_succ_self k⟩
        by_cases h : zeroXorPrefixEvent (k + 1) hk (insertCol dK rest σ) T
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
        · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h, mul_zero]
      have hkkl_step := cor_kkl_applied hR Jkf hR_le hε0 hdef_filt
      have hle_kkl :
          ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
              (if insertCol dK rest σ ∈ badStep then (1 : ℝ) else 0) ≤
          ((PMF.uniformOfFintype (Fin R → Fin M)).toOuterMeasure
            {σ | ε ≤ |2 * posProb zeroXorColParity (Jkf.map Prod.snd) σ - 1|}).toReal := by
        let Bσ : Finset (Fin R → Fin M) := Finset.univ.filter fun σ =>
          ε ≤ |2 * posProb zeroXorColParity (Jkf.map Prod.snd) σ - 1|
        have hBset : {σ : Fin R → Fin M |
            ε ≤ |2 * posProb zeroXorColParity (Jkf.map Prod.snd) σ - 1|} =
            (Bσ : Set _) := by ext σ; simp [Bσ]
        rw [hBset, PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), Finset.sum_filter]
        refine Finset.sum_le_sum fun σ _ => ?_
        by_cases hmem : insertCol dK rest σ ∈ badStep
        · have hnot := (Finset.mem_filter.mp hmem).2.2
          rw [hprob_indep σ] at hnot
          have hge : ε ≤ |2 * posProb zeroXorColParity (Jkf.map Prod.snd) σ - 1| := by
            rw [hpos_eq σ]
            by_contra hlt
            push Not at hlt
            exact hnot ⟨hpk_pos, hlt⟩
          rw [ite_eq_left hmem, mul_one, ite_eq_left hge]
        · rw [ite_eq_right hmem, mul_zero]
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      exact hle_kkl.trans hkkl_step
    · push Not at hex
      have hzero : ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
            (if insertCol dK rest σ ∈ badStep then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [ite_eq_right (hex σ), mul_zero]
      rw [hzero]; exact hη_nn
  calc ∑ rest : {d : Fin D // d ≠ dK} → (Fin R → Fin M),
        ((PMF.uniformOfFintype ({d : Fin D // d ≠ dK} → (Fin R → Fin M))) rest).toReal *
          ∑ σ : Fin R → Fin M, ((PMF.uniformOfFintype (Fin R → Fin M)) σ).toReal *
            (if insertCol dK rest σ ∈ badStep then (1 : ℝ) else 0)
      ≤ ∑ rest : {d : Fin D // d ≠ dK} → (Fin R → Fin M),
          ((PMF.uniformOfFintype ({d : Fin D // d ≠ dK} → (Fin R → Fin M))) rest).toReal * η :=
        Finset.sum_le_sum fun rest _ =>
          mul_le_mul_of_nonneg_left (hper_rest rest) ENNReal.toReal_nonneg
    _ = η := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- **Lemma (`lem:min_main`, `main.tex:1617-1648`)**: if every column `d : Fin D` of `μ` has
conditional average min-entropy deficit `(R M) - H̃_∞(T_d | T_{<d}) ≤ L_col`, then for any
`ε ∈ (0, 1 / 2]` and `L_eff = max R (L_col + 2 D)`, with probability at least
`1 - D · (4 L_eff / (R M)) ^ R / ε²` over uniform independent column queries `ς`,
`Pr_{T ~ μ}[O_D(ς, T)] ∈ [((1 - ε)/2)^D, ((1 + ε)/2)^D]`. -/
theorem lem_min_main {D R M : ℕ} (hR : 0 < R) [NeZero M]
    (μ : PMF (ZeroXorTable D R M)) {L_col ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hcol : ∀ d : Fin D,
      (R * M : ℝ) -
        avgMinEntropy (μ.map fun T => (takePrefix d.1 d.2.le T, Function.uncurry (T d))) ≤
      L_col) :
    let L_eff := max (R : ℝ) (L_col + 2 * (D : ℝ))
    ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
      {ς | ¬(((1 - ε) / 2) ^ D ≤ posProb zeroXorEpoch μ ς ∧
              posProb zeroXorEpoch μ ς ≤ ((1 + ε) / 2) ^ D)}).toReal ≤
      (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by
  classical
  dsimp only
  set L_eff : ℝ := max (R : ℝ) (L_col + 2 * (D : ℝ))
  set η : ℝ := (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2
  have hbad_prob : ∀ (k : ℕ) (hk : k ≤ D),
      ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
        {ς | ¬ZeroXorGoodPrefix μ ε k hk ς}).toReal ≤ (k : ℝ) * η := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : {ς : ZeroXorQuery D R M | ¬ZeroXorGoodPrefix μ ε 0 hk ς} = ∅ := by
        ext ς; simp [ZeroXorGoodPrefix]
      simp [hemp]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ D := Nat.le_of_succ_le hk
      let badK : Finset (ZeroXorQuery D R M) :=
        Finset.univ.filter fun ς => ¬ZeroXorGoodPrefix μ ε k hk_le ς
      let badStep : Finset (ZeroXorQuery D R M) := Finset.univ.filter fun ς =>
        ZeroXorGoodPrefix μ ε k hk_le ς ∧
          ¬(0 < zeroXorPrefixProb μ k hk_le ς ∧
            |2 * (zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς) - 1| < ε)
      have hsub_union : {ς : ZeroXorQuery D R M | ¬ZeroXorGoodPrefix μ ε (k + 1) hk ς} ⊆
          ((badK ∪ badStep : Finset (ZeroXorQuery D R M)) : Set (ZeroXorQuery D R M)) := by
        intro ς hnot
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, badK, badStep]
        by_cases hGk : ZeroXorGoodPrefix μ ε k hk_le ς
        · right
          refine ⟨hGk, ?_⟩
          intro hlast
          apply hnot
          intro j
          by_cases hjk : j.1 < k
          · exact hGk ⟨j.1, hjk⟩
          · have hjeq : j.1 = k := by omega
            have hje : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
            subst hje
            exact hlast
        · left; exact hGk
      have hbadK_eq :
          ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure (badK : Set _)).toReal =
            ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
              {ς | ¬ZeroXorGoodPrefix μ ε k hk_le ς}).toReal := by
        congr 2; ext ς; simp [badK]
      have hbadStep_eq :
          ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure (badStep : Set _)).toReal =
            ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
              {ς | ZeroXorGoodPrefix μ ε k hk_le ς ∧
                ¬(0 < zeroXorPrefixProb μ k hk_le ς ∧
                  |2 * (zeroXorPrefixProb μ (k + 1) hk ς / zeroXorPrefixProb μ k hk_le ς) - 1| <
                    ε)}).toReal := by
        congr 2; ext ς; simp [badStep]
      have hbadStep_le :
          ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure (badStep : Set _)).toReal ≤
            η := hbadStep_eq ▸ lem_min_main_step hR μ hε0 hε_half hcol k hk
      have hfin_u :
          (PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
            ((badK ∪ badStep : Finset (ZeroXorQuery D R M)) : Set _) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          calc _ ≤ (PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure Set.univ :=
                OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe])
      calc ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
              {ς | ¬ZeroXorGoodPrefix μ ε (k + 1) hk ς}).toReal
          ≤ ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
              ((badK ∪ badStep : Finset (ZeroXorQuery D R M)) : Set _)).toReal :=
            ENNReal.toReal_mono hfin_u (OuterMeasure.mono _ hsub_union)
        _ = ∑ ς ∈ badK ∪ badStep, ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal := by
            rw [PMF.toOuterMeasure_apply_finset,
              ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        _ ≤ (∑ ς ∈ badK, ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal) +
              ∑ ς ∈ badStep, ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal := by
            have hun := Finset.sum_union_inter (s₁ := badK) (s₂ := badStep)
              (f := fun ς => ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal)
            have hinter_nn : 0 ≤ ∑ ς ∈ badK ∩ badStep,
                ((PMF.uniformOfFintype (ZeroXorQuery D R M)) ς).toReal :=
              Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            linarith
        _ = ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure (badK : Set _)).toReal +
              ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
                (badStep : Set _)).toReal := by
            rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
              ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
              ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        _ ≤ (k : ℝ) * η + η := add_le_add (hbadK_eq ▸ ih hk_le) hbadStep_le
        _ = ((k + 1 : ℕ) : ℝ) * η := by push_cast; ring
  have hprobD_eq (ς : ZeroXorQuery D R M) :
      zeroXorPrefixProb μ D le_rfl ς = posProb zeroXorEpoch μ ς := by
    dsimp only [zeroXorPrefixProb]
    rw [posProb_eq_sum]
    have hset : {T : ZeroXorTable D R M | zeroXorPrefixEvent D le_rfl ς T} =
        ((Finset.univ.filter fun T : ZeroXorTable D R M => zeroXorEpoch ς T = true) : Set _) := by
      ext T; simp [zeroXorPrefixEvent, zeroXorEpoch_eq_true_iff]
    rw [hset, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
  have hsubD : {ς : ZeroXorQuery D R M |
      ¬(((1 - ε) / 2) ^ D ≤ posProb zeroXorEpoch μ ς ∧
        posProb zeroXorEpoch μ ς ≤ ((1 + ε) / 2) ^ D)} ⊆
      {ς | ¬ZeroXorGoodPrefix μ ε D le_rfl ς} := by
    intro ς hnot hG
    apply hnot
    rw [← hprobD_eq ς]
    exact zeroXorGoodPrefix_bounds μ hε0 hε_half D le_rfl ς hG
  have hfinD : (PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
      {ς | ¬ZeroXorGoodPrefix μ ε D le_rfl ς} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc _ ≤ (PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure Set.univ :=
            OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe])
  calc ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure _).toReal
      ≤ ((PMF.uniformOfFintype (ZeroXorQuery D R M)).toOuterMeasure
          {ς | ¬ZeroXorGoodPrefix μ ε D le_rfl ς}).toReal :=
        ENNReal.toReal_mono hfinD (OuterMeasure.mono _ hsubD)
    _ ≤ (D : ℝ) * η := hbad_prob D le_rfl
    _ = (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by dsimp only [η]; ring

/-! ### Single-Epoch Discrepancy, `thm:min_main`, and Dynamic Lower Bound -/

private theorem two_le_pow_add_pow_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ D : ℕ, (2 : ℝ) ≤ (1 + ε) ^ D + (1 - ε) ^ D
  | 0 => by norm_num
  | D + 1 => by
    have ih := two_le_pow_add_pow_sub hε0 hε1 D
    have hle : (1 - ε) ^ D ≤ (1 + ε) ^ D := pow_le_pow_left₀ (by linarith) (by linarith) D
    have hexp : (1 + ε) ^ (D + 1) + (1 - ε) ^ (D + 1) =
        ((1 + ε) ^ D + (1 - ε) ^ D) + ε * ((1 + ε) ^ D - (1 - ε) ^ D) := by
      rw [pow_succ, pow_succ]; ring
    rw [hexp]
    have hnn : 0 ≤ ε * ((1 + ε) ^ D - (1 - ε) ^ D) := mul_nonneg hε0 (by linarith)
    linarith

/-- Quantitative single-epoch one-way discrepancy upper bound for `zeroXorEpoch`:
combines `lem_good_MB` + `lem_min_main` + `normalizedRow_zeroXorEpoch_sum` without needing `ℬ`. -/
theorem oneWayDiscBound_zeroXorEpoch_le {D R M C : ℕ} (hD : 1 ≤ D) (hR : 0 < R) [NeZero M]
    {Δ ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let L_eff := max (R : ℝ) ((C : ℝ) + Δ + 2 * (D : ℝ))
    oneWayDiscBound
        (normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D R M)))
        (PMF.uniformOfFintype (ZeroXorQuery D R M))
        (PMF.uniformOfFintype (ZeroXorTable D R M)) C ≤
      (D : ℝ) * (2 : ℝ) ^ (-Δ) +
      (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 +
      (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) := by
  classical
  dsimp only
  set μQ := PMF.uniformOfFintype (ZeroXorQuery D R M)
  set μT := PMF.uniformOfFintype (ZeroXorTable D R M)
  set Ψ := normalizedRow zeroXorEpoch μT
  set L_eff : ℝ := max (R : ℝ) ((C : ℝ) + Δ + 2 * (D : ℝ))
  set B_err : ℝ := (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 +
    (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1)
  have h1p_pos : 0 < 1 - (2 : ℝ) ^ (-(D : ℝ)) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hle : (2 : ℝ) ^ (-(D : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : -(D : ℝ) ≤ -1)).trans_eq (by norm_num)
    linarith
  have hB_nn : 0 ≤ B_err := by
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ D := one_le_pow₀ (by linarith)
    have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hLeff_nn : 0 ≤ L_eff := le_trans hRpos.le (le_max_left _ _)
    have hterm1 : 0 ≤ (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by positivity
    have hterm2 : 0 ≤ (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) :=
      mul_nonneg (div_nonneg (by positivity) h1p_pos.le) (by linarith)
    dsimp only [B_err]; linarith
  have hciSup : oneWayDiscBound Ψ μQ μT C ≤ (D : ℝ) * (2 : ℝ) ^ (-Δ) + B_err := by
    rw [oneWayDiscBound_eq_iSup]
    refine ciSup_le fun msg => ?_
    set J := μT.map fun T => (msg T, T)
    let badM : Finset (Fin (2 ^ C)) := Finset.univ.filter fun m =>
      ∃ d : Fin D,
        avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
          Real.logb 2 (Fintype.card (Fin R → Fin M → Bool) : ℝ) - ((C : ℝ) + Δ)
    have hbadM_le : ∑ m ∈ badM, ((μT.map msg) m).toReal ≤ (D : ℝ) * (2 : ℝ) ^ (-Δ) := by
      have hgm := lem_good_MB (D := D) (β := Fin R → Fin M → Bool) msg (lam := (C : ℝ)) (Δ := Δ)
        (by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast])
      dsimp only at hgm
      have hset : {m : Fin (2 ^ C) | ∃ d : Fin D,
          avgMinEntropy ((conditionalSnd J m).map fun T => (takePrefix d.1 d.2.le T, T d)) <
            Real.logb 2 (Fintype.card (Fin R → Fin M → Bool) : ℝ) - ((C : ℝ) + Δ)} =
          (badM : Set _) := by ext m; simp [badM]
      rw [hset, PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hgm
      exact hgm
    have hgoodM_le (m : Fin (2 ^ C)) (hm : m ∉ badM) :
        oneWayDiscDist Ψ μQ (conditionalSnd J m) ≤ B_err := by
      set ν := conditionalSnd J m
      have hcol_m : ∀ d : Fin D,
          (R * M : ℝ) -
            avgMinEntropy (ν.map fun T => (takePrefix d.1 d.2.le T, Function.uncurry (T d))) ≤
          (C : ℝ) + Δ := by
        intro d
        have hnot := (Finset.mem_filter.not.mp hm)
        have hge : Real.logb 2 (Fintype.card (Fin R → Fin M → Bool) : ℝ) - ((C : ℝ) + Δ) ≤
            avgMinEntropy (ν.map fun T => (takePrefix d.1 d.2.le T, T d)) := by
          by_contra hlt
          push Not at hlt
          exact hnot ⟨Finset.mem_univ m, d, hlt⟩
        have hcard_col : Real.logb 2 (Fintype.card (Fin R → Fin M → Bool) : ℝ) = (R * M : ℝ) := by
          have hc : (Fintype.card (Fin R → Fin M → Bool) : ℝ) = (2 : ℝ) ^ (R * M) := by
            simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
          rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
        have heq_unc :
            avgMinEntropy (ν.map fun T => (takePrefix d.1 d.2.le T, Function.uncurry (T d))) =
              avgMinEntropy (ν.map fun T => (takePrefix d.1 d.2.le T, T d)) := by
          set J₁ := ν.map fun T => (takePrefix d.1 d.2.le T, T d)
          set J₂ := ν.map fun T => (takePrefix d.1 d.2.le T, Function.uncurry (T d))
          let eu : (Fin R → Fin M → Bool) ≃ (Fin R × Fin M → Bool) := (Equiv.curry _ _ _).symm
          have hJ₂ : J₂ = J₁.map (Prod.map id eu) := by
            dsimp only [J₁, J₂]; rw [PMF.map_comp]; rfl
          have hfst : J₂.map Prod.fst = J₁.map Prod.fst := by rw [hJ₂, PMF.map_comp]; rfl
          have hcond (p : Fin d.1 → Fin R → Fin M → Bool) (hp : p ∈ (J₁.map Prod.fst).support) :
              conditionalSnd J₂ p = (conditionalSnd J₁ p).map eu := by
            have hP : (ν.map (takePrefix d.1 d.2.le)) p ≠ 0 := by
              have : J₁.map Prod.fst = ν.map (takePrefix d.1 d.2.le) := by
                dsimp only [J₁]; rw [PMF.map_comp]; rfl
              rwa [← this]
            dsimp only [J₁, J₂]
            rw [← conditionalSnd_map_prodMk_map ν _ (fun T => T d) hP,
              ← conditionalSnd_map_prodMk_map ν _ (fun T => Function.uncurry (T d)) hP,
              PMF.map_comp]
            rfl
          have hmin_eu (q : PMF (Fin R → Fin M → Bool)) : minEntropy (q.map eu) = minEntropy q := by
            refine le_antisymm ?_ ?_
            · rw [le_minEntropy_iff]
              intro x
              have heq : (q.map eu) (eu x) = q x := by
                rw [PMF.map_apply, tsum_eq_single x]
                · simp
                · intro x' hx'
                  have : eu x ≠ eu x' := fun h => hx' (eu.injective h).symm
                  simp [this]
              rw [← heq]
              exact toReal_apply_le_rpow_neg_minEntropy (q.map eu) (eu x)
            · rw [le_minEntropy_iff]
              intro y
              have heq : (q.map eu) y = q (eu.symm y) := by
                rw [PMF.map_apply, tsum_eq_single (eu.symm y)]
                · simp
                · intro x hx
                  have : y ≠ eu x := fun h => hx (by rw [h, eu.symm_apply_apply])
                  simp [this]
              rw [heq]
              exact toReal_apply_le_rpow_neg_minEntropy q (eu.symm y)
          rw [avgMinEntropy_eq_neg_logb, avgMinEntropy_eq_neg_logb]
          congr 2
          rw [avgGuessProb_eq_sum, avgGuessProb_eq_sum, hfst]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ∈ (J₁.map Prod.fst).support
          · rw [hcond p hp, hmin_eu]
          · rw [((J₁.map Prod.fst).apply_eq_zero_iff p).mpr hp, ENNReal.toReal_zero, zero_mul,
              zero_mul]
        rw [heq_unc]
        rw [hcard_col] at hge
        linarith
      have hlm := lem_min_main hR ν hε0 hε_half hcol_m
      let badQ : Finset (ZeroXorQuery D R M) := Finset.univ.filter fun ς =>
        ¬(((1 - ε) / 2) ^ D ≤ posProb zeroXorEpoch ν ς ∧
          posProb zeroXorEpoch ν ς ≤ ((1 + ε) / 2) ^ D)
      have hbadQ_le : ∑ ς ∈ badQ, (μQ ς).toReal ≤
          (D : ℝ) * (4 * L_eff / ((R : ℝ) * (M : ℝ))) ^ R / ε ^ 2 := by
        have hset : {ς : ZeroXorQuery D R M |
            ¬(((1 - ε) / 2) ^ D ≤ posProb zeroXorEpoch ν ς ∧
              posProb zeroXorEpoch ν ς ≤ ((1 + ε) / 2) ^ D)} = (badQ : Set _) := by
          ext ς; simp [badQ]
        dsimp only at hlm
        rw [hset, PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hlm
        exact hlm
      have hdisc_pt (ς : ZeroXorQuery D R M) :
          |∑ T, (ν T).toReal * Ψ ς T| ≤
            if ς ∈ badQ then (1 : ℝ)
            else (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) := by
        by_cases hς : ς ∈ badQ
        · rw [ite_eq_left hς]
          calc |∑ T, (ν T).toReal * Ψ ς T|
              ≤ ∑ T, |(ν T).toReal * Ψ ς T| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ T, (ν T).toReal * 1 := by
                refine Finset.sum_le_sum fun T _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (abs_normalizedRow_le_one _ _ _ _)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [sum_toReal]
        · rw [ite_eq_right hς]
          have hgood : ((1 - ε) / 2) ^ D ≤ posProb zeroXorEpoch ν ς ∧
              posProb zeroXorEpoch ν ς ≤ ((1 + ε) / 2) ^ D := by
            by_contra hnot
            exact hς (Finset.mem_filter.mpr ⟨Finset.mem_univ ς, hnot⟩)
          rw [normalizedRow_zeroXorEpoch_sum hD hR ς ν, abs_mul,
            abs_of_nonneg (div_nonneg zero_le_one h1p_pos.le)]
          have h2pow : (1 / 2 : ℝ) ^ D = (2 : ℝ) ^ (-(D : ℝ)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have hlo : (2 : ℝ) ^ (-(D : ℝ)) * (1 - ε) ^ D ≤ posProb zeroXorEpoch ν ς := by
            have : ((1 - ε) / 2) ^ D = (2 : ℝ) ^ (-(D : ℝ)) * (1 - ε) ^ D := by
              rw [div_eq_mul_inv, mul_pow, ← one_div, h2pow]; ring
            linarith [hgood.1]
          have hhi : posProb zeroXorEpoch ν ς ≤ (2 : ℝ) ^ (-(D : ℝ)) * (1 + ε) ^ D := by
            have : ((1 + ε) / 2) ^ D = (2 : ℝ) ^ (-(D : ℝ)) * (1 + ε) ^ D := by
              rw [div_eq_mul_inv, mul_pow, ← one_div, h2pow]; ring
            linarith [hgood.2]
          have hsym := two_le_pow_add_pow_sub hε0.le (by linarith) D
          have habs_diff : |posProb zeroXorEpoch ν ς - (2 : ℝ) ^ (-(D : ℝ))| ≤
              (2 : ℝ) ^ (-(D : ℝ)) * ((1 + ε) ^ D - 1) := by
            rw [abs_le]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(D : ℝ)) := by positivity
            constructor
            · have : (2 : ℝ) ^ (-(D : ℝ)) * (1 - (1 - ε) ^ D) ≤
                  (2 : ℝ) ^ (-(D : ℝ)) * ((1 + ε) ^ D - 1) :=
                mul_le_mul_of_nonneg_left (by linarith) h2pos.le
              linarith
            · linarith
          calc 1 / (1 - (2 : ℝ) ^ (-(D : ℝ))) * |posProb zeroXorEpoch ν ς - (2 : ℝ) ^ (-(D : ℝ))|
              ≤ 1 / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((2 : ℝ) ^ (-(D : ℝ)) * ((1 + ε) ^ D - 1)) :=
                mul_le_mul_of_nonneg_left habs_diff (div_nonneg zero_le_one h1p_pos.le)
            _ = (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) := by ring
      have hbadQ_ind : ∑ ς ∈ badQ, (μQ ς).toReal =
          ∑ ς : ZeroXorQuery D R M, if ς ∈ badQ then (μQ ς).toReal else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext ς; simp
      rw [oneWayDiscDist_eq_sum]
      calc ∑ ς, (μQ ς).toReal * |∑ T, (ν T).toReal * Ψ ς T|
          ≤ ∑ ς, (μQ ς).toReal *
              (if ς ∈ badQ then (1 : ℝ)
               else (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1)) :=
            Finset.sum_le_sum fun ς _ => mul_le_mul_of_nonneg_left (hdisc_pt ς)
              ENNReal.toReal_nonneg
        _ ≤ (∑ ς ∈ badQ, (μQ ς).toReal) +
              (∑ ς, (μQ ς).toReal) *
                ((2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1)) := by
            rw [hbadQ_ind, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun ς _ => ?_
            have h2nn : 0 ≤ (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) *
                ((1 + ε) ^ D - 1) :=
              mul_nonneg (div_nonneg (by positivity) h1p_pos.le)
                (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε) (n := D)])
            by_cases hς : ς ∈ badQ
            · rw [ite_eq_left hς, ite_eq_left hς, mul_one]
              linarith [mul_nonneg (ENNReal.toReal_nonneg (a := μQ ς)) h2nn]
            · rw [ite_eq_right hς, ite_eq_right hς, zero_add]
        _ ≤ B_err := by
            rw [sum_toReal, one_mul]
            dsimp only [B_err]; linarith
    have hdisc_le_one (m : Fin (2 ^ C)) :
        oneWayDiscDist Ψ μQ (conditionalSnd J m) ≤ 1 := by
      rw [oneWayDiscDist_eq_sum]
      calc ∑ ς, (μQ ς).toReal * |∑ T, (conditionalSnd J m T).toReal * Ψ ς T|
          ≤ ∑ ς, (μQ ς).toReal * 1 := by
            refine Finset.sum_le_sum fun ς _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc |∑ T, (conditionalSnd J m T).toReal * Ψ ς T|
                ≤ ∑ T, |(conditionalSnd J m T).toReal * Ψ ς T| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ T, (conditionalSnd J m T).toReal * 1 := by
                  refine Finset.sum_le_sum fun T _ => ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact mul_le_mul_of_nonneg_left (abs_normalizedRow_le_one _ _ _ _)
                    ENNReal.toReal_nonneg
              _ = 1 := by simp [sum_toReal]
        _ = 1 := by simp [sum_toReal]
    have hbadM_ind : ∑ m ∈ badM, ((μT.map msg) m).toReal =
        ∑ m : Fin (2 ^ C), if m ∈ badM then ((μT.map msg) m).toReal else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext m; simp
    rw [oneWayProtocolAdv_eq_sum_disc]
    calc ∑ m : Fin (2 ^ C), ((μT.map msg) m).toReal *
            oneWayDiscDist Ψ μQ (conditionalSnd J m)
        ≤ ∑ m : Fin (2 ^ C), ((μT.map msg) m).toReal *
            (if m ∈ badM then (1 : ℝ) else B_err) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hm
          · exact hdisc_le_one m
          · exact hgoodM_le m hm
      _ ≤ (∑ m ∈ badM, ((μT.map msg) m).toReal) +
            (∑ m : Fin (2 ^ C), ((μT.map msg) m).toReal) * B_err := by
          rw [hbadM_ind, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm : m ∈ badM
          · rw [ite_eq_left hm, ite_eq_left hm, mul_one]
            linarith [mul_nonneg (ENNReal.toReal_nonneg (a := (μT.map msg) m)) hB_nn]
          · rw [ite_eq_right hm, ite_eq_right hm, zero_add]
      _ ≤ (D : ℝ) * (2 : ℝ) ^ (-Δ) + B_err := by
          rw [sum_toReal, one_mul]; linarith
  calc oneWayDiscBound Ψ μQ μT C ≤ (D : ℝ) * (2 : ℝ) ^ (-Δ) + B_err := hciSup
    _ = _ := by dsimp only [B_err]; ring

/-- **Theorem (`thm:min_main`, `main.tex:1356-1358, 1652-1720`)**:
For independent uniform 0-XOR queries `ς_j` and uniform i.i.d. bits `T_j`, the multi-epoch
Generalized 0-XOR function `zeroXorGMP` satisfies `IsHardAtEpoch` at every active epoch `i` with
`g_i = 1 - ℓ · 2 ^ (-D)` (hence `≥ 1 / 2` whenever `2 * ℓ ≤ 2 ^ D`), `β = 2 ^ (-D)`, and
quantitative discrepancy bound `δ_err`. -/
theorem thm_min_main {ℓ D : ℕ} (R M : Fin ℓ → ℕ) (active : Fin ℓ → Bool)
    (hD : 1 ≤ D) (hR : ∀ j, 0 < R j) [∀ j, NeZero (M j)]
    (i : Fin ℓ) (hact : active i = true)
    (C : ℕ) {g_i δ_err Δ ε : ℝ}
    (hg_le : g_i ≤ 1 - (ℓ : ℝ) * (2 : ℝ) ^ (-(D : ℝ)))
    (hδ0 : 0 ≤ δ_err) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hdisc_bd :
      let L_eff := max (R i : ℝ) ((C : ℝ) + Δ + 2 * (D : ℝ))
      (D : ℝ) * (2 : ℝ) ^ (-Δ) +
      (D : ℝ) * (4 * L_eff / ((R i : ℝ) * (M i : ℝ))) ^ (R i) / ε ^ 2 +
      (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) ≤ δ_err) :
    let epochSize : Fin ℓ → ℕ := fun j => D * R j * M j
    let μSEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
      fun j => zeroXorQueryPMF D (R j) (M j)
    let μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
      fun _ => PMF.uniformOfFintype _
    IsHardAtEpoch (zeroXorGMP D R M active) i (μSEp i) (μTEp i)
      (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i) g_i ((2 : ℝ) ^ (-(D : ℝ))) δ_err C := by
  classical
  dsimp only
  let epochSize : Fin ℓ → ℕ := fun j => D * R j * M j
  let μSEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
    fun j => zeroXorQueryPMF D (R j) (M j)
  let μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
    fun j => PMF.uniformOfFintype _
  set β : ℝ := (2 : ℝ) ^ (-(D : ℝ))
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ_half : β ≤ 1 / 2 := by
    dsimp only [β]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -(D : ℝ) ≤ -1)).trans_eq (by norm_num)
  let quiet (sO tO : OtherEpochs epochSize 1 i) : Prop :=
    ∀ j : {j : Fin ℓ // j ≠ i}, active j.1 = true → zeroXorOfBits (sO j) (tO j) = false
  have hquiet_good (sO tO : OtherEpochs epochSize 1 i) (hq : quiet sO tO) :
      IsGoodSlice (zeroXorGMP D R M active) i (μSEp i) (μTEp i) β δ_err C sO tO := by
    have hslice_eq : epochSlice (zeroXorGMP D R M active) i sO tO = zeroXorOfBits := by
      funext si ti
      rw [epochSlice_apply, zeroXorGMP_apply]
      by_cases hval : zeroXorOfBits si ti = true
      · rw [hval, decide_eq_true_iff]
        refine ⟨i, hact, ?_⟩
        simpa [mergeEpoch_self] using hval
      · have hvf : zeroXorOfBits si ti = false := Bool.eq_false_iff.mpr hval
        rw [hvf, decide_eq_false_iff_not]
        rintro ⟨j, hjact, hjtrue⟩
        by_cases hji : j = i
        · subst hji; simp [mergeEpoch_self, hvf] at hjtrue
        · have hqf := hq ⟨j, hji⟩ hjact
          simp [mergeEpoch_ne hji, hqf] at hjtrue
    rw [isGoodSlice_iff, hslice_eq]
    constructor
    · have hzero : ((μSEp i).toOuterMeasure
          {si | (1 - β) / (1 + β) < |meanSign zeroXorOfBits (μTEp i) si|}).toReal = 0 := by
        have hsub : {si | (1 - β) / (1 + β) < |meanSign zeroXorOfBits (μTEp i) si|} ⊆
            ((μSEp i).support)ᶜ := by
          intro si hlt hsupp
          change (1 - β) / (1 + β) < |meanSign zeroXorOfBits (μTEp i) si| at hlt
          dsimp only [μSEp] at hsupp
          rw [zeroXorQueryPMF_eq_map, PMF.support_map] at hsupp
          obtain ⟨ς, -, rfl⟩ := hsupp
          rw [meanSign_eq_two_mul_posProb_sub_one,
            posProb_zeroXorOfBits_encodeZeroXorQuery (hR i) ς] at hlt
          have habs : |2 * β - 1| = 1 - 2 * β := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [show (2 : ℝ) ^ (-(D : ℝ)) = β from rfl, habs] at hlt
          have h1β : 0 < 1 + β := by linarith
          have hle : 1 - 2 * β ≤ (1 - β) / (1 + β) := by
            rw [le_div_iff₀ h1β]; nlinarith
          linarith
        have h0 : (μSEp i).toOuterMeasure
            {si | (1 - β) / (1 + β) < |meanSign zeroXorOfBits (μTEp i) si|} = 0 := by
          refine le_antisymm ?_ bot_le
          calc _ ≤ (μSEp i).toOuterMeasure ((μSEp i).support)ᶜ := OuterMeasure.mono _ hsub
            _ = 0 := by
                rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
                intro si
                by_cases hs : si ∈ (μSEp i).support
                · simp [hs]
                · rw [Set.indicator_of_mem hs]
                  exact ((μSEp i).apply_eq_zero_iff si).mpr hs
        rw [h0, ENNReal.toReal_zero]
      linarith
    · have htransfer :
          oneWayDiscBound (normalizedRow zeroXorOfBits (μTEp i)) (μSEp i) (μTEp i) C ≤
          oneWayDiscBound
            (normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D (R i) (M i))))
            (PMF.uniformOfFintype (ZeroXorQuery D (R i) (M i)))
            (PMF.uniformOfFintype (ZeroXorTable D (R i) (M i))) C := by
        let eT := zeroXorTableEquiv D (R i) (M i)
        have : Nonempty (Fin (epochSize i) → (Fin 1 → Bool)) := ⟨fun _ _ => false⟩
        have : Nonempty (ZeroXorTable D (R i) (M i)) := ⟨fun _ _ _ => false⟩
        have hmapT : (μTEp i).map eT = PMF.uniformOfFintype (ZeroXorTable D (R i) (M i)) :=
          map_uniformOfFintype_equiv eT
        have hrow_eq (ς : ZeroXorQuery D (R i) (M i))
            (t : Fin (epochSize i) → (Fin 1 → Bool)) :
            normalizedRow zeroXorOfBits (μTEp i) (encodeZeroXorQuery ς) t =
              normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D (R i) (M i)))
                ς (eT t) := by
          rw [normalizedRow_eq_ite, normalizedRow_eq_ite]
          dsimp only
          rw [posProb_zeroXorOfBits_encodeZeroXorQuery (hR i) ς,
            posProb_zeroXorEpoch_uniform (hR i) ς, zeroXorOfBits_encodeZeroXorQuery]
        rw [oneWayDiscBound_eq_iSup]
        refine ciSup_le fun msg => ?_
        let msg' : ZeroXorTable D (R i) (M i) → Fin (2 ^ C) := fun T => msg (eT.symm T)
        have hadv_eq :
            oneWayProtocolAdv (normalizedRow zeroXorOfBits (μTEp i)) (μSEp i) (μTEp i) msg =
              oneWayProtocolAdv
                (normalizedRow zeroXorEpoch (PMF.uniformOfFintype (ZeroXorTable D (R i) (M i))))
                (PMF.uniformOfFintype (ZeroXorQuery D (R i) (M i)))
                (PMF.uniformOfFintype (ZeroXorTable D (R i) (M i))) msg' := by
          rw [oneWayProtocolAdv_eq_sum, oneWayProtocolAdv_eq_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [μSEp]
          rw [zeroXorQueryPMF_eq_map, sum_map_mul]
          refine Finset.sum_congr rfl fun ς _ => ?_
          congr 1
          congr 1
          refine Fintype.sum_equiv eT _ _ fun t => ?_
          have hmt : (μTEp i t).toReal =
              ((PMF.uniformOfFintype (ZeroXorTable D (R i) (M i))) (eT t)).toReal := by
            rw [← hmapT, PMF.map_apply, tsum_eq_single t]
            · simp
            · intro t' ht'
              have hne : eT t ≠ eT t' := fun h => ht' (eT.injective h).symm
              simp [hne]
          have hmsg : msg' (eT t) = msg t := by dsimp only [msg']; rw [eT.symm_apply_apply]
          rw [hmsg, hmt, hrow_eq]
        rw [hadv_eq]
        exact oneWayProtocolAdv_le_oneWayDiscBound _ _ _ msg' (by simp)
      exact htransfer.trans ((oneWayDiscBound_zeroXorEpoch_le hD (hR i) hε0 hε_half).trans hdisc_bd)
  have hquiet_prob :
      1 - (ℓ : ℝ) * β ≤
        (((otherEpochsPMF μSEp i).bind fun sO => (otherEpochsPMF μTEp i).map (sO, ·)).toOuterMeasure
          {p | quiet p.1 p.2}).toReal := by
    have hfin_q : {p : OtherEpochs epochSize 1 i × OtherEpochs epochSize 1 i | quiet p.1 p.2} =
        ((Finset.univ.filter fun p : OtherEpochs epochSize 1 i × OtherEpochs epochSize 1 i =>
          quiet p.1 p.2) : Set _) := by ext p; simp
    rw [hfin_q, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), Finset.sum_filter]
    have hμProd (p : OtherEpochs epochSize 1 i × OtherEpochs epochSize 1 i) :
        (((otherEpochsPMF μSEp i).bind fun sO => (otherEpochsPMF μTEp i).map (sO, ·)) p).toReal =
          ((otherEpochsPMF μSEp i) p.1).toReal * ((otherEpochsPMF μTEp i) p.2).toReal := by
      rw [PMF.bind_apply, tsum_eq_single p.1]
      · rw [PMF.map_apply, tsum_eq_single p.2]
        · simp [ENNReal.toReal_mul]
        · intro t' ht'
          have hne : p ≠ (p.1, t') := fun h => ht' (congrArg Prod.snd h).symm
          simp [hne]
      · intro s' hs'
        have h0 : ((otherEpochsPMF μTEp i).map (s', ·)) p = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro t'
          have hne : p ≠ (s', t') := fun h => hs' (congrArg Prod.fst h).symm
          simp [hne]
        rw [h0, mul_zero]
    simp_rw [hμProd]
    rw [Fintype.sum_prod_type]
    have hper_sO (sO : OtherEpochs epochSize 1 i) (hsO : sO ∈ (otherEpochsPMF μSEp i).support) :
        1 - (ℓ : ℝ) * β ≤
          ∑ tO : OtherEpochs epochSize 1 i,
            ((otherEpochsPMF μTEp i) tO).toReal * (if quiet sO tO then (1 : ℝ) else 0) := by
      have hprod :
          ∑ tO : OtherEpochs epochSize 1 i,
            ((otherEpochsPMF μTEp i) tO).toReal * (if quiet sO tO then (1 : ℝ) else 0) =
          ∏ j : {j : Fin ℓ // j ≠ i},
            ∑ tj : Fin (epochSize j.1) → (Fin 1 → Bool),
              ((μTEp j.1) tj).toReal *
                (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun tO _ => ?_
        rw [otherEpochsPMF_eq_pi, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        by_cases hq : quiet sO tO
        · rw [ite_eq_left hq]
          exact (Finset.prod_eq_one fun j _ => by rw [ite_eq_left (hq j)]).symm
        · rw [ite_eq_right hq]
          dsimp only [quiet] at hq
          push Not at hq
          obtain ⟨j₀, hjact, hjne⟩ := hq
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
            rw [ite_eq_right (fun h => hjne (h hjact))])).symm
      rw [hprod]
      have hfactor_ge (j : {j : Fin ℓ // j ≠ i}) :
          1 - β ≤
            ∑ tj : Fin (epochSize j.1) → (Fin 1 → Bool),
              ((μTEp j.1) tj).toReal *
                (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0) := by
        by_cases hjact : active j.1 = true
        · have hsj_supp : sO j ∈ (μSEp j.1).support := by
            rw [otherEpochsPMF_eq_pi, PMF.mem_support_iff, PMF.pi_apply] at hsO
            intro h0
            apply hsO
            exact Finset.prod_eq_zero (Finset.mem_univ j) h0
          dsimp only [μSEp] at hsj_supp
          rw [zeroXorQueryPMF_eq_map, PMF.support_map] at hsj_supp
          obtain ⟨ςj, -, hςj⟩ := hsj_supp
          have hcompl :
              ∑ tj : Fin (epochSize j.1) → (Fin 1 → Bool),
                ((μTEp j.1) tj).toReal *
                  (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0) =
              1 - posProb zeroXorOfBits (μTEp j.1) (sO j) := by
            have hpt (tj : Fin (epochSize j.1) → (Fin 1 → Bool)) :
                ((μTEp j.1) tj).toReal *
                    (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0) +
                  ((μTEp j.1) tj).toReal *
                    (if zeroXorOfBits (sO j) tj = true then (1 : ℝ) else 0) =
                  ((μTEp j.1) tj).toReal := by
              cases zeroXorOfBits (sO j) tj <;> simp [hjact]
            have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun tj _ => hpt tj
            rw [Finset.sum_add_distrib, sum_toReal] at hsum
            rw [posProb_eq_sum]
            linarith
          rw [hcompl, ← hςj, posProb_zeroXorOfBits_encodeZeroXorQuery (hR j.1) ςj]
        · have h1 : ∀ tj, (active j.1 = true → zeroXorOfBits (sO j) tj = false) := fun _ h =>
            absurd h hjact
          simp_rw [ite_eq_left (h1 _), mul_one, sum_toReal]
          linarith
      have h1β_nn : 0 ≤ 1 - β := by linarith
      have hcard_other : Fintype.card {j : Fin ℓ // j ≠ i} ≤ ℓ := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        omega
      calc 1 - (ℓ : ℝ) * β
          ≤ 1 - (Fintype.card {j : Fin ℓ // j ≠ i} : ℝ) * β := by
            have : (Fintype.card {j : Fin ℓ // j ≠ i} : ℝ) ≤ (ℓ : ℝ) := by
              exact_mod_cast hcard_other
            nlinarith
        _ ≤ (1 - β) ^ Fintype.card {j : Fin ℓ // j ≠ i} := by
            have h := one_add_mul_le_pow (a := -β) (by linarith)
              (Fintype.card {j : Fin ℓ // j ≠ i})
            have heq1 : (1 : ℝ) + (-β) = 1 - β := by ring
            have heq2 : (1 : ℝ) + (Fintype.card {j : Fin ℓ // j ≠ i} : ℝ) * (-β) =
                1 - (Fintype.card {j : Fin ℓ // j ≠ i} : ℝ) * β := by ring
            rw [heq1, heq2] at h
            exact h
        _ = ∏ _j : {j : Fin ℓ // j ≠ i}, (1 - β) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ j : {j : Fin ℓ // j ≠ i},
              ∑ tj : Fin (epochSize j.1) → (Fin 1 → Bool),
                ((μTEp j.1) tj).toReal *
                  (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0) := by
            suffices ∀ s : Finset {j : Fin ℓ // j ≠ i},
                ∏ _j ∈ s, (1 - β) ≤
                  ∏ j ∈ s, ∑ tj : Fin (epochSize j.1) → (Fin 1 → Bool),
                    ((μTEp j.1) tj).toReal *
                      (if active j.1 = true → zeroXorOfBits (sO j) tj = false then (1 : ℝ) else 0)
              from this Finset.univ
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hfactor_ge a) ih (Finset.prod_nonneg fun _ _ => h1β_nn)
                (h1β_nn.trans (hfactor_ge a))
    calc 1 - (ℓ : ℝ) * β
        = ∑ sO : OtherEpochs epochSize 1 i,
            ((otherEpochsPMF μSEp i) sO).toReal * (1 - (ℓ : ℝ) * β) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ ∑ sO : OtherEpochs epochSize 1 i,
            ((otherEpochsPMF μSEp i) sO).toReal *
              ∑ tO : OtherEpochs epochSize 1 i,
                ((otherEpochsPMF μTEp i) tO).toReal * (if quiet sO tO then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun sO _ => ?_
          by_cases hsO : sO ∈ (otherEpochsPMF μSEp i).support
          · exact mul_le_mul_of_nonneg_left (hper_sO sO hsO) ENNReal.toReal_nonneg
          · rw [((otherEpochsPMF μSEp i).apply_eq_zero_iff sO).mpr hsO, ENNReal.toReal_zero,
              zero_mul, zero_mul]
      _ = ∑ sO, ∑ tO,
            if quiet sO tO then
              ((otherEpochsPMF μSEp i) sO).toReal * ((otherEpochsPMF μTEp i) tO).toReal
            else 0 := by
          refine Finset.sum_congr rfl fun sO _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun tO _ => by split_ifs <;> ring
  rw [isHardAtEpoch_iff]
  have hsub : {p : OtherEpochs epochSize 1 i × OtherEpochs epochSize 1 i | quiet p.1 p.2} ⊆
      {p | IsGoodSlice (zeroXorGMP D R M active) i (μSEp i) (μTEp i) β δ_err C p.1 p.2} :=
    fun p hp => hquiet_good p.1 p.2 hp
  have hfin : ((otherEpochsPMF μSEp i).bind fun sO =>
      (otherEpochsPMF μTEp i).map (sO, ·)).toOuterMeasure
      {p | IsGoodSlice (zeroXorGMP D R M active) i (μSEp i) (μTEp i) β δ_err C p.1 p.2} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc _ ≤ ((otherEpochsPMF μSEp i).bind fun sO =>
              (otherEpochsPMF μTEp i).map (sO, ·)).toOuterMeasure Set.univ :=
            OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe])
  exact hg_le.trans (hquiet_prob.trans (ENNReal.toReal_mono hfin (OuterMeasure.mono _ hsub)))

/-- Dynamic cell-probe lower bound for `zeroXorGMP`: instantiates `thm_main_formal_finite` with
`thm_min_main`. -/
theorem cor_zero_xor_lower_bound {m ℓ D : ℕ} (R M : Fin ℓ → ℕ) (active : Fin ℓ → Bool)
    {cells w tu l : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ) (hD : 1 ≤ D) (hR : ∀ j, 0 < R j) [∀ j, NeZero (M j)]
    (hact : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 → active i = true)
    (Dds : DynamicGMPDS m (fun j => D * R j * M j) 1 cells w)
    (hsolves : Dds.Solves (zeroXorGMP D R M active)) (htu : Dds.HasUpdateTime tu)
    {t_tot g_i δ_err p η Δ ε : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (hg_le : g_i ≤ 1 - (ℓ : ℝ) * (2 : ℝ) ^ (-(D : ℝ)))
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hl1 : 1 ≤ l) (hl4 : 4 * (l : ℝ) ≤ g_i * (m : ℝ) / 2)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (havg :
      let epochSize : Fin ℓ → ℕ := fun j => D * R j * M j
      let μSEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
        fun j => zeroXorQueryPMF D (R j) (M j)
      let μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin 1 → Bool)) :=
        fun _ => PMF.uniformOfFintype _
      ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (Dds.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hdisc_bd : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      let L_eff := max (R i : ℝ) ((C_hard i : ℝ) + Δ + 2 * (D : ℝ))
      (D : ℝ) * (2 : ℝ) ^ (-Δ) +
      (D : ℝ) * (4 * L_eff / ((R i : ℝ) * (M i : ℝ))) ^ (R i) / ε ^ 2 +
      (2 : ℝ) ^ (-(D : ℝ)) / (1 - (2 : ℝ) ^ (-(D : ℝ))) * ((1 + ε) ^ D - 1) ≤ δ_err)
    (hcap : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      lyMsgBits cells w
        (Nat.floor (8 * p * ((tu * (D * R i * M i) : ℕ) : ℝ)) +
          tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), D * R j * M j) ≤
        C_hard i) :
    ∃ (i : Fin ℓ) (_ : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6),
      let epochSize : Fin ℓ → ℕ := fun j => D * R j * M j
      let β : ℝ := (2 : ℝ) ^ (-(D : ℝ))
      let S := tu * epochSize i
      let S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
      let C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
      let t_tot' := 30 * t_tot / g_i ^ 2
      let t_q' := 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
      (1 - 2 * η) * (1 - 10 * δ_err) *
        ((1 / 2 : ℝ) *
          (Real.exp (-((3000 : ℝ) *
            (Real.log p⁻¹ *
              ((t_q' + 1) +
                Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
              Real.log β⁻¹ + 3))) -
            Real.exp (-(6 * p * (S : ℝ))))) ≤
        Real.sqrt (2 * (4 * (C_msg : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
        2 * (5 * Real.sqrt (((C_msg : ℝ) + (l : ℝ)) / (g_i * (m : ℝ) / 2)) + 100 * δ_err) +
        η⁻¹ * δ_err := by
  have hβ0 : (0 : ℝ) < (2 : ℝ) ^ (-(D : ℝ)) := by positivity
  have hβ1 : (2 : ℝ) ^ (-(D : ℝ)) ≤ 1 := by
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -(D : ℝ) ≤ 0)).trans_eq (Real.rpow_zero 2)
  exact thm_main_formal_finite hm hℓ (zeroXorGMP D R M active)
    (fun j => zeroXorQueryPMF D (R j) (M j)) (fun j => PMF.uniformOfFintype _)
    Dds hsolves htu C_hard ht_tot_nn hg0 hg1 hβ0 hβ1 hδ0 hδ90 hp0 hp_half hl1 hl4 hη0 hη4 havg
    (fun i h1 h2 => thm_min_main R M active hD hR i (hact i h1 h2) (C_hard i) hg_le hδ0 hε0
      hε_half (hdisc_bd i h1 h2))
    hcap

end Papers.arxiv_2510_17717
