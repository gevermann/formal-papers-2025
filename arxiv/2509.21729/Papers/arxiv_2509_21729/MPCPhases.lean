module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCAlgorithm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Phase MPC Convergence, Grid Guessing, and Formalization Notes

Companion module to `MPCAlgorithm.lean` for Section 4 (`sec:MPC`) of
*New Parallel and Streaming Algorithms for Directed Densest Subgraph* (`arXiv:2509.21729`):

* Multi-phase invocation wrapper `algMPCIterPhases` and convergence bound
  `algMPCIterPhases_approx` (`R = ⌈16 √(δ log_{1+ε} n) / δ⌉ + 1` phases).
* Geometric `(1+ε)`-grid covering (`exists_geom_grid_point`, `exists_mpc_grid_guess`).
* Compiling formalization-note counterexamples (`lemma_mpc_converge_small_n_counterexample`,
  `algMPC_literal_alpha_neighborhood_exceeds_mem`) justifying the large-`n` threshold and the
  repaired freezing parameter `α = (1+ε)^√(δ log_{1+ε} n)`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset Cslib.Probability.PMF
open scoped ENNReal

section MultiPhase

variable {V : Type*}

/-- Number of invocations `R = ⌈16 √(δ log_{1+ε} n) / δ⌉ + 1` of Algorithm 2 per `(D, z)` guess
in Theorem 4.3 (`main.tex:761`). -/
@[expose] noncomputable def mpcNumPhases (n : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ⌉₊ + 1

/-- Formula for `mpcNumPhases`. -/
theorem mpcNumPhases_eq (n : ℕ) (ε δ : ℝ) :
    mpcNumPhases n ε δ = ⌈16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ⌉₊ + 1 :=
  rfl

/-- Multi-phase state tracking the current active sets `(curS, curT)` and an optional early-returned
"potential vertex sets" pair (`main.tex:761-764`). -/
@[ext]
structure MPCPhaseState (V : Type*) where
  /-- Current active left vertex set. -/
  curS : Finset V
  /-- Current active right vertex set. -/
  curT : Finset V
  /-- First early-returned potential pair `(S, T)`, if any invocation returned early. -/
  potential : Option (Finset V × Finset V)

/-- Execute `R` sequential invocations of `algMPCWithAlpha` for a fixed guess `(D, z)`, recording
any early-returned pair as a potential vertex-set pair (`main.tex:761-764`). -/
@[expose] noncomputable def algMPCIterPhases (G : Digraph V) (n : ℕ) (ε δ D z α : ℝ) :
    ℕ → MPCPhaseState V → PMF (MPCPhaseState V)
  | 0, st => PMF.pure st
  | r + 1, st =>
    (algMPCIterPhases G n ε δ D z α r st).bind fun st' ↦
      (algMPCWithAlpha G st'.curS st'.curT n ε δ D z α).map fun res ↦
        let pot := match st'.potential with
          | some p => some p
          | none => if res.returnedEarly then some (res.left, res.right) else none
        ⟨res.left, res.right, pot⟩

/-- Base case of `algMPCIterPhases`: `0` phases return `PMF.pure st`. -/
theorem algMPCIterPhases_zero (G : Digraph V) (n : ℕ) (ε δ D z α : ℝ) (st : MPCPhaseState V) :
    algMPCIterPhases G n ε δ D z α 0 st = PMF.pure st :=
  rfl

/-- Inductive step of `algMPCIterPhases`. -/
theorem algMPCIterPhases_succ (G : Digraph V) (n : ℕ) (ε δ D z α : ℝ) (r : ℕ)
    (st : MPCPhaseState V) :
    algMPCIterPhases G n ε δ D z α (r + 1) st =
      (algMPCIterPhases G n ε δ D z α r st).bind fun st' ↦
        (algMPCWithAlpha G st'.curS st'.curT n ε δ D z α).map fun res ↦
          let pot := match st'.potential with
            | some p => some p
            | none => if res.returnedEarly then some (res.left, res.right) else none
          ⟨res.left, res.right, pot⟩ :=
  rfl

/-- Phase invariant after `r` invocations of `algMPCWithAlpha`. -/
private def mpcPhaseInv (G : Digraph V) (Sstar Tstar S₀ T₀ : Finset V) (n : ℕ) (ε δ D : ℝ)
    (r : ℕ) (st : MPCPhaseState V) : Prop :=
  (∃ S' T', st.potential = some (S', T') ∧
    S'.Nonempty ∧ T'.Nonempty ∧ D / (2 * (1 + ε) ^ 2) ≤ density G S' T') ∨
  (st.potential = none ∧ Sstar ⊆ st.curS ∧ Tstar ⊆ st.curT ∧ st.curS ⊆ S₀ ∧ st.curT ⊆ T₀ ∧
    ∃ cS cT : ℕ, cS + cT = r ∧
      (st.curS.card : ℝ) ≤ (S₀.card : ℝ) / mpcGamma n ε δ ^ cS ∧
      (st.curT.card : ℝ) ≤ (T₀.card : ℝ) / mpcGamma n ε δ ^ cT)

/-- Failure probability across `r` invocations of `algMPCWithAlpha` is at most
`r * mpcSteps n ε δ / n²`. -/
private theorem algMPCIterPhases_inv_fail_le (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S₀) (hTstar : Tstar ⊆ T₀)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S₀.card + T₀.card ≤ n)
    {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α) (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hDpos : 0 < D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) (r : ℕ) :
    ((algMPCIterPhases G n ε δ D z α r ⟨S₀, T₀, none⟩).toOuterMeasure
      {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D r st}).toReal ≤
      (r : ℝ) * (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := by
  have h1εpos : 0 < 1 + ε := by linarith
  have hγpos : 0 < mpcGamma n ε δ := by
    rw [mpcGamma_eq]
    exact Real.rpow_pos_of_pos h1εpos _
  induction r with
  | zero =>
    have h0 : mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D 0 ⟨S₀, T₀, none⟩ := by
      refine Or.inr ⟨rfl, hSstar, hTstar, Subset.rfl, Subset.rfl, 0, 0, rfl, by simp, by simp⟩
    unfold algMPCIterPhases
    rw [PMF.toOuterMeasure_pure_apply]
    have hnot : (⟨S₀, T₀, none⟩ : MPCPhaseState V) ∉
        {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D 0 st} := by
      simp [h0]
    rw [ite_eq_right hnot, ENNReal.toReal_zero]
    positivity
  | succ r ih =>
    unfold algMPCIterPhases
    have hbind := toOuterMeasure_bind_failure_toReal_le
      (algMPCIterPhases G n ε δ D z α r ⟨S₀, T₀, none⟩)
      (fun st' ↦ (algMPCWithAlpha G st'.curS st'.curT n ε δ D z α).map fun res ↦
        let pot := match st'.potential with
          | some p => some p
          | none => if res.returnedEarly then some (res.left, res.right) else none
        ⟨res.left, res.right, pot⟩)
      {st | mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D r st}
      {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D (r + 1) st}
      (error := (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2) (by positivity)
      (fun st' _ hst' ↦ by
        simp only [Set.mem_ofPred_eq] at hst'
        rw [PMF.toOuterMeasure_map_apply]
        rcases hst' with ⟨S', T', hpot, hS', hT', hden⟩ |
          ⟨hnone, hSs, hTs, hS0, hT0, cS, cT, hsum, hcS, hcT⟩
        · have hempty : (fun res : MPCAlgResult V ↦
              let pot := match st'.potential with
                | some p => some p
                | none => if res.returnedEarly then some (res.left, res.right) else none
              MPCPhaseState.mk res.left res.right pot) ⁻¹'
              {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D (r + 1) st} = ∅ := by
            ext res
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_not, hpot]
            exact Or.inl ⟨S', T', rfl, hS', hT', hden⟩
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity
        · have hn_cur : st'.curS.card + st'.curT.card ≤ n :=
            (Nat.add_le_add (card_le_card hS0) (card_le_card hT0)).trans hn_ge
          have hconv := lemma_mpc_converge_density_ge G hstar hSs hTs hn hn_cur hε0 hε1 hα_ge hbig
            hDpos hD_high hz_low hz_high
          set goodRes : Set (MPCAlgResult V) :=
            {res |
              (res.returnedEarly = true ∧ res.left.Nonempty ∧ res.right.Nonempty ∧
                D / (2 * (1 + ε) ^ 2) ≤ density G res.left res.right) ∨
              (res.returnedEarly = false ∧ Sstar ⊆ res.left ∧ Tstar ⊆ res.right ∧
                res.left ⊆ st'.curS ∧ res.right ⊆ st'.curT ∧
                ((res.left.card : ℝ) ≤ (st'.curS.card : ℝ) / mpcGamma n ε δ ∨
                 (res.right.card : ℝ) ≤ (st'.curT.card : ℝ) / mpcGamma n ε δ))}
          have hsub_res : (fun res : MPCAlgResult V ↦
              let pot := match st'.potential with
                | some p => some p
                | none => if res.returnedEarly then some (res.left, res.right) else none
              MPCPhaseState.mk res.left res.right pot) ⁻¹'
              {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D (r + 1) st} ⊆ goodResᶜ := by
            intro res hbad hgood
            apply hbad
            rcases hgood with ⟨htrue, hSl, hTr, hden⟩ | ⟨hfalse, hSs', hTs', hSubS, hSubT, hshr⟩
            · refine Or.inl ⟨res.left, res.right, ?_, hSl, hTr, hden⟩
              simp [hnone, htrue]
            · refine Or.inr ⟨by simp [hnone, hfalse], hSs', hTs', hSubS.trans hS0,
                hSubT.trans hT0, ?_⟩
              have hSle : (res.left.card : ℝ) ≤ (st'.curS.card : ℝ) :=
                Nat.cast_le.mpr (card_le_card hSubS)
              have hTle : (res.right.card : ℝ) ≤ (st'.curT.card : ℝ) :=
                Nat.cast_le.mpr (card_le_card hSubT)
              rcases hshr with hSshr | hTshr
              · refine ⟨cS + 1, cT, by omega, ?_, hTle.trans hcT⟩
                calc (res.left.card : ℝ)
                    ≤ (st'.curS.card : ℝ) / mpcGamma n ε δ := hSshr
                  _ ≤ ((S₀.card : ℝ) / mpcGamma n ε δ ^ cS) / mpcGamma n ε δ :=
                      div_le_div_of_nonneg_right hcS hγpos.le
                  _ = (S₀.card : ℝ) / mpcGamma n ε δ ^ (cS + 1) := by
                      rw [div_div, pow_succ]
              · refine ⟨cS, cT + 1, by omega, hSle.trans hcS, ?_⟩
                calc (res.right.card : ℝ)
                    ≤ (st'.curT.card : ℝ) / mpcGamma n ε δ := hTshr
                  _ ≤ ((T₀.card : ℝ) / mpcGamma n ε δ ^ cT) / mpcGamma n ε δ :=
                      div_le_div_of_nonneg_right hcT hγpos.le
                  _ = (T₀.card : ℝ) / mpcGamma n ε δ ^ (cT + 1) := by
                      rw [div_div, pow_succ]
          have hadd := toOuterMeasure_toReal_add_compl
            (algMPCWithAlpha G st'.curS st'.curT n ε δ D z α) goodRes
          have hcomp_le : ((algMPCWithAlpha G st'.curS st'.curT n ε δ D z α).toOuterMeasure
              goodResᶜ).toReal ≤ (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := by linarith
          exact (toOuterMeasure_toReal_mono_set _ hsub_res).trans hcomp_le)
    have hcompl_eq :
        {st : MPCPhaseState V | mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D r st}ᶜ =
        {st : MPCPhaseState V | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D r st} := rfl
    rw [hcompl_eq] at hbind
    calc _ ≤ ((algMPCIterPhases G n ε δ D z α r ⟨S₀, T₀, none⟩).toOuterMeasure
            {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D r st}).toReal +
          (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := hbind
      _ ≤ (r : ℝ) * (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 +
          (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := add_le_add ih le_rfl
      _ = ((r + 1 : ℕ) : ℝ) * (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := by push_cast; ring

/-- Lower-bound-free multi-phase convergence: for any `0 < D ≤ density G Sstar Tstar / (1 + ε)^2`
and `z` in the parameter window, after `R = mpcNumPhases n ε δ` invocations of `algMPCWithAlpha`
an early-returned pair `(S', T')` with `D / (2 * (1 + ε)^2) ≤ density G S' T'` is found with
probability at least `1 - R * t / n²`. -/
theorem algMPCIterPhases_density_ge (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S₀) (hTstar : Tstar ⊆ T₀)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S₀.card + T₀.card ≤ n)
    (hS0_lt : S₀.card < n) (hT0_lt : T₀.card < n)
    {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α) (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hDpos : 0 < D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    let R := mpcNumPhases n ε δ
    1 - (R : ℝ) * (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPCIterPhases G n ε δ D z α R ⟨S₀, T₀, none⟩).toOuterMeasure
        {st | ∃ S' T', st.potential = some (S', T') ∧ S'.Nonempty ∧ T'.Nonempty ∧
          D / (2 * (1 + ε) ^ 2) ≤ density G S' T'}).toReal := by
  intro R
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_pos h1ε (by exact_mod_cast hn)
  have hγ_ge_n : ∀ c : ℕ, 8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ ≤ (c : ℝ) →
      (n : ℝ) ≤ mpcGamma n ε δ ^ c := by
    intro c hc
    rw [mpcGamma_eq, ← Real.rpow_natCast, ← Real.rpow_mul h1εpos.le]
    have hexp : Real.logb (1 + ε) (n : ℝ) ≤
        Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 * (c : ℝ) := by
      have hsq : Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) *
          Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) = δ * Real.logb (1 + ε) (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have h1 : Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 *
          (8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ) =
          Real.logb (1 + ε) (n : ℝ) := by
        calc Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 *
              (8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ)
            = (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) *
                Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ))) / δ := by ring
          _ = (δ * Real.logb (1 + ε) (n : ℝ)) / δ := by rw [hsq]
          _ = Real.logb (1 + ε) (n : ℝ) := mul_div_cancel_left₀ _ hδ0.ne'
      calc Real.logb (1 + ε) (n : ℝ)
          = Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 *
              (8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ) := h1.symm
        _ ≤ Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 * (c : ℝ) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
    calc (n : ℝ) = (1 + ε) ^ Real.logb (1 + ε) (n : ℝ) :=
          (Real.rpow_logb h1εpos h1ε.ne' hnpos).symm
      _ ≤ (1 + ε) ^ (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8 * (c : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1ε.le hexp
  set goalSet : Set (MPCPhaseState V) :=
    {st | ∃ S' T', st.potential = some (S', T') ∧ S'.Nonempty ∧ T'.Nonempty ∧
      D / (2 * (1 + ε) ^ 2) ≤ density G S' T'}
  have hsub : goalSetᶜ ⊆ {st | ¬mpcPhaseInv G Sstar Tstar S₀ T₀ n ε δ D R st} := by
    intro st hnot hinv
    rcases hinv with hpot | ⟨_, hSs, hTs, _, _, cS, cT, hsum, hcS, hcT⟩
    · exact hnot hpot
    · have hR_ge : 16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ ≤ (R : ℝ) := by
        have hceil := Nat.le_ceil (16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ)
        have hle : (⌈16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ⌉₊ : ℝ) ≤ (R : ℝ) := by
          simp [R, mpcNumPhases]
        exact hceil.trans hle
      have hRsum : (cS : ℝ) + (cT : ℝ) = (R : ℝ) := by exact_mod_cast hsum
      have hdouble : 16 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ =
          2 * (8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ) := by ring
      rcases le_or_gt cT cS with hle | hlt
      · have hcS_ge : 8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ ≤ (cS : ℝ) := by
          have : (cT : ℝ) ≤ (cS : ℝ) := by exact_mod_cast hle
          linarith
        have hγn := hγ_ge_n cS hcS_ge
        have h1 : (1 : ℝ) ≤ (st.curS.card : ℝ) :=
          Nat.one_le_cast.mpr (hstar.left_nonempty.mono hSs).card_pos
        have hlt1 : (S₀.card : ℝ) / mpcGamma n ε δ ^ cS < 1 := by
          rw [div_lt_one (lt_of_lt_of_le hnpos hγn)]
          exact (Nat.cast_lt.mpr hS0_lt).trans_le hγn
        linarith
      · have hcT_ge : 8 * Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / δ ≤ (cT : ℝ) := by
          have : (cS : ℝ) ≤ (cT : ℝ) := by exact_mod_cast hlt.le
          linarith
        have hγn := hγ_ge_n cT hcT_ge
        have h1 : (1 : ℝ) ≤ (st.curT.card : ℝ) :=
          Nat.one_le_cast.mpr (hstar.right_nonempty.mono hTs).card_pos
        have hlt1 : (T₀.card : ℝ) / mpcGamma n ε δ ^ cT < 1 := by
          rw [div_lt_one (lt_of_lt_of_le hnpos hγn)]
          exact (Nat.cast_lt.mpr hT0_lt).trans_le hγn
        linarith
  have hfail := (toOuterMeasure_toReal_mono_set _ hsub).trans
    (algMPCIterPhases_inv_fail_le G hstar hSstar hTstar hn hn_ge hε0 hε1 hα_ge hbig
      hDpos hD_high hz_low hz_high R)
  have hadd := toOuterMeasure_toReal_add_compl
    (algMPCIterPhases G n ε δ D z α R ⟨S₀, T₀, none⟩) goalSet
  linarith

/-- After `R = mpcNumPhases n ε δ` invocations of `algMPCWithAlpha` on a good `(D, z)` guess with
`|S₀| < n` and `|T₀| < n` (in particular `S₀ = T₀ = univ` with `n = 2 |V|`), an early-returned
`2(1+ε)^6`-approximate densest subgraph is found with probability at least `1 - R * t / n²`. -/
theorem algMPCIterPhases_approx (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S₀) (hTstar : Tstar ⊆ T₀)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S₀.card + T₀.card ≤ n)
    (hS0_lt : S₀.card < n) (hT0_lt : T₀.card < n)
    {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α) (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hDpos : 0 < D)
    (hD_low : density G Sstar Tstar / (1 + ε) ^ 3 ≤ D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    let R := mpcNumPhases n ε δ
    1 - (R : ℝ) * (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPCIterPhases G n ε δ D z α R ⟨S₀, T₀, none⟩).toOuterMeasure
        {st | ∃ S' T', st.potential = some (S', T') ∧
          IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) S' T'}).toReal := by
  intro R
  refine (algMPCIterPhases_density_ge G hstar hSstar hTstar hn hn_ge hS0_lt hT0_lt
    hε0 hε1 hδ0 hα_ge hbig hDpos hD_high hz_low hz_high).trans
    (toOuterMeasure_toReal_mono_set _ fun st hst ↦ ?_)
  obtain ⟨S', T', hpot, hS', hT', hden⟩ := hst
  exact ⟨S', T', hpot, isApprox_of_density_ge_D G hstar hε0 hD_low hS' hT' hden⟩

/-- Geometric `(1+ε)`-grid covering lemma: for any `0 < a ≤ x ≤ b`, there exists an index
`j ≤ ⌊log_{1+ε}(b / a)⌋` such that `x / (1+ε) ≤ a * (1+ε)^j ≤ x`. -/
theorem exists_geom_grid_point {a b x ε : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ j : ℕ, j ≤ ⌊Real.logb (1 + ε) (b / a)⌋₊ ∧
      x / (1 + ε) ≤ a * (1 + ε) ^ j ∧ a * (1 + ε) ^ j ≤ x := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hxa : 1 ≤ x / a := (one_le_div ha).mpr hax
  set j := ⌊Real.logb (1 + ε) (x / a)⌋₊
  have hj_le : j ≤ ⌊Real.logb (1 + ε) (b / a)⌋₊ :=
    Nat.floor_mono
      (Real.logb_le_logb_of_le h1ε (by positivity) (div_le_div_of_nonneg_right hxb ha.le))
  have hj_log_le : (j : ℝ) ≤ Real.logb (1 + ε) (x / a) :=
    Nat.floor_le (Real.logb_nonneg h1ε hxa)
  have hj_lt : Real.logb (1 + ε) (x / a) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlow : (1 + ε) ^ j ≤ x / a := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le h1ε (by positivity)).mp hj_log_le
  have hhigh : x / a < (1 + ε) ^ (j + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact (Real.logb_lt_iff_lt_rpow h1ε (by positivity)).mp hj_lt
  refine ⟨j, hj_le, ?_, ?_⟩
  · rw [div_le_iff₀ h1εpos]
    have hmul : x < a * (1 + ε) ^ (j + 1) := (div_lt_iff₀' ha).mp hhigh
    rw [pow_succ] at hmul
    linarith
  · exact (le_div_iff₀' ha).mp hlow

/-- Existence of a `(D, z)` guess in the `(1+ε)`-grid over `[(1+ε)^(-3), |V|] × [1/√|V|, √|V|]`
satisfying Lemma 4.2's parameter window whenever `G` has at least one edge. -/
theorem exists_mpc_grid_guess [Fintype V] (G : Digraph V) {Sstar Tstar : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) (hedge : ∃ u v : V, G.Adj u v)
    {ε : ℝ} (hε : 0 < ε) :
    let m := Fintype.card V
    ∃ (jD jz : ℕ),
      jD ≤ ⌊Real.logb (1 + ε) ((m : ℝ) * (1 + ε))⌋₊ ∧
      jz ≤ ⌊Real.logb (1 + ε) (m : ℝ)⌋₊ ∧
      let D := (1 + ε) ^ (jD : ℕ) / (1 + ε) ^ 3
      let z := (1 + ε) ^ (jz : ℕ) / Real.sqrt (m : ℝ)
      0 < D ∧
      density G Sstar Tstar / (1 + ε) ^ 3 ≤ D ∧ D ≤ density G Sstar Tstar / (1 + ε) ^ 2 ∧
      ratio Sstar Tstar / (1 + ε) ≤ z ∧ z ≤ ratio Sstar Tstar := by
  intro m
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hmpos : (0 : ℝ) < m :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hstar.left_nonempty.card_pos (card_le_univ Sstar))
  have hsqpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hD1 : 1 ≤ density G Sstar Tstar := one_le_density_of_isDensestSubgraph hstar hedge
  have hDm : density G Sstar Tstar ≤ (m : ℝ) := density_le_card G Sstar Tstar
  have hxD_low : 1 / (1 + ε) ^ 3 ≤ density G Sstar Tstar / (1 + ε) ^ 2 := by
    have h1 : 1 / (1 + ε) ^ 3 ≤ 1 / (1 + ε) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ h1ε.le (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right hD1 (by positivity))
  have hxD_high : density G Sstar Tstar / (1 + ε) ^ 2 ≤ (m : ℝ) / (1 + ε) ^ 2 :=
    div_le_div_of_nonneg_right hDm (by positivity)
  obtain ⟨jD, hjD_le, hD_low', hD_high'⟩ :=
    exists_geom_grid_point hε (by positivity : (0 : ℝ) < 1 / (1 + ε) ^ 3) hxD_low hxD_high
  have hdiv_D : ((m : ℝ) / (1 + ε) ^ 2) / (1 / (1 + ε) ^ 3) = (m : ℝ) * (1 + ε) := by
    field_simp [h1εpos.ne']
  rw [hdiv_D] at hjD_le
  have hz_low_b : 1 / Real.sqrt (m : ℝ) ≤ ratio Sstar Tstar :=
    inv_sqrt_card_le_ratio hstar.left_nonempty hstar.right_nonempty
  have hz_high_b : ratio Sstar Tstar ≤ Real.sqrt (m : ℝ) :=
    ratio_le_sqrt_card hstar.right_nonempty
  obtain ⟨jz, hjz_le, hz_low', hz_high'⟩ :=
    exists_geom_grid_point hε (by positivity : (0 : ℝ) < 1 / Real.sqrt (m : ℝ)) hz_low_b hz_high_b
  have hdiv_z : Real.sqrt (m : ℝ) / (1 / Real.sqrt (m : ℝ)) = (m : ℝ) := by
    rw [div_div_eq_mul_div, div_one, Real.mul_self_sqrt hmpos.le]
  rw [hdiv_z] at hjz_le
  refine ⟨jD, jz, hjD_le, hjz_le, by positivity, ?_, ?_, ?_, ?_⟩
  · have h1 : (density G Sstar Tstar / (1 + ε) ^ 2) / (1 + ε) =
        density G Sstar Tstar / (1 + ε) ^ 3 := by field_simp
    have h2 : (1 / (1 + ε) ^ 3) * (1 + ε) ^ jD = (1 + ε) ^ jD / (1 + ε) ^ 3 := by ring
    linarith
  · have h2 : (1 / (1 + ε) ^ 3) * (1 + ε) ^ jD = (1 + ε) ^ jD / (1 + ε) ^ 3 := by ring
    linarith
  · have h2 : (1 / Real.sqrt (m : ℝ)) * (1 + ε) ^ jz =
        (1 + ε) ^ jz / Real.sqrt (m : ℝ) := by ring
    linarith
  · have h2 : (1 / Real.sqrt (m : ℝ)) * (1 + ε) ^ jz =
        (1 + ε) ^ jz / Real.sqrt (m : ℝ) := by ring
    linarith

end MultiPhase

section Counterexamples

/-- **Formalization-note counterexample 1**: without the large-`n` hypothesis invoked in the proof
(`main.tex:739`), the literal unguarded statement of Lemma 4.2 (`main.tex:699-712`) fails on
`V = Fin 32` with a single edge `(0, 0)`, `ε = 1/2`, `δ = 1/100`, `D = 4/9`, `z = 1`, because
`mpcSteps = 0` so Algorithm 2 returns `(univ, univ)` with probability `1`, violating both the
`2(1+ε)^6`-approximation bound and size reduction by `γ > 1`. -/
theorem lemma_mpc_converge_small_n_counterexample :
    ∃ (G : Digraph (Fin 32)) (Sstar Tstar : Finset (Fin 32)) (ε δ D z : ℝ),
      IsDensestSubgraph G Sstar Tstar ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      density G Sstar Tstar / (1 + ε) ^ 3 ≤ D ∧ D ≤ density G Sstar Tstar / (1 + ε) ^ 2 ∧
      ratio Sstar Tstar / (1 + ε) ≤ z ∧ z ≤ ratio Sstar Tstar ∧
      let S := (Finset.univ : Finset (Fin 32))
      let T := (Finset.univ : Finset (Fin 32))
      let n := S.card + T.card
      ((algMPC G S T n ε δ D z).toOuterMeasure
        {res |
          IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) res.left res.right ∨
          ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
           (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ)}).toReal <
        1 - (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 := by
  let G : Digraph (Fin 32) := ⟨fun u v ↦ u = 0 ∧ v = 0⟩
  let Sstar : Finset (Fin 32) := {0}
  let Tstar : Finset (Fin 32) := {0}
  have hden1 : density G Sstar Tstar = 1 := density_singleton_of_adj (G := G) ⟨rfl, rfl⟩
  have hrat1 : ratio Sstar Tstar = 1 := by
    rw [ratio_eq]
    simp [Sstar, Tstar]
  refine ⟨G, Sstar, Tstar, 1 / 2, 1 / 100, 4 / 9, 1, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hden1]; norm_num, by rw [hden1]; norm_num,
    by rw [hrat1]; norm_num, by rw [hrat1], ?_⟩
  · refine ⟨singleton_nonempty 0, singleton_nonempty 0, fun A B ↦ ?_⟩
    rw [hden1]
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have hE : (edgesBetween G A B).card ≤ 1 := by
          have hsub : edgesBetween G A B ⊆ {(0, 0)} := by
            intro e he
            obtain ⟨_, _, h1, h2⟩ := mem_edgesBetween.mp he
            simp [Prod.ext_iff, h1, h2]
          exact (card_le_card hsub).trans (by simp)
        rw [density_eq]
        have hsq : (1 : ℝ) ≤ Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
          have h1 : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr hA.card_pos
          have h2 : (1 : ℝ) ≤ B.card := Nat.one_le_cast.mpr hB.card_pos
          exact Real.one_le_sqrt.mpr (by nlinarith)
        rw [div_le_one (by linarith)]
        exact (Nat.cast_le.mpr hE).trans (by simpa using hsq)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB, density_empty_right]; norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, density_empty_left]; norm_num
  · dsimp only
    set S : Finset (Fin 32) := Finset.univ
    set T : Finset (Fin 32) := Finset.univ
    have hcardS : S.card = 32 := by simp [S]
    have hcardT : T.card = 32 := by simp [T]
    have hn64 : S.card + T.card = 64 := by omega
    have hlog_lt : Real.logb (1 + (1 / 2 : ℝ)) ((64 : ℕ) : ℝ) < 12 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      have h12 : (1 + (1 / 2 : ℝ)) ^ (12 : ℝ) = (3 / 2 : ℝ) ^ (12 : ℕ) := by
        rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num]
        exact Real.rpow_natCast (3 / 2 : ℝ) 12
      rw [h12]
      norm_num
    have hlog_pos : 0 < Real.logb (1 + (1 / 2 : ℝ)) ((64 : ℕ) : ℝ) :=
      Real.logb_pos (by norm_num) (by norm_num)
    have hsteps0 : mpcSteps (S.card + T.card) (1 / 2) (1 / 100) = 0 := by
      rw [mpcSteps_eq, hn64]
      apply Nat.floor_eq_zero.mpr
      have hsq : Real.sqrt ((1 / 100 : ℝ) * Real.logb (1 + 1 / 2) ((64 : ℕ) : ℝ)) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      linarith
    have hγ_gt1 : 1 < mpcGamma (S.card + T.card) (1 / 2) (1 / 100) := by
      rw [mpcGamma_eq, hn64]
      have hsqpos : 0 < Real.sqrt ((1 / 100 : ℝ) * Real.logb (1 + 1 / 2) ((64 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (by norm_num) hlog_pos)
      exact Real.one_lt_rpow (by norm_num) (div_pos hsqpos (by norm_num))
    have hα_lt : mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100) < 32 := by
      rw [mpcAlphaRepaired_eq, hn64]
      have hsq : Real.sqrt ((1 / 100 : ℝ) * Real.logb (1 + 1 / 2) ((64 : ℕ) : ℝ)) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      calc (1 + (1 / 2 : ℝ)) ^
            Real.sqrt ((1 / 100 : ℝ) * Real.logb (1 + 1 / 2) ((64 : ℕ) : ℝ))
          < (1 + (1 / 2 : ℝ)) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsq
        _ < 32 := by norm_num
    have hαpos : 0 < mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100) := by
      rw [mpcAlphaRepaired_eq]
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hF1le : (frozenLeft G S T ((4 / 9 : ℝ) / (2 * 1))
        (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100))).card ≤ 1 := by
      have hsub : frozenLeft G S T ((4 / 9 : ℝ) / (2 * 1))
          (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100)) ⊆ {0} := by
        intro u hu
        have hgt := (mem_frozenLeft.mp hu).2
        by_contra hne
        have hu0 : u ≠ 0 := by simpa using hne
        have hdeg0 : degLeft G T u = 0 := by
          classical
          rw [degLeft_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ h
          exact hu0 h.1
        rw [hdeg0, Nat.cast_zero] at hgt
        have hpos : 0 < (4 / 9 : ℝ) / (2 * 1) *
            mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100) := by positivity
        linarith
      exact (card_le_card hsub).trans (by simp)
    have hF2le : (frozenRight G S T ((4 / 9 : ℝ) * 1 / 2)
        (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100))).card ≤ 1 := by
      have hsub : frozenRight G S T ((4 / 9 : ℝ) * 1 / 2)
          (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100)) ⊆ {0} := by
        intro v hv
        have hgt := (mem_frozenRight.mp hv).2
        by_contra hne
        have hv0 : v ≠ 0 := by simpa using hne
        have hdeg0 : degRight G S v = 0 := by
          classical
          rw [degRight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ h
          exact hv0 h.2
        rw [hdeg0, Nat.cast_zero] at hgt
        have hpos : 0 < (4 / 9 : ℝ) * 1 / 2 *
            mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100) := by positivity
        linarith
      exact (card_le_card hsub).trans (by simp)
    have hsq32 : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) = 32 := by
      rw [hcardS, show ((32 : ℕ) : ℝ) * ((32 : ℕ) : ℝ) = 32 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hnot_early : ¬mpcFrozenEarlyCond S T
        (frozenLeft G S T ((4 / 9 : ℝ) / (2 * 1))
          (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100)))
        (frozenRight G S T ((4 / 9 : ℝ) * 1 / 2)
          (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100)))
        1 (mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100)) := by
      rw [mpcFrozenEarlyCond_iff]
      have h1lt : (1 : ℝ) < 32 / mpcAlphaRepaired (S.card + T.card) (1 / 2) (1 / 100) :=
        (one_lt_div hαpos).mpr hα_lt
      rw [hsq32, one_mul]
      push Not
      exact ⟨(Nat.cast_le.mpr hF1le).trans_lt (by simpa using h1lt),
        (Nat.cast_le.mpr hF2le).trans_lt (by simpa using h1lt)⟩
    have halg : algMPC G S T (S.card + T.card) (1 / 2) (1 / 100) (4 / 9) 1 =
        PMF.pure ⟨S, T, false⟩ := by
      rw [algMPC_eq, algMPCWithAlpha_eq_iter_of_not_early _ _ _ _ _ _ _ _ _ hnot_early,
        hsteps0, algMPCIterPMF_zero]
    have hnot_approx : ¬IsApproxDensestSubgraph G (2 * (1 + (1 / 2 : ℝ)) ^ 6) S T := by
      intro happrox
      have hE : edgesBetween G S T = {(0, 0)} := by
        ext ⟨u, v⟩
        simp only [mem_edgesBetween, mem_singleton, Prod.mk.injEq, S, T, mem_univ, true_and, G]
      have hdenST : density G S T = 1 / 32 := by
        rw [density_eq, hE, card_singleton, hsq32]
        norm_num
      have h1 := happrox.le_mul_density Sstar Tstar
      rw [hden1, hdenST] at h1
      norm_num at h1
    have hnot_shr :
        ¬((S.card : ℝ) ≤ (S.card : ℝ) / mpcGamma (S.card + T.card) (1 / 2) (1 / 100)) := by
      push Not
      exact div_lt_self (by rw [hcardS]; norm_num) hγ_gt1
    have hnot_shrT :
        ¬((T.card : ℝ) ≤ (T.card : ℝ) / mpcGamma (S.card + T.card) (1 / 2) (1 / 100)) := by
      push Not
      exact div_lt_self (by rw [hcardT]; norm_num) hγ_gt1
    rw [halg, hsteps0, PMF.toOuterMeasure_pure_apply]
    have hnotmem : (⟨S, T, false⟩ : MPCAlgResult (Fin 32)) ∉
        {res |
          IsApproxDensestSubgraph G (2 * (1 + (1 / 2 : ℝ)) ^ 6) res.left res.right ∨
          ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma (S.card + T.card) (1 / 2) (1 / 100) ∨
           (res.right.card : ℝ) ≤
             (T.card : ℝ) / mpcGamma (S.card + T.card) (1 / 2) (1 / 100))} := by
      simp only [Set.mem_ofPred_eq, not_or]
      exact ⟨hnot_approx, hnot_shr, hnot_shrT⟩
    rw [ite_eq_right hnotmem, ENNReal.toReal_zero]
    norm_num

/-- **Formalization-note counterexample 2**: with the literal `main.tex:586` freezing factor
`α = (1 + ε)^√(log_{1+ε} n)` and `t = √(δ log_{1+ε} n) / 2`, the claimed neighborhood size bound
`((36 log n / ε²) · α)^t ∈ O(n^δ)` (`main.tex:769`) fails for every `δ ∈ (0, 1/4]` and
`ε ∈ (0, 1)`. -/
theorem algMPC_literal_alpha_neighborhood_exceeds_mem {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (C : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧
      C * (n : ℝ) ^ δ <
        ((36 * Real.log (n : ℝ) / ε ^ 2) * mpcAlphaLiteral n ε) ^
          (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hα_pow (n : ℕ) (hn : 2 ≤ n) :
      (mpcAlphaLiteral n ε) ^ (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) =
        (n : ℝ) ^ (Real.sqrt δ / 2) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlognn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
      Real.logb_nonneg h1ε (by exact_mod_cast (show 1 ≤ n by omega))
    rw [mpcAlphaLiteral_eq, ← Real.rpow_mul h1εpos.le,
      show Real.sqrt (Real.logb (1 + ε) (n : ℝ)) *
          (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) =
        Real.logb (1 + ε) (n : ℝ) * (Real.sqrt δ / 2) by
        rw [Real.sqrt_mul hδ0.le]
        calc Real.sqrt (Real.logb (1 + ε) (n : ℝ)) *
              (Real.sqrt δ * Real.sqrt (Real.logb (1 + ε) (n : ℝ)) / 2)
            = (Real.sqrt (Real.logb (1 + ε) (n : ℝ)) * Real.sqrt (Real.logb (1 + ε) (n : ℝ))) *
                (Real.sqrt δ / 2) := by ring
          _ = Real.logb (1 + ε) (n : ℝ) * (Real.sqrt δ / 2) := by
              rw [Real.mul_self_sqrt hlognn],
      Real.rpow_mul h1εpos.le, Real.rpow_logb h1εpos h1ε.ne' hnpos]
  have hge_half : δ ≤ Real.sqrt δ / 2 := by
    have hsq : (2 * δ) ^ 2 ≤ δ := by nlinarith
    have : 2 * δ ≤ Real.sqrt δ := by
      rw [Real.le_sqrt (by positivity) hδ0.le]
      exact hsq
    linarith
  set B := max 1 (C + 1)
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let n₁ : ℕ := ⌈Real.exp (max 1 (B * ε ^ 2 / 36))⌉₊ + 2
  let n₂ : ℕ := ⌈(1 + ε) ^ (4 / δ)⌉₊ + 2
  refine ⟨max n₁ n₂, by omega, ?_⟩
  set n := max n₁ n₂
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow_ge : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (Real.sqrt δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hge_half
  have hexp_ge1 : 1 ≤ Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2 := by
    have h4 : (1 + ε) ^ (4 / δ) ≤ (n : ℝ) := by
      have h1 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
      have h2 : (1 + ε) ^ (4 / δ) ≤ (⌈(1 + ε) ^ (4 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(1 + ε) ^ (4 / δ)⌉₊ : ℝ) ≤ (n₂ : ℝ) := by simp [n₂]
      linarith
    have hlog4 : 4 / δ ≤ Real.logb (1 + ε) (n : ℝ) :=
      (Real.le_logb_iff_rpow_le h1ε hnpos).mpr h4
    have hprod4 : 4 ≤ δ * Real.logb (1 + ε) (n : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hlog4
      linarith
    have hsqrt2 : 2 ≤ Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    linarith
  have hexp_le : Real.exp (max 1 (B * ε ^ 2 / 36)) ≤ (n : ℝ) := by
    have h1 : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
    have h2 : Real.exp (max 1 (B * ε ^ 2 / 36)) ≤
        (⌈Real.exp (max 1 (B * ε ^ 2 / 36))⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp (max 1 (B * ε ^ 2 / 36))⌉₊ : ℝ) ≤ (n₁ : ℝ) := by simp [n₁]
    linarith
  have hlog_ge_max : max 1 (B * ε ^ 2 / 36) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (max 1 (B * ε ^ 2 / 36))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hbase_ge1 : 1 ≤ 36 * Real.log (n : ℝ) / ε ^ 2 := by
    have hlog1 : 1 ≤ Real.log (n : ℝ) := (le_max_left 1 _).trans hlog_ge_max
    rw [one_le_div (sq_pos_of_pos hε0)]
    nlinarith
  have hfactor_gt : B ≤ 36 * Real.log (n : ℝ) / ε ^ 2 := by
    have hlogB : B * ε ^ 2 / 36 ≤ Real.log (n : ℝ) := (le_max_right 1 _).trans hlog_ge_max
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    linarith
  have hfactor_pow : B ≤ (36 * Real.log (n : ℝ) / ε ^ 2) ^
      (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) := by
    calc B ≤ 36 * Real.log (n : ℝ) / ε ^ 2 := hfactor_gt
      _ = (36 * Real.log (n : ℝ) / ε ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (36 * Real.log (n : ℝ) / ε ^ 2) ^
          (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_ge1
  have hsplit : ((36 * Real.log (n : ℝ) / ε ^ 2) * mpcAlphaLiteral n ε) ^
        (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) =
      (n : ℝ) ^ (Real.sqrt δ / 2) * (36 * Real.log (n : ℝ) / ε ^ 2) ^
        (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) := by
    rw [Real.mul_rpow (by linarith) (by rw [mpcAlphaLiteral_eq]; positivity),
      hα_pow n hn2, mul_comm]
  rw [hsplit]
  have hC_lt_B : C < B := lt_of_lt_of_le (by linarith) (le_max_right 1 (C + 1))
  calc C * (n : ℝ) ^ δ
      < B * (n : ℝ) ^ δ := mul_lt_mul_of_pos_right hC_lt_B (Real.rpow_pos_of_pos hnpos δ)
    _ ≤ B * (n : ℝ) ^ (Real.sqrt δ / 2) := mul_le_mul_of_nonneg_left hpow_ge hBpos.le
    _ = (n : ℝ) ^ (Real.sqrt δ / 2) * B := by ring
    _ ≤ (n : ℝ) ^ (Real.sqrt δ / 2) *
        (36 * Real.log (n : ℝ) / ε ^ 2) ^ (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left hfactor_pow (Real.rpow_pos_of_pos hnpos _).le

end Counterexamples

end Papers.arxiv_2509_21729
