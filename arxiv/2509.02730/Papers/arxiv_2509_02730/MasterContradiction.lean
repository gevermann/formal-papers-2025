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
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.CombinatorialLemma
public import Papers.arxiv_2509_02730.Correlation
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.InfoTheory
public import Papers.arxiv_2509_02730.MinEntropy
public import Papers.arxiv_2509_02730.RandomProcess
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good Advantage (`cor:advantage`) and Master Contradiction Engine

This module formalizes Lemma `lem:advantage`, Corollary `cor:advantage`, and the unified master
contradiction engine (`main_proof.tex:251-401`) of *Lower Bounds for Linear Operators*
(`arXiv:2509.02730`).

## Main results

* `lemma_advantage` and `cor_advantage` (`main_proof.tex:251-284`): advantage lower bound for the
  compressed output `Z_{ρ_j}` conditioned on `(Z_Alice = z_Alice, E = 1)`.
* `compressedProcess_impossible`: unified contradiction combining
  `expect_klDivBits_targetM_given_zAlice_le`, `lemma_l2S`, `lemma_corr`, `cor_advantage`,
  Markov's inequality, and `combinatorial_lemma`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

section Process

variable {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
variable {U_ty Msg : Type}

/-! ### Good Advantage (`lem:advantage` & `cor:advantage`, `main_proof.tex:251-284`) -/

/-- **Lemma (Advantage, `main_proof.tex:255-276`)**:
For any fixed `M : G` and `i : Fin m`, if `bobFlag = true` implies `bobDetOut = ⟨M_i, X⟩` and
`Pr_X[bobFlag = true] ≥ δ`, then the compressed process outputs `⟨M_i, X⟩` with probability at
least `(1 + δ) / 2` over uniform `(X, r)`. -/
public theorem lemma_advantage
    (P : CompressedProcess n m S G U_ty Msg) (M : G) (i : Fin m) {delta : ℝ}
    (hcorrect : ∀ x, P.bobFlag i (P.alice M i) (P.merlin M x) x = true →
      P.bobDetOut i (P.alice M i) (P.merlin M x) x = decide ((M.1 i).1 ⬝ᵥ x = 1))
    (hflag : delta ≤ ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
      {x | P.bobFlag i (P.alice M i) (P.merlin M x) x = true}).toReal) :
    (1 + delta) / 2 ≤
      ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
        {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal := by
  classical
  have hX_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hLHS :
      ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
        {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal =
      (1 + ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
        {x | P.bobFlag i (P.alice M i) (P.merlin M x) x = true}).toReal) / 2 := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    calc _
        = ∑ x : Fin n → ZMod 2,
            (((uniformOfFintype (Fin n → ZMod 2)) x).toReal / 2 +
              (if x ∈ {x | P.bobFlag i (P.alice M i) (P.merlin M x) x = true}
                then ((uniformOfFintype (Fin n → ZMod 2)) x).toReal else 0) / 2) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Fintype.sum_bool]
          have hu (r : Bool) :
              ((uniformOfFintype ((Fin n → ZMod 2) × Bool)) (x, r)).toReal =
                ((uniformOfFintype (Fin n → ZMod 2)) x).toReal / 2 := by
            rw [uniformOfFintype_apply, uniformOfFintype_apply, ENNReal.toReal_inv,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
              Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev,
              mul_comm, div_eq_mul_inv]
          simp_rw [hu]
          by_cases hf : P.bobFlag i (P.alice M i) (P.merlin M x) x = true
          · have hc := hcorrect x hf
            simp only [Set.mem_ofPred_eq, P.output_of_bobFlag_true hf, hc, hf, ite_true]
          · have hff : P.bobFlag i (P.alice M i) (P.merlin M x) x = false :=
              Bool.eq_false_iff.mpr hf
            simp only [Set.mem_ofPred_eq, P.output_of_bobFlag_false hff, hff, Bool.false_eq_true,
              ↓reduceIte]
            cases decide ((M.1 i).1 ⬝ᵥ x = 1) <;> simp
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_toReal, add_div]
          congr 2
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h : x ∈ {x | P.bobFlag i (P.alice M i) (P.merlin M x) x = true} <;> simp [h]
  linarith

/-- **Corollary (`cor:advantage`, `main_proof.tex:279-284`)**:
If for every `M : G` and `i : Fin m`, the process outputs `⟨M_i, X⟩` with probability at least
`p_acc` over uniform `(X, r)`, then conditioned on ANY supported `(Z_Alice = z, E = true)`, the
expected sign correlation `E[χ_{M_{ρ_j}}(X) · Z_{ρ_j} | Z_Alice = z, E = true]` is at least
`2 * p_acc - 1`, and hence the expected absolute conditional bias over `(Z_{ρ_j}, B_{ρ_j})` is at
least `2 * p_acc - 1`. -/
public theorem cor_advantage
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta p_acc : ℝ} (hbeta : 1 < beta)
    (hacc : ∀ (M : G) (i : Fin m),
      p_acc ≤ ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
        {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal)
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
        rw [PMF.mem_support_iff]; intro h0
        have := conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω
        rw [h0, ite_self, ENNReal.zero_div] at this
        exact (PMF.mem_support_iff _ _).mp hωsupp this
      exact ⟨ω, ⟨hωz, hωE⟩, hω_base⟩
    let μ := ν.filter ev hev
    2 * p_acc - 1 ≤
      ∑ c : Bool × Bool, ((μ.map (bobPair P)) c).toReal *
        |∑ ω, (conditionalSnd (μ.map fun ω ↦ (bobPair P ω, ω)) c ω).toReal *
          (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign c.1)| := by
  classical
  dsimp only
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  set ev : Set (Sample n m ℓ S G) :=
    {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
  have hev : ∃ ω ∈ ev, ω ∈ ν.support := by
    have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta z hz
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
  -- Step 1: Show `2 * p_acc - 1 ≤ E_μ[χ(targetM, sampleX) * boolToSign (targetZ)]` using
  -- independence of `(X, r)`.
  let pred : G × (Fin ℓ ↪ Fin m) × Fin ℓ → Prop := fun a ↦
    let ω₀ : Sample n m ℓ S G := (a.1, fun _ ↦ 0, a.2.1, a.2.2, false)
    zAlice P ω₀ = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω₀ = true
  have hpred : ∃ a, pred a := by
    obtain ⟨ω₀, hω₀, _⟩ := hev
    exact ⟨(sampleM ω₀, sampleRho ω₀, sampleJ ω₀), hω₀⟩
  have hindep := filter_basePMF_prod_indep hℓ_pos hℓ_lt hS hG pred hpred
  have hpred_supp : ∃ ω ∈ {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)}, ω ∈ ν.support := by
    obtain ⟨⟨M0, r0, j0⟩, hp0⟩ := hpred
    exact ⟨(M0, fun _ ↦ 0, r0, j0, false), hp0, mem_support_uniformOfFintype _⟩
  have hev_set : ev = {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} := rfl
  have hμ_eq : μ = ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp := by
    ext ω; rw [show μ = ν.filter ev hev from rfl, PMF.filter_apply, PMF.filter_apply, hev_set]
  have hE_ge :
      2 * p_acc - 1 ≤ ∑ ω, (μ ω).toReal *
        (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign (targetZ P ω)) := by
    let score : (G × (Fin ℓ ↪ Fin m) × Fin ℓ) × ((Fin n → ZMod 2) × Bool) → ℝ :=
      fun ab ↦ chi ((ab.1.1.1 (ab.1.2.1 ab.1.2.2)).1) ab.2.1 *
        StaticCellProbeDS.boolToSign (P.output ab.1.1 ab.2.1 (ab.1.2.1 ab.1.2.2) ab.2.2)
    have hmap_score :
        ∑ ω, (μ ω).toReal *
            (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign (targetZ P ω)) =
          ∑ ab, ((μ.map fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω)))
            ab).toReal * score ab :=
      (sum_map_mul μ (fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω)))
        score).symm
    rw [hmap_score, hμ_eq, hindep, sum_bind_mul]
    have hinner (a : G × (Fin ℓ ↪ Fin m) × Fin ℓ) :
        2 * p_acc - 1 ≤
          ∑ ab, (((uniformOfFintype ((Fin n → ZMod 2) × Bool)).map (a, ·)) ab).toReal *
            score ab := by
      rw [sum_map_mul]
      have hsign (xr : (Fin n → ZMod 2) × Bool) :
          score (a, xr) =
            2 * (if P.output a.1 xr.1 (a.2.1 a.2.2) xr.2 =
                decide ((a.1.1 (a.2.1 a.2.2)).1 ⬝ᵥ xr.1 = 1) then (1 : ℝ) else 0) - 1 := by
        simp only [score, StaticCellProbeDS.chi_mul_boolToSign]
        split_ifs <;> norm_num
      simp_rw [hsign, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal,
        mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, mul_ite, mul_one, mul_zero]
      have hprob := hacc a.1 (a.2.1 a.2.2)
      have hsum_eq :
          (∑ x : (Fin n → ZMod 2) × Bool,
            if P.output a.1 x.1 (a.2.1 a.2.2) x.2 = decide ((a.1.1 (a.2.1 a.2.2)).1 ⬝ᵥ x.1 = 1)
            then ((uniformOfFintype ((Fin n → ZMod 2) × Bool)) x).toReal else 0) =
          ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
            {xr | P.output a.1 xr.1 (a.2.1 a.2.2) xr.2 =
              decide ((a.1.1 (a.2.1 a.2.2)).1 ⬝ᵥ xr.1 = 1)}).toReal := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun xr _ ↦ ?_
        by_cases h : P.output a.1 xr.1 (a.2.1 a.2.2) xr.2 =
            decide ((a.1.1 (a.2.1 a.2.2)).1 ⬝ᵥ xr.1 = 1) <;> simp [h]
      linarith
    calc 2 * p_acc - 1
        = ∑ a, (((ν.filter {ω | pred (sampleM ω, sampleRho ω, sampleJ ω)} hpred_supp).map
            fun ω ↦ (sampleM ω, sampleRho ω, sampleJ ω)) a).toReal * (2 * p_acc - 1) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hinner a) ENNReal.toReal_nonneg
  -- Step 2: Tower law + `x ≤ |x|` over `c = bobPair P ω`!
  have htower :
      ∑ ω, (μ ω).toReal *
          (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign (targetZ P ω)) =
        ∑ c : Bool × Bool, ((μ.map (bobPair P)) c).toReal *
          ∑ ω, (conditionalSnd (μ.map fun ω ↦ (bobPair P ω, ω)) c ω).toReal *
            (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign c.1) := by
    have h1 := sum_conditionalSnd_map μ (bobPair P)
      (fun c ω ↦ chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign c.1)
    rw [← sum_map_mul μ (bobPair P) (fun c ↦
      ∑ ω, (conditionalSnd (μ.map fun ω' ↦ (bobPair P ω', ω')) c ω).toReal *
        (chi (targetM ω) (sampleX ω) * StaticCellProbeDS.boolToSign c.1))] at h1
    exact h1.symm
  rw [htower] at hE_ge
  refine hE_ge.trans (Finset.sum_le_sum fun c _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg

/-! ### Unified Master Contradiction (`main_proof.tex:354-401`) -/

/-- **Unified Master Contradiction**: No `CompressedProcess n m S G U_ty Msg` can simultaneously
satisfy the information-theoretic, average-min-entropy, correlation, and advantage inequalities
matching `main_proof.tex:360-401`. Unifies `thm:main`, `cor:multiphase`,
  and `lem:tight_log_bound`. -/
public theorem compressedProcess_impossible
    [Fintype U_ty] [Fintype Msg]
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg)
    {gamma beta p_acc : ℝ}
    (hbeta : 2 < beta)
    (hacc : ∀ (M : G) (i : Fin m),
      p_acc ≤ ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
        {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal)
    (hadv : (2 : ℝ) ^ (-gamma + 2) ≤ 2 * p_acc - 1)
    (hS_avg : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
        (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg) ≤
      (3 / 8 : ℝ) * beta)
    (hmin : (n : ℝ) + 2 * gamma ≤ (n : ℝ) + Real.logb 2 S.card - 10 * beta)
    (hcorr : 6 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) ≤ (2 : ℝ) ^ (-2 * gamma)) :
    False := by
  classical
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  set ν := basePMF hℓ_pos hℓ_lt hG
  have hbeta1 : 1 < beta := by linarith
  set evE : Set (Sample n m ℓ S G) := {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω = true}
  have hE_prob : (3 / 4 : ℝ) ≤ (ν.toOuterMeasure evE).toReal :=
    eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta1
  have hevE : ∃ ω ∈ evE, ω ∈ ν.support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp (lt_of_lt_of_le (by norm_num) hE_prob)
  set νE := ν.filter evE hevE
  -- Define the two nonnegative score functions `f(z) = D(M_t|_{z} ‖ U_S)` and `g(z) = I(M_t; X | z,
  -- E=1, B, Z)`.
  let f : ZAliceTy n m ℓ S Msg → ℝ := fun z ↦
    klDivBits ((conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).map targetM)
      (uniformOfFinset S hS)
  let g : ZAliceTy n m ℓ S Msg → ℝ := fun z ↦
    condMutualInformation
      ((conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z).map
        fun ω ↦ (bobPair P ω, targetM ω, sampleX ω))
  -- (A) `E_ν[f(Z_Alice)] ≤ (3/8) * beta`.
  have hf_nn (z : ZAliceTy n m ℓ S Msg) : 0 ≤ f z := by
    refine klDivBits_nonneg fun a ha ↦ ?_
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact (mem_support_uniformOfFinset_iff hS _).mpr (targetMS ω).2
  have hf_avg : ∑ z, ((ν.map (zAlice P)) z).toReal * f z ≤ (3 / 8 : ℝ) * beta := by
    have h1 := expect_klDivBits_targetM_given_zAlice_le hℓ_pos hℓ_lt hS hG P
    have hEq :
        ∑ z, ((ν.map (zAlice P)) z).toReal * f z =
          Real.logb 2 S.card - condEntropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) := by
      have hterm (z : ZAliceTy n m ℓ S Msg) :
          ((ν.map (zAlice P)) z).toReal * f z =
            ((ν.map (zAlice P)) z).toReal * Real.logb 2 S.card -
              ((ν.map (zAlice P)) z).toReal *
                entropy ((conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).map targetM) := by
        have hsupp : ((conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).map targetM).support ⊆
            (S : Set (Fin n → ZMod 2)) := by
          intro a ha
          obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
          exact (targetMS ω).2
        rw [show f z = Real.logb 2 S.card -
            entropy ((conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z).map targetM) from
          klDivBits_uniformOfFinset _ hS hsupp]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      congr 1
      have hce := entropy_map_prodMk_eq_add_sum ν (zAlice P) targetM
      rw [condEntropy_eq_sub, PMF.map_comp]
      change _ = entropy (ν.map fun ω ↦ (zAlice P ω, targetM ω)) - entropy (ν.map (zAlice P))
      linarith
    linarith
  -- (B) `E_{νE}[g(Z_Alice)] ≤ 2 * log₂ |U_ty| / ℓ`.
  have hg_nn (z : ZAliceTy n m ℓ S Msg) : 0 ≤ g z := condMutualInfo_nonneg _
  have hg_avg : ∑ z, ((νE.map (zAlice P)) z).toReal * g z ≤
      2 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
    have hlc := lemma_corr hℓ_pos hℓ_lt hS hG P hbeta1
    have hEq :
        ∑ z, ((νE.map (zAlice P)) z).toReal * g z =
          condMutualInformation
            (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), targetM ω, sampleX ω)) := by
      rw [condMutualInformation_eq_condEntropy_sub,
        condEntropy_pair_eq_sum νE (zAlice P) (bobPair P) targetM]
      have hreassoc :
          condEntropy (νE.map fun ω ↦ (((zAlice P ω, bobPair P ω), sampleX ω), targetM ω)) =
            condEntropy (νE.map fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω)) := by
        simp only [conditionalEntropy, PMF.map_comp]
        have e1 := entropy_map_eq_of_comp νE
          (F := fun ω ↦ (zAlice P ω, (bobPair P ω, sampleX ω)))
          (e := (Equiv.prodAssoc _ _ _).symm) (Equiv.prodAssoc _ _ _).symm.injective (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp νE
          (F := fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω))
          (e := Prod.map (Equiv.prodAssoc _ _ _).symm id)
          ((Equiv.prodAssoc _ _ _).symm.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        dsimp only [Prod.map, Equiv.prodAssoc, id_eq, Equiv.coe_fn_symm_mk] at e1 e2
        change entropy (νE.map fun ω ↦ (((zAlice P ω, bobPair P ω), sampleX ω), targetM ω)) -
            entropy (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), sampleX ω)) =
          entropy (νE.map fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω)) -
            entropy (νE.map fun ω ↦ (zAlice P ω, (bobPair P ω, sampleX ω)))
        linarith
      rw [hreassoc, condEntropy_pair_eq_sum νE (zAlice P) (fun ω ↦ (bobPair P ω,
        sampleX ω)) targetM,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← mul_sub, ← condMutualInformation_eq_condEntropy_sub]
    linarith
  -- (C) Markov union bound under `νE.map (zAlice P)`:
  -- `Pr_{νE}[f > β] ≤ (4/3) * Pr_ν[f > β] ≤ (4/3) * (3/8) = 1/2`, and
  -- `Pr_{νE}[g > 6 log₂|U| / ℓ] ≤ 1/3`; since `1/2 + 1/3 < 1`, there exists a good `z`!
  have hmarkov_f :
      ((νE.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal ≤ 1 / 2 := by
    have hle_base :
        ((νE.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal ≤
          ((ν.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal /
            (ν.toOuterMeasure evE).toReal := by
      have hE_pos : 0 < (ν.toOuterMeasure evE).toReal := by linarith
      rw [le_div_iff₀ hE_pos, toOuterMeasure_apply_toReal (νE.map (zAlice P)),
        toOuterMeasure_apply_toReal (ν.map (zAlice P)), Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : beta < f z
      · rw [ite_eq_left (show z ∈ {z | beta < f z} from hz),
          ite_eq_left (show z ∈ {z | beta < f z} from hz)]
        have hdom : (νE.map (zAlice P)) z * ν.toOuterMeasure evE ≤ (ν.map (zAlice P)) z := by
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          by_cases hEq : z = zAlice P ω
          · rw [ite_eq_left hEq, ite_eq_left hEq,
              show νE ω = ν.filter evE hevE ω from rfl, PMF.filter_apply,
              ← PMF.toOuterMeasure_apply]
            have hE_ne : ν.toOuterMeasure evE ≠ 0 := (ENNReal.toReal_pos_iff.mp hE_pos).1.ne'
            have hE_top : ν.toOuterMeasure evE ≠ ⊤ := toOuterMeasure_ne_top _ _
            by_cases hmem : ω ∈ evE
            · rw [Set.indicator_of_mem hmem, mul_assoc, ENNReal.inv_mul_cancel hE_ne hE_top,
                mul_one]
            · rw [Set.indicator_of_notMem hmem, zero_mul, zero_mul]; exact bot_le
          · simp [hEq]
        have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hdom
        rwa [ENNReal.toReal_mul] at hreal
      · simp [hz]
    have hmarkov_base :
        ((ν.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal * beta ≤
          (3 / 8 : ℝ) * beta := by
      refine le_trans ?_ hf_avg
      rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : beta < f z
      · rw [ite_eq_left (show z ∈ {z | beta < f z} from hz)]
        exact mul_le_mul_of_nonneg_left hz.le ENNReal.toReal_nonneg
      · rw [ite_eq_right (show z ∉ {z | beta < f z} from hz), zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (hf_nn z)
    have hbase_le : ((ν.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal ≤ 3 / 8 := by
      have : 0 < beta := by linarith
      nlinarith
    have hdiv_le : ((ν.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal /
        (ν.toOuterMeasure evE).toReal ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hU_nonempty : Nonempty U_ty := ⟨P.merlin ⟨hG.choose, hG.choose_spec⟩ (fun _ ↦ 0)⟩
  have hlogU_nn : 0 ≤ Real.logb 2 (Fintype.card U_ty) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := U_ty))
  have hℓ_pos_r : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
  set thresh : ℝ := 6 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ)
  have hmarkov_g :
      ((νE.map (zAlice P)).toOuterMeasure {z | thresh < g z}).toReal ≤ 1 / 3 := by
    by_cases hU1 : Real.logb 2 (Fintype.card U_ty) = 0
    · -- If `log₂ |U| = 0`, then `E_{νE}[g] = 0`, so `g z = 0` on all supported `z`!
      have hsum0 : ∑ z, ((νE.map (zAlice P)) z).toReal * g z = 0 := by
        have hle0 : ∑ z, ((νE.map (zAlice P)) z).toReal * g z ≤ 0 := by
          simpa [hU1] using hg_avg
        exact le_antisymm hle0
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn z))
      have hzero_on : ∀ z, ((νE.map (zAlice P)) z).toReal * g z = 0 := fun z ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (hg_nn _)).mp hsum0 z (Finset.mem_univ z)
      have hprob0 : ((νE.map (zAlice P)).toOuterMeasure {z | thresh < g z}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : thresh < g z
        · rw [ite_eq_left (show z ∈ {z | thresh < g z} from hz)]
          have hg_pos : 0 < g z := lt_of_le_of_lt (by simp [thresh, hU1]) hz
          rcases mul_eq_zero.mp (hzero_on z) with h0 | h0
          · exact h0
          · exact absurd h0 hg_pos.ne'
        · rw [ite_eq_right (show z ∉ {z | thresh < g z} from hz)]
      linarith
    · have hlogU_pos : 0 < Real.logb 2 (Fintype.card U_ty) := lt_of_le_of_ne hlogU_nn (Ne.symm hU1)
      have hthresh_pos : 0 < thresh := by positivity
      have hprod : ((νE.map (zAlice P)).toOuterMeasure {z | thresh < g z}).toReal * thresh ≤
          2 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
        refine le_trans ?_ hg_avg
        rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hz : thresh < g z
        · rw [ite_eq_left (show z ∈ {z | thresh < g z} from hz)]
          exact mul_le_mul_of_nonneg_left hz.le ENNReal.toReal_nonneg
        · rw [ite_eq_right (show z ∉ {z | thresh < g z} from hz), zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg (hg_nn z)
      have h3 : 2 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) = (1 / 3 : ℝ) * thresh := by
        simp only [thresh]; ring
      nlinarith
  -- Find a supported `z` under `νE.map (zAlice P)` satisfying BOTH `f z ≤ beta` and `g z ≤ thresh`.
  have hexists_z : ∃ z ∈ (νE.map (zAlice P)).support, f z ≤ beta ∧ g z ≤ thresh := by
    by_contra hnone
    push Not at hnone
    have hcover : (νE.map (zAlice P)).support ⊆ {z | beta < f z} ∪ {z | thresh < g z} := by
      intro z hz
      by_cases h1 : f z ≤ beta
      · exact Or.inr (hnone z hz h1)
      · exact Or.inl (lt_of_not_ge h1)
    have h1 : (1 : ℝ) ≤
        ((νE.map (zAlice P)).toOuterMeasure {z | beta < f z}).toReal +
          ((νE.map (zAlice P)).toOuterMeasure {z | thresh < g z}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib,
        ← sum_toReal (νE.map (zAlice P))]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : z ∈ (νE.map (zAlice P)).support
      · rcases hcover hz with hf | hg
        · rw [ite_eq_left hf]
          have : 0 ≤ (if z ∈ {z | thresh < g z} then ((νE.map (zAlice P)) z).toReal else 0) := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
        · rw [ite_eq_left hg]
          have : 0 ≤ (if z ∈ {z | beta < f z} then ((νE.map (zAlice P)) z).toReal else 0) := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, ENNReal.toReal_zero]
        split_ifs <;> norm_num
    linarith
  obtain ⟨z, hzE, hfz, hgz⟩ := hexists_z
  have hz_supp : z ∈ (ν.map (zAlice P)).support := by
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hzE
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨ω, ((PMF.mem_support_filter_iff _).mp hω).2, rfl⟩
  -- (D) Identify `conditionalSnd (νE.map (zAlice, ·)) z` with `ν.filter (zAlice = z ∧ E = true)`
  -- and feed all three bounds into `combinatorial_lemma` (`lem:comb`)!
  set evZ : Set (Sample n m ℓ S G) :=
    {ω | zAlice P ω = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta1 ω = true}
  have hevZ : ∃ ω ∈ evZ, ω ∈ ν.support := by
    obtain ⟨ω, hω, hωz⟩ := (PMF.mem_support_map_iff _ _ _).mp hzE
    obtain ⟨hω_E, hω_ν⟩ := (PMF.mem_support_filter_iff _).mp hω
    exact ⟨ω, ⟨hωz, hω_E⟩, hω_ν⟩
  set μZ := ν.filter evZ hevZ
  have hμZ_eq : conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z = μZ := by
    have hzE_ne : (νE.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hzE
    have hE_ne : ν.toOuterMeasure evE ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le (by norm_num) hE_prob)).1.ne'
    have hE_top : ν.toOuterMeasure evE ≠ ⊤ := toOuterMeasure_ne_top _ _
    have hνE_z : (νE.map (zAlice P)) z = ν.toOuterMeasure evZ / ν.toOuterMeasure evE := by
      rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      rw [show νE ω' = ν.filter evE hevE ω' from rfl, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
      by_cases h1 : z = zAlice P ω' <;> by_cases h2 : ω' ∈ evE
      · have hm : ω' ∈ evZ := ⟨h1.symm, h2⟩
        simp only [ite_eq_left h1, Set.indicator_of_mem h2, Set.indicator_of_mem hm]; ring
      · have hnm : ω' ∉ evZ := fun h ↦ h2 h.2
        simp [h1, h2, hnm]
      · have hnm : ω' ∉ evZ := fun h ↦ h1 h.1.symm
        simp [h1, hnm]
      · have hnm : ω' ∉ evZ := fun h ↦ h2 h.2
        simp [h1, hnm]
    ext ω
    rw [conditionalSnd_map_prodMk_apply νE (zAlice P) hzE_ne ω, hνE_z]
    by_cases h1 : zAlice P ω = z <;> by_cases h2 : ω ∈ evE
    · have hm : ω ∈ evZ := ⟨h1, h2⟩
      rw [ite_eq_left h1, show νE ω = ν.filter evE hevE ω from rfl,
        show μZ ω = ν.filter evZ hevZ ω from rfl, PMF.filter_apply, PMF.filter_apply,
        ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply,
        Set.indicator_of_mem h2, Set.indicator_of_mem hm,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hE_top))
          (Or.inl (ENNReal.inv_ne_top.mpr hE_ne)),
        inv_inv]
      calc (ν.toOuterMeasure evE * (ν.toOuterMeasure evZ)⁻¹) * (ν ω * (ν.toOuterMeasure evE)⁻¹)
          = ν ω * (ν.toOuterMeasure evZ)⁻¹ * (ν.toOuterMeasure evE * (ν.toOuterMeasure evE)⁻¹) :=
            by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hE_ne hE_top, mul_one]
    · have hnm : ω ∉ evZ := fun h ↦ h2 h.2
      rw [ite_eq_left h1, show νE ω = ν.filter evE hevE ω from rfl,
        show μZ ω = ν.filter evZ hevZ ω from rfl, PMF.filter_apply, PMF.filter_apply,
        Set.indicator_of_notMem h2, Set.indicator_of_notMem hnm, zero_mul, ENNReal.zero_div,
        zero_mul]
    · have hnm : ω ∉ evZ := fun h ↦ h1 h.1
      rw [ite_eq_right h1, show μZ ω = ν.filter evZ hevZ ω from rfl, PMF.filter_apply,
        Set.indicator_of_notMem hnm, ENNReal.zero_div, zero_mul]
    · have hnm : ω ∉ evZ := fun h ↦ h2 h.2
      rw [ite_eq_right h1, show μZ ω = ν.filter evZ hevZ ω from rfl, PMF.filter_apply,
        Set.indicator_of_notMem hnm, ENNReal.zero_div, zero_mul]
  have h1 := cor_advantage hℓ_pos hℓ_lt hS hG P hbeta1 hacc z hz_supp
  have h2 := lemma_l2S hℓ_pos hℓ_lt hS hG P hbeta z hz_supp hfz
  have h3 : condMutualInformation (μZ.map fun ω ↦ (bobPair P ω, targetM ω, sampleX ω)) ≤
      (2 : ℝ) ^ (-2 * gamma) := by
    rw [← hμZ_eq]
    exact hgz.trans hcorr
  exact combinatorial_lemma μZ (bobPair P) targetM sampleX
    (fun c ↦ StaticCellProbeDS.boolToSign c.1)
    (fun c ↦ StaticCellProbeDS.boolToSign_eq_one_or_neg_one c.1)
    (hadv.trans h1) (hmin.trans h2) h3

end Process

end Papers.arxiv_2509_02730
