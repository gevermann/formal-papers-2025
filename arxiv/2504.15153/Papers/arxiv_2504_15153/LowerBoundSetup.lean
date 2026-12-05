module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2504_15153.Defs

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsection 3.2: Conditional Query Models, Fallback Simulation & Scale Geometry

Foundational setup for Theorem 7 (`main.tex:313-316`, [ACK15]):
- Non-adaptive conditional query algorithm models under both the `none`-on-empty oracle
  (`NonAdaptiveCondAlg`, `condOracleStep`) and the fallback-to-`D_{[n]}` oracle of `main.tex:123`
  (`NonAdaptiveFallbackAlg`, `condOracleFallbackStep`), together with the exact `2q`-query
  simulation reduction (`simulateFallbackAlg`, `factorTwoSuccessProb_simulateFallbackAlg`).
- Product Bernoulli prior `bernVecPMF`, multi-coordinate override conditioning
  (`bernVec_override_sum`), Chebyshev variance tail (`bernVec_chebyshev`), and small-subset hit
  bound (`bernVec_hit_le`).
- Query cardinality scales `queryScale`, blocked windows `badScales` (`|badScales A| ≤ 37 q`), and
  geometric sum bounds (`unblocked_geom_sums`) at unblocked scales.
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Non-Adaptive Conditional Query Models -/

/-- Weighted conditional oracle response on subset `S ⊆ Fin n`: returns `some (i, w(i))` with
probability `w(i) / W(S)` when `W(S) > 0`, and `none` when `W(S) = 0`. -/
public noncomputable def condOracleStep {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset (Fin n)) : PMF (Option (Fin n × ℝ)) := by
  classical
  exact if hS : 0 < subsetWeight w S then
    (condWeightPMF w S (fun i _ => hw i) hS).map fun i => some (i, w i)
  else
    PMF.pure none

/-- Semantic evaluation of `condOracleStep` on a positive-weight subset `S`. -/
public lemma condOracleStep_of_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Finset (Fin n)} (hS : 0 < subsetWeight w S) :
    condOracleStep w hw S =
      (condWeightPMF w S (fun i _ => hw i) hS).map fun i => some (i, w i) := by
  classical
  unfold condOracleStep
  simp only [hS, ↓reduceDIte]

/-- Semantic evaluation of `condOracleStep` on a zero-weight subset `S`. -/
public lemma condOracleStep_of_not_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Finset (Fin n)} (hS : ¬ 0 < subsetWeight w S) :
    condOracleStep w hw S = PMF.pure none := by
  classical
  unfold condOracleStep
  simp only [hS, ↓reduceDIte]

/-- Fallback weighted conditional oracle response (`main.tex:123`): returns `(i, w(i))` from
`D_S` when `W(S) > 0`, and an i.i.d. sample `(i, w(i))` from `D_{[n]}` when `W(S) = 0`. -/
public noncomputable def condOracleFallbackStep {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) (S : Finset (Fin n)) : PMF (Fin n × ℝ) := by
  classical
  exact if hS : 0 < subsetWeight w S then
    (condWeightPMF w S (fun i _ => hw i) hS).map fun i => (i, w i)
  else
    (weightPMF w hw hW).map fun i => (i, w i)

/-- Deterministic non-adaptive `q`-query conditional sum-estimation algorithm (`none`-on-empty
oracle). -/
@[ext]
public structure NonAdaptiveCondAlg (n q : ℕ) where
  /-- Fixed sequence of `q` query subsets chosen before observing any samples. -/
  queries : Fin q → Finset (Fin n)
  /-- Every query subset is nonempty. -/
  queries_nonempty : ∀ r : Fin q, (queries r).Nonempty
  /-- Estimator mapping the `q` oracle responses to a total-weight estimate `W_hat ∈ ℝ`. -/
  estimator : (Fin q → Option (Fin n × ℝ)) → ℝ

/-- Deterministic non-adaptive `q`-query conditional sum-estimation algorithm under the
fallback-to-`D_{[n]}` oracle (`main.tex:123`). -/
@[ext]
public structure NonAdaptiveFallbackAlg (n q : ℕ) where
  /-- Fixed sequence of `q` query subsets chosen before observing any samples. -/
  queries : Fin q → Finset (Fin n)
  /-- Every query subset is nonempty. -/
  queries_nonempty : ∀ r : Fin q, (queries r).Nonempty
  /-- Estimator mapping the `q` fallback oracle responses to a total-weight estimate `W_hat ∈ ℝ`. -/
  estimator : (Fin q → Fin n × ℝ) → ℝ

/-- Transcript distribution of `A : NonAdaptiveCondAlg n q` on weight vector `w`. -/
public noncomputable def transcriptPMF {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : PMF (Fin q → Option (Fin n × ℝ)) :=
  piFin fun r => condOracleStep w hw (A.queries r)

/-- Semantic product characterization of `transcriptPMF`. -/
public lemma transcriptPMF_eq {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    transcriptPMF A w hw = piFin fun r => condOracleStep w hw (A.queries r) := by rfl

/-- Transcript distribution of `A : NonAdaptiveFallbackAlg n q` on weight vector `w`. -/
public noncomputable def fallbackTranscriptPMF {n q : ℕ} (A : NonAdaptiveFallbackAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) : PMF (Fin q → Fin n × ℝ) :=
  piFin fun r => condOracleFallbackStep w hw hW (A.queries r)

/-- Factor-`2` sum-estimation success probability of a deterministic algorithm `A` on `w`. -/
public noncomputable def factorTwoSuccessProb {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : ℝ :=
  ((transcriptPMF A w hw).toOuterMeasure
    {τ | totalWeight w / 2 ≤ A.estimator τ ∧ A.estimator τ ≤ 2 * totalWeight w}).toReal

/-- Semantic formula for `factorTwoSuccessProb`. -/
public lemma factorTwoSuccessProb_eq {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    factorTwoSuccessProb A w hw =
      ((transcriptPMF A w hw).toOuterMeasure
        {τ | totalWeight w / 2 ≤ A.estimator τ ∧ A.estimator τ ≤ 2 * totalWeight w}).toReal := by
  rfl

/-- Factor-`2` sum-estimation success probability of a deterministic fallback-oracle algorithm. -/
public noncomputable def fallbackFactorTwoSuccessProb {n q : ℕ} (A : NonAdaptiveFallbackAlg n q)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) : ℝ :=
  ((fallbackTranscriptPMF A w hw hW).toOuterMeasure
    {τ | totalWeight w / 2 ≤ A.estimator τ ∧ A.estimator τ ≤ 2 * totalWeight w}).toReal

/-- Factor-`2` success probability of a randomized non-adaptive `q`-query algorithm `(μ, algs)`. -/
public noncomputable def randomizedSuccessProb {n q : ℕ} {ι : Type*} [Fintype ι]
    (μ : PMF ι) (algs : ι → NonAdaptiveCondAlg n q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : ℝ :=
  ∑ idx : ι, (μ idx).toReal * factorTwoSuccessProb (algs idx) w hw

/-- Semantic formula for `randomizedSuccessProb`. -/
public lemma randomizedSuccessProb_eq {n q : ℕ} {ι : Type*} [Fintype ι]
    (μ : PMF ι) (algs : ι → NonAdaptiveCondAlg n q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    randomizedSuccessProb μ algs w hw =
      ∑ idx : ι, (μ idx).toReal * factorTwoSuccessProb (algs idx) w hw := by rfl

/-- Factor-`2` success probability of a randomized fallback-oracle non-adaptive algorithm. -/
public noncomputable def randomizedFallbackSuccessProb {n q : ℕ} {ι : Type*} [Fintype ι]
    (μ : PMF ι) (algs : ι → NonAdaptiveFallbackAlg n q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) : ℝ :=
  ∑ idx : ι, (μ idx).toReal * fallbackFactorTwoSuccessProb (algs idx) w hw hW

/-- Semantic formula for `randomizedFallbackSuccessProb`. -/
public lemma randomizedFallbackSuccessProb_eq {n q : ℕ} {ι : Type*} [Fintype ι]
    (μ : PMF ι) (algs : ι → NonAdaptiveFallbackAlg n q) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) :
    randomizedFallbackSuccessProb μ algs w hw hW =
      ∑ idx : ι, (μ idx).toReal * fallbackFactorTwoSuccessProb (algs idx) w hw hW := by rfl

/-- Simulate any `q`-query fallback-oracle algorithm using `2q` queries to the `none`-oracle:
queries `0..q-1` are `A.queries r`, and queries `q..2q-1` are `Finset.univ` (supplying exact
fallback samples from `D_{[n]}`). -/
public def simulateFallbackAlg {n q : ℕ} (hn : 0 < n) (A : NonAdaptiveFallbackAlg n q) :
    NonAdaptiveCondAlg n (2 * q) where
  queries r :=
    if h : r.1 < q then A.queries ⟨r.1, h⟩ else Finset.univ
  queries_nonempty r := by
    by_cases h : r.1 < q
    · simp only [h, ↓reduceDIte]; exact A.queries_nonempty ⟨r.1, h⟩
    · simp only [h, ↓reduceDIte]; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  estimator τ :=
    A.estimator fun r =>
      match τ ⟨r.1, by omega⟩ with
      | some p => p
      | none =>
        match τ ⟨q + r.1, by omega⟩ with
        | some p => p
        | none => (⟨0, hn⟩, 0)

/-- Exact simulation identity: `simulateFallbackAlg hn A` has the exact same factor-`2` success
probability as `A` on every positive-weight universe `w`. -/
public theorem factorTwoSuccessProb_simulateFallbackAlg {n q : ℕ} (hn : 0 < n)
    (A : NonAdaptiveFallbackAlg n q) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) :
    factorTwoSuccessProb (simulateFallbackAlg hn A) w hw =
      fallbackFactorTwoSuccessProb A w hw hW := by
  classical
  -- Map `τ : Fin (2*q) → Option (Fin n × ℝ)` to `Fin q → Fin n × ℝ`.
  let proj : (Fin (2 * q) → Option (Fin n × ℝ)) → (Fin q → Fin n × ℝ) := fun τ r =>
    match τ ⟨r.1, by omega⟩ with
    | some p => p
    | none =>
      match τ ⟨q + r.1, by omega⟩ with
      | some p => p
      | none => (⟨0, hn⟩, 0)
  have hmap : (transcriptPMF (simulateFallbackAlg hn A) w hw).map proj =
      fallbackTranscriptPMF A w hw hW := by
    -- Express both sides as `piFin` over `Fin q`.
    have hsplit :
        transcriptPMF (simulateFallbackAlg hn A) w hw =
          (piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
            (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              fun k : Fin (2 * q) =>
                if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩ := by
      ext τ
      have h1 :
          ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
            (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              fun k : Fin (2 * q) =>
                if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩) τ =
          (∏ r : Fin q, condOracleStep w hw (A.queries r) (τ ⟨r.1, by omega⟩)) *
            (∏ r : Fin q, condOracleStep w hw Finset.univ (τ ⟨q + r.1, by omega⟩)) := by
        let e : (Fin q → Option (Fin n × ℝ)) × (Fin q → Option (Fin n × ℝ)) ≃
            (Fin (2 * q) → Option (Fin n × ℝ)) :=
          { toFun := fun p k => if hk : k.1 < q then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - q, by omega⟩
            invFun := fun f => (fun r => f ⟨r.1, by omega⟩, fun r => f ⟨q + r.1, by omega⟩)
            left_inv := fun ⟨f₁, f₂⟩ => by
              ext r
              · simp [r.2]
              · have hnot : ¬ (q + r.1 < q) := by omega
                have hsub : q + r.1 - q = r.1 := by omega
                simp [hnot, hsub]
            right_inv := fun f => by
              funext k
              by_cases hk : k.1 < q
              · simp [hk]
              · have hadd : q + (k.1 - q) = k.1 := by omega
                simp [hk, hadd] }
        have hpair :
            ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
              (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
                e (τ₁, τ₂)) =
            ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
              (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
                (τ₁, τ₂)).map e := by
          rw [PMF.map_bind]
          congr 1
          funext τ₁
          rw [PMF.map_comp]
          rfl
        change (((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
            (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              e (τ₁, τ₂)) τ) = _
        rw [hpair, map_equiv_apply, bind_map_prodMk_apply, piFin_apply, piFin_apply]
        rfl
      rw [h1]
      unfold transcriptPMF
      rw [piFin_apply]
      let eqv : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← Equiv.prod_comp eqv, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hval : eqv (Sum.inl r) = ⟨r.1, by omega⟩ := Fin.ext (by simp [eqv])
        simp only [simulateFallbackAlg, hval, r.2, ↓reduceDIte]
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hval : eqv (Sum.inr r) = ⟨q + r.1, by omega⟩ :=
          Fin.ext (by simp [eqv, Nat.add_comm])
        have hnot : ¬ q + r.1 < q := by omega
        simp only [simulateFallbackAlg, hval, hnot, ↓reduceDIte]
    rw [hsplit, PMF.map_bind]
    have hcomp :
        ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
          (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
            proj (fun k : Fin (2 * q) =>
              if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩)) =
        piFin fun r : Fin q =>
          (condOracleStep w hw (A.queries r)).bind fun o₁ =>
            (condOracleStep w hw Finset.univ).map fun o₂ =>
              match o₁ with
              | some p => p
              | none => match o₂ with | some p => p | none => (⟨0, hn⟩, 0) := by
      have hproj_eq : ∀ (τ₁ τ₂ : Fin q → Option (Fin n × ℝ)),
          proj (fun k : Fin (2 * q) =>
            if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩) =
          fun r : Fin q =>
            match τ₁ r with
            | some p => p
            | none => match τ₂ r with | some p => p | none => (⟨0, hn⟩, 0) := by
        intro τ₁ τ₂
        funext r
        have hlt : r.1 < q := r.2
        have hnot : ¬ (q + r.1 < q) := by omega
        have hsub : q + r.1 - q = r.1 := by omega
        simp [proj, hlt, hnot, hsub]
      simp_rw [hproj_eq]
      have hpair := piFin_pair (fun r : Fin q => condOracleStep w hw (A.queries r))
        (fun _r : Fin q => condOracleStep w hw Finset.univ)
      have hmap_pair := congrArg (PMF.map fun (v : (Fin q → Option (Fin n × ℝ)) ×
          (Fin q → Option (Fin n × ℝ))) (r : Fin q) =>
        match v.1 r with
        | some p => p
        | none => match v.2 r with | some p => p | none => (⟨0, hn⟩, 0)) hpair
      rw [PMF.map_bind] at hmap_pair
      have hlhs :
          ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun y₁ =>
            ((piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun y₂ => (y₁, y₂)).map
              fun v r => match v.1 r with
                | some p => p
                | none => match v.2 r with | some p => p | none => (⟨0, hn⟩, 0)) =
          ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
            (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              fun r : Fin q =>
                match τ₁ r with
                | some p => p
                | none => match τ₂ r with | some p => p | none => (⟨0, hn⟩, 0)) := by
        congr 1; funext τ₁; rw [PMF.map_comp]; rfl
      rw [hlhs] at hmap_pair
      let comb : Option (Fin n × ℝ) × Option (Fin n × ℝ) → Fin n × ℝ := fun p =>
        match p.1 with
        | some x => x
        | none => match p.2 with | some x => x | none => (⟨0, hn⟩, 0)
      have hfn :
          ((fun (v : (Fin q → Option (Fin n × ℝ)) × (Fin q → Option (Fin n × ℝ))) (r : Fin q) =>
              match v.1 r with
              | some p => p
              | none => match v.2 r with | some p => p | none => (⟨0, hn⟩, 0)) ∘
            fun (v : Fin q → Option (Fin n × ℝ) × Option (Fin n × ℝ)) =>
              (fun j => (v j).1, fun j => (v j).2)) =
          fun v j => comb (v j) := rfl
      rw [hmap_pair, PMF.map_comp, hfn, ← piFin_map (g := fun _ => comb)]
      congr 1; funext r
      rw [PMF.map_bind]
      congr 1; funext o₁
      rw [PMF.map_comp]
      rfl
    have hrhs : ∀ r : Fin q,
        ((condOracleStep w hw (A.queries r)).bind fun o₁ =>
          (condOracleStep w hw Finset.univ).map fun o₂ =>
            match o₁ with
            | some p => p
            | none => match o₂ with | some p => p | none => (⟨0, hn⟩, 0)) =
        condOracleFallbackStep w hw hW (A.queries r) := by
      intro r
      unfold condOracleStep condOracleFallbackStep
      by_cases hS : 0 < subsetWeight w (A.queries r)
      · simp only [hS, ↓reduceDIte, PMF.bind_map]
        have hconst : ∀ i : Fin n,
            ((if h : 0 < subsetWeight w Finset.univ then
                (condWeightPMF w Finset.univ (fun i _ => hw i) h).map fun i => some (i, w i)
              else PMF.pure none).map fun _ => (i, w i)) = PMF.pure (i, w i) :=
          fun i => PMF.map_const _ _
        change (condWeightPMF w (A.queries r) (fun i _ => hw i) hS).bind
          (fun i => (if h : 0 < subsetWeight w Finset.univ then
              (condWeightPMF w Finset.univ (fun i _ => hw i) h).map fun i => some (i, w i)
            else PMF.pure none).map fun _ => (i, w i)) = _
        simp_rw [hconst]
        rfl
      · simp only [hS, ↓reduceDIte, PMF.pure_bind]
        have hpos : 0 < subsetWeight w Finset.univ := by simpa [subsetWeight_univ] using hW
        simp only [hpos, ↓reduceDIte, PMF.map_comp]
        have hcond_w :
            condWeightPMF w Finset.univ (fun i _ => hw i) hpos = weightPMF w hw hW := by
          ext i
          refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)).mp ?_
          rw [condWeightPMF_apply_toReal, weightPMF_apply_toReal]
          simp [subsetWeight_univ]
        rw [hcond_w]
        rfl
    have hstep_bind :
        ((piFin fun r : Fin q => condOracleStep w hw (A.queries r)).bind fun τ₁ =>
          ((piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
            fun k : Fin (2 * q) =>
              if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩).map proj) =
        fallbackTranscriptPMF A w hw hW := by
      have hsimp :
          ∀ τ₁ : Fin q → Option (Fin n × ℝ),
            ((piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              fun k : Fin (2 * q) =>
                if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩).map proj =
            (piFin fun _r : Fin q => condOracleStep w hw Finset.univ).map fun τ₂ =>
              proj (fun k : Fin (2 * q) =>
                if hk : k.1 < q then τ₁ ⟨k.1, hk⟩ else τ₂ ⟨k.1 - q, by omega⟩) := by
        intro τ₁; rw [PMF.map_comp]; rfl
      simp_rw [hsimp]
      rw [hcomp]
      unfold fallbackTranscriptPMF
      congr 1; funext r; exact hrhs r
    exact hstep_bind
  unfold factorTwoSuccessProb fallbackFactorTwoSuccessProb
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-! ### Bernoulli Prior, Binomial Chebyshev Bound & Coordinate Override -/

/-- Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`. -/
private noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      simp)

private lemma bernPMF_apply_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 true).toReal = p := by
  simp [bernPMF, ENNReal.toReal_ofReal hp0]

private lemma bernPMF_apply_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernPMF, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Product Bernoulli distribution `Bern(p)^n` on `Fin n → Bool`. -/
public noncomputable def bernVecPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → Bool) :=
  iid (bernPMF p hp0 hp1) n

/-- Indicator `{0, 1}` weight vector associated to a Boolean vector `b : Fin n → Bool`. -/
public def boolWeight {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i => if b i then 1 else 0

/-- Semantic evaluation of `boolWeight`. -/
public lemma boolWeight_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolWeight b i = if b i then 1 else 0 := by rfl

/-- Nonnegativity of `boolWeight`. -/
public lemma boolWeight_nonneg {n : ℕ} (b : Fin n → Bool) (i : Fin n) : 0 ≤ boolWeight b i := by
  by_cases h : b i <;> simp [boolWeight, h]

/-- Number of active (`true`) indices of `b` inside `S ⊆ Fin n`. -/
public def boolCount {n : ℕ} (S : Finset (Fin n)) (b : Fin n → Bool) : ℕ :=
  (S.filter fun i => b i = true).card

/-- Cardinality characterization of `boolCount`. -/
public lemma boolCount_eq_card {n : ℕ} (S : Finset (Fin n)) (b : Fin n → Bool) :
    boolCount S b = (S.filter fun i => b i = true).card := by rfl

/-- Subset weight of a binary vector equals its `boolCount`. -/
public lemma subsetWeight_boolWeight {n : ℕ} (b : Fin n → Bool) (S : Finset (Fin n)) :
    subsetWeight (boolWeight b) S = (boolCount S b : ℝ) := by
  change (∑ i ∈ S, boolWeight b i) = (boolCount S b : ℝ)
  simp only [boolWeight, boolCount, Finset.sum_boole]

/-- Override coordinates of `b` in `T` to `true`. -/
public def overrideTrue {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) : Fin n → Bool :=
  fun x => if x ∈ T then true else b x

/-- Pointwise evaluation of `overrideTrue`. -/
public lemma overrideTrue_apply {n : ℕ} (T : Finset (Fin n)) (b : Fin n → Bool) (x : Fin n) :
    overrideTrue T b x = if x ∈ T then true else b x := by rfl

/-- Active count decomposition after overriding coordinates in `T` to `true`. -/
public lemma boolCount_overrideTrue {n : ℕ} (S T : Finset (Fin n)) (b : Fin n → Bool) :
    boolCount S (overrideTrue T b) = (S ∩ T).card + boolCount (S \ T) b := by
  have hdisj : Disjoint (S ∩ T) ((S \ T).filter fun i => b i = true) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_inter] at hi1
    rw [Finset.mem_filter, Finset.mem_sdiff] at hi2
    exact hi2.1.2 hi1.2
  have hunion :
      (S.filter fun i => overrideTrue T b i = true) =
        (S ∩ T) ∪ ((S \ T).filter fun i => b i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      overrideTrue]
    by_cases hT : i ∈ T <;> simp [hT]
  simp only [boolCount, hunion, Finset.card_union_of_disjoint hdisj]

/-- Single-coordinate conditioning identity for `bernVecPMF`: fixing coordinate `a` to `true`
multiplies the expectation by `p`. -/
private lemma bernVec_sum_fix_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (if b a = true then f b else 0) =
      p * ∑ b : Fin n → Bool,
        (bernVecPMF n p hp0 hp1 b).toReal * f (Function.update b a true) := by
  have hpi : bernVecPMF n p hp0 hp1 = pi (fun _ : Fin n => bernPMF p hp0 hp1) := by
    ext b; rw [bernVecPMF, ← piFin_const, piFin_apply, pi_apply]
  have hrew :
      ∀ g : (Fin n → Bool) → ℝ,
        ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * g b =
          p * (∑ b : Fin n → Bool,
              (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1)
                a (PMF.pure true)) b).toReal * g b) +
          (1 - p) * (∑ b : Fin n → Bool,
              (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1)
                a (PMF.pure false)) b).toReal * g b) := by
    intro g
    have hbind : bernVecPMF n p hp0 hp1 =
        (bernPMF p hp0 hp1).bind fun val =>
          pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure val)) := by
      rw [hpi]
      exact (pi_bind_update (fun _ : Fin n => bernPMF p hp0 hp1) a).symm
    rw [hbind, sum_bind_mul, Fintype.sum_bool, bernPMF_apply_true, bernPMF_apply_false]
  rw [hrew (fun b => if b a = true then f b else 0)]
  -- On the `true` branch `b a = true`, on the `false` branch `b a = false`.
  have htrue_branch :
      ∑ b : Fin n → Bool,
        (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true)) b).toReal *
          (if b a = true then f b else 0) =
      ∑ b : Fin n → Bool,
        (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true)) b).toReal *
          f b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : b a = true
    · simp [hba]
    · have h0 : pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true)) b =
      0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp [Function.update_self, PMF.pure_apply, hba]
      simp [h0]
  have hfalse_branch :
      ∑ b : Fin n → Bool,
        (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure false)) b).toReal *
          (if b a = true then f b else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hba : b a = true
    · have h0 : pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure false)) b =
      0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp [Function.update_self, PMF.pure_apply, hba]
      simp [h0]
    · simp [hba]
  rw [htrue_branch, hfalse_branch, mul_zero, add_zero]
  congr 1
  rw [hrew (fun b => f (Function.update b a true))]
  have hupd_eq :
      ∀ (v : Bool),
        ∑ b : Fin n → Bool,
          (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure v)) b).toReal *
            f (Function.update b a true) =
        ∑ b : Fin n → Bool,
          (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true)) b).toReal *
            f b := by
    intro v
    have hmap_eq :
        (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure v))).map
          (fun b => Function.update b a true) =
        pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true)) := by
      ext c
      rw [PMF.map_apply, pi_apply]
      by_cases hca : c a = true
      · -- Only `b` agreeing with `c` off `a` and having `b a = v` contributes.
        let b₀ : Fin n → Bool := Function.update c a v
        rw [tsum_eq_single b₀]
        · have heq : Function.update b₀ a true = c := by
            funext i
            by_cases hi : i = a
            · subst hi; simp [hca]
            · simp [b₀, hi]
          have hcond : c = Function.update b₀ a true := heq.symm
          simp only [hcond, ↓reduceIte, pi_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i = a
          · subst hi; simp [b₀]
          · simp [b₀, hi]
        · intro b hb
          by_cases hba : b a = v
          · have hne : c ≠ Function.update b a true := by
              intro hEq
              apply hb
              funext i
              by_cases hi : i = a
              · subst hi; simp [b₀, hba]
              · have := congrFun hEq i
                simp only [b₀, Function.update_of_ne hi] at this ⊢
                exact this.symm
            simp only [hne, ↓reduceIte]
          · have h0 : pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure v)) b =
            0 := by
              rw [pi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
              simp [Function.update_self, PMF.pure_apply, hba]
            simp [h0]
      · have h0 : ∏ i : Fin n,
        Function.update (fun _ : Fin n => bernPMF p hp0 hp1) a (PMF.pure true) i (c i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          simp [Function.update_self, PMF.pure_apply, hca]
        rw [h0]
        refine tsum_eq_zero_iff.mpr fun b => ?_
        have hne : c ≠ Function.update b a true := by
          intro hEq
          have := congrFun hEq a
          simp [hca] at this
        simp only [hne, ↓reduceIte]
    rw [← sum_map_mul, hmap_eq]
  rw [hupd_eq true, hupd_eq false]
  ring

/-- Multi-coordinate conditioning identity for `bernVecPMF`: fixing all coordinates in `T` to
`true` multiplies the expectation by `p ^ T.card` and replaces `b` with `overrideTrue T b`. -/
public lemma bernVec_override_sum {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    ∑ b : Fin n → Bool,
        (bernVecPMF n p hp0 hp1 b).toReal * (if ∀ x ∈ T, b x = true then f b else 0) =
      p ^ T.card * ∑ b : Fin n → Bool,
        (bernVecPMF n p hp0 hp1 b).toReal * f (overrideTrue T b) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have hov : ∀ b : Fin n → Bool, overrideTrue ∅ b = b := fun b => by
      funext i; simp [overrideTrue]
    simp [hov]
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    have hsplit :
        ∀ b : Fin n → Bool,
          (if ∀ x ∈ insert a T, b x = true then f b else 0) =
          if b a = true then (if ∀ x ∈ T, b x = true then f b else 0) else 0 := by
      intro b
      by_cases hba : b a = true
      · simp [hba]
      · simp [hba]
    simp_rw [hsplit]
    rw [bernVec_sum_fix_one hp0 hp1 a]
    have hupd_mem :
        ∀ b : Fin n → Bool,
          (if ∀ x ∈ T, Function.update b a true x = true then f (Function.update b a true) else 0) =
          if ∀ x ∈ T, b x = true then f (Function.update b a true) else 0 := by
      intro b
      have hiff : (∀ x ∈ T, Function.update b a true x = true) ↔ ∀ x ∈ T, b x = true := by
        refine forall₂_congr fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [Function.update, hne]
      simp only [hiff]
    simp_rw [hupd_mem]
    rw [ih (fun b => f (Function.update b a true)), ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    funext x
    by_cases hxa : x = a
    · subst hxa; simp [overrideTrue]
    · simp [overrideTrue, Function.update, hxa]

/-- Second-moment / Chebyshev tail inequality for `boolCount S` under `bernVecPMF n p`. -/
public lemma bernVec_chebyshev {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) {t : ℝ} (ht : 0 < t) :
    ((bernVecPMF n p hp0 hp1).toOuterMeasure
      {b | t ≤ |(boolCount S b : ℝ) - p * (S.card : ℝ)|}).toReal ≤
      p * (S.card : ℝ) / t ^ 2 := by
  classical
  let Z : Fin n → Bool → ℝ := fun _ x => (if x then (1 : ℝ) else 0) - p
  have hZ_mean : ∀ i : Fin n, ∑ x : Bool, (bernPMF p hp0 hp1 x).toReal * Z i x = 0 := by
    intro i
    rw [Fintype.sum_bool, bernPMF_apply_true, bernPMF_apply_false]
    simp [Z]; ring
  have hZ_var : ∀ i : Fin n,
      ∑ x : Bool, (bernPMF p hp0 hp1 x).toReal * (Z i x) ^ 2 = p * (1 - p) := by
    intro i
    rw [Fintype.sum_bool, bernPMF_apply_true, bernPMF_apply_false]
    simp [Z]; ring
  have hdiff : ∀ b : Fin n → Bool,
      (boolCount S b : ℝ) - p * (S.card : ℝ) = ∑ i ∈ S, Z i (b i) := by
    intro b
    rw [← subsetWeight_boolWeight]
    change (∑ i ∈ S, boolWeight b i) - p * (S.card : ℝ) = ∑ i ∈ S, Z i (b i)
    simp only [boolWeight, Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hpair_zero : ∀ i j : Fin n, i ≠ j →
      ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z j (b j)) = 0 := by
    intro i j hij
    have hpi : bernVecPMF n p hp0 hp1 = pi (fun _ : Fin n => bernPMF p hp0 hp1) := by
      ext b; rw [bernVecPMF, ← piFin_const, piFin_apply, pi_apply]
    have hbind : bernVecPMF n p hp0 hp1 =
        (bernPMF p hp0 hp1).bind fun val =>
          pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) := by
      rw [hpi]
      exact (pi_bind_update (fun _ : Fin n => bernPMF p hp0 hp1) i).symm
    rw [hbind, sum_bind_mul]
    have hinner : ∀ val : Bool,
        ∑ b : Fin n → Bool,
          (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) b).toReal *
            (Z i (b i) * Z j (b j)) = 0 := by
      intro val
      have hfix : ∀ b : Fin n → Bool,
          (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) b).toReal *
            (Z i (b i) * Z j (b j)) =
          Z i val *
            ((pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) b).toReal *
              Z j (b j)) := by
        intro b
        by_cases hbi : b i = val
        · rw [hbi]; ring
        · have h0 :
              pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) b = 0 := by
            rw [pi_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [Function.update_self, PMF.pure_apply, hbi]
          simp [h0]
      simp_rw [hfix, ← Finset.mul_sum]
      have hmap :
          (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val))).map
            (fun b => b j) = bernPMF p hp0 hp1 := by
        rw [pi_map_eval]
        simp [Function.update, Ne.symm hij]
      have h0 :
          ∑ b : Fin n → Bool,
            (pi (Function.update (fun _ : Fin n => bernPMF p hp0 hp1) i (PMF.pure val)) b).toReal *
              Z j (b j) = 0 := by
        rw [← sum_map_mul, hmap]
        exact hZ_mean j
      rw [h0, mul_zero]
    rw [Fintype.sum_bool, hinner true, hinner false]
    ring
  have hdiag : ∀ i : Fin n,
      ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z i (b i)) =
        p * (1 - p) := by
    intro i
    have hmap : (bernVecPMF n p hp0 hp1).map (fun b => b i) = bernPMF p hp0 hp1 :=
      iid_map_eval (bernPMF p hp0 hp1) i
    calc
      ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z i (b i))
        = ∑ x : Bool, (((bernVecPMF n p hp0 hp1).map (fun b => b i)) x).toReal * (Z i x) ^ 2 := by
            rw [sum_map_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ x : Bool, (bernPMF p hp0 hp1 x).toReal * (Z i x) ^ 2 := by rw [hmap]
      _ = p * (1 - p) := hZ_var i
  have hvar :
      ∑ b : Fin n → Bool,
          (bernVecPMF n p hp0 hp1 b).toReal * ((boolCount S b : ℝ) - p * (S.card : ℝ)) ^ 2 =
        p * (1 - p) * (S.card : ℝ) := by
    simp_rw [hdiff, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ i ∈ S, ∑ b : Fin n → Bool,
          ∑ j ∈ S, (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z j (b j)) =
        ∑ i ∈ S, ∑ j ∈ S,
          ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z j (b j)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ i ∈ S,
        ∑ j ∈ S, ∑ b : Fin n → Bool,
          (bernVecPMF n p hp0 hp1 b).toReal * (Z i (b i) * Z j (b j)) = p * (1 - p) := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji; exact hpair_zero i j (Ne.symm hji)
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Apply Markov's inequality on `((boolCount S b) - p * S.card)^2`.
  have hmarkov :
      t ^ 2 * ((bernVecPMF n p hp0 hp1).toOuterMeasure
        {b | t ≤ |(boolCount S b : ℝ) - p * (S.card : ℝ)|}).toReal ≤
      p * (S.card : ℝ) := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    calc
      ∑ b : Fin n → Bool, t ^ 2 *
          (if b ∈ {b | t ≤ |(boolCount S b : ℝ) - p * (S.card : ℝ)|}
           then (bernVecPMF n p hp0 hp1 b).toReal else 0)
        ≤ ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal *
            ((boolCount S b : ℝ) - p * (S.card : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : b ∈ {b | t ≤ |(boolCount S b : ℝ) - p * (S.card : ℝ)|}
          · simp only [hb, ↓reduceIte]
            rw [Set.mem_ofPred_eq] at hb
            have hsq : t ^ 2 ≤ ((boolCount S b : ℝ) - p * (S.card : ℝ)) ^ 2 := by
              have h1 := mul_self_le_mul_self ht.le hb
              rwa [← sq, ← sq, sq_abs] at h1
            nlinarith [ENNReal.toReal_nonneg (a := bernVecPMF n p hp0 hp1 b)]
          · simp only [hb, ↓reduceIte, mul_zero]
            exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      _ = p * (1 - p) * (S.card : ℝ) := hvar
      _ ≤ p * (S.card : ℝ) := by
          have hp2 : 0 ≤ p * p * (S.card : ℝ) := by positivity
          linarith
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  linarith

/-- Union bound on small-subset hit probability under `bernVecPMF n p`:
`Pr[0 < boolCount S b] ≤ p * S.card`. -/
public lemma bernVec_hit_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    ((bernVecPMF n p hp0 hp1).toOuterMeasure {b | 0 < boolCount S b}).toReal ≤
      p * (S.card : ℝ) := by
  have hmean :
      ∑ b : Fin n → Bool, (bernVecPMF n p hp0 hp1 b).toReal * (boolCount S b : ℝ) =
        p * (S.card : ℝ) := by
    have hrew : ∀ b, (boolCount S b : ℝ) = ∑ i ∈ S, if b i = true then (1 : ℝ) else 0 := by
      intro b; simp [boolCount]
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i ∈ S,
        ∑ b : Fin n → Bool,
          (bernVecPMF n p hp0 hp1 b).toReal * (if b i = true then (1 : ℝ) else 0) = p := by
      intro i _
      have hmap : (bernVecPMF n p hp0 hp1).map (fun b => b i) = bernPMF p hp0 hp1 :=
        iid_map_eval (bernPMF p hp0 hp1) i
      rw [← sum_map_mul (f := fun b : Fin n → Bool => b i)
        (score := fun x : Bool => if x = true then (1 : ℝ) else 0),
        hmap, Fintype.sum_bool, bernPMF_apply_true]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [toOuterMeasure_apply_toReal, ← hmean]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b ∈ {b | 0 < boolCount S b}
  · simp only [hb, ↓reduceIte]
    rw [Set.mem_ofPred_eq] at hb
    have h1 : (1 : ℝ) ≤ (boolCount S b : ℝ) := by exact_mod_cast hb
    nlinarith [ENNReal.toReal_nonneg (a := bernVecPMF n p hp0 hp1 b)]
  · simp only [hb, ↓reduceIte]
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-! ### Query Scales, Blocked Windows, and Geometric Sums -/

private lemma exists_mul_eight_pow_gt (n : ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ j : ℕ, n < S.card * 8 ^ (j + 1) := by
  refine ⟨n, ?_⟩
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have h2 : n < 8 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (by norm_num))
  exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_left _ h1)

/-- Cardinality scale `j` of a nonempty subset `S ⊆ Fin n`: the unique `j : ℕ` satisfying
`S.card * 8^j ≤ n < S.card * 8^(j + 1)`. -/
public noncomputable def queryScale (n : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty) : ℕ := by
  classical
  exact Nat.find (exists_mul_eight_pow_gt n hS)

/-- Cardinality scale bracket `S.card * 8^(queryScale n S hS) ≤ n < S.card * 8^(queryScale + 1)`. -/
public lemma queryScale_spec (n : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    S.card * 8 ^ (queryScale n S hS) ≤ n ∧ n < S.card * 8 ^ (queryScale n S hS + 1) := by
  classical
  refine ⟨?_, Nat.find_spec (exists_mul_eight_pow_gt n hS)⟩
  cases hq : queryScale n S hS with
  | zero =>
    simp only [pow_zero, mul_one]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  | succ j' =>
    have hnot := Nat.find_min (exists_mul_eight_pow_gt n hS) (show j' < queryScale n S hS by omega)
    exact Nat.le_of_not_lt hnot

/-- Blocked window of scales around scale `j` occupied by `m` queries. -/
private def badWindow (j m : ℕ) : Finset ℕ :=
  Finset.Icc (j - (15 + 3 * Nat.log 2 (m + 1))) (j + (15 + 3 * Nat.log 2 (m + 1)))

private lemma card_badWindow_le (j m : ℕ) (hm : 1 ≤ m) :
    (badWindow j m).card ≤ 37 * m := by
  unfold badWindow
  rw [Nat.card_Icc]
  have hlog : Nat.log 2 (m + 1) ≤ m := by
    have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_pow_self (by norm_num)
    have h2 : Nat.log 2 (m + 1) < m + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h1
    omega
  omega

/-- Number of queries of `A` at cardinality scale `j`. -/
public noncomputable def scaleCount {n q : ℕ} (A : NonAdaptiveCondAlg n q) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : Fin q =>
    queryScale n (A.queries r) (A.queries_nonempty r) = j).card

/-- Set of scales blocked by any query of `A`. -/
public noncomputable def badScales {n q : ℕ} (A : NonAdaptiveCondAlg n q) : Finset ℕ := by
  classical
  let occ : Finset ℕ :=
    Finset.univ.image fun r : Fin q => queryScale n (A.queries r) (A.queries_nonempty r)
  exact occ.biUnion fun j => badWindow j (scaleCount A j)

/-- Upper bound on the number of blocked scales of a `q`-query algorithm. -/
public lemma card_badScales_le {n q : ℕ} (A : NonAdaptiveCondAlg n q) :
    (badScales A).card ≤ 37 * q := by
  classical
  let occ : Finset ℕ :=
    Finset.univ.image fun r : Fin q => queryScale n (A.queries r) (A.queries_nonempty r)
  have hsum_counts : ∑ j ∈ occ, scaleCount A j = q := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin q))) (t := occ)
      (f := fun r : Fin q => queryScale n (A.queries r) (A.queries_nonempty r))
      (fun r _ => Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    simpa [scaleCount] using hpart.symm
  calc
    (badScales A).card
      ≤ ∑ j ∈ occ, (badWindow j (scaleCount A j)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ occ, 37 * scaleCount A j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
        have hpos : 1 ≤ scaleCount A (queryScale n (A.queries r) (A.queries_nonempty r)) :=
          Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
        exact card_badWindow_le _ _ hpos
    _ = 37 * ∑ j ∈ occ, scaleCount A j := by rw [← Finset.mul_sum]
    _ = 37 * q := by rw [hsum_counts]

/-- Key geometric sum bound: if `k ∉ badScales A`, then
`∑_{r : j_r < k} 1 / 2^(k - j_r - 1) ≤ 1 / 4096` and
`∑_{r : j_r > k} 1 / 2^(j_r - k - 1) ≤ 1 / 4096`. -/
public lemma unblocked_geom_sums {n q : ℕ} (A : NonAdaptiveCondAlg n q) {k : ℕ}
    (hk : k ∉ badScales A) :
    let Qbig := Finset.univ.filter fun r : Fin q =>
      queryScale n (A.queries r) (A.queries_nonempty r) < k
    let Qsmall := Finset.univ.filter fun r : Fin q =>
      k < queryScale n (A.queries r) (A.queries_nonempty r)
    (∀ r : Fin q, queryScale n (A.queries r) (A.queries_nonempty r) ≠ k) ∧
    (∑ r ∈ Qbig, (1 : ℝ) / (2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) - 1)) ≤
      1 / 4096 ∧
    (∑ r ∈ Qsmall,
        (1 : ℝ) / (2 : ℝ) ^ (queryScale n (A.queries r) (A.queries_nonempty r) - k - 1)) ≤
      1 / 4096 := by
  classical
  intro Qbig Qsmall
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  have hdist : ∀ j : ℕ, 1 ≤ scaleCount A j →
      (j < k → 16 + 3 * Nat.log 2 (scaleCount A j + 1) ≤ k - j) ∧
      (k < j → 16 + 3 * Nat.log 2 (scaleCount A j + 1) ≤ j - k) ∧
      j ≠ k := by
    intro j hj
    have hj_occ : j ∈ Finset.univ.image sc := by
      rcases Finset.card_pos.mp hj with ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
    have hnot : k ∉ badWindow j (scaleCount A j) := by
      intro hmem
      exact hk (Finset.mem_biUnion.mpr ⟨j, hj_occ, hmem⟩)
    simp only [badWindow, Finset.mem_Icc, not_and_or, not_le] at hnot
    refine ⟨fun hjk => by omega, fun hkj => by omega, fun heq => ?_⟩
    subst heq
    omega
  -- Helper: finite sum of `2^{-(d + 12)/2}` over `d ∈ S ⊆ {d | 16 ≤ d}` is at most `1 / 4096`.
  have hhalf_sum : ∀ (S : Finset ℕ), (∀ d ∈ S, 16 ≤ d) →
      ∑ d ∈ S, (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) ≤ 1 / 4096 := by
    intro S hS
    -- Map `d ↦ (d + 12) / 2`; each `a ≥ 14` has fiber size at most `2`.
    let N := S.sup (fun d => (d + 12) / 2) + 1
    have hsub : S ⊆ (Finset.Ico 14 N).biUnion fun a => ({2 * a - 12, 2 * a - 11} : Finset ℕ) := by
      intro d hd
      have hd16 := hS d hd
      set a := (d + 12) / 2
      have ha14 : 14 ≤ a := by omega
      have haN : a < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun d => (d + 12) / 2) hd)
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha14, haN⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsum_union_le : ∀ (A B : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
        ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
      intro A B f hf
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
      have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    have hsum_biUnion_le : ∀ (T : Finset ℕ) (g : ℕ → Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
        ∑ x ∈ T.biUnion g, f x ≤ ∑ a ∈ T, ∑ x ∈ g a, f x := by
      intro T g f hf
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact le_trans (hsum_union_le _ _ f hf) (add_le_add le_rfl ih)
    have hpair_le : ∀ a : ℕ, 14 ≤ a →
        ∑ d ∈ ({2 * a - 12, 2 * a - 11} : Finset ℕ), (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) ≤
          2 * ((1 : ℝ) / 2) ^ a := by
      intro a ha
      have h1 : ((2 * a - 12) + 12) / 2 = a := by omega
      have h2 : ((2 * a - 11) + 12) / 2 = a := by omega
      have hne : 2 * a - 12 ≠ 2 * a - 11 := by omega
      rw [Finset.sum_pair hne, h1, h2, one_div_pow]
      ring_nf; rfl
    have hgeom : ∑ a ∈ Finset.Ico 14 N, ((1 : ℝ) / 2) ^ a ≤ ((1 : ℝ) / 2) ^ 13 := by
      by_cases hN : N ≤ 14
      · have hempty : Finset.Ico 14 N = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        positivity
      · push Not at hN
        obtain ⟨L, hNL⟩ : ∃ L, N = 14 + L := ⟨N - 14, by omega⟩
        rw [hNL]
        have hshift :
            ∑ a ∈ Finset.Ico 14 (14 + L), ((1 : ℝ) / 2) ^ a =
              ((1 : ℝ) / 2) ^ 14 * ∑ t ∈ Finset.range L, ((1 : ℝ) / 2) ^ t := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          have hsub_eq : 14 + L - 14 = L := by omega
          rw [hsub_eq]
          refine Finset.sum_congr rfl fun t _ => by rw [pow_add]
        rw [hshift, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
        have hpow_nn : 0 ≤ ((1 : ℝ) / 2) ^ L := by positivity
        have hbound : (((1 : ℝ) / 2) ^ L - 1) / ((1 : ℝ) / 2 - 1) ≤ 2 := by
          have : (((1 : ℝ) / 2) ^ L - 1) / ((1 : ℝ) / 2 - 1) = 2 * (1 - ((1 : ℝ) / 2) ^ L) := by
            ring
          linarith
        have hstep : ((1 : ℝ) / 2) ^ 14 * 2 = ((1 : ℝ) / 2) ^ 13 := by norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 14]
    calc
      ∑ d ∈ S, (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2)
        ≤ ∑ d ∈ (Finset.Ico 14 N).biUnion fun a => ({2 * a - 12, 2 * a - 11} : Finset ℕ),
            (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ a ∈ Finset.Ico 14 N,
            ∑ d ∈ ({2 * a - 12, 2 * a - 11} : Finset ℕ), (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) :=
            hsum_biUnion_le _ _ _ fun _ => by positivity
      _ ≤ ∑ a ∈ Finset.Ico 14 N, 2 * ((1 : ℝ) / 2) ^ a :=
            Finset.sum_le_sum fun a ha => hpair_le a (Finset.mem_Ico.mp ha).1
      _ = 2 * ∑ a ∈ Finset.Ico 14 N, ((1 : ℝ) / 2) ^ a := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((1 : ℝ) / 2) ^ 13 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = 1 / 4096 := by norm_num
  -- Per-scale bound: `m / 2^(d - 1) ≤ 1 / 2^((d + 12) / 2)` when `16 + 3 * Nat.log 2 (m + 1) ≤ d`.
  have hscale_bound : ∀ {m d : ℕ}, 1 ≤ m → 16 + 3 * Nat.log 2 (m + 1) ≤ d →
      (m : ℝ) / (2 : ℝ) ^ (d - 1) ≤ (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) := by
    intro m d hm hd
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
      have h1 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (m + 1)
      exact_mod_cast (show m ≤ 2 ^ (Nat.log 2 (m + 1) + 1) by omega)
    have hexp : Nat.log 2 (m + 1) + 1 + (d + 12) / 2 ≤ d - 1 := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      (m : ℝ) * (2 : ℝ) ^ ((d + 12) / 2)
        ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) * (2 : ℝ) ^ ((d + 12) / 2) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1 + (d + 12) / 2) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hexp
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hpos : 1 ≤ scaleCount A (sc r) :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
    exact (hdist (sc r) hpos).2.2
  · -- Group `Qbig` by distance `d = k - sc r`.
    let Dbig : Finset ℕ := Qbig.image fun r => k - sc r
    have hpart :
        ∑ r ∈ Qbig, (1 : ℝ) / (2 : ℝ) ^ (k - sc r - 1) =
          ∑ d ∈ Dbig, ((Qbig.filter fun r => k - sc r = d).card : ℝ) / (2 : ℝ) ^ (d - 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => k - sc r)
        (fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcongr :
          ∑ r ∈ Qbig.filter (fun r => k - sc r = d), (1 : ℝ) / (2 : ℝ) ^ (k - sc r - 1) =
          ∑ _r ∈ Qbig.filter (fun r => k - sc r = d), (1 : ℝ) / (2 : ℝ) ^ (d - 1) :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hpart]
    have hterm_le : ∀ d ∈ Dbig,
        ((Qbig.filter fun r => k - sc r = d).card : ℝ) / (2 : ℝ) ^ (d - 1) ≤
          (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r₀, hr₀, rfl⟩
      have hlt : sc r₀ < k := (Finset.mem_filter.mp hr₀).2
      have hcard_eq : (Qbig.filter fun r => k - sc r = k - sc r₀).card = scaleCount A (sc r₀) := by
        congr 1
        ext r
        simp only [Qbig, sc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; omega
        · intro h; rw [h]; exact ⟨hlt, rfl⟩
      rw [hcard_eq]
      have hpos : 1 ≤ scaleCount A (sc r₀) :=
        Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
      exact hscale_bound hpos ((hdist (sc r₀) hpos).1 hlt)
    have hD16 : ∀ d ∈ Dbig, 16 ≤ d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r₀, hr₀, rfl⟩
      have hlt : sc r₀ < k := (Finset.mem_filter.mp hr₀).2
      have hpos : 1 ≤ scaleCount A (sc r₀) :=
        Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
      have := (hdist (sc r₀) hpos).1 hlt
      omega
    exact le_trans (Finset.sum_le_sum hterm_le) (hhalf_sum Dbig hD16)
  · -- Group `Qsmall` by distance `d = sc r - k`.
    let Dsmall : Finset ℕ := Qsmall.image fun r => sc r - k
    have hpart :
        ∑ r ∈ Qsmall, (1 : ℝ) / (2 : ℝ) ^ (sc r - k - 1) =
          ∑ d ∈ Dsmall, ((Qsmall.filter fun r => sc r - k = d).card : ℝ) / (2 : ℝ) ^ (d - 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => sc r - k)
        (fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcongr :
          ∑ r ∈ Qsmall.filter (fun r => sc r - k = d), (1 : ℝ) / (2 : ℝ) ^ (sc r - k - 1) =
          ∑ _r ∈ Qsmall.filter (fun r => sc r - k = d), (1 : ℝ) / (2 : ℝ) ^ (d - 1) :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hpart]
    have hterm_le : ∀ d ∈ Dsmall,
        ((Qsmall.filter fun r => sc r - k = d).card : ℝ) / (2 : ℝ) ^ (d - 1) ≤
          (1 : ℝ) / (2 : ℝ) ^ ((d + 12) / 2) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r₀, hr₀, rfl⟩
      have hgt : k < sc r₀ := (Finset.mem_filter.mp hr₀).2
      have hcard_eq :
          (Qsmall.filter fun r => sc r - k = sc r₀ - k).card = scaleCount A (sc r₀) := by
        congr 1
        ext r
        simp only [Qsmall, sc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; omega
        · intro h; rw [h]; exact ⟨hgt, rfl⟩
      rw [hcard_eq]
      have hpos : 1 ≤ scaleCount A (sc r₀) :=
        Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
      exact hscale_bound hpos ((hdist (sc r₀) hpos).2.1 hgt)
    have hD16 : ∀ d ∈ Dsmall, 16 ≤ d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r₀, hr₀, rfl⟩
      have hgt : k < sc r₀ := (Finset.mem_filter.mp hr₀).2
      have hpos : 1 ≤ scaleCount A (sc r₀) :=
        Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
      have := (hdist (sc r₀) hpos).2.1 hgt
      omega
    exact le_trans (Finset.sum_le_sum hterm_le) (hhalf_sum Dsmall hD16)

/-- Finite union bound for `PMF.toOuterMeasure`. -/
public lemma toOuterMeasure_biUnion_finset_le {α ι : Type*} (p : PMF α)
    (s : Finset ι) (f : ι → Set α) :
    p.toOuterMeasure (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, p.toOuterMeasure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (MeasureTheory.measure_union_le _ _) (add_le_add le_rfl ih)

/-- Point mass of `p.map some` at `some a`. -/
public lemma map_some_apply {α : Type*} (p : PMF α) (a : α) :
    (p.map some) (some a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

/-- Pairwise coordinate joint probability under a product PMF `pi p`. -/
public lemma toOuterMeasure_pi_pair {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i))
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (x₁ : α i₁) (x₂ : α i₂) :
    ((pi p).toOuterMeasure {f | f i₁ = x₁ ∧ f i₂ = x₂}).toReal =
      (p i₁ x₁).toReal * (p i₂ x₂).toReal := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [toOuterMeasure_apply_toReal]
  let g : ∀ i, α i → ℝ := fun i y =>
    if h1 : i = i₁ then (if y = h1 ▸ x₁ then (p i y).toReal else 0)
    else if h2 : i = i₂ then (if y = h2 ▸ x₂ then (p i y).toReal else 0)
    else (p i y).toReal
  trans (∑ f : ∀ i, α i, ∏ i : ι, g i (f i))
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [pi_apply, ENNReal.toReal_prod]
    by_cases hf : f i₁ = x₁ ∧ f i₂ = x₂
    · simp only [Set.mem_ofPred_eq, hf, and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h1 : i = i₁
      · subst h1; simp [g, hf.1]
      · by_cases h2 : i = i₂
        · subst h2; simp [g, h1, hf.2]
        · simp only [g, h1, h2, ↓reduceDIte]
    · simp only [Set.mem_ofPred_eq, hf, ↓reduceIte]
      rw [not_and_or] at hf
      rcases hf with h1 | h2
      · symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
        simp [g, h1]
      · symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₂) ?_
        simp [g, hne.symm, h2]
  rw [← Fintype.prod_sum]
  have hfac : ∀ i : ι,
      ∑ y : α i, g i y =
        if i = i₁ then (p i₁ x₁).toReal
        else if i = i₂ then (p i₂ x₂).toReal
        else 1 := by
    intro i
    by_cases h1 : i = i₁
    · subst h1
      simp only [g, ↓reduceDIte, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases h2 : i = i₂
      · subst h2
        simp only [g, h1, ↓reduceDIte, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [g, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact sum_toReal (p i)
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂_mem]
  have hrest :
      ∏ i ∈ (Finset.univ.erase i₁).erase i₂,
        (if i = i₁ then (p i₁ x₁).toReal else if i = i₂ then (p i₂ x₂).toReal else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hi₁, hi₂]
  simp [hne.symm, hrest]


end Papers.arxiv_2504_15153
