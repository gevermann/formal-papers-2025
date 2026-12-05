module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.DAGReduction
public import «Papers».arxiv_2508_20302.PhaseHelpers

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Phase Weighted Hopset Reduction (Lemma 3.6)

Formalizes Section 3.2's single-phase weighted hopset algorithm (`main.tex:462-501`):

- Effective hopbound reduction factor `lamPrime`.
- Single-sample LDD + bidirected star augmentation + `dagReduction` + scale-up (`oneSampleHopset`).
- `R`-repetition parallel amplification (`onePhasePMF`).
- Lemma 3.6 (`lem:onephase`, `onePhasePMF_spec`): deterministic distance preservation, general-`a`
  and small-`a` size bounds, parallel work/depth/oracle cost bounds, and `1 - (1 / 2)^R`
  path-shortcutting guarantee.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.lamPrime`: per-epoch hopbound reduction factor `λ'`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.oneSampleHopset`: single LDD sample post-processing.
- `Papers.«arxiv-2508.20302».WeightedDigraph.onePhasePMF`: `R`-repetition weighted phase.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.onePhasePMF_spec`: Lemma 3.6 (`lem:onephase`).
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Single-Phase Hopset Reduction (Lemma 3.6, `lem:onephase`) -/

/-- Effective per-epoch hopbound reduction factor `λ'` (`main.tex:441`):
`min(ε, 1) * λ / (14400 * (deg + 3) * (log n)^2)`. -/
noncomputable def lamPrime (n deg lam : ℕ) (eps : ℝ) : ℝ :=
  min eps 1 * (lam : ℝ) / (14400 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)

/-- Semantic formula for `lamPrime`. -/
theorem lamPrime_eq (n deg lam : ℕ) (eps : ℝ) :
    lamPrime n deg lam eps =
      min eps 1 * (lam : ℝ) / (14400 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  rfl

/-- Positivity of `lamPrime` for `n ≥ 9`, `lam ≥ 1`, `eps > 0`. -/
theorem lamPrime_pos {n deg lam : ℕ} {eps : ℝ} (hn : 9 ≤ n) (hlam : 1 ≤ lam) (heps : 0 < eps) :
    0 < lamPrime n deg lam eps := by
  unfold lamPrime
  have hmin : 0 < min eps 1 := lt_min heps zero_lt_one
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  positivity

/-- Deterministic post-processing of a single LDD sample `out` in phase `j` (`main.tex:464`):
adds bidirected stars of length `d` on `out.blocks`, runs `dagReduction` on `(G_j - Erem) ∪ stars`,
and scales up `stars ∪ E_dag` by `σ`. -/
noncomputable def oneSampleHopset [Fintype V] [DecidableEq V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (σ d : ℕ+) (out : LddOut V) : WeightedDigraph V × ParCost :=
  let Gj := G.scaleDown σ
  let stars := blockStars out.blocks d
  let Gstar := (Gj.deleteEdges out.cutEdges).union stars
  let dagRes := dagReduction oracle Gstar out.blocks
  ((stars.union dagRes.1).scaleUp σ, ParCost.seq out.cost dagRes.2)

/-- Single-phase algorithm for scale `j` (`main.tex:462-465`): runs `R` independent LDD samples
in parallel, post-processes each with `oneSampleHopset`, and outputs the union of their hopsets
with parallel cost accounting. -/
noncomputable def onePhasePMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (deg j R : ℕ) : PMF (WeightedDigraph V × ParCost) :=
  let σ := scaleFactor eps j
  let d : ℕ+ := ⟨max 1 (lam * h / 2), by omega⟩
  (iid (lddPMF (G.scaleDown σ) deg d.1) R).map fun ω ↦
    let samples := (List.finRange R).map fun r ↦ oneSampleHopset oracle G σ d (ω r)
    (unionList (samples.map Prod.fst), ParCost.parList (samples.map Prod.snd))

/-- **Lemma 3.6 (`lem:onephase`, `main.tex:468-501`)**:
for any weighted graph `G` on `n ≥ 9` vertices, parameters `lam, h ≥ 9`, `ε > 0`, `a, b ≥ 0`,
`lam * h / 2 ≤ n ^ deg`, scale `j`, and repetition count `R`:
1. **Deterministic support invariants**: every `(E_j, cost)` in
   `(onePhasePMF oracle G deg j R).support` satisfies:
   - distance preservation `∀ u v, G.dist u v ≤ (G.union E_j).dist u v`,
   - general-`a` edge count bound
     `E_j.edgeCount ≤ R * (2 * |V_nonIso| + (1 + a)^T_DAG * (m + 2 * |V_nonIso| + T_DAG * b))`,
   - small-`a` edge count bound (when `a * T_DAG ≤ 1`):
     `E_j.edgeCount ≤ R * (2 * |V_nonIso| + 3 * T_DAG * (a * (m + 2 * |V_nonIso|) + b))`,
   - `cost.seqOracleCalls ≤ R * T_DAG`,
   - `cost.maxOracleEdges ≤ E_j.edgeCount + G.edgeCount + 2 * G.nonIsolated.card`,
   - `cost.addWork ≤ R * ((lddLevels n + 1) * (4 * lddSampleCount n deg * (G.edgeCount + n)))`,
   - `cost.addDepth ≤ (lddLevels n + 1) * (lam * h / 2 + 1)`.
2. **High-probability path shortcutting**: for any `u, v : V` and any walk `p : Walk G u v` with
   `1 ≤ p.hopLength` and `2^j ≤ ℓ(p) / |p| ≤ 2^(j+1)`, the probability that `G ∪ E_j` fails to
   contain a walk `q` from `u` to `v` with
   `q.hopLength ≤ p.hopLength / lamPrime n deg lam eps + h` and
   `q.weight ≤ (1 + eps)^(T_DAG + 2) * p.weight` is at most `(1 / 2) ^ R`. -/
theorem onePhasePMF_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ} (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) {deg : ℕ} (j R : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (heps : 0 < eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V ^ deg) :
    let T_DAG := dagIters (groupFactor lam h) (Fintype.card V)
    let μ := onePhasePMF oracle G deg j R
    (∀ res ∈ μ.support,
      (∀ u v : V, G.dist u v ≤ (G.union res.1).dist u v) ∧
      (res.1.edgeCount : ℝ) ≤ (R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
        (1 + a) ^ T_DAG * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) +
          (T_DAG : ℝ) * b)) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (res.1.edgeCount : ℝ) ≤ (R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b))) ∧
      res.2.seqOracleCalls ≤ R * T_DAG ∧
      res.2.maxOracleEdges ≤ res.1.edgeCount + G.edgeCount + 2 * G.nonIsolated.card ∧
      res.2.addWork ≤ R * ((lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (G.edgeCount + Fintype.card V))) ∧
      res.2.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (lam * h / 2 + 1)) ∧
    (∀ {u v : V} (p : Walk G u v),
      1 ≤ p.hopLength →
      (p.hopLength : ℝ) * (2 : ℝ) ^ j ≤ (p.weight : ℝ) →
      (p.weight : ℝ) ≤ (p.hopLength : ℝ) * (2 : ℝ) ^ (j + 1) →
      (μ.toOuterMeasure {res | ¬∃ q : Walk (G.union res.1) u v,
        (q.hopLength : ℝ) ≤
          (p.hopLength : ℝ) / lamPrime (Fintype.card V) deg lam eps + (h : ℝ) ∧
        (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)}).toReal ≤
        (1 / 2 : ℝ) ^ R) := by
  intro T_DAG μ
  set σ := scaleFactor eps j
  set d : ℕ+ := ⟨max 1 (lam * h / 2), by omega⟩
  have hd_eq : d.1 = lam * h / 2 := by
    have h81 : 81 ≤ lam * h := by nlinarith
    simp [d, max_eq_right (by omega : 1 ≤ lam * h / 2)]
  have hd1 : 1 ≤ d.1 := d.2
  have hd_le' : d.1 ≤ Fintype.card V ^ deg := hd_eq ▸ hd_le
  have h2d_le : 2 * d.1 ≤ lam * h := by omega
  have hldd := lddPMF_spec (G.scaleDown σ) hn hd1 hd_le'
  -- Single-sample deterministic properties.
  have hsample : ∀ out ∈ (lddPMF (G.scaleDown σ) deg d.1).support,
      let s := oneSampleHopset oracle G σ d out
      let stars := blockStars out.blocks d
      let Gstar := ((G.scaleDown σ).deleteEdges out.cutEdges).union stars
      let dagRes := dagReduction oracle Gstar out.blocks
      (∀ u v : V, G.dist u v ≤ (G.union s.1).dist u v) ∧
      IsHopset Gstar dagRes.1 ((1 + eps) ^ T_DAG) h ∧
      (s.1.edgeCount : ℝ) ≤ 2 * (G.nonIsolated.card : ℝ) +
        (1 + a) ^ T_DAG * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) + (T_DAG : ℝ) * b) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (s.1.edgeCount : ℝ) ≤ 2 * (G.nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b)) ∧
      s.2.seqOracleCalls ≤ T_DAG ∧
      s.2.maxOracleEdges ≤ s.1.edgeCount + G.edgeCount + 2 * G.nonIsolated.card ∧
      s.2.addWork ≤ (lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (G.edgeCount + Fintype.card V)) ∧
      s.2.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (lam * h / 2 + 1) := by
    intro out hout
    obtain ⟨_, htopo, hwdiam, hor0, horm0, hwork, hdepth⟩ := hldd.1 out hout
    set Gj := G.scaleDown σ
    set stars := blockStars out.blocks d
    set Gstar := (Gj.deleteEdges out.cutEdges).union stars
    obtain ⟨hscc, hsdiam⟩ := blockStars_topo_and_strongDiam (d := d) htopo
    have hsdiam_lh : ∀ C ∈ out.blocks, Gstar.HasStrongDiameter C (lam * h) := fun C hC ↦ by
      rw [hasStrongDiameter_iff]
      intro x hx y hy
      exact le_trans ((hasStrongDiameter_iff.mp (hsdiam C hC)) x hx y hy)
        (Nat.cast_le.mpr h2d_le)
    obtain ⟨_, hdag_hop, hdag_calls, hdag_work, hdag_depth, hdag_max, hdag_gen, hdag_sm⟩ :=
      dagReduction_spec hlam hh heps.le ha hb oracle Gstar out.blocks
        hscc.toIsTopologicalBlockOrder hsdiam_lh
    set T_b := dagIters (groupFactor lam h) out.blocks.length
    have hTb_le : T_b ≤ T_DAG :=
      dagIters_mono (by have := eight_le_groupFactor hlam hh; omega)
        (length_le_card_of_topo hscc.toIsTopologicalBlockOrder)
    have hstar_edges : stars.edgeCount ≤ 2 * G.nonIsolated.card := by
      have h1 := edgeCount_blockStars_le (G := Gj) (d := d) (dw := d.1)
        htopo.pairwise_disjoint hwdiam
      rwa [nonIsolated_scaleDown] at h1
    have hGstar_edges : Gstar.edgeCount ≤ G.edgeCount + 2 * G.nonIsolated.card := by
      calc Gstar.edgeCount
          ≤ (Gj.deleteEdges out.cutEdges).edgeCount + stars.edgeCount := edgeCount_union_le _ _
        _ ≤ Gj.edgeCount + 2 * G.nonIsolated.card :=
            Nat.add_le_add (edgeCount_deleteEdges_le Gj _) hstar_edges
        _ = G.edgeCount + 2 * G.nonIsolated.card := by rw [edgeCount_scaleDown]
    have hdist_Gj :
        ∀ u v : V, Gj.dist u v ≤
          (Gj.union (stars.union (dagReduction oracle Gstar out.blocks).1)).dist u v := by
      intro u v
      have h1 : Gj.dist u v ≤ (Gj.union stars).dist u v := blockStars_dist_preserve hwdiam u v
      have h2 : (Gj.union stars).dist u v ≤ Gstar.dist u v := by
        refine le_dist_of_forall_walk fun p ↦ ?_
        have hl : ∀ {x y : V} (ha : Gstar.Adj x y),
            ∃ ha' : (Gj.union stars).Adj x y,
              ((Gj.union stars).edgeLen ha' : ℕ) ≤ (Gstar.edgeLen ha : ℕ) := by
          intro x y ha
          rcases edgeLen_union_eq_left_or_right ha with ⟨hL, heq⟩ | ⟨hR, heq⟩
          · have hGj := ((adj_deleteEdges_iff Gj out.cutEdges x y).mp hL).2
            refine ⟨adj_union_left hGj, ?_⟩
            rw [heq, edgeLen_deleteEdges]
            exact edgeLen_union_le_left hGj
          · exact ⟨adj_union_right hR, by rw [heq]; exact edgeLen_union_le_right hR⟩
        have hw : ∀ {a b : V} (q : Walk Gstar a b),
            ∃ q' : Walk (Gj.union stars) a b, q'.weight ≤ q.weight := by
          intro a b q
          induction q with
          | nil => exact ⟨Walk.nil, le_rfl⟩
          | cons ha r ih =>
            obtain ⟨ha', hle⟩ := hl ha
            obtain ⟨q', hq'⟩ := ih
            exact ⟨Walk.cons ha' q', by simp only [Walk.weight_cons]; omega⟩
        obtain ⟨q', hq'⟩ := hw p
        exact le_trans (dist_le_walk_weight q') (Nat.cast_le.mpr hq')
      refine dist_le_dist_union_of_edge_ge
        (G := Gj) (H := stars.union (dagReduction oracle Gstar out.blocks).1) ?_ u v
      intro x y hxy
      rcases edgeLen_union_eq_left_or_right hxy with ⟨hS, heq⟩ | ⟨hD, heq⟩
      · rw [heq]
        exact le_trans (blockStars_dist_preserve hwdiam x y)
          (le_trans (dist_union_le_right Gj stars x y) (dist_le_edgeLen hS))
      · rw [heq]
        exact le_trans (blockStars_dist_preserve hwdiam x y)
          (le_trans (by
            refine le_dist_of_forall_walk fun p ↦ ?_
            have hl : ∀ {a b : V} (ha : Gstar.Adj a b),
                ∃ ha' : (Gj.union stars).Adj a b,
                  ((Gj.union stars).edgeLen ha' : ℕ) ≤ (Gstar.edgeLen ha : ℕ) := by
              intro a b ha
              rcases edgeLen_union_eq_left_or_right ha with ⟨hL, heq'⟩ | ⟨hR, heq'⟩
              · have hGj := ((adj_deleteEdges_iff Gj out.cutEdges a b).mp hL).2
                refine ⟨adj_union_left hGj, ?_⟩
                rw [heq', edgeLen_deleteEdges]
                exact edgeLen_union_le_left hGj
              · exact ⟨adj_union_right hR, by rw [heq']; exact edgeLen_union_le_right hR⟩
            have hw : ∀ {a b : V} (q : Walk Gstar a b),
                ∃ q' : Walk (Gj.union stars) a b, q'.weight ≤ q.weight := by
              intro a b q
              induction q with
              | nil => exact ⟨Walk.nil, le_rfl⟩
              | cons ha r ih =>
                obtain ⟨ha', hle⟩ := hl ha
                obtain ⟨q', hq'⟩ := ih
                exact ⟨Walk.cons ha' q', by simp only [Walk.weight_cons]; omega⟩
            obtain ⟨q', hq'⟩ := hw p
            exact le_trans (dist_le_walk_weight q') (Nat.cast_le.mpr hq'))
            (le_trans (hdag_hop.dist_le x y)
              (le_trans (dist_union_le_right Gstar _ x y) (dist_le_edgeLen hD))))
    have hhop_T :
        IsHopset Gstar (dagReduction oracle Gstar out.blocks).1 ((1 + eps) ^ T_DAG) h := by
      refine ⟨hdag_hop.dist_le, fun u v ↦ ?_⟩
      have hpow_le : (1 + eps) ^ T_b ≤ (1 + eps) ^ T_DAG :=
        pow_le_pow_right₀ (by linarith) hTb_le
      exact le_trans (hdag_hop.hopDist_le u v)
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_le) bot_le)
    have hpow_a : (1 + a) ^ T_b ≤ (1 + a) ^ T_DAG := pow_le_pow_right₀ (by linarith) hTb_le
    have hsample_edges_le :
        ((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount ≤
          2 * G.nonIsolated.card + (dagReduction oracle Gstar out.blocks).1.edgeCount := by
      rw [edgeCount_scaleUp]
      exact le_trans (edgeCount_union_le stars _) (Nat.add_le_add_right hstar_edges _)
    have hgen_sz :
        (((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount : ℝ) ≤
          2 * (G.nonIsolated.card : ℝ) +
            (1 + a) ^ T_DAG *
              ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) + (T_DAG : ℝ) * b) := by
      have h1 :
          (((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount : ℝ) ≤
            2 * (G.nonIsolated.card : ℝ) +
              ((dagReduction oracle Gstar out.blocks).1.edgeCount : ℝ) := by
        exact_mod_cast hsample_edges_le
      have h2 : (Gstar.edgeCount : ℝ) + (T_b : ℝ) * b ≤
          (G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) + (T_DAG : ℝ) * b := by
        have hGsR : (Gstar.edgeCount : ℝ) ≤ (G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) := by
          exact_mod_cast hGstar_edges
        have hTbR : (T_b : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTb_le
        nlinarith
      have h3 : (1 + a) ^ T_b * ((Gstar.edgeCount : ℝ) + (T_b : ℝ) * b) ≤
          (1 + a) ^ T_DAG *
            ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) + (T_DAG : ℝ) * b) :=
        mul_le_mul hpow_a h2 (by positivity) (by positivity)
      linarith
    have hsm_sz : a * (T_DAG : ℝ) ≤ 1 →
        (((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount : ℝ) ≤
          2 * (G.nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b) := by
      intro haT
      have hTbR : (T_b : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTb_le
      have haTb : a * (T_b : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hTbR ha) haT
      have hd_sm := hdag_sm haTb
      have h1 :
          (((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount : ℝ) ≤
            2 * (G.nonIsolated.card : ℝ) +
              ((dagReduction oracle Gstar out.blocks).1.edgeCount : ℝ) := by
        exact_mod_cast hsample_edges_le
      have hGsR : (Gstar.edgeCount : ℝ) ≤ (G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) := by
        exact_mod_cast hGstar_edges
      have hmul : 3 * (T_b : ℝ) * (a * (Gstar.edgeCount : ℝ) + b) ≤
          3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b) :=
        mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      linarith
    refine ⟨dist_le_dist_union_scaleUp_of_scaleDown σ hdist_Gj, hhop_T, hgen_sz, hsm_sz,
      ?_, ?_, ?_, ?_⟩
    · change out.cost.seqOracleCalls + (dagReduction oracle Gstar out.blocks).2.seqOracleCalls ≤
        T_DAG
      omega
    · change max out.cost.maxOracleEdges (dagReduction oracle Gstar out.blocks).2.maxOracleEdges ≤
        ((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount +
          G.edgeCount + 2 * G.nonIsolated.card
      have hdag_le_s : (dagReduction oracle Gstar out.blocks).1.edgeCount ≤
          ((stars.union (dagReduction oracle Gstar out.blocks).1).scaleUp σ).edgeCount := by
        rw [edgeCount_scaleUp]; exact edgeCount_le_union_right stars _
      omega
    · change out.cost.addWork + (dagReduction oracle Gstar out.blocks).2.addWork ≤ _
      rw [hdag_work, add_zero]
      rwa [edgeCount_scaleDown] at hwork
    · change out.cost.addDepth + (dagReduction oracle Gstar out.blocks).2.addDepth ≤ _
      rw [hdag_depth, add_zero]
      rwa [hd_eq] at hdepth
  constructor
  · -- Part 1: Deterministic support invariants.
    intro res hres
    rw [show μ = (iid (lddPMF (G.scaleDown σ) deg d.1) R).map _ from rfl,
      PMF.mem_support_map_iff] at hres
    rcases hres with ⟨ω, hω, rfl⟩
    have hω_supp : ∀ r : Fin R, ω r ∈ (lddPMF (G.scaleDown σ) deg d.1).support :=
      (mem_support_iid_iff _ _).mp hω
    set samples := (List.finRange R).map fun r ↦ oneSampleHopset oracle G σ d (ω r)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine dist_le_dist_union_unionList fun H hH ↦ ?_
      rw [List.mem_map] at hH
      rcases hH with ⟨s, hs, rfl⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      exact (hsample (ω r) (hω_supp r)).1
    · have h1 := edgeCount_unionList_le (samples.map Prod.fst)
      have h1R : ((unionList (samples.map Prod.fst)).edgeCount : ℝ) ≤
          (((samples.map Prod.fst).map edgeCount).sum : ℝ) := by exact_mod_cast h1
      have hsum : (((samples.map Prod.fst).map edgeCount).sum : ℝ) ≤
          (R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
            (1 + a) ^ T_DAG * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) +
              (T_DAG : ℝ) * b)) := by
        set B := 2 * (G.nonIsolated.card : ℝ) +
          (1 + a) ^ T_DAG * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ) + (T_DAG : ℝ) * b)
        rw [List.map_map, List.map_map, Nat.cast_list_sum]
        have hlen : ((List.finRange R).map
            ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).length = R := by
          simp
        calc (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).map
                (Nat.cast (R := ℝ))).sum
            ≤ (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).length : ℝ) *
                B := by
              have hls := List.sum_le_length_nsmul
                (((List.finRange R).map
                  ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).map
                  (Nat.cast (R := ℝ))) B fun x hx ↦ by
                rw [List.mem_map] at hx
                rcases hx with ⟨y, hy, rfl⟩
                rw [List.mem_map] at hy
                rcases hy with ⟨r, _, rfl⟩
                exact (hsample (ω r) (hω_supp r)).2.2.1
              simpa [nsmul_eq_mul] using hls
          _ = (R : ℝ) * B := by rw [hlen]
      linarith
    · intro haT
      have h1 := edgeCount_unionList_le (samples.map Prod.fst)
      have h1R : ((unionList (samples.map Prod.fst)).edgeCount : ℝ) ≤
          (((samples.map Prod.fst).map edgeCount).sum : ℝ) := by exact_mod_cast h1
      have hsum : (((samples.map Prod.fst).map edgeCount).sum : ℝ) ≤
          (R : ℝ) * (2 * (G.nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b)) := by
        set B := 2 * (G.nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((G.edgeCount : ℝ) + 2 * (G.nonIsolated.card : ℝ)) + b)
        rw [List.map_map, List.map_map, Nat.cast_list_sum]
        have hlen : ((List.finRange R).map
            ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).length = R := by
          simp
        calc (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).map
                (Nat.cast (R := ℝ))).sum
            ≤ (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).length : ℝ) *
                B := by
              have hls := List.sum_le_length_nsmul
                (((List.finRange R).map
                  ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleHopset oracle G σ d (ω r))).map
                  (Nat.cast (R := ℝ))) B fun x hx ↦ by
                rw [List.mem_map] at hx
                rcases hx with ⟨y, hy, rfl⟩
                rw [List.mem_map] at hy
                rcases hy with ⟨r, _, rfl⟩
                exact (hsample (ω r) (hω_supp r)).2.2.2.1 haT
              simpa [nsmul_eq_mul] using hls
          _ = (R : ℝ) * B := by rw [hlen]
      linarith
    · rw [ParCost.parList_seqOracleCalls]
      have hle := List.sum_le_length_nsmul ((samples.map Prod.snd).map ParCost.seqOracleCalls) T_DAG
        (fun x hx ↦ by
          rw [List.mem_map] at hx
          rcases hx with ⟨c, hc, rfl⟩
          rw [List.mem_map] at hc
          rcases hc with ⟨s, hs, rfl⟩
          rw [List.mem_map] at hs
          rcases hs with ⟨r, _, rfl⟩
          exact (hsample (ω r) (hω_supp r)).2.2.2.2.1)
      simpa [samples] using hle
    · refine ParCost.parList_maxOracleEdges_le _ fun c hc ↦ ?_
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      have hs_mem : s.1 ∈ samples.map Prod.fst := List.mem_map_of_mem hs
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      have hle1 := (hsample (ω r) (hω_supp r)).2.2.2.2.2.1
      have hle2 := edgeCount_le_unionList_of_mem hs_mem
      dsimp only
      omega
    · rw [ParCost.parList_addWork]
      have hle := List.sum_le_length_nsmul ((samples.map Prod.snd).map ParCost.addWork)
        ((lddLevels (Fintype.card V) + 1) *
          (4 * lddSampleCount (Fintype.card V) deg * (G.edgeCount + Fintype.card V)))
        (fun x hx ↦ by
          rw [List.mem_map] at hx
          rcases hx with ⟨c, hc, rfl⟩
          rw [List.mem_map] at hc
          rcases hc with ⟨s, hs, rfl⟩
          rw [List.mem_map] at hs
          rcases hs with ⟨r, _, rfl⟩
          exact (hsample (ω r) (hω_supp r)).2.2.2.2.2.2.1)
      simpa [samples] using hle
    · refine ParCost.parList_addDepth_le _ fun c hc ↦ ?_
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      exact (hsample (ω r) (hω_supp r)).2.2.2.2.2.2.2
  · -- Part 2: High-probability path shortcutting (Lemma 3.6).
    intro u v p hplen hlo hhi
    set pj := scaledWalk G σ p
    have hlem37 := scaled_walk_weight_bounds G heps j p hlo
    have h3over : (1 + 2 * eps) / ((σ : ℕ) : ℝ) ≤ 3 / (min eps 1 * (2 : ℝ) ^ j) :=
      one_add_two_eps_div_scaleFactor_le heps j
    have hpj_le : (pj.weight : ℝ) ≤ 6 * (p.hopLength : ℝ) / min eps 1 := by
      have hpw_nn : (0 : ℝ) ≤ (p.weight : ℝ) := Nat.cast_nonneg _
      have hmin_pos : 0 < min eps 1 := lt_min heps zero_lt_one
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      calc (pj.weight : ℝ)
          ≤ (1 + 2 * eps) * ((p.weight : ℝ) / ((σ : ℕ) : ℝ)) := hlem37.2
        _ = (p.weight : ℝ) * ((1 + 2 * eps) / ((σ : ℕ) : ℝ)) := by ring
        _ ≤ (p.weight : ℝ) * (3 / (min eps 1 * (2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_left h3over hpw_nn
        _ ≤ ((p.hopLength : ℝ) * (2 : ℝ) ^ (j + 1)) * (3 / (min eps 1 * (2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_right hhi (by positivity)
        _ = 6 * (p.hopLength : ℝ) / min eps 1 := by
            rw [pow_succ]; field_simp; ring
    set n := Fintype.card V
    have hd_ge : (lam * h : ℝ) ≤ 3 * (d.1 : ℝ) := by
      have h81 : 81 ≤ lam * h := by nlinarith
      have : lam * h ≤ 3 * d.1 := by rw [hd_eq]; omega
      exact_mod_cast this
    have hd_posR : (0 : ℝ) < (d.1 : ℝ) := Nat.cast_pos.mpr d.2
    have hlh_posR : (0 : ℝ) < (lam * h : ℝ) := by positivity
    have h1d_le : 1 / (d.1 : ℝ) ≤ 3 / ((lam : ℝ) * (h : ℝ)) := by
      rw [div_le_div_iff₀ hd_posR hlh_posR]
      linarith
    set E_bound : ℝ := 3600 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 /
      (min eps 1 * (lam : ℝ) * (h : ℝ)) * (p.hopLength : ℝ)
    have hmin_pos : 0 < min eps 1 := lt_min heps zero_lt_one
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    have hE_pos : 0 < E_bound := by
      have hpl_pos : (0 : ℝ) < (p.hopLength : ℝ) := by exact_mod_cast hplen
      positivity
    have hsum_le_E : (∑ k : Fin pj.edges.length,
        ((lddPMF (G.scaleDown σ) deg d.1).toOuterMeasure
          {out | pj.edges[k] ∈ out.cutEdges}).toReal) ≤ E_bound := by
      have h1 := sum_ldd_cut_prob_walk (G.scaleDown σ) hn hd1 hd_le' pj
      have hnum_nn : 0 ≤ 200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
      calc (∑ k : Fin pj.edges.length,
              ((lddPMF (G.scaleDown σ) deg d.1).toOuterMeasure
                {out | pj.edges[k] ∈ out.cutEdges}).toReal)
          ≤ 200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 / (d.1 : ℝ) * (pj.weight : ℝ) := h1
        _ = (200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 * (1 / (d.1 : ℝ))) *
              (pj.weight : ℝ) := by ring
        _ ≤ (200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 * (3 / ((lam : ℝ) * (h : ℝ)))) *
              (6 * (p.hopLength : ℝ) / min eps 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1d_le hnum_nn) hpj_le (Nat.cast_nonneg _)
              (by positivity)
        _ = E_bound := by simp only [E_bound]; field_simp; ring
    set t := 2 * E_bound
    have ht_pos : 0 < t := by linarith
    let badOut : LddOut V → Prop := fun out ↦ t ≤ (walkCutCount pj out.cutEdges : ℝ)
    have hbad_half : ((lddPMF (G.scaleDown σ) deg d.1).toOuterMeasure {out | badOut out}).toReal ≤
        1 / 2 := by
      have hev : {out : LddOut V | badOut out} =
          {out : LddOut V | t ≤ ((Finset.univ.filter
            (fun k : Fin pj.edges.length ↦ pj.edges[k] ∈ out.cutEdges)).card : ℝ)} := by
        ext out
        simp only [Set.mem_ofPred_eq, badOut, walkCutCount_eq_card_fin]
      rw [hev]
      have hm := pmf_markov_count_le (lddPMF (G.scaleDown σ) deg d.1)
        (fun (k : Fin pj.edges.length) (out : LddOut V) ↦ pj.edges[k] ∈ out.cutEdges) ht_pos
        hsum_le_E
      have hdiv : E_bound / t = 1 / 2 := by simp only [t]; field_simp
      rwa [hdiv] at hm
    have hgood_imp : ∀ ω ∈ (iid (lddPMF (G.scaleDown σ) deg d.1) R).support,
        (∃ r : Fin R, ¬badOut (ω r)) →
        let samples := (List.finRange R).map fun r ↦ oneSampleHopset oracle G σ d (ω r)
        ∃ q : Walk (G.union (unionList (samples.map Prod.fst))) u v,
          (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrime n deg lam eps + (h : ℝ) ∧
          (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ) := by
      intro ω hω ⟨r, hr_good⟩ samples
      have hout_supp := (mem_support_iid_iff _ _).mp hω r
      have hhop_r := (hsample (ω r) hout_supp).2.1
      set stars := blockStars (ω r).blocks d
      set Gstar := ((G.scaleDown σ).deleteEdges (ω r).cutEdges).union stars
      set E_dag := (dagReduction oracle Gstar (ω r).blocks).1
      have hhop_union : (((G.scaleDown σ).deleteEdges (ω r).cutEdges).union
          (stars.union E_dag)).HasApproxHopbound ((1 + eps) ^ T_DAG) h := by
        rw [← union_assoc]
        exact hhop_r.hasApproxHopbound
      have halpha1 : (1 : ℝ) ≤ (1 + eps) ^ T_DAG := one_le_pow₀ (by linarith)
      obtain ⟨qj, hqj_len, hqj_wt⟩ :=
        walk_shortcut_with_cut_edges halpha1 hhop_union pj
      obtain ⟨q_s, hqs_len, hqs_wt⟩ := walk_scaleUp_from_scaleDown G (stars.union E_dag) σ qj
      have hmem_sample : (oneSampleHopset oracle G σ d (ω r)).1 ∈ samples.map Prod.fst :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      obtain ⟨q, hq_len, hq_wt⟩ := walk_lift_unionList hmem_sample q_s
      refine ⟨q, ?_, ?_⟩
      · have hk_lt : (walkCutCount pj (ω r).cutEdges : ℝ) < t := not_le.mp hr_good
        have hh1_le : ((h + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
          have : h + 1 ≤ 2 * h := by omega
          exact_mod_cast this
        have hlen_nat : q.hopLength ≤ walkCutCount pj (ω r).cutEdges * (h + 1) + h := by
          have heq_len : q.hopLength = qj.hopLength := hq_len.trans hqs_len
          omega
        have hlenR : (q.hopLength : ℝ) ≤
            (walkCutCount pj (ω r).cutEdges : ℝ) * ((h + 1 : ℕ) : ℝ) + (h : ℝ) := by
          exact_mod_cast hlen_nat
        have hmul : (walkCutCount pj (ω r).cutEdges : ℝ) * ((h + 1 : ℕ) : ℝ) ≤
            t * (2 * (h : ℝ)) :=
          mul_le_mul hk_lt.le hh1_le (by positivity) ht_pos.le
        have ht2h : t * (2 * (h : ℝ)) = (p.hopLength : ℝ) / lamPrime n deg lam eps := by
          simp only [t, E_bound, lamPrime]
          have hlam_ne : (lam : ℝ) ≠ 0 := by positivity
          have hh_ne : (h : ℝ) ≠ 0 := by positivity
          have hmin_ne : min eps 1 ≠ 0 := ne_of_gt hmin_pos
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
          have hdeg_ne : ((deg + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        linarith
      · have h12 : 1 + 2 * eps ≤ (1 + eps) ^ 2 := by nlinarith
        have hqwtR : (q.weight : ℝ) ≤ ((σ : ℕ) : ℝ) * (qj.weight : ℝ) := by
          have : q.weight ≤ (σ : ℕ) * qj.weight := le_trans hq_wt hqs_wt
          exact_mod_cast this
        have hσ_ne : ((σ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero σ)
        calc (q.weight : ℝ)
            ≤ ((σ : ℕ) : ℝ) * (qj.weight : ℝ) := hqwtR
          _ ≤ ((σ : ℕ) : ℝ) * ((1 + eps) ^ T_DAG * (pj.weight : ℝ)) :=
              mul_le_mul_of_nonneg_left hqj_wt (Nat.cast_nonneg _)
          _ ≤ ((σ : ℕ) : ℝ) * ((1 + eps) ^ T_DAG *
                ((1 + 2 * eps) * ((p.weight : ℝ) / ((σ : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlem37.2 (by positivity)) (Nat.cast_nonneg _)
          _ = (1 + eps) ^ T_DAG * (1 + 2 * eps) * (p.weight : ℝ) := by field_simp
          _ ≤ (1 + eps) ^ T_DAG * (1 + eps) ^ 2 * (p.weight : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h12 (by positivity)) (Nat.cast_nonneg _)
          _ = (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ) := by rw [pow_add]
    have hmap : μ.toOuterMeasure {res | ¬∃ q : Walk (G.union res.1) u v,
        (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrime n deg lam eps + (h : ℝ) ∧
        (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)} ≤
        (iid (lddPMF (G.scaleDown σ) deg d.1) R).toOuterMeasure
          {ω : Fin R → LddOut V | ∀ r : Fin R, badOut (ω r)} := by
      set D := iid (lddPMF (G.scaleDown σ) deg d.1) R
      set f : (Fin R → LddOut V) → WeightedDigraph V × ParCost := fun ω ↦
        let samples := (List.finRange R).map fun r ↦ oneSampleHopset oracle G σ d (ω r)
        (unionList (samples.map Prod.fst), ParCost.parList (samples.map Prod.snd))
      set Ebad : Set (WeightedDigraph V × ParCost) :=
        {res | ¬∃ q : Walk (G.union res.1) u v,
          (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrime n deg lam eps + (h : ℝ) ∧
          (q.weight : ℝ) ≤ (1 + eps) ^ (T_DAG + 2) * (p.weight : ℝ)}
      rw [show μ = D.map f from rfl, PMF.toOuterMeasure_map_apply]
      have hinter : (f ⁻¹' Ebad) ∩ D.support ⊆
          {ω | ∀ r : Fin R, badOut (ω r)} ∩ D.support := by
        intro ω ⟨hfail, hω⟩
        refine ⟨fun r ↦ ?_, hω⟩
        by_contra hnotbad
        exact hfail (hgood_imp ω hω ⟨r, hnotbad⟩)
      calc D.toOuterMeasure (f ⁻¹' Ebad)
          = D.toOuterMeasure ((f ⁻¹' Ebad) ∩ D.support) := by
            apply D.toOuterMeasure_apply_eq_of_inter_support_eq
            ext ω; simp
        _ ≤ D.toOuterMeasure ({ω | ∀ r : Fin R, badOut (ω r)} ∩ D.support) :=
            (D.toOuterMeasure).mono hinter
        _ = D.toOuterMeasure {ω | ∀ r : Fin R, badOut (ω r)} := by
            apply D.toOuterMeasure_apply_eq_of_inter_support_eq
            ext ω; simp
    calc (μ.toOuterMeasure _).toReal
        ≤ ((iid (lddPMF (G.scaleDown σ) deg d.1) R).toOuterMeasure
            {ω : Fin R → LddOut V | ∀ r : Fin R, badOut (ω r)}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmap
      _ ≤ (1 / 2 : ℝ) ^ R :=
          iid_forall_bad_le_pow (lddPMF (G.scaleDown σ) deg d.1) R badOut hbad_half

end WeightedDigraph

end Papers.arxiv_2508_20302
