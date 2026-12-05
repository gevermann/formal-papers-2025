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

public import «Papers».arxiv_2508_20302.DAGShortcut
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
# Unweighted One-Epoch Shortcut Reduction (for Corollary 3.2)

Formalizes the unweighted single-epoch shortcut construction needed for Corollary 3.2
(`col:shortcutreduction`) and Theorem 1.1 (`thm:overview`), avoiding the `O(log N)` edge-weight
scaling loop and stretch factor `ε`:

- `lamPrimeUnweighted`: effective per-epoch hopbound reduction factor `λ / (2400 (deg + 3) log² n)`.
- `oneSampleShortcut`: single LDD sample + unit-length block stars + `dagShortcutReduction`.
- `oneEpochShortcutPMF`: `R`-repetition parallel unweighted shortcut epoch.
- `oneEpochShortcutPMF_spec`: deterministic transitive-closure inclusion, unit-weight invariant,
  general-`a` and small-`a` size bounds, parallel cost bounds, and `1 - (1 / 2)^R`
  path-shortcutting guarantee.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.lamPrimeUnweighted`: unweighted reduction factor.
- `Papers.«arxiv-2508.20302».WeightedDigraph.oneSampleShortcut`: single LDD shortcut sample.
- `Papers.«arxiv-2508.20302».WeightedDigraph.oneEpochShortcutPMF`: `R`-repetition shortcut epoch.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.oneEpochShortcutPMF_spec`: unweighted one-epoch
  shortcut reduction theorem.
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Unweighted One-Epoch Shortcut Reduction (for Corollary 3.2) -/

/-- Effective per-epoch hopbound reduction factor for unweighted shortcuts (Corollary 3.2):
`λ / (2400 * (deg + 3) * (log n)^2)`. -/
noncomputable def lamPrimeUnweighted (n deg lam : ℕ) : ℝ :=
  (lam : ℝ) / (2400 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)

/-- Semantic formula for `lamPrimeUnweighted`. -/
theorem lamPrimeUnweighted_eq (n deg lam : ℕ) :
    lamPrimeUnweighted n deg lam =
      (lam : ℝ) / (2400 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  rfl

/-- Positivity of `lamPrimeUnweighted` for `n ≥ 9` and `lam ≥ 1`. -/
theorem lamPrimeUnweighted_pos {n deg lam : ℕ} (hn : 9 ≤ n) (hlam : 1 ≤ lam) :
    0 < lamPrimeUnweighted n deg lam := by
  unfold lamPrimeUnweighted
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  positivity

/-- Deterministic post-processing of a single LDD sample for unweighted shortcutting:
adds unit-length stars on `out.blocks`, runs `dagShortcutReduction`, and returns the union
`stars ∪ E_dag` (as a unit-weighted digraph) together with the sequential cost. -/
noncomputable def oneSampleShortcut [Fintype V] [DecidableEq V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (out : LddOut V) : WeightedDigraph V × ParCost :=
  let stars := blockStars out.blocks 1
  let Gstar := ((ofDigraph G).deleteEdges out.cutEdges).union stars
  let dagRes := dagShortcutReduction oracle Gstar.toDigraph out.blocks
  (stars.union (ofDigraph dagRes.1.toDigraph), ParCost.seq out.cost dagRes.2)

/-- Single-epoch unweighted shortcut reduction: `R` independent parallel repetitions of LDD +
unit stars + `dagShortcutReduction`. -/
noncomputable def oneEpochShortcutPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (deg R : ℕ) : PMF (WeightedDigraph V × ParCost) :=
  let d := max 1 (lam * h / 2)
  (iid (lddPMF (ofDigraph G) deg d) R).map fun ω ↦
    let samples := (List.finRange R).map fun r ↦ oneSampleShortcut oracle G (ω r)
    (unionList (samples.map Prod.fst), ParCost.parList (samples.map Prod.snd))

/-- Weight of any walk in `ofDigraph G` equals its hoplength. -/
private theorem walk_weight_ofDigraph_eq_hopLength (G : Digraph V) [DecidableRel G.Adj]
    {u v : V} (p : Walk (ofDigraph G) u v) : p.weight = p.hopLength := by
  induction p with
  | nil => rfl
  | cons hadj rest ih =>
    simp only [Walk.weight_cons, Walk.hopLength_cons, edgeLen_ofDigraph]
    change 1 + rest.weight = rest.hopLength + 1
    omega

/-- **Unweighted one-epoch shortcut reduction specification** (used in Corollary 3.2 and
Theorem 1.1): for any unweighted graph `G` on `n ≥ 9` vertices, `lam, h ≥ 9`, `a, b ≥ 0`,
`lam * h / 2 ≤ n ^ deg`, and repetition count `R`:
1. **Deterministic support invariants**: every `(E, cost)` in
   `(oneEpochShortcutPMF oracle G deg R).support` is unit-weighted, lies inside the transitive
   closure of `G`, and satisfies the general-`a`, small-`a`, oracle-call, oracle-edge-count, work,
   and depth bounds.
2. **High-probability path shortcutting**: for any `u, v : V` and any walk
   `p : Walk (ofDigraph G) u v` with `1 ≤ p.hopLength`, the probability that `(ofDigraph G) ∪ E`
   fails to contain a walk `q` from `u` to `v` with
   `q.hopLength ≤ p.hopLength / lamPrimeUnweighted n deg lam + h` is at most `(1 / 2) ^ R`. -/
theorem oneEpochShortcutPMF_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] {deg : ℕ} (R : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V ^ deg) :
    let T_DAG := dagIters (groupFactor lam h) (Fintype.card V)
    let μ := oneEpochShortcutPMF oracle G deg R
    (∀ res ∈ μ.support,
      (∀ {u v : V} (he : res.1.Adj u v), res.1.edgeLen he = 1) ∧
      (∀ u v : V, res.1.Adj u v → Relation.ReflTransGen G.Adj u v) ∧
      (res.1.edgeCount : ℝ) ≤ (R : ℝ) * (2 * ((ofDigraph G).nonIsolated.card : ℝ) +
        (1 + a) ^ T_DAG * ((digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          (T_DAG : ℝ) * b)) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (res.1.edgeCount : ℝ) ≤ (R : ℝ) * (2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
            2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b))) ∧
      res.2.seqOracleCalls ≤ R * T_DAG ∧
      res.2.maxOracleEdges ≤ res.1.edgeCount + digraphEdgeCount G +
        2 * (ofDigraph G).nonIsolated.card ∧
      res.2.addWork ≤ R * ((lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (digraphEdgeCount G + Fintype.card V))) ∧
      res.2.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (lam * h / 2 + 1)) ∧
    (∀ {u v : V} (p : Walk (ofDigraph G) u v),
      1 ≤ p.hopLength →
      (μ.toOuterMeasure {res | ¬∃ q : Walk ((ofDigraph G).union res.1) u v,
        (q.hopLength : ℝ) ≤
          (p.hopLength : ℝ) / lamPrimeUnweighted (Fintype.card V) deg lam + (h : ℝ)}).toReal ≤
        (1 / 2 : ℝ) ^ R) := by
  intro T_DAG μ
  set d := max 1 (lam * h / 2)
  have hd_eq : d = lam * h / 2 := by
    have h81 : 81 ≤ lam * h := by nlinarith
    simp [d, max_eq_right (by omega : 1 ≤ lam * h / 2)]
  have hd1 : 1 ≤ d := by omega
  have hd_le' : d ≤ Fintype.card V ^ deg := hd_eq ▸ hd_le
  have hldd := lddPMF_spec (ofDigraph G) hn hd1 hd_le'
  -- Single-sample deterministic properties.
  have hsample : ∀ out ∈ (lddPMF (ofDigraph G) deg d).support,
      let s := oneSampleShortcut oracle G out
      (∀ {u v : V} (he : s.1.Adj u v), s.1.edgeLen he = 1) ∧
      (∀ u v : V, s.1.Adj u v → Relation.ReflTransGen G.Adj u v) ∧
      (((ofDigraph G).deleteEdges out.cutEdges).union s.1).HasApproxHopbound 1 h ∧
      (s.1.edgeCount : ℝ) ≤ 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
        (1 + a) ^ T_DAG * ((digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          (T_DAG : ℝ) * b) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (s.1.edgeCount : ℝ) ≤ 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
            2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b)) ∧
      s.2.seqOracleCalls ≤ T_DAG ∧
      s.2.maxOracleEdges ≤ s.1.edgeCount + digraphEdgeCount G +
        2 * (ofDigraph G).nonIsolated.card ∧
      s.2.addWork ≤ (lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (digraphEdgeCount G + Fintype.card V)) ∧
      s.2.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (lam * h / 2 + 1) := by
    intro out hout
    obtain ⟨_, htopo, hwdiam, hor0, horm0, hwork, hdepth⟩ := hldd.1 out hout
    set stars := blockStars out.blocks 1
    set Gstar := ((ofDigraph G).deleteEdges out.cutEdges).union stars
    have hstars_unit : ∀ {x y : V} (he : stars.Adj x y), stars.edgeLen he = 1 := fun he ↦
      (adj_blockStars_imp he).2
    have hGstar_unit : ∀ {x y : V} (he : Gstar.Adj x y), Gstar.edgeLen he = 1 := by
      intro x y he
      rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
      · rw [heq, edgeLen_deleteEdges]; exact edgeLen_ofDigraph G _
      · rw [heq]; exact hstars_unit hR
    have hGstar_eq : ofDigraph Gstar.toDigraph = Gstar := ofDigraph_toDigraph_of_unit hGstar_unit
    obtain ⟨hscc, hsdiam⟩ := blockStars_topo_and_strongDiam (d := 1) htopo
    have hsdiam_lh :
        ∀ C ∈ out.blocks, (ofDigraph Gstar.toDigraph).HasStrongDiameter C (lam * h) := by
      rw [hGstar_eq]
      intro C hC
      rw [hasStrongDiameter_iff]
      intro x hx y hy
      exact le_trans ((hasStrongDiameter_iff.mp (hsdiam C hC)) x hx y hy)
        (Nat.cast_le.mpr (by nlinarith))
    obtain ⟨_, hdag_sc, hdag_calls, hdag_work, hdag_depth, hdag_max, hdag_gen, hdag_sm⟩ :=
      dagShortcutReduction_spec hlam hh ha hb oracle Gstar.toDigraph out.blocks
        (hGstar_eq.symm ▸ hscc.toIsTopologicalBlockOrder) hsdiam_lh
    set dagRes := dagShortcutReduction oracle Gstar.toDigraph out.blocks
    set E_u := ofDigraph dagRes.1.toDigraph
    have hEu_edges : E_u.edgeCount = dagRes.1.edgeCount := by
      simp only [edgeCount, edgeSet, E_u]
      congr 1
      exact Finset.filter_congr fun e _ ↦ adj_ofDigraph dagRes.1.toDigraph e.1 e.2
    have hstars_tc : ∀ u v : V, stars.Adj u v → Relation.ReflTransGen G.Adj u v := by
      intro u v huv
      obtain ⟨⟨C, hC, hu, hv⟩, _⟩ := adj_blockStars_imp huv
      have hd_fin : (ofDigraph G).dist u v ≤ d := (hasWeakDiameter_iff.mp (hwdiam C hC)) u hu v hv
      have hr : (ofDigraph G).Reachable u v :=
        (dist_lt_top_iff _ u v).mp (lt_of_le_of_lt hd_fin (WithTop.coe_lt_top _))
      have hrt := (reachable_iff_reflTransGen (ofDigraph G) u v).mp hr
      exact Relation.ReflTransGen.mono (fun a b hab ↦ (adj_ofDigraph G a b).mp hab) u v hrt
    have hGstar_tc : ∀ u v : V, Gstar.toDigraph.Adj u v → Relation.ReflTransGen G.Adj u v := by
      intro u v huv
      rcases (adj_union_iff _ _ u v).mp huv with hL | hR
      · exact Relation.ReflTransGen.single
          ((adj_ofDigraph G u v).mp ((adj_deleteEdges_iff _ _ u v).mp hL).2)
      · exact hstars_tc u v hR
    have hs_tc : ∀ u v : V, (stars.union E_u).Adj u v → Relation.ReflTransGen G.Adj u v := by
      intro u v huv
      rcases (adj_union_iff stars E_u u v).mp huv with hL | hR
      · exact hstars_tc u v hL
      · have hrt : Relation.ReflTransGen Gstar.toDigraph.Adj u v :=
          hdag_sc.sub_tc u v ((adj_ofDigraph _ u v).mp hR)
        clear huv hR
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact ih.trans (hGstar_tc _ _ hab)
    have hs_unit :
        ∀ {u v : V} (he : (stars.union E_u).Adj u v), (stars.union E_u).edgeLen he = 1 := by
      intro u v he
      rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
      · rw [heq]; exact hstars_unit hL
      · rw [heq]; exact edgeLen_ofDigraph _ hR
    have hhop1 :
        (((ofDigraph G).deleteEdges out.cutEdges).union (stars.union E_u)).HasApproxHopbound
          1 h := by
      rw [← union_assoc, hasApproxHopbound_iff]
      intro u v
      have hsup_eq : ofDigraph (Gstar.toDigraph ⊔ dagRes.1.toDigraph) = Gstar.union E_u := by
        have h1 : Gstar.toDigraph ⊔ dagRes.1.toDigraph = (Gstar.union E_u).toDigraph := by
          symm
          rw [toDigraph_union, toDigraph_ofDigraph]
        have h2 : ofDigraph (Gstar.union E_u).toDigraph = Gstar.union E_u := by
          refine ofDigraph_toDigraph_of_unit fun he ↦ ?_
          rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
          · rw [heq]; exact hGstar_unit hL
          · rw [heq]; exact edgeLen_ofDigraph _ hR
        rw [← h2]
        apply WeightedDigraph.ext
        funext x y
        change (if (Gstar.toDigraph ⊔ dagRes.1.toDigraph).Adj x y then some 1 else none) =
          (if (Gstar.union E_u).toDigraph.Adj x y then some 1 else none)
        by_cases hA : (Gstar.union E_u).toDigraph.Adj x y <;> simp only [h1, hA, ↓reduceIte]
      by_cases hr : (Gstar.union E_u).Reachable u v
      · have hr' : (ofDigraph (Gstar.toDigraph ⊔ dagRes.1.toDigraph)).Reachable u v := by
          rwa [hsup_eq]
        have hd_le_h : (Gstar.union E_u).dist u v ≤ h := by
          have := (hasReachabilityDiameter_iff.mp hdag_sc.diam_le) u v hr'
          rwa [hsup_eq] at this
        rw [hopDist_eq_dist_of_dist_le hd_le_h, ENNReal.ofReal_one, one_mul]
      · rw [(dist_eq_top_iff _ u v).mpr hr, ENNReal.ofReal_one, one_mul]; exact le_top
    set T_b := dagIters (groupFactor lam h) out.blocks.length
    have hTb_le : T_b ≤ T_DAG :=
      dagIters_mono (by have := eight_le_groupFactor hlam hh; omega)
        (length_le_card_of_topo hscc.toIsTopologicalBlockOrder)
    have hstar_edges : stars.edgeCount ≤ 2 * (ofDigraph G).nonIsolated.card :=
      edgeCount_blockStars_le (G := ofDigraph G) (d := 1) (dw := d) htopo.pairwise_disjoint hwdiam
    have hGstar_edges :
        digraphEdgeCount Gstar.toDigraph ≤
          digraphEdgeCount G + 2 * (ofDigraph G).nonIsolated.card := by
      have hdg : digraphEdgeCount Gstar.toDigraph = Gstar.edgeCount := by
        simp [digraphEdgeCount, hGstar_eq]
      rw [hdg]
      calc Gstar.edgeCount
          ≤ ((ofDigraph G).deleteEdges out.cutEdges).edgeCount + stars.edgeCount :=
            edgeCount_union_le _ _
        _ ≤ (ofDigraph G).edgeCount + 2 * (ofDigraph G).nonIsolated.card :=
            Nat.add_le_add (edgeCount_deleteEdges_le _ _) hstar_edges
        _ = digraphEdgeCount G + 2 * (ofDigraph G).nonIsolated.card := rfl
    have hpow_a : (1 + a) ^ T_b ≤ (1 + a) ^ T_DAG := pow_le_pow_right₀ (by linarith) hTb_le
    have hsample_edges_le :
        (stars.union E_u).edgeCount ≤ 2 * (ofDigraph G).nonIsolated.card + dagRes.1.edgeCount := by
      rw [← hEu_edges]
      exact le_trans (edgeCount_union_le stars E_u) (Nat.add_le_add_right hstar_edges _)
    have hgen_sz : ((stars.union E_u).edgeCount : ℝ) ≤
        2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          (1 + a) ^ T_DAG *
            ((digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
              (T_DAG : ℝ) * b) := by
      have h1 : ((stars.union E_u).edgeCount : ℝ) ≤
          2 * ((ofDigraph G).nonIsolated.card : ℝ) + (dagRes.1.edgeCount : ℝ) := by
        exact_mod_cast hsample_edges_le
      have h2 : (digraphEdgeCount Gstar.toDigraph : ℝ) + (T_b : ℝ) * b ≤
          (digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
            (T_DAG : ℝ) * b := by
        have hGsR : (digraphEdgeCount Gstar.toDigraph : ℝ) ≤
            (digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) := by
          exact_mod_cast hGstar_edges
        have hTbR : (T_b : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTb_le
        nlinarith
      have h3 : (1 + a) ^ T_b * ((digraphEdgeCount Gstar.toDigraph : ℝ) + (T_b : ℝ) * b) ≤
          (1 + a) ^ T_DAG *
            ((digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
              (T_DAG : ℝ) * b) :=
        mul_le_mul hpow_a h2 (by positivity) (by positivity)
      linarith
    have hsm_sz : a * (T_DAG : ℝ) ≤ 1 →
        ((stars.union E_u).edgeCount : ℝ) ≤
          2 * ((ofDigraph G).nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
              2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b) := by
      intro haT
      have hTbR : (T_b : ℝ) ≤ (T_DAG : ℝ) := by exact_mod_cast hTb_le
      have haTb : a * (T_b : ℝ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hTbR ha) haT
      have hd_sm := hdag_sm haTb
      have h1 : ((stars.union E_u).edgeCount : ℝ) ≤
          2 * ((ofDigraph G).nonIsolated.card : ℝ) + (dagRes.1.edgeCount : ℝ) := by
        exact_mod_cast hsample_edges_le
      have hGsR : (digraphEdgeCount Gstar.toDigraph : ℝ) ≤
          (digraphEdgeCount G : ℝ) + 2 * ((ofDigraph G).nonIsolated.card : ℝ) := by
        exact_mod_cast hGstar_edges
      have hmul : 3 * (T_b : ℝ) * (a * (digraphEdgeCount Gstar.toDigraph : ℝ) + b) ≤
          3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
            2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b) :=
        mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      linarith
    refine ⟨hs_unit, hs_tc, hhop1, hgen_sz, hsm_sz, ?_, ?_, ?_, ?_⟩
    · change out.cost.seqOracleCalls + dagRes.2.seqOracleCalls ≤ T_DAG
      omega
    · change max out.cost.maxOracleEdges dagRes.2.maxOracleEdges ≤
        (stars.union E_u).edgeCount + digraphEdgeCount G + 2 * (ofDigraph G).nonIsolated.card
      have hdag_le_s : dagRes.1.edgeCount ≤ (stars.union E_u).edgeCount := by
        rw [← hEu_edges]; exact edgeCount_le_union_right stars E_u
      omega
    · change out.cost.addWork + dagRes.2.addWork ≤ _
      rw [hdag_work, add_zero]
      exact hwork
    · change out.cost.addDepth + dagRes.2.addDepth ≤ _
      rw [hdag_depth, add_zero]
      rwa [hd_eq] at hdepth
  constructor
  · -- Part 1: Deterministic support invariants.
    intro res hres
    rw [show μ = (iid (lddPMF (ofDigraph G) deg d) R).map _ from rfl,
      PMF.mem_support_map_iff] at hres
    rcases hres with ⟨ω, hω, rfl⟩
    have hω_supp : ∀ r : Fin R, ω r ∈ (lddPMF (ofDigraph G) deg d).support :=
      (mem_support_iid_iff _ _).mp hω
    set samples := (List.finRange R).map fun r ↦ oneSampleShortcut oracle G (ω r)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine unit_unionList fun H hH ↦ ?_
      rw [List.mem_map] at hH
      rcases hH with ⟨s, hs, rfl⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      exact (hsample (ω r) (hω_supp r)).1
    · refine adj_unionList_imp fun H hH ↦ ?_
      rw [List.mem_map] at hH
      rcases hH with ⟨s, hs, rfl⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      exact (hsample (ω r) (hω_supp r)).2.1
    · have h1 := edgeCount_unionList_le (samples.map Prod.fst)
      have h1R : ((unionList (samples.map Prod.fst)).edgeCount : ℝ) ≤
          (((samples.map Prod.fst).map edgeCount).sum : ℝ) := by exact_mod_cast h1
      have hsum : (((samples.map Prod.fst).map edgeCount).sum : ℝ) ≤
          (R : ℝ) * (2 * ((ofDigraph G).nonIsolated.card : ℝ) +
            (1 + a) ^ T_DAG * ((digraphEdgeCount G : ℝ) +
              2 * ((ofDigraph G).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b)) := by
        set B := 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          (1 + a) ^ T_DAG * ((digraphEdgeCount G : ℝ) +
            2 * ((ofDigraph G).nonIsolated.card : ℝ) + (T_DAG : ℝ) * b)
        rw [List.map_map, List.map_map, Nat.cast_list_sum]
        have hlen : ((List.finRange R).map
            ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).length = R := by
          simp
        calc (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).map
                (Nat.cast (R := ℝ))).sum
            ≤ (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).length : ℝ) *
                B := by
              have hls := List.sum_le_length_nsmul
                (((List.finRange R).map
                  ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).map
                  (Nat.cast (R := ℝ))) B fun x hx ↦ by
                rw [List.mem_map] at hx
                rcases hx with ⟨y, hy, rfl⟩
                rw [List.mem_map] at hy
                rcases hy with ⟨r, _, rfl⟩
                exact (hsample (ω r) (hω_supp r)).2.2.2.1
              simpa [nsmul_eq_mul] using hls
          _ = (R : ℝ) * B := by rw [hlen]
      linarith
    · intro haT
      have h1 := edgeCount_unionList_le (samples.map Prod.fst)
      have h1R : ((unionList (samples.map Prod.fst)).edgeCount : ℝ) ≤
          (((samples.map Prod.fst).map edgeCount).sum : ℝ) := by exact_mod_cast h1
      have hsum : (((samples.map Prod.fst).map edgeCount).sum : ℝ) ≤
          (R : ℝ) * (2 * ((ofDigraph G).nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
              2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b)) := by
        set B := 2 * ((ofDigraph G).nonIsolated.card : ℝ) +
          3 * (T_DAG : ℝ) * (a * ((digraphEdgeCount G : ℝ) +
            2 * ((ofDigraph G).nonIsolated.card : ℝ)) + b)
        rw [List.map_map, List.map_map, Nat.cast_list_sum]
        have hlen : ((List.finRange R).map
            ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).length = R := by
          simp
        calc (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).map
                (Nat.cast (R := ℝ))).sum
            ≤ (((List.finRange R).map
                ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).length : ℝ) *
                B := by
              have hls := List.sum_le_length_nsmul
                (((List.finRange R).map
                  ((edgeCount ∘ Prod.fst) ∘ fun r ↦ oneSampleShortcut oracle G (ω r))).map
                  (Nat.cast (R := ℝ))) B fun x hx ↦ by
                rw [List.mem_map] at hx
                rcases hx with ⟨y, hy, rfl⟩
                rw [List.mem_map] at hy
                rcases hy with ⟨r, _, rfl⟩
                exact (hsample (ω r) (hω_supp r)).2.2.2.2.1 haT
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
          exact (hsample (ω r) (hω_supp r)).2.2.2.2.2.1)
      simpa [samples] using hle
    · refine ParCost.parList_maxOracleEdges_le _ fun c hc ↦ ?_
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      have hs_mem : s.1 ∈ samples.map Prod.fst := List.mem_map_of_mem hs
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      have hle1 := (hsample (ω r) (hω_supp r)).2.2.2.2.2.2.1
      have hle2 := edgeCount_le_unionList_of_mem hs_mem
      dsimp only
      omega
    · rw [ParCost.parList_addWork]
      have hle := List.sum_le_length_nsmul ((samples.map Prod.snd).map ParCost.addWork)
        ((lddLevels (Fintype.card V) + 1) *
          (4 * lddSampleCount (Fintype.card V) deg * (digraphEdgeCount G + Fintype.card V)))
        (fun x hx ↦ by
          rw [List.mem_map] at hx
          rcases hx with ⟨c, hc, rfl⟩
          rw [List.mem_map] at hc
          rcases hc with ⟨s, hs, rfl⟩
          rw [List.mem_map] at hs
          rcases hs with ⟨r, _, rfl⟩
          exact (hsample (ω r) (hω_supp r)).2.2.2.2.2.2.2.1)
      simpa [samples] using hle
    · refine ParCost.parList_addDepth_le _ fun c hc ↦ ?_
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      rw [List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩
      exact (hsample (ω r) (hω_supp r)).2.2.2.2.2.2.2.2
  · -- Part 2: High-probability unweighted path shortcutting.
    intro u v p hplen
    set n := Fintype.card V
    have hpwt : p.weight = p.hopLength := walk_weight_ofDigraph_eq_hopLength G p
    have hd_ge : (lam * h : ℝ) ≤ 3 * (d : ℝ) := by
      have h81 : 81 ≤ lam * h := by nlinarith
      have : lam * h ≤ 3 * d := by rw [hd_eq]; omega
      exact_mod_cast this
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlh_posR : (0 : ℝ) < (lam * h : ℝ) := by positivity
    have h1d_le : 1 / (d : ℝ) ≤ 3 / ((lam : ℝ) * (h : ℝ)) := by
      rw [div_le_div_iff₀ hd_posR hlh_posR]
      linarith
    set E_bound : ℝ := 600 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 /
      ((lam : ℝ) * (h : ℝ)) * (p.hopLength : ℝ)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    have hE_pos : 0 < E_bound := by
      have hpl_pos : (0 : ℝ) < (p.hopLength : ℝ) := by exact_mod_cast hplen
      positivity
    have hsum_le_E : (∑ k : Fin p.edges.length,
        ((lddPMF (ofDigraph G) deg d).toOuterMeasure
          {out | p.edges[k] ∈ out.cutEdges}).toReal) ≤ E_bound := by
      have h1 := sum_ldd_cut_prob_walk (ofDigraph G) hn hd1 hd_le' p
      rw [hpwt] at h1
      have hnum_nn : 0 ≤ 200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
      calc (∑ k : Fin p.edges.length,
              ((lddPMF (ofDigraph G) deg d).toOuterMeasure
                {out | p.edges[k] ∈ out.cutEdges}).toReal)
          ≤ 200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 / (d : ℝ) * (p.hopLength : ℝ) := h1
        _ = (200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 * (1 / (d : ℝ))) *
              (p.hopLength : ℝ) := by ring
        _ ≤ (200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 * (3 / ((lam : ℝ) * (h : ℝ)))) *
              (p.hopLength : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1d_le hnum_nn)
              (Nat.cast_nonneg _)
        _ = E_bound := by simp only [E_bound]; field_simp; ring
    set t := 2 * E_bound
    have ht_pos : 0 < t := by linarith
    let badOut : LddOut V → Prop := fun out ↦ t ≤ (walkCutCount p out.cutEdges : ℝ)
    have hbad_half : ((lddPMF (ofDigraph G) deg d).toOuterMeasure {out | badOut out}).toReal ≤
        1 / 2 := by
      have hev : {out : LddOut V | badOut out} =
          {out : LddOut V | t ≤ ((Finset.univ.filter
            (fun k : Fin p.edges.length ↦ p.edges[k] ∈ out.cutEdges)).card : ℝ)} := by
        ext out
        simp only [Set.mem_ofPred_eq, badOut, walkCutCount_eq_card_fin]
      rw [hev]
      have hm := pmf_markov_count_le (lddPMF (ofDigraph G) deg d)
        (fun (k : Fin p.edges.length) (out : LddOut V) ↦ p.edges[k] ∈ out.cutEdges) ht_pos hsum_le_E
      have hdiv : E_bound / t = 1 / 2 := by simp only [t]; field_simp
      rwa [hdiv] at hm
    have hgood_imp : ∀ ω ∈ (iid (lddPMF (ofDigraph G) deg d) R).support,
        (∃ r : Fin R, ¬badOut (ω r)) →
        let samples := (List.finRange R).map fun r ↦ oneSampleShortcut oracle G (ω r)
        ∃ q : Walk ((ofDigraph G).union (unionList (samples.map Prod.fst))) u v,
          (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrimeUnweighted n deg lam + (h : ℝ) := by
      intro ω hω ⟨r, hr_good⟩ samples
      have hout_supp := (mem_support_iid_iff _ _).mp hω r
      have hhop_r := (hsample (ω r) hout_supp).2.2.1
      obtain ⟨q_s, hqs_len, _⟩ := walk_shortcut_with_cut_edges (le_refl (1 : ℝ)) hhop_r p
      have hmem_sample : (oneSampleShortcut oracle G (ω r)).1 ∈ samples.map Prod.fst :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      obtain ⟨q, hq_len, _⟩ := walk_lift_unionList hmem_sample q_s
      refine ⟨q, ?_⟩
      have hk_lt : (walkCutCount p (ω r).cutEdges : ℝ) < t := not_le.mp hr_good
      have hh1_le : ((h + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
        have : h + 1 ≤ 2 * h := by omega
        exact_mod_cast this
      have hlenR : (q.hopLength : ℝ) ≤
          (walkCutCount p (ω r).cutEdges : ℝ) * ((h + 1 : ℕ) : ℝ) + (h : ℝ) := by
        rw [hq_len]
        exact_mod_cast hqs_len
      have hmul : (walkCutCount p (ω r).cutEdges : ℝ) * ((h + 1 : ℕ) : ℝ) ≤ t * (2 * (h : ℝ)) :=
        mul_le_mul hk_lt.le hh1_le (by positivity) ht_pos.le
      have ht2h : t * (2 * (h : ℝ)) = (p.hopLength : ℝ) / lamPrimeUnweighted n deg lam := by
        simp only [t, E_bound, lamPrimeUnweighted]
        have hlam_ne : (lam : ℝ) ≠ 0 := by positivity
        have hh_ne : (h : ℝ) ≠ 0 := by positivity
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
        have hdeg_ne : ((deg + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hmap : μ.toOuterMeasure {res | ¬∃ q : Walk ((ofDigraph G).union res.1) u v,
        (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrimeUnweighted n deg lam + (h : ℝ)} ≤
        (iid (lddPMF (ofDigraph G) deg d) R).toOuterMeasure
          {ω : Fin R → LddOut V | ∀ r : Fin R, badOut (ω r)} := by
      set D := iid (lddPMF (ofDigraph G) deg d) R
      set f : (Fin R → LddOut V) → WeightedDigraph V × ParCost := fun ω ↦
        let samples := (List.finRange R).map fun r ↦ oneSampleShortcut oracle G (ω r)
        (unionList (samples.map Prod.fst), ParCost.parList (samples.map Prod.snd))
      set Ebad : Set (WeightedDigraph V × ParCost) :=
        {res | ¬∃ q : Walk ((ofDigraph G).union res.1) u v,
          (q.hopLength : ℝ) ≤ (p.hopLength : ℝ) / lamPrimeUnweighted n deg lam + (h : ℝ)}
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
        ≤ ((iid (lddPMF (ofDigraph G) deg d) R).toOuterMeasure
            {ω : Fin R → LddOut V | ∀ r : Fin R, badOut (ω r)}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmap
      _ ≤ (1 / 2 : ℝ) ^ R :=
          iid_forall_bad_le_pow (lddPMF (ofDigraph G) deg d) R badOut hbad_half

end WeightedDigraph

end Papers.arxiv_2508_20302
