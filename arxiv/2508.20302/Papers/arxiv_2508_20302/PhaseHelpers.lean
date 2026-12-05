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
public import «Papers».arxiv_2508_20302.LDD

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Building Blocks for Single-Phase Reductions (Lemma 3.7, Stars, Path Splitting)

Provides the shared probabilistic and graph-theoretic building blocks used by both the weighted
single-phase hopset construction (`OnePhase.lean`, Lemma 3.6) and its unweighted shortcut
counterpart (`OnePhaseShortcut.lean`, Corollary 3.2):

- Repaired length scaling `ℓ_j(e) = ⌈ℓ(e) / σ⌉` with `σ = max 1 ⌈ε · 2^j⌉` and Lemma 3.7
  (`lem:apxellj`), together with a compiling counterexample to the literal `main.tex:446`
  scaling formula.
- Bidirected star augmentation (`blockStars`), proving distance preservation, SCC strong
  diameter `≤ 2 d`, topological SCC ordering, and `≤ 2 |V_nonIso|` edge count.
- General `PMF` Markov inequality and `iid` amplification (`iid_forall_bad_le_pow`) without
  finiteness hypotheses on the sample space.
- Path-splitting shortcut lemma (`walk_shortcut_with_cut_edges`) and walk-lifting helpers.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.scaleFactor`: scaling factor `σ = max 1 ⌈ε · 2^j⌉`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.blockStars`: bidirected stars on LDD blocks.
- `Papers.«arxiv-2508.20302».WeightedDigraph.walkCutCount`: number of edges of a walk in a cut.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.literal_scaled_length_counterexample`: refutes
  the literal `main.tex:446` formula against Lemma 3.7 (`main.tex:475`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.scaled_walk_weight_bounds`: Lemma 3.7 (`lem:apxellj`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.blockStars_topo_and_strongDiam`: star augmentation
  produces a topologically ordered SCC decomposition of strong diameter `≤ 2 d`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.walk_shortcut_with_cut_edges`: path-splitting lemma.
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Lemma 3.7 (`lem:apxellj`) and Counterexample to Literal `main.tex:446` -/

/-- Monotonicity of `dagIters k z` in `z` for `2 ≤ k`. -/
theorem dagIters_mono {k a b : ℕ} (hk : 2 ≤ k) (hab : a ≤ b) :
    dagIters k a ≤ dagIters k b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    by_cases ha1 : a ≤ 1
    · by_cases ha0 : a = 0
      · subst ha0; simp
      · have ha1' : a = 1 := by omega
        subst ha1'
        by_cases hb1 : b = 1
        · subst hb1; simp
        · rw [dagIters_one, dagIters_eq_succ hk (by omega)]; omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [dagIters_eq_succ hk ha2, dagIters_eq_succ hk hb2]
      have hdiv_le : (a + k - 1) / k ≤ (b + k - 1) / k := Nat.div_le_div_right (by omega)
      have hdiv_lt : (b + k - 1) / k < b := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : b + k ≤ b * k := by nlinarith
        omega
      exact Nat.add_le_add_left (ih _ hdiv_lt hdiv_le) 1

/-- Literal edge-scaling formula written on `main.tex:446`:
`⌈ℓ(e) * min(1, 1 / (ε * 2^j))⌉`. -/
noncomputable def literalScaledLen (eps : ℝ) (j : ℕ) (w : ℕ+) : ℕ :=
  Nat.ceil ((w : ℝ) * min 1 (1 / (eps * (2 : ℝ) ^ j)))

/-- **Counterexample to literal `main.tex:446` scaling formula**:
with `ε = 1 / 100`, `j = 7`, and a single-edge path `p` of length `ℓ(p) = 128` (so
`ℓ(p) / |p| = 128 = 2^7 ∈ [2^7, 2^8]`), we have `σ = ⌈ε · 2^7⌉ = 2`, while the literal formula
on `main.tex:446` gives `ℓ_j(p) = ⌈128 / 1.28⌉ = 100 > 65.28 = (1 + 2 ε) · (ℓ(p) / σ)`,
violating Lemma 3.7 (`main.tex:475`). -/
theorem literal_scaled_length_counterexample :
    let eps : ℝ := 1 / 100
    let j : ℕ := 7
    let w : ℕ+ := ⟨128, by norm_num⟩
    let σ : ℕ := Nat.ceil (eps * (2 : ℝ) ^ j)
    (2 : ℝ) ^ j ≤ (w : ℝ) ∧ (w : ℝ) ≤ (2 : ℝ) ^ (j + 1) ∧
    (1 + 2 * eps) * ((w : ℝ) / (σ : ℝ)) < (literalScaledLen eps j w : ℝ) := by
  dsimp only [literalScaledLen]
  have hσ : Nat.ceil ((1 / 100 : ℝ) * (2 : ℝ) ^ 7) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hmin : min (1 : ℝ) (1 / ((1 / 100 : ℝ) * (2 : ℝ) ^ 7)) = 25 / 32 := by
    rw [min_eq_right] <;> norm_num
  have hceil : Nat.ceil (((128 : ℕ) : ℝ) * (25 / 32 : ℝ)) = 100 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hσ, hmin]
  change (1 + 2 * (1 / 100 : ℝ)) * (((128 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) <
    (Nat.ceil (((128 : ℕ) : ℝ) * (25 / 32 : ℝ)) : ℝ)
  rw [hceil]
  norm_num

/-- Positive scaling factor `σ = max 1 ⌈ε · 2^j⌉` for phase `j` (`main.tex:473`). -/
noncomputable def scaleFactor (eps : ℝ) (j : ℕ) : ℕ+ :=
  ⟨max 1 (Nat.ceil (eps * (2 : ℝ) ^ j)), by omega⟩

/-- For `ε > 0`, `(scaleFactor eps j : ℕ) = Nat.ceil (eps * 2^j)`. -/
theorem scaleFactor_val_of_pos {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    (scaleFactor eps j : ℕ) = Nat.ceil (eps * (2 : ℝ) ^ j) := by
  have hpos : 0 < eps * (2 : ℝ) ^ j := by positivity
  have h1 : 1 ≤ Nat.ceil (eps * (2 : ℝ) ^ j) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    linarith)
  simp [scaleFactor, max_eq_right h1]

/-- For `ε > 0`, `eps * 2^j ≤ (scaleFactor eps j : ℝ)`. -/
theorem mul_pow_le_scaleFactor {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    eps * (2 : ℝ) ^ j ≤ ((scaleFactor eps j : ℕ) : ℝ) := by
  rw [scaleFactor_val_of_pos heps j]
  exact Nat.le_ceil _

/-- Map a walk in `G` to the corresponding walk in `G.scaleDown σ`. -/
def scaledWalk (G : WeightedDigraph V) (σ : ℕ+) {u v : V} (p : Walk G u v) :
    Walk (G.scaleDown σ) u v :=
  p.map fun h ↦ (adj_scaleDown G σ _ _).mpr h

@[simp]
theorem scaledWalk_hopLength (G : WeightedDigraph V) (σ : ℕ+) {u v : V} (p : Walk G u v) :
    (scaledWalk G σ p).hopLength = p.hopLength :=
  p.hopLength_map (fun h ↦ (adj_scaleDown G σ _ _).mpr h)

/-- Basic two-sided walk-weight bounds under `scaleDown σ`:
`p.weight / σ ≤ (scaledWalk G σ p).weight ≤ p.weight / σ + p.hopLength`. -/
theorem scaledWalk_weight_basic (G : WeightedDigraph V) (σ : ℕ+) {u v : V} (p : Walk G u v) :
    (p.weight : ℝ) / ((σ : ℕ) : ℝ) ≤ ((scaledWalk G σ p).weight : ℝ) ∧
    ((scaledWalk G σ p).weight : ℝ) ≤ (p.weight : ℝ) / ((σ : ℕ) : ℝ) + (p.hopLength : ℝ) := by
  induction p with
  | nil => simp [scaledWalk, Walk.map]
  | cons hadj rest ih =>
    have hstep : (scaledWalk G σ (Walk.cons hadj rest)).weight =
        ((G.scaleDown σ).edgeLen ((adj_scaleDown G σ _ _).mpr hadj) : ℕ) +
          (scaledWalk G σ rest).weight := rfl
    rw [hstep]
    simp only [Walk.weight_cons, Walk.hopLength_cons, Nat.cast_add, Nat.cast_one]
    have hel : ((G.scaleDown σ).edgeLen ((adj_scaleDown G σ _ _).mpr hadj) : ℕ) =
        (ceilDivPNat (G.edgeLen hadj) σ : ℕ) := by
      rw [edgeLen_scaleDown]
    rw [hel]
    have hlo : ((G.edgeLen hadj : ℕ) : ℝ) / ((σ : ℕ) : ℝ) ≤
        ((ceilDivPNat (G.edgeLen hadj) σ : ℕ) : ℝ) := div_le_ceilDivPNat (G.edgeLen hadj) σ
    have hhi : ((ceilDivPNat (G.edgeLen hadj) σ : ℕ) : ℝ) <
        ((G.edgeLen hadj : ℕ) : ℝ) / ((σ : ℕ) : ℝ) + 1 :=
      ceilDivPNat_lt_div_add_one (G.edgeLen hadj) σ
    rw [add_div]
    constructor
    · linarith [ih.1, hlo]
    · linarith [ih.2, hhi]

/-- **Lemma 3.7 (`lem:apxellj`, `main.tex:474-482`)** with repaired scaling `ℓ_j(e) = ⌈ℓ(e) / σ⌉`
where `σ = ⌈ε · 2^j⌉`: for every `ε > 0` and every walk `p` in `G` with `2^j ≤ ℓ(p) / |p|`
(i.e. `|p| · 2^j ≤ ℓ(p)`),
`ℓ(p) / σ ≤ ℓ_j(p) ≤ (1 + 2 ε) · (ℓ(p) / σ)`. -/
theorem scaled_walk_weight_bounds (G : WeightedDigraph V) {eps : ℝ} (heps : 0 < eps) (j : ℕ)
    {u v : V} (p : Walk G u v) (hratio : (p.hopLength : ℝ) * (2 : ℝ) ^ j ≤ (p.weight : ℝ)) :
    let σ := scaleFactor eps j
    (p.weight : ℝ) / ((σ : ℕ) : ℝ) ≤ ((scaledWalk G σ p).weight : ℝ) ∧
    ((scaledWalk G σ p).weight : ℝ) ≤ (1 + 2 * eps) * ((p.weight : ℝ) / ((σ : ℕ) : ℝ)) := by
  intro σ
  have hbasic := scaledWalk_weight_basic G σ p
  refine ⟨hbasic.1, ?_⟩
  by_cases hsmall : eps * (2 : ℝ) ^ j ≤ 1
  · have hσ1 : σ = 1 := by
      apply PNat.eq
      rw [scaleFactor_val_of_pos heps j]
      have hceil1 : Nat.ceil (eps * (2 : ℝ) ^ j) = 1 := by
        rw [Nat.ceil_eq_iff (by norm_num)]
        exact ⟨by simp only [Nat.sub_self, Nat.cast_zero]; positivity, by simpa using hsmall⟩
      exact hceil1
    have hwt_eq : (scaledWalk G σ p).weight = p.weight := by
      rw [hσ1]
      clear hratio hbasic hsmall hσ1 σ
      induction p with
      | nil => rfl
      | cons hadj rest ih =>
        have hstep : (scaledWalk G 1 (Walk.cons hadj rest)).weight =
            ((G.scaleDown 1).edgeLen ((adj_scaleDown G 1 _ _).mpr hadj) : ℕ) +
              (scaledWalk G 1 rest).weight := rfl
        rw [hstep, Walk.weight_cons]
        have hel : ((G.scaleDown 1).edgeLen ((adj_scaleDown G 1 _ _).mpr hadj) : ℕ) =
            (G.edgeLen hadj : ℕ) := by
          rw [edgeLen_scaleDown]
          change ((G.edgeLen hadj : ℕ) + 1 - 1) / 1 = (G.edgeLen hadj : ℕ)
          omega
        omega
    rw [hwt_eq, hσ1]
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    have hpw_nn : (0 : ℝ) ≤ (p.weight : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hsmall
    have hσ_pos : (0 : ℝ) < ((σ : ℕ) : ℝ) := Nat.cast_pos.mpr σ.2
    have hσ_lt : ((σ : ℕ) : ℝ) < 2 * (eps * (2 : ℝ) ^ j) := by
      rw [scaleFactor_val_of_pos heps j]
      have hceil_lt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ eps * (2 : ℝ) ^ j)
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hhop_le : (p.hopLength : ℝ) ≤ 2 * eps * ((p.weight : ℝ) / ((σ : ℕ) : ℝ)) := by
      have h1 : (p.hopLength : ℝ) ≤ (p.weight : ℝ) / (2 : ℝ) ^ j :=
        (le_div_iff₀ hpow_pos).mpr hratio
      have h2 : (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 * eps / ((σ : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hσ_pos]
        linarith
      have hpw_nn : (0 : ℝ) ≤ (p.weight : ℝ) := Nat.cast_nonneg _
      calc (p.hopLength : ℝ)
          ≤ (p.weight : ℝ) * (1 / (2 : ℝ) ^ j) := by simpa [div_eq_mul_inv] using h1
        _ ≤ (p.weight : ℝ) * (2 * eps / ((σ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hpw_nn
        _ = 2 * eps * ((p.weight : ℝ) / ((σ : ℕ) : ℝ)) := by ring
    linarith [hbasic.2]

/-- Uniform bound `(1 + 2 ε) / σ ≤ 3 / (min(ε, 1) · 2^j)` valid for all `ε > 0` (both `ε ≤ 1`
and `ε > 1`, matching `main.tex:441`). -/
theorem one_add_two_eps_div_scaleFactor_le {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    (1 + 2 * eps) / ((scaleFactor eps j : ℕ) : ℝ) ≤ 3 / (min eps 1 * (2 : ℝ) ^ j) := by
  have hσ_ge : eps * (2 : ℝ) ^ j ≤ ((scaleFactor eps j : ℕ) : ℝ) :=
    mul_pow_le_scaleFactor heps j
  have hσ_pos : (0 : ℝ) < ((scaleFactor eps j : ℕ) : ℝ) := Nat.cast_pos.mpr (scaleFactor eps j).2
  have hden_pos : (0 : ℝ) < min eps 1 * (2 : ℝ) ^ j := by
    have : 0 < min eps 1 := lt_min heps zero_lt_one
    positivity
  rw [div_le_div_iff₀ hσ_pos hden_pos]
  by_cases hle : eps ≤ 1
  · rw [min_eq_left hle]
    have h1 : 1 + 2 * eps ≤ 3 := by linarith
    have h2 : (1 + 2 * eps) * (eps * (2 : ℝ) ^ j) ≤ 3 * (eps * (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  · push Not at hle
    rw [min_eq_right hle.le, one_mul]
    have h1 : 1 + 2 * eps ≤ 3 * eps := by linarith
    have h2 : (1 + 2 * eps) * (2 : ℝ) ^ j ≤ 3 * (eps * (2 : ℝ) ^ j) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
      linarith
    linarith

/-! ### Distance Preservation and Walk-Lifting Helpers -/

/-- A unit-weighted digraph equals `ofDigraph G.toDigraph`. -/
theorem ofDigraph_toDigraph_of_unit {G : WeightedDigraph V}
    (hunit : ∀ {u v : V} (h : G.Adj u v), G.edgeLen h = 1) :
    ofDigraph G.toDigraph = G := by
  ext u v
  cases hw : G.weight u v with
  | none => simp [ofDigraph, toDigraph, hw]
  | some c =>
    have hadj : G.Adj u v := by simp [Adj, hw]
    have hc : c = 1 := by
      have h1 := hunit hadj
      simp only [edgeLen, hw, Option.get_some] at h1
      exact h1
    subst hc
    simp [ofDigraph, toDigraph, hw]

/-- If every edge `(x, y)` of `H` has length at least `G.dist x y`, then adding `H` to `G`
does not decrease shortest-path distances. -/
theorem dist_le_dist_union_of_edge_ge {G H : WeightedDigraph V}
    (hge : ∀ {x y : V} (he : H.Adj x y), G.dist x y ≤ ((H.edgeLen he : ℕ) : ℕ∞)) :
    ∀ u v : V, G.dist u v ≤ (G.union H).dist u v := by
  intro u v
  refine le_dist_of_forall_walk fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    simp only [Walk.weight_cons, Nat.cast_add]
    have hedge : G.dist a b ≤ (((G.union H).edgeLen hadj : ℕ) : ℕ∞) := by
      rcases edgeLen_union_eq_left_or_right hadj with ⟨hG, heq⟩ | ⟨hH, heq⟩
      · rw [heq]; exact dist_le_edgeLen hG
      · rw [heq]; exact hge hH
    exact le_trans (dist_triangle G a b c) (add_le_add hedge ih)

/-- If every graph in `Hs` preserves distances in `G`, then so does `unionList Hs`. -/
theorem dist_le_dist_union_unionList {G : WeightedDigraph V} {Hs : List (WeightedDigraph V)}
    (hHs : ∀ H ∈ Hs, ∀ u v : V, G.dist u v ≤ (G.union H).dist u v) :
    ∀ u v : V, G.dist u v ≤ (G.union (unionList Hs)).dist u v := by
  suffices ∀ acc : WeightedDigraph V,
      (∀ u v, G.dist u v ≤ (G.union acc).dist u v) →
      ∀ Ls : List (WeightedDigraph V),
      (∀ H ∈ Ls, ∀ u v, G.dist u v ≤ (G.union H).dist u v) →
      ∀ u v, G.dist u v ≤ (G.union (Ls.foldl union acc)).dist u v by
    exact this (empty V) (fun u v ↦ by simp) Hs hHs
  intro acc hacc Ls
  induction Ls generalizing acc with
  | nil => intro _ u v; exact hacc u v
  | cons H Ls ih =>
    intro hLs u v
    apply ih (acc.union H) (fun x y ↦ ?_) (fun K hK ↦ hLs K (List.mem_cons_of_mem H hK)) u v
    refine dist_le_dist_union_of_edge_ge (G := G) (H := acc.union H) ?_ x y
    intro a b hab
    rcases edgeLen_union_eq_left_or_right hab with ⟨h1, heq⟩ | ⟨h2, heq⟩
    · rw [heq]
      exact le_trans (hacc a b) (le_trans (dist_union_le_right G acc a b) (dist_le_edgeLen h1))
    · rw [heq]
      exact le_trans (hLs H List.mem_cons_self a b)
        (le_trans (dist_union_le_right G H a b) (dist_le_edgeLen h2))

/-- If `H_j` preserves distances in `G.scaleDown σ`, then `H_j.scaleUp σ` preserves distances
in `G` (`main.tex:505`). -/
theorem dist_le_dist_union_scaleUp_of_scaleDown {G H : WeightedDigraph V} (σ : ℕ+)
    (hpres : ∀ u v : V, (G.scaleDown σ).dist u v ≤ ((G.scaleDown σ).union H).dist u v) :
    ∀ u v : V, G.dist u v ≤ (G.union (H.scaleUp σ)).dist u v := by
  refine dist_le_dist_union_of_edge_ge fun {x y} he ↦ ?_
  have hH : H.Adj x y := (adj_scaleUp H σ x y).mp he
  have hlen : ((H.scaleUp σ).edgeLen he : ℕ) = (σ : ℕ) * (H.edgeLen hH : ℕ) := by
    rw [edgeLen_scaleUp]; rfl
  rw [hlen, Nat.cast_mul]
  have hd1 : (G.scaleDown σ).dist x y ≤ ((H.edgeLen hH : ℕ) : ℕ∞) :=
    le_trans (hpres x y) (le_trans (dist_union_le_right _ _ x y) (dist_le_edgeLen hH))
  exact le_trans (dist_le_mul_dist_scaleDown G σ x y) (mul_le_mul_of_nonneg_left hd1 bot_le)

/-- Every edge of `H ∈ Hs` is present in `unionList Hs`. -/
theorem adj_unionList_of_mem {Hs : List (WeightedDigraph V)} {H : WeightedDigraph V}
    (hH : H ∈ Hs) {u v : V} (ha : H.Adj u v) : (unionList Hs).Adj u v := by
  have hfold : ∀ (acc : WeightedDigraph V) (Ls : List (WeightedDigraph V)),
      (acc.Adj u v ∨ ∃ K ∈ Ls, K.Adj u v) → (Ls.foldl union acc).Adj u v := by
    intro acc Ls
    induction Ls generalizing acc with
    | nil =>
      rintro (h | ⟨_, h, _⟩)
      · exact h
      · simp at h
    | cons K Ls ih =>
      rintro (h | ⟨M, hM, hMa⟩)
      · exact ih (acc.union K) (Or.inl (adj_union_left h))
      · rcases List.mem_cons.mp hM with rfl | htail
        · exact ih (acc.union M) (Or.inl (adj_union_right hMa))
        · exact ih (acc.union K) (Or.inr ⟨M, htail, hMa⟩)
  exact hfold (empty V) Hs (Or.inr ⟨H, hH, ha⟩)

/-- If every graph in `Hs` is unit-weighted, then so is `unionList Hs`. -/
theorem unit_unionList {Hs : List (WeightedDigraph V)}
    (hunit : ∀ H ∈ Hs, ∀ {u v : V} (ha : H.Adj u v), H.edgeLen ha = 1) :
    ∀ {u v : V} (ha : (unionList Hs).Adj u v), (unionList Hs).edgeLen ha = 1 := by
  suffices ∀ (acc : WeightedDigraph V),
      (∀ {u v : V} (ha : acc.Adj u v), acc.edgeLen ha = 1) →
      ∀ (Ls : List (WeightedDigraph V)),
      (∀ H ∈ Ls, ∀ {u v : V} (ha : H.Adj u v), H.edgeLen ha = 1) →
      ∀ {u v : V} (ha : (Ls.foldl union acc).Adj u v), (Ls.foldl union acc).edgeLen ha = 1 by
    intro u v ha
    exact this (empty V) (fun ha' ↦ False.elim (adj_empty _ _ ha')) Hs hunit ha
  intro acc hacc Ls
  induction Ls generalizing acc with
  | nil => intro _ _ _ ha; exact hacc ha
  | cons K Ls ih =>
    intro hLs u v ha
    refine ih (acc.union K) (fun {x y} hxy ↦ ?_)
      (fun M hM ↦ hLs M (List.mem_cons_of_mem K hM)) ha
    rcases edgeLen_union_eq_left_or_right hxy with ⟨hL, heq⟩ | ⟨hR, heq⟩
    · rw [heq]; exact hacc hL
    · rw [heq]; exact hLs K List.mem_cons_self hR

/-- If every edge of every graph in `Hs` lies in the transitive closure of `G₀`, then so does
every edge of `unionList Hs`. -/
theorem adj_unionList_imp {Hs : List (WeightedDigraph V)} {P : V → V → Prop}
    (hP : ∀ H ∈ Hs, ∀ u v : V, H.Adj u v → P u v) :
    ∀ u v : V, (unionList Hs).Adj u v → P u v := by
  suffices ∀ (acc : WeightedDigraph V), (∀ u v, acc.Adj u v → P u v) →
      ∀ (Ls : List (WeightedDigraph V)), (∀ H ∈ Ls, ∀ u v, H.Adj u v → P u v) →
      ∀ u v, (Ls.foldl union acc).Adj u v → P u v from
    this (empty V) (fun _ _ ha ↦ False.elim (adj_empty _ _ ha)) Hs hP
  intro acc hacc Ls
  induction Ls generalizing acc with
  | nil => intro _ u v ha; exact hacc u v ha
  | cons K Ls ih =>
    intro hLs u v ha
    refine ih (acc.union K) (fun x y hxy ↦ ?_)
      (fun M hM ↦ hLs M (List.mem_cons_of_mem K hM)) u v ha
    rcases (adj_union_iff acc K x y).mp hxy with hL | hR
    · exact hacc x y hL
    · exact hLs K List.mem_cons_self x y hR

/-- Edge count of any member `H ∈ Hs` is at most `(unionList Hs).edgeCount`. -/
theorem edgeCount_le_unionList_of_mem [Fintype V] {Hs : List (WeightedDigraph V)}
    {H : WeightedDigraph V} (hH : H ∈ Hs) :
    H.edgeCount ≤ (unionList Hs).edgeCount := by
  refine Finset.card_le_card fun e he ↦ ?_
  exact (mem_edgeSet _ _).mpr (adj_unionList_of_mem hH ((mem_edgeSet _ _).mp he))

/-- Lift a walk from `G ∪ H` into `G ∪ unionList Hs` when `H ∈ Hs` without increasing
hoplength or weight. -/
theorem walk_lift_unionList {G : WeightedDigraph V} {Hs : List (WeightedDigraph V)}
    {H : WeightedDigraph V} (hH : H ∈ Hs) {u v : V} (p : Walk (G.union H) u v) :
    ∃ q : Walk (G.union (unionList Hs)) u v,
      q.hopLength = p.hopLength ∧ q.weight ≤ p.weight := by
  have hsub : ∀ {x y : V} (ha : (G.union H).Adj x y),
      ∃ ha' : (G.union (unionList Hs)).Adj x y,
        ((G.union (unionList Hs)).edgeLen ha' : ℕ) ≤ ((G.union H).edgeLen ha : ℕ) := by
    have hfold : ∀ (acc : WeightedDigraph V) (Ls : List (WeightedDigraph V)) {x y : V},
        (∀ ha : H.Adj x y,
          (∃ ha1 : acc.Adj x y, (acc.edgeLen ha1 : ℕ) ≤ (H.edgeLen ha : ℕ)) ∨ H ∈ Ls) →
        ∀ ha : H.Adj x y,
          ∃ ha' : (Ls.foldl union acc).Adj x y,
            ((Ls.foldl union acc).edgeLen ha' : ℕ) ≤ (H.edgeLen ha : ℕ) := by
      intro acc Ls
      induction Ls generalizing acc with
      | nil =>
        intro x y h ha
        rcases h ha with h1 | hmem
        · exact h1
        · simp at hmem
      | cons K Ls ih =>
        intro x y h ha
        refine ih (acc.union K) (fun ha0 ↦ ?_) ha
        rcases h ha0 with ⟨ha1, hle1⟩ | hmem
        · left
          exact ⟨adj_union_left ha1, le_trans (edgeLen_union_le_left ha1) hle1⟩
        · rcases List.mem_cons.mp hmem with rfl | htail
          · left
            exact ⟨adj_union_right ha0, edgeLen_union_le_right ha0⟩
          · exact Or.inr htail
    intro x y ha
    rcases edgeLen_union_eq_left_or_right ha with ⟨hG, heq⟩ | ⟨hHa, heq⟩
    · exact ⟨adj_union_left hG, by rw [heq]; exact edgeLen_union_le_left hG⟩
    · obtain ⟨hu, hle⟩ := hfold (empty V) Hs (fun _ ↦ Or.inr hH) hHa
      exact ⟨adj_union_right hu, by rw [heq]; exact le_trans (edgeLen_union_le_right hu) hle⟩
  induction p with
  | nil => exact ⟨Walk.nil, rfl, le_rfl⟩
  | cons hadj rest ih =>
    obtain ⟨hadj', hle⟩ := hsub hadj
    obtain ⟨q', hql, hqw⟩ := ih
    exact ⟨Walk.cons hadj' q', by simp [hql], by simp only [Walk.weight_cons]; omega⟩

/-- Lift a walk in `(G.scaleDown σ).union H` to `G.union (H.scaleUp σ)` preserving hoplength
and multiplying weight by at most `σ`. -/
theorem walk_scaleUp_from_scaleDown (G H : WeightedDigraph V) (σ : ℕ+)
    {u v : V} (q : Walk ((G.scaleDown σ).union H) u v) :
    ∃ q' : Walk (G.union (H.scaleUp σ)) u v,
      q'.hopLength = q.hopLength ∧ q'.weight ≤ (σ : ℕ) * q.weight := by
  induction q with
  | nil => exact ⟨Walk.nil, rfl, by simp⟩
  | cons hadj rest ih =>
    obtain ⟨q', hql, hqw⟩ := ih
    rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
    · have hG : G.Adj _ _ := (adj_scaleDown G σ _ _).mp hL
      have hU : (G.union (H.scaleUp σ)).Adj _ _ := adj_union_left hG
      have hlen : ((G.union (H.scaleUp σ)).edgeLen hU : ℕ) ≤
          (σ : ℕ) * (((G.scaleDown σ).union H).edgeLen hadj : ℕ) := by
        rw [heq, edgeLen_scaleDown]
        exact le_trans (edgeLen_union_le_left hG) (le_mul_ceilDivPNat (G.edgeLen hG) σ)
      refine ⟨Walk.cons hU q', by simp [hql], ?_⟩
      simp only [Walk.weight_cons, Nat.mul_add]
      omega
    · have hUp : (H.scaleUp σ).Adj _ _ := (adj_scaleUp H σ _ _).mpr hR
      have hU : (G.union (H.scaleUp σ)).Adj _ _ := adj_union_right hUp
      have hlen : ((G.union (H.scaleUp σ)).edgeLen hU : ℕ) ≤
          (σ : ℕ) * (((G.scaleDown σ).union H).edgeLen hadj : ℕ) := by
        rw [heq]
        have h1 := edgeLen_union_le_right (G := G) hUp
        have h2 : ((H.scaleUp σ).edgeLen hUp : ℕ) = (σ : ℕ) * (H.edgeLen hR : ℕ) := by
          rw [edgeLen_scaleUp]; rfl
        exact le_trans h1 (le_of_eq h2)
      refine ⟨Walk.cons hU q', by simp [hql], ?_⟩
      simp only [Walk.weight_cons, Nat.mul_add]
      omega

/-- `nonIsolated` is invariant under `scaleDown`. -/
theorem nonIsolated_scaleDown [Fintype V] (G : WeightedDigraph V) (σ : ℕ+) :
    (G.scaleDown σ).nonIsolated = G.nonIsolated := by
  ext v; simp [nonIsolated]

/-! ### Bidirected Star Augmentation (`main.tex:464`) -/

/-- Bidirected stars of edge length `d` added on every nonempty block in `blocks`
(`main.tex:464`). -/
noncomputable def blockStars [DecidableEq V] (blocks : List (Finset V)) (d : ℕ+) :
    WeightedDigraph V :=
  unionList (blocks.map fun C ↦ if h : C.Nonempty then starGraph C h.choose d else empty V)

/-- Every edge of `blockStars blocks d` has both endpoints in some block `C ∈ blocks` and has
edge length `d`. -/
theorem adj_blockStars_imp [DecidableEq V] {blocks : List (Finset V)} {d : ℕ+} {u v : V}
    (h : (blockStars blocks d).Adj u v) :
    (∃ C ∈ blocks, u ∈ C ∧ v ∈ C) ∧ (blockStars blocks d).edgeLen h = d := by
  suffices ∀ (acc : WeightedDigraph V),
      (∀ {x y} (ha : acc.Adj x y), (∃ C ∈ blocks, x ∈ C ∧ y ∈ C) ∧ acc.edgeLen ha = d) →
      ∀ (Ls : List (Finset V)), (∀ C ∈ Ls, C ∈ blocks) →
      ∀ {x y} (ha : ((Ls.map fun C ↦
        if h : C.Nonempty then starGraph C h.choose d else empty V).foldl union acc).Adj x y),
        (∃ C ∈ blocks, x ∈ C ∧ y ∈ C) ∧
          ((Ls.map fun C ↦
            if h : C.Nonempty then starGraph C h.choose d else empty V).foldl union acc).edgeLen
              ha = d by
    exact this (empty V) (fun ha ↦ False.elim (adj_empty _ _ ha)) blocks (fun _ hC ↦ hC) h
  intro acc hacc Ls
  induction Ls generalizing acc with
  | nil => intro _ x y ha; exact hacc ha
  | cons C Ls ih =>
    intro hsub x y ha
    simp only [List.map_cons, List.foldl_cons] at ha ⊢
    refine ih _ (fun {a b} hab ↦ ?_) (fun D hD ↦ hsub D (List.mem_cons_of_mem C hD)) ha
    rcases edgeLen_union_eq_left_or_right hab with ⟨hL, heq⟩ | ⟨hR, heq⟩
    · exact ⟨(hacc hL).1, by rw [heq, (hacc hL).2]⟩
    · by_cases hCne : C.Nonempty
      · simp only [dite_eq_left hCne] at hR
        simp only [Adj, starGraph] at hR
        split_ifs at hR with hstar
        · refine ⟨⟨C, hsub C List.mem_cons_self, hstar.2.1, hstar.2.2.1⟩, ?_⟩
          rw [heq]
          simp [dite_eq_left hCne, edgeLen, starGraph, hstar]
        · simp at hR
      · simp only [dite_eq_right hCne] at hR
        exact False.elim (adj_empty _ _ hR)

/-- `blockStars` contains each individual block's star edges. -/
private theorem adj_blockStars_of_mem [DecidableEq V] {blocks : List (Finset V)} {d : ℕ+}
    {C : Finset V} (hC : C ∈ blocks) (hCne : C.Nonempty) {u v : V}
    (hs : (starGraph C hCne.choose d).Adj u v) :
    (blockStars blocks d).Adj u v := by
  refine adj_unionList_of_mem (H := starGraph C hCne.choose d) ?_ hs
  refine List.mem_map.mpr ⟨C, hC, ?_⟩
  simp [hCne]

/-- Distance preservation of `blockStars` when every block has weak diameter at most `d`
(`main.tex:505`). -/
theorem blockStars_dist_preserve [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} {d : ℕ+}
    (hwdiam : ∀ C ∈ blocks, G.HasWeakDiameter C d) :
    ∀ u v : V, G.dist u v ≤ (G.union (blockStars blocks d)).dist u v := by
  refine dist_le_dist_union_of_edge_ge fun {x y} he ↦ ?_
  obtain ⟨⟨C, hC, hx, hy⟩, hlen⟩ := adj_blockStars_imp he
  rw [hlen]
  exact (hasWeakDiameter_iff.mp (hwdiam C hC)) x hx y hy

/-- Star augmentation makes `(G - Erem) ∪ blockStars blocks d` a topologically ordered SCC
decomposition with strong diameter at most `2 * d` on every block (`main.tex:464`). -/
theorem blockStars_topo_and_strongDiam [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {Erem : Finset (V × V)} {blocks : List (Finset V)} {d : ℕ+}
    (htopo : IsTopologicalBlockOrder (G.deleteEdges Erem) blocks) :
    let G' := (G.deleteEdges Erem).union (blockStars blocks d)
    IsTopologicalSCCOrder G' blocks ∧ ∀ C ∈ blocks, G'.HasStrongDiameter C (2 * d) := by
  intro G'
  have hsdiam : ∀ C ∈ blocks, G'.HasStrongDiameter C (2 * d) := by
    intro C hC
    have hCne : C.Nonempty := htopo.nonempty C hC
    set c := hCne.choose
    have hc : c ∈ C := hCne.choose_spec
    have hstar_adj : ∀ {x y : V}, x ∈ C → y ∈ C → x ≠ y → (x = c ∨ y = c) →
        (G'.restrict C).Adj x y := by
      intro x y hx hy hne hce
      rw [adj_restrict_iff]
      refine ⟨hx, hy, adj_union_right (adj_blockStars_of_mem hC hCne ?_)⟩
      simp only [Adj, starGraph]
      rw [ite_eq_left ⟨hc, hx, hy, hne, hce⟩]
      rfl
    have hstar_dist : ∀ {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (hce : x = c ∨ y = c),
        (G'.restrict C).dist x y ≤ (d : ℕ) := by
      intro x y hx hy hne hce
      have hadj := hstar_adj hx hy hne hce
      have hlen_le : ((G'.restrict C).edgeLen hadj : ℕ) ≤ (d : ℕ) := by
        rw [edgeLen_restrict]
        have hs : (blockStars blocks d).Adj x y := by
          refine adj_blockStars_of_mem hC hCne ?_
          simp only [Adj, starGraph]
          rw [ite_eq_left ⟨hc, hx, hy, hne, hce⟩]
          rfl
        have hle := edgeLen_union_le_right (G := G.deleteEdges Erem) hs
        have heq := (adj_blockStars_imp hs).2
        exact le_trans hle (le_of_eq (congrArg PNat.val heq))
      exact le_trans (dist_le_edgeLen hadj) (Nat.cast_le.mpr hlen_le)
    rw [hasStrongDiameter_iff]
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp
    · by_cases huc : u = c
      · exact le_trans (hstar_dist hu hv huv (Or.inl huc)) (Nat.cast_le.mpr (by omega))
      · by_cases hvc : v = c
        · exact le_trans (hstar_dist hu hv huv (Or.inr hvc)) (Nat.cast_le.mpr (by omega))
        · calc (G'.restrict C).dist u v
              ≤ (G'.restrict C).dist u c + (G'.restrict C).dist c v := dist_triangle _ _ _ _
            _ ≤ (d : ℕ) + (d : ℕ) :=
                add_le_add (hstar_dist hu hc huc (Or.inr rfl))
                  (hstar_dist hc hv (Ne.symm hvc) (Or.inl rfl))
            _ = ((2 * (d : ℕ) : ℕ) : ℕ∞) := by
                rw [← Nat.cast_add]; congr 1; omega
  have htopo' : IsTopologicalBlockOrder G' blocks :=
    { nonempty := htopo.nonempty
      pairwise_disjoint := htopo.pairwise_disjoint
      covers := htopo.covers
      topo := fun i j {u v} hu hv hadj ↦ by
        rcases (adj_union_iff _ _ u v).mp hadj with hG | hS
        · exact htopo.topo i j hu hv hG
        · obtain ⟨⟨C, hC, huC, hvC⟩, _⟩ := adj_blockStars_imp hS
          obtain ⟨idx, hidx, hCeq⟩ := List.mem_iff_getElem.mp hC
          let fidx : Fin blocks.length := ⟨idx, hidx⟩
          have hu' : u ∈ blocks[fidx] := by simpa [fidx, hCeq] using huC
          have hv' : v ∈ blocks[fidx] := by simpa [fidx, hCeq] using hvC
          have hi : i = fidx := unique_block_index htopo.pairwise_disjoint hu hu'
          have hj : j = fidx := unique_block_index htopo.pairwise_disjoint hv hv'
          simp [hi, hj] }
  have hru : G'.restrict Finset.univ = G' := by ext x y; simp [restrict]
  refine ⟨⟨htopo', fun C hC u hu v ↦ ?_⟩, hsdiam⟩
  rw [stronglyConnected_iff]
  constructor
  · intro hv
    have hrm1 := dist_restrict_mono (G := G') (Finset.subset_univ C) u v
    have hrm2 := dist_restrict_mono (G := G') (Finset.subset_univ C) v u
    rw [hru] at hrm1 hrm2
    have hd1 : G'.dist u v ≤ (2 * d : ℕ) :=
      le_trans hrm1 ((hasStrongDiameter_iff.mp (hsdiam C hC)) u hu v hv)
    have hd2 : G'.dist v u ≤ (2 * d : ℕ) :=
      le_trans hrm2 ((hasStrongDiameter_iff.mp (hsdiam C hC)) v hv u hu)
    exact ⟨(dist_lt_top_iff G' u v).mp (lt_of_le_of_lt hd1 (WithTop.coe_lt_top _)),
      (dist_lt_top_iff G' v u).mp (lt_of_le_of_lt hd2 (WithTop.coe_lt_top _))⟩
  · rintro ⟨huv, hvu⟩
    obtain ⟨C', hC', hv'⟩ := htopo'.covers v
    obtain ⟨i, hi, hCeq⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨j, hj, hC'eq⟩ := List.mem_iff_getElem.mp hC'
    let fi : Fin blocks.length := ⟨i, hi⟩
    let fj : Fin blocks.length := ⟨j, hj⟩
    have hu_i : u ∈ blocks[fi] := by simpa [fi, hCeq] using hu
    have hv_j : v ∈ blocks[fj] := by simpa [fj, hC'eq] using hv'
    obtain ⟨p1⟩ := huv.exists_walk
    obtain ⟨p2⟩ := hvu.exists_walk
    have hle1 : i ≤ j := walk_topo_index_le htopo' p1 hu_i hv_j
    have hle2 : j ≤ i := walk_topo_index_le htopo' p2 hv_j hu_i
    have heq : i = j := le_antisymm hle1 hle2
    subst heq
    rw [← hCeq, hC'eq]
    exact hv'

/-- Edge count of `blockStars`: at most `2 * G.nonIsolated.card` (hence both `≤ 2 * n` and
`≤ 4 * m`) whenever the blocks are pairwise disjoint and have finite weak diameter `dw` in `G`. -/
theorem edgeCount_blockStars_le [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} {d : ℕ+} {dw : ℕ}
    (hdisj : blocks.Pairwise Disjoint)
    (hwdiam : ∀ C ∈ blocks, G.HasWeakDiameter C dw) :
    (blockStars blocks d).edgeCount ≤ 2 * G.nonIsolated.card := by
  have hnoniso_of_ge2 : ∀ C ∈ blocks, 2 ≤ C.card → C ⊆ G.nonIsolated := by
    intro C hC hcard v hv
    have hex : ∃ w ∈ C, w ≠ v := by
      have hne : (C.erase v).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨w, hw, hne⟩ := hex
    have hd : G.dist v w ≤ dw := (hasWeakDiameter_iff.mp (hwdiam C hC)) v hv w hw
    have hr : G.Reachable v w :=
      (dist_lt_top_iff G v w).mp (lt_of_le_of_lt hd (WithTop.coe_lt_top _))
    obtain ⟨p⟩ := hr.exists_walk
    cases p with
    | nil => exact False.elim (hne rfl)
    | @cons _ z _ hadj _ =>
      simp only [nonIsolated, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨z, Or.inl hadj⟩
  have hsum_le : ∀ Ls : List (Finset V), Ls.Pairwise Disjoint →
      (∀ C ∈ Ls, 2 ≤ C.card → C ⊆ G.nonIsolated) →
      (Ls.map (fun C ↦ C.card - 1)).sum ≤ G.nonIsolated.card := by
    intro Ls hdj hsub
    have hfold : (Ls.map (fun C ↦ if 2 ≤ C.card then C.card else 0)).sum ≤ G.nonIsolated.card := by
      suffices ∀ (S : Finset V), (∀ C ∈ Ls, 2 ≤ C.card → C ⊆ S) →
          (Ls.map (fun C ↦ if 2 ≤ C.card then C.card else 0)).sum ≤ S.card from
        this G.nonIsolated hsub
      clear hsub
      induction Ls with
      | nil => intro S _; simp
      | cons C Ls ih =>
        intro S hS
        rw [List.pairwise_cons] at hdj
        simp only [List.map_cons, List.sum_cons]
        by_cases h2 : 2 ≤ C.card
        · simp only [h2, ↓reduceIte]
          have hCS : C ⊆ S := hS C List.mem_cons_self h2
          have hrec := ih hdj.2 (S \ C) fun D hD hD2 ↦ by
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨hS D (List.mem_cons_of_mem C hD) hD2 hx,
              Finset.disjoint_right.mp (hdj.1 D hD) hx⟩
          rw [Finset.card_sdiff_of_subset hCS] at hrec
          have hC_le : C.card ≤ S.card := Finset.card_le_card hCS
          omega
        · simp only [h2, ↓reduceIte, zero_add]
          exact ih hdj.2 S fun D hD hD2 ↦ hS D (List.mem_cons_of_mem C hD) hD2
    refine le_trans ?_ hfold
    clear hdj hsub hfold
    induction Ls with
    | nil => simp
    | cons C Ls ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : C.card - 1 ≤ if 2 ≤ C.card then C.card else 0 := by split_ifs <;> omega
      omega
  have h1 := edgeCount_unionList_le
    (blocks.map fun C ↦ if h : C.Nonempty then starGraph C h.choose d else empty V)
  have h2 : ((blocks.map fun C ↦
        if h : C.Nonempty then starGraph C h.choose d else empty V).map edgeCount).sum ≤
      2 * (blocks.map fun C ↦ C.card - 1).sum := by
    rw [List.map_map]
    clear hdisj hwdiam hnoniso_of_ge2 hsum_le h1
    induction blocks with
    | nil => simp
    | cons C Ls ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hc : (if h : C.Nonempty then starGraph C h.choose d else empty V).edgeCount ≤
          2 * (C.card - 1) := by
        split_ifs with hne
        · exact edgeCount_starGraph_le C hne.choose d
        · simp
      omega
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left 2 (hsum_le blocks hdisj hnoniso_of_ge2)))

/-- `G.nonIsolated.card ≤ min (Fintype.card V) (2 * G.edgeCount)`. -/
theorem card_nonIsolated_le_min [Fintype V] (G : WeightedDigraph V) :
    G.nonIsolated.card ≤ Fintype.card V ∧ G.nonIsolated.card ≤ 2 * G.edgeCount := by
  classical
  refine ⟨Finset.card_le_univ _, ?_⟩
  have hsub : G.nonIsolated ⊆ G.edgeSet.image Prod.fst ∪ G.edgeSet.image Prod.snd := by
    intro v hv
    simp only [nonIsolated, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨w, hvw | hwv⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, w), (mem_edgeSet _ _).mpr hvw, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, v), (mem_edgeSet _ _).mpr hwv, rfl⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (G.edgeSet.image Prod.fst) (G.edgeSet.image Prod.snd)
  have h3 : (G.edgeSet.image Prod.fst).card ≤ G.edgeSet.card := Finset.card_image_le
  have h4 : (G.edgeSet.image Prod.snd).card ≤ G.edgeSet.card := Finset.card_image_le
  change G.nonIsolated.card ≤ 2 * G.edgeSet.card
  omega

/-! ### General `PMF` Markov Inequality and `iid` Amplification -/

/-- Finite-indicator Markov inequality for an arbitrary `PMF α` (requiring no `Fintype α`):
if `∑ k : Fin m, Pr[P k a] ≤ B` and `0 < t`, then `Pr[t ≤ #{k | P k a}] ≤ B / t`. -/
theorem pmf_markov_count_le {α : Type*} (μ : PMF α) {m : ℕ} (P : Fin m → α → Prop)
    [∀ k, DecidablePred (P k)] {B t : ℝ} (ht : 0 < t)
    (hsum : (∑ k : Fin m, (μ.toOuterMeasure {a | P k a}).toReal) ≤ B) :
    (μ.toOuterMeasure
      {a | t ≤ ((Finset.univ.filter (fun k : Fin m ↦ P k a)).card : ℝ)}).toReal ≤ B / t := by
  classical
  have htsum_fin : ∀ (s : Finset (Fin m)) (f : Fin m → α → ℝ≥0∞),
      (∑ k ∈ s, ∑' a, f k a) = ∑' a, ∑ k ∈ s, f k a := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, ih, tsum_add]
  have ht_enn : ENNReal.ofReal t *
      μ.toOuterMeasure {x | t ≤ ((Finset.univ.filter (fun k : Fin m ↦ P k x)).card : ℝ)} ≤
      ∑ k : Fin m, μ.toOuterMeasure {x | P k x} := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    have hrhs : (∑ k : Fin m, μ.toOuterMeasure {x | P k x}) =
        ∑' a, ∑ k : Fin m, ({x | P k x}.indicator (fun x ↦ μ x) a) := by
      simp_rw [PMF.toOuterMeasure_apply]
      exact htsum_fin Finset.univ (fun k a ↦ ({x | P k x}.indicator (fun x ↦ μ x) a))
    rw [hrhs]
    refine tsum_le_tsum fun a ↦ ?_
    by_cases ha : t ≤ ((Finset.univ.filter (fun k : Fin m ↦ P k a)).card : ℝ)
    · rw [Set.indicator_of_mem
        (show a ∈ {x | t ≤ ((Finset.univ.filter (fun k : Fin m ↦ P k x)).card : ℝ)} from ha)]
      have hcard_eq : (∑ k : Fin m, ({x | P k x}.indicator (fun x ↦ μ x) a)) =
          ((Finset.univ.filter (fun k : Fin m ↦ P k a)).card : ℝ≥0∞) * μ a := by
        have hterm : ∀ k : Fin m, ({x | P k x}.indicator (fun x ↦ μ x) a) =
            if P k a then μ a else 0 := fun k ↦ by
          by_cases hpk : P k a <;> simp [Set.indicator, hpk]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      rw [hcard_eq]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      have hcast : ((Finset.univ.filter (fun k : Fin m ↦ P k a)).card : ℝ≥0∞) =
          ENNReal.ofReal ((Finset.univ.filter (fun k : Fin m ↦ P k a)).card : ℝ) := by
        simp
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal ha
    · rw [Set.indicator_of_notMem
        (show a ∉ {x | t ≤ ((Finset.univ.filter (fun k : Fin m ↦ P k x)).card : ℝ)} from ha),
        mul_zero]
      exact bot_le
  have hsum_nt : (∑ k : Fin m, μ.toOuterMeasure {a | P k a}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦ toOuterMeasure_ne_top μ _
  have hreal := ENNReal.toReal_mono hsum_nt ht_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_sum (fun k _ ↦ toOuterMeasure_ne_top μ _)] at hreal
  rw [le_div_iff₀ ht]
  linarith

/-- Independent-repetition amplification for an arbitrary `PMF α` (requiring no `Fintype α`):
if a bad event has probability at most `q`, then it occurs on all `R` independent draws with
probability at most `q ^ R`. -/
theorem iid_forall_bad_le_pow {α : Type*} (μ : PMF α) (R : ℕ) (bad : α → Prop) {q : ℝ}
    (hbad : (μ.toOuterMeasure {a | bad a}).toReal ≤ q) :
    ((iid μ R).toOuterMeasure {ω : Fin R → α | ∀ r : Fin R, bad (ω r)}).toReal ≤ q ^ R := by
  have hprefix : ∀ m ≤ R,
      (iid μ R).toOuterMeasure {ω : Fin R → α | ∀ r : Fin R, r.1 < m → bad (ω r)} =
        (μ.toOuterMeasure {a | bad a}) ^ m := by
    intro m hm
    induction m with
    | zero =>
      have huniv : {ω : Fin R → α | ∀ r : Fin R, r.1 < 0 → bad (ω r)} = Set.univ := by
        ext ω; simp
      rw [huniv, pow_zero, PMF.toOuterMeasure_apply, Set.indicator_univ, (iid μ R).tsum_coe]
    | succ m ih =>
      let i : Fin R := ⟨m, hm⟩
      let P : (Fin R → α) → Prop := fun ω ↦ ∀ r : Fin R, r.1 < m → bad (ω r)
      have hP_indep : ∀ ω a, P (Function.update ω i a) ↔ P ω := by
        intro ω a
        refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
        have hne : r ≠ i := fun h ↦ by subst h; simp [i] at hr
        simp [Function.update_of_ne hne]
      have heq : {ω : Fin R → α | ∀ r : Fin R, r.1 < m + 1 → bad (ω r)} =
          {ω : Fin R → α | P ω ∧ bad (ω i)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, P]
        constructor
        · intro h
          exact ⟨fun r hr ↦ h r (by omega), h i (by simp [i])⟩
        · rintro ⟨h1, h2⟩ r hr
          by_cases hrm : r.1 < m
          · exact h1 r hrm
          · have hri : r = i := Fin.ext (by simp [i]; omega)
            rwa [hri]
      rw [heq, iid_toOuterMeasure_indep_coord μ i P hP_indep bad, ih (by omega), pow_succ]
  have heqR : {ω : Fin R → α | ∀ r : Fin R, bad (ω r)} =
      {ω : Fin R → α | ∀ r : Fin R, r.1 < R → bad (ω r)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; exact forall_congr' fun r ↦ by simp [r.2]
  rw [heqR, hprefix R le_rfl, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hbad R

/-! ### Path-Splitting Shortcut Lemma and Expected Walk-Cut Bound -/

/-- Number of edges of a walk `p` that belong to a cut set `Erem`. -/
def walkCutCount [DecidableEq V] {G : WeightedDigraph V} {u v : V} (p : Walk G u v)
    (Erem : Finset (V × V)) : ℕ :=
  (p.edges.filter (fun e ↦ e ∈ Erem)).length

/-- `walkCutCount p Erem` equals the Finset filter cardinality over `Fin p.edges.length`. -/
theorem walkCutCount_eq_card_fin [DecidableEq V] {G : WeightedDigraph V} {u v : V}
    (p : Walk G u v) (Erem : Finset (V × V)) :
    walkCutCount p Erem =
      (Finset.univ.filter (fun k : Fin p.edges.length ↦ p.edges[k] ∈ Erem)).card := by
  unfold walkCutCount
  suffices ∀ ls : List (V × V),
      (ls.filter (fun e ↦ e ∈ Erem)).length =
        (Finset.univ.filter (fun k : Fin ls.length ↦ ls[k] ∈ Erem)).card from this p.edges
  intro ls
  induction ls with
  | nil => simp
  | cons e ls ih =>
    simp only [List.filter_cons, List.length_cons]
    have hcard : (Finset.univ.filter (fun k : Fin (ls.length + 1) ↦ (e :: ls)[k] ∈ Erem)).card =
        (if e ∈ Erem then 1 else 0) +
          (Finset.univ.filter (fun k : Fin ls.length ↦ ls[k] ∈ Erem)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
        Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl
    rw [hcard, ← ih]
    by_cases he : e ∈ Erem <;> simp [he, add_comm]

/-- Sum of `Pr[e ∈ out.cutEdges]` along the edges of a walk `p` in `G`. -/
theorem sum_ldd_cut_prob_walk [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) {deg d : ℕ}
    (hn : 9 ≤ Fintype.card V) (hd1 : 1 ≤ d) (hd_le : d ≤ Fintype.card V ^ deg)
    {u v : V} (p : Walk G u v) :
    let μ := lddPMF G deg d
    (∑ k : Fin p.edges.length, (μ.toOuterMeasure {out | p.edges[k] ∈ out.cutEdges}).toReal) ≤
      200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 / (d : ℝ) *
        (p.weight : ℝ) := by
  obtain ⟨_, hprob⟩ := lddPMF_spec G hn hd1 hd_le
  set C : ℝ := 200 * ((deg + 3 : ℕ) : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 / (d : ℝ)
  dsimp only
  induction p with
  | nil =>
    change (∑ k : Fin 0, ((lddPMF G deg d).toOuterMeasure
      {out | ([] : List (V × V))[k] ∈ out.cutEdges}).toReal) ≤ C * ((0 : ℕ) : ℝ)
    simp
  | @cons x y z hadj rest ih =>
    change (∑ k : Fin (rest.edges.length + 1), ((lddPMF G deg d).toOuterMeasure
      {out | ((x, y) :: rest.edges)[k] ∈ out.cutEdges}).toReal) ≤
      C * ((((G.edgeLen hadj : ℕ) + rest.weight : ℕ) : ℝ))
    rw [Nat.cast_add, Fin.sum_univ_succ]
    have h0 : ((lddPMF G deg d).toOuterMeasure
        {out | ((x, y) :: rest.edges)[(0 : Fin (rest.edges.length + 1))] ∈ out.cutEdges}).toReal ≤
        C * ((G.edgeLen hadj : ℕ) : ℝ) := by
      have h1 := hprob hadj
      have hCeq : C * ((G.edgeLen hadj : ℕ) : ℝ) =
          200 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
            (Real.log (Fintype.card V : ℝ)) ^ 2 / (d : ℝ) := by
        simp only [C]; ring
      simpa only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, hCeq] using h1
    have htail : (∑ k : Fin rest.edges.length,
        ((lddPMF G deg d).toOuterMeasure
          {out | ((x, y) :: rest.edges)[k.succ] ∈ out.cutEdges}).toReal) ≤
        C * (rest.weight : ℝ) := by
      simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] using ih
    linarith

/-- **Path-splitting lemma**: if `(G - Erem) ∪ H` has `α`-approximate hopbound `h` (`1 ≤ α`),
then every walk `p : Walk G u v` with `k = walkCutCount p Erem` cut edges can be replaced in
`G ∪ H` by a walk `q` of hoplength at most `k * (h + 1) + h` and weight at most `α * p.weight`. -/
theorem walk_shortcut_with_cut_edges [DecidableEq V] {G H : WeightedDigraph V}
    {Erem : Finset (V × V)} {α : ℝ} {h : ℕ} (hα : 1 ≤ α)
    (hhop : ((G.deleteEdges Erem).union H).HasApproxHopbound α h) :
    ∀ {u v : V} (p : Walk G u v),
      ∃ q : Walk (G.union H) u v,
        q.hopLength ≤ walkCutCount p Erem * (h + 1) + h ∧
        (q.weight : ℝ) ≤ α * (p.weight : ℝ) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have liftSub : ∀ {a b : V} (q : Walk ((G.deleteEdges Erem).union H) a b),
      ∃ q' : Walk (G.union H) a b, q'.hopLength = q.hopLength ∧ q'.weight ≤ q.weight := by
    intro a b q
    induction q with
    | nil => exact ⟨Walk.nil, rfl, le_rfl⟩
    | @cons x y z hadj rest ih =>
      obtain ⟨q', hlen, hwt⟩ := ih
      have hadj' : (G.union H).Adj x y := by
        rcases (adj_union_iff _ _ x y).mp hadj with h1 | h2
        · exact adj_union_left ((adj_deleteEdges_iff G Erem x y).mp h1).2
        · exact adj_union_right h2
      have hel : ((G.union H).edgeLen hadj' : ℕ) ≤
          (((G.deleteEdges Erem).union H).edgeLen hadj : ℕ) := by
        rcases edgeLen_union_eq_left_or_right hadj with ⟨h1, heq⟩ | ⟨h2, heq⟩
        · rw [heq, edgeLen_deleteEdges]
          exact edgeLen_union_le_left ((adj_deleteEdges_iff G Erem x y).mp h1).2
        · rw [heq]
          exact edgeLen_union_le_right h2
      refine ⟨Walk.cons hadj' q', by simp [hlen], ?_⟩
      simp only [Walk.weight_cons]; omega
  have hsplit : ∀ {a b : V} (p : Walk G a b),
      (walkCutCount p Erem = 0 ∧
        ∃ p' : Walk ((G.deleteEdges Erem).union H) a b, p'.weight ≤ p.weight) ∨
      ∃ (x y : V) (p₁ : Walk ((G.deleteEdges Erem).union H) a x) (he : G.Adj x y)
        (p₂ : Walk G y b),
        p₁.weight + (G.edgeLen he : ℕ) + p₂.weight ≤ p.weight ∧
        walkCutCount p Erem = 1 + walkCutCount p₂ Erem := by
    intro a b p
    induction p with
    | nil => left; exact ⟨by simp [walkCutCount, Walk.edges], Walk.nil, le_rfl⟩
    | @cons x y z hadj rest ih =>
      by_cases hmem : (x, y) ∈ Erem
      · right
        refine ⟨x, y, Walk.nil, hadj, rest, by simp [Walk.weight_cons], ?_⟩
        simp [walkCutCount, Walk.edges, hmem, add_comm]
      · have hdel : ((G.deleteEdges Erem).union H).Adj x y :=
          adj_union_left ((adj_deleteEdges_iff G Erem x y).mpr ⟨hmem, hadj⟩)
        have hdel_le :
            (((G.deleteEdges Erem).union H).edgeLen hdel : ℕ) ≤ (G.edgeLen hadj : ℕ) := by
          have h1 := edgeLen_union_le_left (H := H)
            ((adj_deleteEdges_iff G Erem x y).mpr ⟨hmem, hadj⟩)
          rw [edgeLen_deleteEdges] at h1
          exact h1
        rcases ih with ⟨hk0, p', hp'⟩ | ⟨x', y', p₁, he, p₂, hwt, hk⟩
        · left
          refine ⟨by simpa [walkCutCount, Walk.edges, hmem] using hk0,
            Walk.cons hdel p', ?_⟩
          simp only [Walk.weight_cons]; omega
        · right
          refine ⟨x', y', Walk.cons hdel p₁, he, p₂, ?_, ?_⟩
          · simp only [Walk.weight_cons]; omega
          · simpa [walkCutCount, Walk.edges, hmem] using hk
  intro u v p
  suffices ∀ k {a b : V} (p : Walk G a b), walkCutCount p Erem = k →
      ∃ q : Walk (G.union H) a b,
        q.hopLength ≤ k * (h + 1) + h ∧
        (q.weight : ℝ) ≤ α * (p.weight : ℝ) from this (walkCutCount p Erem) p rfl
  intro k
  induction k with
  | zero =>
    intro a b p hk0
    rcases hsplit p with ⟨_, p', hp'⟩ | ⟨_, _, _, _, _, _, hk⟩
    · obtain ⟨q₀, hqlen, hqwt⟩ :=
        (hasApproxHopbound_iff_walks hα_pos).mp hhop a b (Reachable.of_walk p')
      have hd_le : (((G.deleteEdges Erem).union H).dist a b).toNat ≤ p.weight := by
        have h1 := dist_le_walk_weight p'
        exact le_trans (ENat.toNat_le_of_le_natCast h1) hp'
      obtain ⟨q, hql, hqw⟩ := liftSub q₀
      refine ⟨q, by omega, ?_⟩
      calc (q.weight : ℝ) ≤ (q₀.weight : ℝ) := by exact_mod_cast hqw
        _ ≤ α * ((((G.deleteEdges Erem).union H).dist a b).toNat : ℝ) := hqwt
        _ ≤ α * (p.weight : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_le) hα_pos.le
    · omega
  | succ k ih =>
    intro a b p hksucc
    rcases hsplit p with ⟨hk0, _⟩ | ⟨x, y, p₁, he, p₂, hwt, hk⟩
    · omega
    · obtain ⟨q₁₀, hq1len, hq1wt⟩ :=
        (hasApproxHopbound_iff_walks hα_pos).mp hhop a x (Reachable.of_walk p₁)
      have hd1_le : (((G.deleteEdges Erem).union H).dist a x).toNat ≤ p₁.weight :=
        ENat.toNat_le_of_le_natCast (dist_le_walk_weight p₁)
      obtain ⟨q₁, hq1l, hq1w⟩ := liftSub q₁₀
      have hk2 : walkCutCount p₂ Erem = k := by omega
      obtain ⟨q₂, hq2l, hq2w⟩ := ih p₂ hk2
      let he' : (G.union H).Adj x y := adj_union_left he
      have hel_le : ((G.union H).edgeLen he' : ℕ) ≤ (G.edgeLen he : ℕ) :=
        edgeLen_union_le_left he
      refine ⟨q₁.append (Walk.cons he' q₂), ?_, ?_⟩
      · simp only [Walk.hopLength_append, Walk.hopLength_cons]
        have hstep : (k + 1) * (h + 1) + h = h + (k * (h + 1) + h + 1) := by ring
        omega
      · simp only [Walk.weight_append, Walk.weight_cons, Nat.cast_add]
        have h1 : (q₁.weight : ℝ) ≤ α * (p₁.weight : ℝ) := by
          calc (q₁.weight : ℝ) ≤ (q₁₀.weight : ℝ) := by exact_mod_cast hq1w
            _ ≤ α * ((((G.deleteEdges Erem).union H).dist a x).toNat : ℝ) := hq1wt
            _ ≤ α * (p₁.weight : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd1_le) hα_pos.le
        have h2 : (((G.union H).edgeLen he' : ℕ) : ℝ) ≤ α * ((G.edgeLen he : ℕ) : ℝ) := by
          have hleR : (((G.union H).edgeLen he' : ℕ) : ℝ) ≤ ((G.edgeLen he : ℕ) : ℝ) := by
            exact_mod_cast hel_le
          have he_nn : (0 : ℝ) ≤ ((G.edgeLen he : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hsumR :
            (p₁.weight : ℝ) + ((G.edgeLen he : ℕ) : ℝ) + (p₂.weight : ℝ) ≤ (p.weight : ℝ) := by
          exact_mod_cast hwt
        calc (q₁.weight : ℝ) + ((((G.union H).edgeLen he' : ℕ) : ℝ) + (q₂.weight : ℝ))
            ≤ α * (p₁.weight : ℝ) + (α * ((G.edgeLen he : ℕ) : ℝ) + α * (p₂.weight : ℝ)) := by
              linarith
          _ = α * ((p₁.weight : ℝ) + ((G.edgeLen he : ℕ) : ℝ) + (p₂.weight : ℝ)) := by ring
          _ ≤ α * (p.weight : ℝ) := mul_le_mul_of_nonneg_left hsumR hα_pos.le

end WeightedDigraph

end Papers.arxiv_2508_20302
