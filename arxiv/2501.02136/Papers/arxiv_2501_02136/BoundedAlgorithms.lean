module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs
public import Papers.arxiv_2501_02136.Traversal
public import Papers.arxiv_2501_02136.UnboundedMedium
public import Papers.arxiv_2501_02136.TreeChernoff
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-degree forest orientation and vertex coloring LCAs

This module formalizes Section 4 and Theorems 1.3–1.4 of `arXiv:2501.02136`:

* **Algorithm 3 (`alg:bdd`) and Theorem 4.1 (`thm:ub-bdd`) / Theorem 1.3 (`thm:ub-bdd-reph`)**:
  an adjacency-list-only randomized LCA `randBoundedOrient` that `r`-orients any `n`-vertex forest
  of maximum degree at most `Δ` (`2 ≤ Δ`, `1 ≤ r ≤ Δ`) with very high probability `≥ 1 - n^{-c}`
  using at most `Δ * n^{1 - log_Δ r + ε}` probes per edge query for all sufficiently large
  `n ≥ N(ε, c)`.
* **Algorithm 4 (`alg:color`) and Theorem 4.3 (`thm:color`)**: an adjacency-list-only randomized
  LCA `randBoundedColor` that properly `2^r`-colors any `n`-vertex forest of constant maximum
  degree `Δ` (`2 ≤ r ≤ log_2 Δ`) with very high probability `≥ 1 - n^{-c}` using at most
  `n^{1 - log_Δ r + ε}` probes per vertex query for all sufficiently large `n ≥ N(r, Δ, ε, c)`.
* **Theorem 1.4 (`thm_four_coloring`)**: for any constant `Δ : ℕ`, there exists `β > 0` depending
  only on `Δ` such that a randomized LCA `4`-colors any `n`-vertex forest of maximum degree at
  most `Δ` with very high probability using at most `n^{1 - β}` probes per vertex query.

## Main definitions

* `Papers.arxiv_2501_02136.detBoundedOrient`, `Papers.arxiv_2501_02136.randBoundedOrient`:
  Algorithm 3 (`alg:bdd`).
* `Papers.arxiv_2501_02136.detBoundedColor`, `Papers.arxiv_2501_02136.randBoundedColor`:
  Algorithm 4 (`alg:color`).

## Main results

* `Papers.arxiv_2501_02136.thm_ub_bdd`: Theorem 4.1 (`thm:ub-bdd`).
* `Papers.arxiv_2501_02136.thm_ub_bdd_reph`: Theorem 1.3 (`thm:ub-bdd-reph`).
* `Papers.arxiv_2501_02136.thm_color`: Theorem 4.3 (`thm:color`).
* `Papers.arxiv_2501_02136.thm_four_coloring`: Theorem 1.4.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph
open scoped ENNReal

/-! ### Algorithm 3 (`alg:bdd`): bounded-degree forest orientation -/

/-- Untruncated deterministic instance of Algorithm 3 (`alg:bdd`). -/
noncomputable def detBoundedOrientUnbounded {n : ℕ} (Δ r : ℕ) (col : EdgeQuery n → Fin r) :
    DetLCA n (EdgeQuery n) EdgeDir :=
  ⟨fun e ↦
    (dfsBounded Δ (fun q ↦ decide (col q = col e)) e.u).map fun p ↦
      orientByComponent p.1 p.2 e⟩

/-- Truncated deterministic instance of Algorithm 3 (`alg:bdd`) with probe budget `B`. -/
noncomputable def detBoundedOrient {n : ℕ} (Δ r B : ℕ) (col : EdgeQuery n → Fin r) :
    DetLCA n (EdgeQuery n) EdgeDir :=
  (detBoundedOrientUnbounded Δ r col).truncate B EdgeDir.forward

/-- Randomized Algorithm 3 (`alg:bdd`, `arXiv:2501.02136`). -/
noncomputable def randBoundedOrient {n : ℕ} (Δ r B : ℕ) [NeZero r] :
    RandLCA n (EdgeQuery n) EdgeDir :=
  (Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).map
    (detBoundedOrient Δ r B)

/-- Every deterministic instance of Algorithm 3 uses only adjacency-list probes. -/
theorem detBoundedOrient_usesOnlyListAndDegree {n : ℕ} (Δ r B : ℕ) (col : EdgeQuery n → Fin r) :
    (detBoundedOrient Δ r B col).UsesOnlyListAndDegree := by
  refine DetLCA.usesOnlyListAndDegree_truncate B EdgeDir.forward ?_
  rw [DetLCA.usesOnlyListAndDegree_iff]
  intro e
  exact ProbeTree.usesOnlyListAndDegree_map _
    (dfsBounded_usesOnlyListAndDegree Δ _ e.u)

/-- Deterministic correctness of Algorithm 3 whenever every monochromatic connected component
has size at most `B / Δ` (so truncation never triggers on any edge). -/
private theorem detBoundedOrient_isROrientationOn_of_comp_le {n Δ r B : ℕ}
    (G : GraphInput n) (hG : G.graph.IsAcyclic) (hΔ : ∀ v, G.deg v ≤ Δ)
    (col : EdgeQuery n → Fin r)
    (hcomp : ∀ (c₀ : Fin r) (v : Fin n),
      Δ * (compVerts (percolatedGraph G.graph (fun q ↦ decide (col q = c₀))) v).card ≤ B) :
    (detBoundedOrient Δ r B col).IsROrientationOn G (r : ℝ) := by
  classical
  rw [DetLCA.isROrientationOn_iff]
  intro w
  rw [(detBoundedOrient Δ r B col).outDegree_toOrientation G w]
  set outN : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    ∃ h : G.graph.Adj w x,
      (w < x ∧ (detBoundedOrient Δ r B col).eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
      (x < w ∧ (detBoundedOrient Δ r B col).eval G (EdgeQuery.ofNe h.ne) = .backward)
  let H : Fin r → SimpleGraph (Fin n) := fun c₀ ↦
    percolatedGraph G.graph (fun q ↦ decide (col q = c₀))
  let outCol : Fin r → Finset (Fin n) := fun c₀ ↦
    Finset.univ.filter fun x : Fin n ↦
      ∃ h : (H c₀).Adj w x,
        (w < x ∧ orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w)
          (EdgeQuery.ofNe h.ne) = .forward) ∨
        (x < w ∧ orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w)
          (EdgeQuery.ofNe h.ne) = .backward)
  have hsub : outN ⊆ Finset.univ.biUnion outCol := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hadj, hcase⟩
    let q : EdgeQuery n := EdgeQuery.ofNe hadj.ne
    let c₀ : Fin r := col q
    refine Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ c₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, ?_⟩⟩
    have hHadj : (H c₀).Adj w x :=
      (percolatedGraph_adj G.graph _ w x).mpr ⟨hadj, hadj.ne, by simp [q, c₀]⟩
    have hpc : (detBoundedOrientUnbounded Δ r col).probeCount G q ≤ B := by
      simp only [detBoundedOrientUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_map]
      have h1 := dfsBounded_probeCount_le G hΔ (fun q' ↦ decide (col q' = c₀)) q.u
      rw [← percolatedGraph_eq_filteredGraph] at h1
      exact h1.trans (hcomp c₀ q.u)
    have heval : (detBoundedOrient Δ r B col).eval G q =
        orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w) q := by
      rw [detBoundedOrient, DetLCA.eval_truncate_of_le _ _ _ _ _ hpc]
      simp only [detBoundedOrientUnbounded, DetLCA.eval_mk, ProbeTree.eval_map]
      have hdfs := dfsBounded_eval_eq G hΔ (fun q' ↦ decide (col q' = c₀)) q.u
      rw [← percolatedGraph_eq_filteredGraph] at hdfs
      change orientByComponent
        ((dfsBounded Δ (fun q' ↦ decide (col q' = c₀)) q.u).eval G).1
        ((dfsBounded Δ (fun q' ↦ decide (col q' = c₀)) q.u).eval G).2 q = _
      rw [hdfs]
      have hreach : (H c₀).Reachable q.u w := by
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · simp [q, EdgeQuery.ofNe_of_lt hlt]
        · simp only [q, EdgeQuery.ofNe_of_gt hgt]
          exact hHadj.symm.reachable
      rw [compVerts_eq_of_reachable hreach, compEdges_eq_of_reachable hreach]
    refine ⟨hHadj, ?_⟩
    rcases hcase with ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩
    · left; exact ⟨hlt, heval.symm.trans hdir⟩
    · right; exact ⟨hgt, heval.symm.trans hdir⟩
  have hcard : outN.card ≤ r := by
    calc outN.card
        ≤ (Finset.univ.biUnion outCol).card := Finset.card_le_card hsub
      _ ≤ ∑ c₀ : Fin r, (outCol c₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _c₀ : Fin r, 1 := Finset.sum_le_sum fun c₀ _ ↦
            card_orientByComponent_away_le_one (percolatedGraph_isAcyclic hG _) w
      _ = r := by simp
  exact_mod_cast hcard

/-- Color-class union bound helper connecting `uniformOfFintype (EdgeQuery n → Fin r)` to
`prop_tree_chernoff_exp`. -/
private theorem uniform_color_all_components_tail_le {n Δ r : ℕ} {ε' : ℝ} [NeZero r]
    (G : SimpleGraph (Fin n))
    (hp_low : (Δ : ℝ) ^ (-1 + ε') ≤ 1 / (r : ℝ))
    (hchernoff : ∀ (p : Set.Icc (0 : ℝ) 1), (Δ : ℝ) ^ (-1 + ε') ≤ p.1 →
      ((edgePercolationPMF n p).toOuterMeasure
        {keep | ∃ v : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε') ≤
          ((compVerts (percolatedGraph G keep) v).card : ℝ)}).toReal ≤
        (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) :
    ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure
      {col | ∃ (c₀ : Fin r) (v : Fin n),
        (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') ≤
          ((compVerts (percolatedGraph G (fun q ↦ decide (col q = c₀))) v).card : ℝ)}).toReal ≤
      (r : ℝ) * ((n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos r))
  have hp_mem : (1 / (r : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hr_pos).mpr hr_ge1⟩
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / (r : ℝ), hp_mem⟩
  have hlog_eq : 1 + Real.log p.1 / Real.log (Δ : ℝ) + ε' =
      1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε' := by
    simp only [p, one_div, Real.log_inv, neg_div]
    ring
  let badColor : Fin r → Set (EdgeQuery n → Fin r) := fun c₀ ↦
    {col | ∃ v : Fin n,
      (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') ≤
        ((compVerts (percolatedGraph G (fun q ↦ decide (col q = c₀))) v).card : ℝ)}
  have hsub : {col : EdgeQuery n → Fin r | ∃ (c₀ : Fin r) (v : Fin n),
      (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') ≤
        ((compVerts (percolatedGraph G (fun q ↦ decide (col q = c₀))) v).card : ℝ)} ⊆
      ⋃ c₀ ∈ (Finset.univ : Finset (Fin r)), badColor c₀ := by
    intro col ⟨c₀, v, hv⟩
    exact Set.mem_biUnion (Finset.mem_univ c₀) ⟨v, hv⟩
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure.mono hsub)
  refine hmono.trans ((pmf_toOuterMeasure_biUnion_toReal_le _ Finset.univ badColor).trans ?_)
  have hper : ∀ c₀ : Fin r,
      ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure
        (badColor c₀)).toReal ≤ (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5))) := by
    intro c₀
    have hmap := uniform_color_indicator_eq_edgePercolation (n := n) c₀
    have hpre : badColor c₀ = (fun col (q : EdgeQuery n) ↦ decide (col q = c₀)) ⁻¹'
        {keep | ∃ v : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε') ≤
          ((compVerts (percolatedGraph G keep) v).card : ℝ)} := by
      ext col
      simp only [badColor, Set.mem_preimage, Set.mem_ofPred_eq, hlog_eq]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
    exact hchernoff p hp_low
  calc ∑ c₀ : Fin r,
          ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure
            (badColor c₀)).toReal
      ≤ ∑ _c₀ : Fin r, (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5))) :=
          Finset.sum_le_sum fun c₀ _ ↦ hper c₀
    _ = (r : ℝ) * ((n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- **Theorem 4.1** (`thm:ub-bdd`, `arXiv:2501.02136`): for any fixed `ε > 0` and confidence
exponent `c : ℝ`, there exists `N(ε, c)` such that for all `n ≥ N(ε, c)` and all integer
parameters `2 ≤ Δ` and `1 ≤ r ≤ Δ`, there is an adjacency-list-only randomized LCA whose
worst-case probe complexity is at most `Δ * n^{1 - log_Δ r + ε}` per edge query and that
`r`-orients every `n`-vertex forest of maximum degree at most `Δ` with probability at least
`1 - n^{-c}`. -/
theorem thm_ub_bdd {ε c : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Δ r : ℕ), 2 ≤ Δ → 1 ≤ r → r ≤ Δ →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε)) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G (r : ℝ)}).toReal := by
  -- Define `ε₁(ε)` for the small-`Δ` regime (`2 ≤ Δ < 2^{2 / ε}`) and `ε₂ = ε / 4` for large `Δ`.
  let M : ℝ := max 2 ((2 : ℝ) ^ (2 / ε))
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hlogM_ge : (1 / 2 : ℝ) ≤ Real.log M := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := half_le_log_of_two_le (le_refl 2)
    exact h2.trans (Real.log_le_log (by norm_num) hM_ge2)
  have hlogM_pos : 0 < Real.log M := by linarith
  let ε₁ : ℝ := min (ε / 2) (1 / (M * Real.log M))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  let ε₂ : ℝ := ε / 4
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨N₁, hN₁⟩ := prop_tree_chernoff_exp hε₁_pos
  obtain ⟨N₂, hN₂⟩ := prop_tree_chernoff_exp hε₂_pos
  obtain ⟨N₃, hN₃⟩ := mul_exp_neg_rpow_le_rpow_neg (c := c + 1) hε₁_pos
  obtain ⟨N₄, hN₄⟩ := mul_exp_neg_rpow_le_rpow_neg (c := c + 1) hε₂_pos
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)), fun n hn Δ r hΔ hr1 hrΔ ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogΔ_ge : (1 / 2 : ℝ) ≤ Real.log (Δ : ℝ) := half_le_log_of_two_le hΔ
  have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := by linarith
  have hN1 : N₁ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hN2 : N₂ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hN3 : N₃ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hN4 : N₄ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  -- Helper for trivial `0`-probe orientation when `r = Δ` or `n ≤ r`.
  have htriv : (r = Δ ∨ n ≤ r) →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε)) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G (r : ℝ)}).toReal := by
    intro hcase
    let D0 : DetLCA n (EdgeQuery n) EdgeDir := ⟨fun _ ↦ ProbeTree.ret EdgeDir.forward⟩
    refine ⟨PMF.pure D0, ?_, ?_, ?_⟩
    · intro D hD
      have hEq : D = D0 := by simpa using hD
      rw [hEq, DetLCA.usesOnlyListAndDegree_iff]
      intro e; exact ProbeTree.usesOnlyListAndDegree_ret EdgeDir.forward
    · intro D hD G e
      have hEq : D = D0 := by simpa using hD
      rw [hEq]
      have h0 : D0.probeCount G e = 0 := by simp [D0, DetLCA.probeCount_mk]
      rw [h0, Nat.cast_zero]
      positivity
    · intro G _ hdeg
      have hori : D0.IsROrientationOn G (r : ℝ) := by
        classical
        rw [DetLCA.isROrientationOn_iff]
        intro v
        rw [D0.outDegree_toOrientation G v]
        have hsub : (Finset.univ.filter fun w : Fin n ↦
            ∃ h : G.graph.Adj v w,
              (v < w ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
              (w < v ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .backward)) ⊆
            G.graph.neighborFinset v := by
          intro w hw
          exact (SimpleGraph.mem_neighborFinset G.graph v w).mpr (Finset.mem_filter.mp hw).2.1
        have hcard : (Finset.univ.filter fun w : Fin n ↦
            ∃ h : G.graph.Adj v w,
              (v < w ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
              (w < v ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .backward)).card ≤ G.deg v := by
          rw [G.deg_eq_degree, SimpleGraph.degree]
          exact Finset.card_le_card hsub
        rcases hcase with rfl | hnr
        · exact_mod_cast hcard.trans (hdeg v)
        · exact_mod_cast hcard.trans ((G.deg_le v).trans hnr)
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : D0 ∈ {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G (r : ℝ)} := hori
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      linarith [Real.rpow_pos_of_pos hn_pos (-c)]
  -- Check trivial cases `r = Δ` or `n ≤ r`.
  by_cases hr_eq : r = Δ
  · exact htriv (Or.inl hr_eq)
  by_cases hnr : n ≤ r
  · exact htriv (Or.inr hnr)
  have hr_lt_Δ : r < Δ := lt_of_le_of_ne hrΔ hr_eq
  have hr_lt_n : r < n := Nat.lt_of_not_ge hnr
  let B : ℕ := Nat.floor ((Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε))
  have hB_le : (B : ℝ) ≤ (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) :=
    Nat.floor_le (by positivity)
  -- Reduce `thm_ub_bdd` to any `r' ∈ [1, r]` and `ε' > 0` with `1 / r' ≥ Δ^{-1 + ε'}`
  -- and `1 - log_Δ r' + ε' ≤ 1 - log_Δ r + ε`.
  have hreduce : ∀ (r' : ℕ) (ε' : ℝ), 1 ≤ r' → r' ≤ r → 0 < ε' →
      (Δ : ℝ) ^ (-1 + ε') ≤ 1 / (r' : ℝ) →
      1 - Real.log (r' : ℝ) / Real.log (Δ : ℝ) + ε' ≤
        1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε →
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsAcyclic → (∀ v, G.degree v ≤ Δ) →
        ∀ (p : Set.Icc (0 : ℝ) 1), (Δ : ℝ) ^ (-1 + ε') ≤ p.1 →
          ((edgePercolationPMF n p).toOuterMeasure
            {keep | ∃ v : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε') ≤
              ((compVerts (percolatedGraph G keep) v).card : ℝ)}).toReal ≤
            (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) →
      (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5))) ≤ (n : ℝ) ^ (-(c + 1)) →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε)) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G (r : ℝ)}).toReal := by
    intro r' ε' hr'1 hr'r hε' hp_low hexp_le hch hdom
    let _ : NeZero r' := ⟨by omega⟩
    refine ⟨randBoundedOrient Δ r' B, ?_, ?_, ?_⟩
    · intro D hD
      rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
      exact detBoundedOrient_usesOnlyListAndDegree Δ r' B col
    · intro D hD G e
      rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
      have hpc : (detBoundedOrient Δ r' B col).probeCount G e ≤ B :=
        DetLCA.probeCount_truncate_le _ _ _ _ _
      exact (Nat.cast_le.mpr hpc).trans hB_le
    · intro G hG hdeg
      classical
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (randBoundedOrient (n := n) Δ r' B)
        {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G (r : ℝ)}
      suffices hfail : ((randBoundedOrient (n := n) Δ r' B).toOuterMeasure
          {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G (r : ℝ)}ᶜ).toReal ≤
          (n : ℝ) ^ (-c) by linarith
      rw [randBoundedOrient, PMF.toOuterMeasure_map_apply]
      have hsub : detBoundedOrient Δ r' B ⁻¹'
          {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G (r : ℝ)}ᶜ ⊆
          {col : EdgeQuery n → Fin r' | ∃ (c₀ : Fin r') (v : Fin n),
            (n : ℝ) ^ (1 - Real.log (r' : ℝ) / Real.log (Δ : ℝ) + ε') ≤
              ((compVerts (percolatedGraph G.graph
                (fun q ↦ decide (col q = c₀))) v).card : ℝ)} := by
        intro col hcol
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnot
        apply hcol
        have hori_r' : (detBoundedOrient Δ r' B col).IsROrientationOn G (r' : ℝ) := by
          refine detBoundedOrient_isROrientationOn_of_comp_le G hG hdeg col fun c₀ v ↦ ?_
          have hlt := hnot c₀ v
          have hpow_le : (n : ℝ) ^ (1 - Real.log (r' : ℝ) / Real.log (Δ : ℝ) + ε') ≤
              (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
          have hmul : ((Δ * (compVerts (percolatedGraph G.graph
              (fun q ↦ decide (col q = c₀))) v).card : ℕ) : ℝ) ≤
              (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (hlt.le.trans hpow_le) hΔ_pos.le
          exact Nat.le_floor hmul
        exact hori_r'.mono (by exact_mod_cast hr'r)
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r')).toOuterMeasure.mono hsub)
      have hdeg' : ∀ v, G.graph.degree v ≤ Δ := fun v ↦ by rw [← G.deg_eq_degree]; exact hdeg v
      have htail := uniform_color_all_components_tail_le (n := n) (Δ := Δ) (r := r') G.graph
        hp_low (hch G.graph hG hdeg')
      have hr'_le_n : (r' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hr'r.trans hr_lt_n.le)
      calc ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r')).toOuterMeasure
              (detBoundedOrient Δ r' B ⁻¹'
                {D | D.IsROrientationOn G (r : ℝ)}ᶜ)).toReal
          ≤ (r' : ℝ) * ((n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) := hmono.trans htail
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) :=
              mul_le_mul hr'_le_n hdom (by positivity) hn_pos.le
        _ = (n : ℝ) ^ (-c) := by
              have h1 : (n : ℝ) * (n : ℝ) ^ (-(c + 1)) =
                  (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_one]
              rw [h1, ← Real.rpow_add hn_pos]
              congr 1; ring
  -- Split on `Δ < M` vs `M ≤ Δ`.
  by_cases hΔM : (Δ : ℝ) < M
  · -- Small-`Δ` regime (`2 ≤ Δ < M`): `1 / r ≥ Δ^{-1 + ε₁}` directly!
    have hp_low : (Δ : ℝ) ^ (-1 + ε₁) ≤ 1 / (r : ℝ) := by
      have hΔ_sub : (r : ℝ) ≤ (Δ : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast hr_lt_Δ
        linarith
      have hΔ_sub_pos : 0 < (Δ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ Δ by exact_mod_cast hΔ]
      have hquot : (Δ : ℝ) / ((Δ : ℝ) - 1) ≤ (Δ : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_left hΔ_pos.le hr_pos hΔ_sub
      have hlog_step : 1 / (Δ : ℝ) ≤ Real.log ((Δ : ℝ) / (r : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hΔ_pos hΔ_sub_pos)
        have hinv : 1 - ((Δ : ℝ) / ((Δ : ℝ) - 1))⁻¹ = 1 / (Δ : ℝ) := by field_simp; ring
        have h2 := Real.log_le_log (div_pos hΔ_pos hΔ_sub_pos) hquot
        linarith
      have hε₁_le : ε₁ ≤ 1 / ((Δ : ℝ) * Real.log (Δ : ℝ)) := by
        have h1 : ε₁ ≤ 1 / (M * Real.log M) := min_le_right _ _
        have h2 : (Δ : ℝ) * Real.log (Δ : ℝ) ≤ M * Real.log M :=
          mul_le_mul hΔM.le (Real.log_le_log hΔ_pos hΔM.le) hlogΔ_pos.le hM_pos.le
        exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) h2)
      have hlog_ineq : (-1 + ε₁) * Real.log (Δ : ℝ) ≤ Real.log (1 / (r : ℝ)) := by
        have hmul : ε₁ * Real.log (Δ : ℝ) ≤ 1 / (Δ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hε₁_le hlogΔ_pos.le
          have h2 : 1 / ((Δ : ℝ) * Real.log (Δ : ℝ)) * Real.log (Δ : ℝ) = 1 / (Δ : ℝ) := by
            field_simp
          linarith
        have hlog_div : Real.log ((Δ : ℝ) / (r : ℝ)) = Real.log (Δ : ℝ) - Real.log (r : ℝ) :=
          Real.log_div (ne_of_gt hΔ_pos) (ne_of_gt hr_pos)
        rw [one_div, Real.log_inv]
        linarith
      rw [Real.rpow_def_of_pos hΔ_pos]
      have hexp := Real.exp_le_exp.mpr (show Real.log (Δ : ℝ) * (-1 + ε₁) ≤ Real.log (1 / (r : ℝ))
        by linarith)
      rwa [Real.exp_log (by positivity)] at hexp
    exact hreduce r ε₁ hr1 (le_refl r) hε₁_pos hp_low
      (by linarith [min_le_left (ε / 2) (1 / (M * Real.log M))])
      (fun G _ hG hdeg p hp ↦ hN₁ n hN1 Δ hΔ G hG hdeg p hp)
      (hN₃ n hN3)
  · -- Large-`Δ` regime (`M ≤ Δ`, so `2^{2 / ε} ≤ Δ`, hence `log_Δ 2 ≤ ε / 2`).
    push Not at hΔM
    have hlog2_le : Real.log (2 : ℝ) / Real.log (Δ : ℝ) ≤ ε / 2 := by
      have h2pow : (2 : ℝ) ^ (2 / ε) ≤ (Δ : ℝ) := (le_max_right _ _).trans hΔM
      have hlog := Real.log_le_log (by positivity) h2pow
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      rw [div_le_iff₀ hlogΔ_pos]
      have hmul : 2 * Real.log 2 ≤ Real.log (Δ : ℝ) * ε := by
        have h1 := mul_le_mul_of_nonneg_right hlog hε.le
        have hrew : 2 / ε * Real.log 2 * ε = 2 * Real.log 2 := by field_simp
        linarith
      nlinarith
    by_cases hr_small : (r : ℝ) ≤ (Δ : ℝ) ^ (1 - ε₂)
    · -- Subcase 3a: `r ≤ Δ^{1 - ε / 4}` — run Algorithm 3 directly with `r` colors!
      have hp_low : (Δ : ℝ) ^ (-1 + ε₂) ≤ 1 / (r : ℝ) := by
        rw [show (-1 : ℝ) + ε₂ = -(1 - ε₂) by ring, Real.rpow_neg hΔ_pos.le, one_div]
        exact inv_anti₀ hr_pos hr_small
      exact hreduce r ε₂ hr1 (le_refl r) hε₂_pos hp_low
        (by dsimp only [ε₂]; linarith)
        (fun G _ hG hdeg p hp ↦ hN₂ n hN2 Δ hΔ G hG hdeg p hp)
        (hN₄ n hN4)
    · -- Subcase 3b: `Δ^{1 - ε / 4} < r < Δ` — use `r' = ⌊Δ^{1 - ε / 4}⌋`.
      push Not at hr_small
      let r' : ℕ := Nat.floor ((Δ : ℝ) ^ (1 - ε₂))
      by_cases hr'0 : r' = 0
      · -- `Δ^{1 - ε / 4} < 1` forces `ε > 4`, so deterministic `1`-color `dfsBounded` suffices!
        have hlt1 : (Δ : ℝ) ^ (1 - ε₂) < 1 := (Nat.floor_eq_zero).mp hr'0
        have hexp_neg : 1 - ε₂ < 0 := by
          by_contra hge
          push Not at hge
          have h1 : (1 : ℝ) ≤ (Δ : ℝ) ^ (1 - ε₂) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Δ)) hge
          linarith
        have hε_gt1 : 1 ≤ 1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε := by
          have hlogr_le : Real.log (r : ℝ) / Real.log (Δ : ℝ) ≤ 1 := by
            rw [div_le_one hlogΔ_pos]
            exact Real.log_le_log hr_pos (by exact_mod_cast hrΔ)
          dsimp only [ε₂] at hexp_neg
          linarith
        let D0 : DetLCA n (EdgeQuery n) EdgeDir := detBoundedOrient Δ 1 B (fun _ ↦ 0)
        refine ⟨PMF.pure D0, ?_, ?_, ?_⟩
        · intro D hD
          have hEq : D = D0 := by simpa using hD
          rw [hEq]
          exact detBoundedOrient_usesOnlyListAndDegree Δ 1 B _
        · intro D hD G e
          have hEq : D = D0 := by simpa using hD
          rw [hEq]
          exact (Nat.cast_le.mpr (DetLCA.probeCount_truncate_le _ _ _ _ _)).trans hB_le
        · intro G hG hdeg
          have hΔn_le_B : Δ * n ≤ B := by
            have h1 : (n : ℝ) ≤ (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) := by
              have h := Real.rpow_le_rpow_of_exponent_le hn_ge1 hε_gt1
              rwa [Real.rpow_one] at h
            have hmul : ((Δ * n : ℕ) : ℝ) ≤
                (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) := by
              push_cast
              exact mul_le_mul_of_nonneg_left h1 hΔ_pos.le
            exact Nat.le_floor hmul
          have hori1 : D0.IsROrientationOn G (1 : ℝ) := by
            simpa only [D0, Nat.cast_one] using
              detBoundedOrient_isROrientationOn_of_comp_le (r := 1) G hG hdeg (fun _ ↦ 0)
                fun c₀ v ↦ by
                  have hcard : (compVerts
                      (percolatedGraph G.graph (fun _ ↦ decide ((0 : Fin 1) = c₀))) v).card ≤ n :=
                    (Finset.card_le_univ (α := Fin n) _).trans (by simp)
                  exact (Nat.mul_le_mul_left Δ hcard).trans hΔn_le_B
          have hori : D0.IsROrientationOn G (r : ℝ) := hori1.mono (by exact_mod_cast hr1)
          rw [PMF.toOuterMeasure_pure_apply]
          have hmem : D0 ∈ {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G (r : ℝ)} :=
            hori
          simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
          linarith [Real.rpow_pos_of_pos hn_pos (-c)]
      · -- `r' ≥ 1`: apply `hreduce` to `r'` with `ε₂ = ε / 4`!
        have hr'1 : 1 ≤ r' := by omega
        have hr'_le_pow : (r' : ℝ) ≤ (Δ : ℝ) ^ (1 - ε₂) := Nat.floor_le (by positivity)
        have hr'_le_r : r' ≤ r := by
          have : (r' : ℝ) ≤ (r : ℝ) := hr'_le_pow.trans hr_small.le
          exact_mod_cast this
        have hp_low : (Δ : ℝ) ^ (-1 + ε₂) ≤ 1 / (r' : ℝ) := by
          rw [show (-1 : ℝ) + ε₂ = -(1 - ε₂) by ring, Real.rpow_neg hΔ_pos.le, one_div]
          exact inv_anti₀ (by positivity) hr'_le_pow
        have hexp_le : 1 - Real.log (r' : ℝ) / Real.log (Δ : ℝ) + ε₂ ≤
            1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε := by
          have hlt_add : (Δ : ℝ) ^ (1 - ε₂) < (r' : ℝ) + 1 := Nat.lt_floor_add_one _
          have hr'1_r : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
          have h2r' : (Δ : ℝ) ^ (1 - ε₂) ≤ 2 * (r' : ℝ) := by linarith
          have hlog_2r' := Real.log_le_log (by positivity) h2r'
          rw [Real.log_rpow hΔ_pos, Real.log_mul (by norm_num) (by positivity)] at hlog_2r'
          have hdiv_r' : 1 - ε₂ - Real.log (2 : ℝ) / Real.log (Δ : ℝ) ≤
              Real.log (r' : ℝ) / Real.log (Δ : ℝ) := by
            have h1 := (div_le_div_iff_of_pos_right hlogΔ_pos).mpr hlog_2r'
            rw [mul_div_cancel_right₀ _ (ne_of_gt hlogΔ_pos), add_div] at h1
            linarith
          have hlog_r_lt : Real.log (r : ℝ) / Real.log (Δ : ℝ) ≤ 1 := by
            rw [div_le_one hlogΔ_pos]
            exact Real.log_le_log hr_pos (by exact_mod_cast hrΔ)
          dsimp only [ε₂] at hdiv_r' ⊢
          linarith
        exact hreduce r' ε₂ hr'1 hr'_le_r hε₂_pos hp_low hexp_le
          (fun G _ hG hdeg p hp ↦ hN₂ n hN2 Δ hΔ G hG hdeg p hp)
          (hN₄ n hN4)

/-- **Theorem 1.3** (`thm:ub-bdd-reph`, `arXiv:2501.02136`, rephrasing of Theorem 4.1):
for any `ε > 0` and confidence exponent `c : ℝ`, for all sufficiently large `n` and all
`2 ≤ Δ`, `1 ≤ r ≤ Δ`, there is an adjacency-list-only randomized LCA that `r`-orients any
`n`-vertex forest of maximum degree at most `Δ` with probability at least `1 - n^{-c}` using at
most `Δ * n^{1 - log_Δ r + ε}` probes per edge query. -/
theorem thm_ub_bdd_reph {ε c : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Δ r : ℕ), 2 ≤ Δ → 1 ≤ r → r ≤ Δ →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (Δ : ℝ) * (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε)) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G (r : ℝ)}).toReal :=
  thm_ub_bdd hε

/-! ### Algorithm 4 (`alg:color`): bounded-degree forest `2^r`-coloring & 4-coloring -/

/-- Run `k` sequential bounded-degree DFS traversals for labels `0, 1, ..., k - 1`, computing the
2-coloring bit of vertex `v` in each label's connected component (`alg:color`). -/
noncomputable def collectTwoColors {n Δ r : ℕ} (col : EdgeQuery n → Fin r) (v : Fin n) :
    (k : ℕ) → k ≤ r → ProbeTree n (Fin k → Fin 2)
  | 0, _ => ProbeTree.ret Fin.elim0
  | k + 1, hk =>
      (collectTwoColors (Δ := Δ) col v k (Nat.le_of_succ_le hk)).bind fun f ↦
        (dfsBounded Δ (fun q ↦ decide (col q = ⟨k, hk⟩)) v).map fun p ↦
          Fin.snoc f (twoColorByComponent p.1 p.2 v)

/-- `collectTwoColors` uses only adjacency-list probes. -/
theorem collectTwoColors_usesOnlyListAndDegree {n Δ r : ℕ} (col : EdgeQuery n → Fin r) (v : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ r), (collectTwoColors (Δ := Δ) col v k hk).UsesOnlyListAndDegree
  | 0, _ => ProbeTree.usesOnlyListAndDegree_ret _
  | k + 1, hk =>
      ProbeTree.usesOnlyListAndDegree_bind
        (collectTwoColors_usesOnlyListAndDegree col v k (Nat.le_of_succ_le hk))
        fun _ ↦ ProbeTree.usesOnlyListAndDegree_map _
          (dfsBounded_usesOnlyListAndDegree Δ _ v)

/-- Total probe count of `collectTwoColors` is at most the sum of `Δ * |C_i(v)|` over `i < k`. -/
theorem collectTwoColors_probeCount_le {n Δ r : ℕ} (G : GraphInput n) (hΔ : ∀ v, G.deg v ≤ Δ)
    (col : EdgeQuery n → Fin r) (v : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ r),
      (collectTwoColors (Δ := Δ) col v k hk).probeCount G ≤
        ∑ i : Fin k, Δ *
          (compVerts
            (percolatedGraph G.graph (fun q ↦ decide (col q = ⟨i.1, lt_of_lt_of_le i.2 hk⟩)))
            v).card
  | 0, _ => by simp [collectTwoColors]
  | k + 1, hk => by
      simp only [collectTwoColors, ProbeTree.probeCount_bind, ProbeTree.probeCount_map,
        Fin.sum_univ_castSucc]
      have ih := collectTwoColors_probeCount_le G hΔ col v k (Nat.le_of_succ_le hk)
      have hlast := dfsBounded_probeCount_le G hΔ (fun q ↦ decide (col q = ⟨k, hk⟩)) v
      rw [← percolatedGraph_eq_filteredGraph] at hlast
      exact Nat.add_le_add ih hlast

/-- Exact coordinate evaluation of `collectTwoColors`. -/
theorem collectTwoColors_eval_eq {n Δ r : ℕ} (G : GraphInput n) (hΔ : ∀ v, G.deg v ≤ Δ)
    (col : EdgeQuery n → Fin r) (v : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ r) (i : Fin k),
      (collectTwoColors (Δ := Δ) col v k hk).eval G i =
        let H := percolatedGraph G.graph (fun q ↦ decide (col q = ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
        twoColorByComponent (compVerts H v) (compEdges H v) v
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
      simp only [collectTwoColors, ProbeTree.eval_bind, ProbeTree.eval_map]
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        have hdfs := dfsBounded_eval_eq G hΔ (fun q ↦ decide (col q = ⟨k, hk⟩)) v
        rw [← percolatedGraph_eq_filteredGraph] at hdfs
        change twoColorByComponent
          ((dfsBounded Δ (fun q ↦ decide (col q = ⟨k, hk⟩)) v).eval G).1
          ((dfsBounded Δ (fun q ↦ decide (col q = ⟨k, hk⟩)) v).eval G).2 v = _
        rw [hdfs]
        rfl
      · intro j
        simp only [Fin.snoc_castSucc]
        exact collectTwoColors_eval_eq G hΔ col v k (Nat.le_of_succ_le hk) j

/-- Canonical bijection encoding `r`-tuples of bits `(Fin r → Fin 2)` as colors in `Fin (2 ^ r)`. -/
noncomputable def colorEncode (r : ℕ) : (Fin r → Fin 2) ≃ Fin (2 ^ r) :=
  (Fintype.equivFin (Fin r → Fin 2)).trans (finCongr (by simp))

/-- Untruncated deterministic instance of Algorithm 4 (`alg:color`). -/
noncomputable def detBoundedColorUnbounded {n : ℕ} (Δ r : ℕ) (col : EdgeQuery n → Fin r) :
    DetLCA n (Fin n) (Fin (2 ^ r)) :=
  ⟨fun v ↦ (collectTwoColors (Δ := Δ) col v r le_rfl).map (colorEncode r)⟩

/-- Truncated deterministic instance of Algorithm 4 (`alg:color`) with probe budget `B`. -/
noncomputable def detBoundedColor {n : ℕ} (Δ r B : ℕ) (col : EdgeQuery n → Fin r) :
    DetLCA n (Fin n) (Fin (2 ^ r)) :=
  (detBoundedColorUnbounded Δ r col).truncate B ⟨0, pow_pos (by omega) r⟩

/-- Randomized Algorithm 4 (`alg:color`, `arXiv:2501.02136`). -/
noncomputable def randBoundedColor {n : ℕ} (Δ r B : ℕ) [NeZero r] :
    RandLCA n (Fin n) (Fin (2 ^ r)) :=
  (Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).map
    (detBoundedColor Δ r B)

/-- Every deterministic instance of Algorithm 4 uses only adjacency-list probes. -/
theorem detBoundedColor_usesOnlyListAndDegree {n : ℕ} (Δ r B : ℕ) (col : EdgeQuery n → Fin r) :
    (detBoundedColor Δ r B col).UsesOnlyListAndDegree := by
  refine DetLCA.usesOnlyListAndDegree_truncate B _ ?_
  rw [DetLCA.usesOnlyListAndDegree_iff]
  intro v
  exact ProbeTree.usesOnlyListAndDegree_map _
    (collectTwoColors_usesOnlyListAndDegree col v r le_rfl)

/-- Deterministic correctness of Algorithm 4 whenever the sum of monochromatic component sizes
times `Δ` at every vertex fits within probe budget `B`. -/
private theorem detBoundedColor_isProperColoringOn_of_comp_le {n Δ r B : ℕ}
    (G : GraphInput n) (hG : G.graph.IsAcyclic) (hΔ : ∀ v, G.deg v ≤ Δ)
    (col : EdgeQuery n → Fin r)
    (hcomp : ∀ v : Fin n,
      ∑ i : Fin r, Δ * (compVerts (percolatedGraph G.graph (fun q ↦ decide (col q = i))) v).card ≤
        B) :
    (detBoundedColor Δ r B col).IsProperColoringOn G := by
  rw [DetLCA.isProperColoringOn_iff]
  intro u v huv
  have hpc_u : (detBoundedColorUnbounded Δ r col).probeCount G u ≤ B := by
    simp only [detBoundedColorUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_map]
    exact (collectTwoColors_probeCount_le G hΔ col u r le_rfl).trans (hcomp u)
  have hpc_v : (detBoundedColorUnbounded Δ r col).probeCount G v ≤ B := by
    simp only [detBoundedColorUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_map]
    exact (collectTwoColors_probeCount_le G hΔ col v r le_rfl).trans (hcomp v)
  rw [detBoundedColor, DetLCA.eval_truncate_of_le _ _ _ _ _ hpc_u,
    DetLCA.eval_truncate_of_le _ _ _ _ _ hpc_v]
  simp only [detBoundedColorUnbounded, DetLCA.eval_mk, ProbeTree.eval_map]
  intro hEq
  have hfun := (colorEncode r).injective hEq
  let i : Fin r := col (EdgeQuery.ofNe huv.ne)
  have hi := congrFun hfun i
  rw [collectTwoColors_eval_eq G hΔ col u r le_rfl i,
    collectTwoColors_eval_eq G hΔ col v r le_rfl i] at hi
  let Hi := percolatedGraph G.graph (fun q ↦ decide (col q = i))
  have hHi_acyc : Hi.IsAcyclic := percolatedGraph_isAcyclic hG _
  have hHi_adj : Hi.Adj u v :=
    (percolatedGraph_adj G.graph _ u v).mpr ⟨huv, huv.ne, by simp [i]⟩
  exact twoColorByComponent_adj_ne hHi_acyc hHi_adj hi

/-- **Theorem 4.3** (`thm:color`, `arXiv:2501.02136`): for fixed constants `r, Δ` with
`2 ≤ r ≤ log_2 Δ`, any fixed `ε > 0`, and any confidence exponent `c : ℝ`, for all sufficiently
large `n` there is an adjacency-list-only randomized LCA that properly `2^r`-colors any `n`-vertex
forest of maximum degree at most `Δ` with probability at least `1 - n^{-c}` using at most
`n^{1 - log_Δ r + ε}` probes per vertex query. -/
theorem thm_color {r Δ : ℕ} {ε c : ℝ} (hr2 : 2 ≤ r)
    (hr_log : (r : ℝ) ≤ Real.log (Δ : ℝ) / Real.log (2 : ℝ)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ A : RandLCA n (Fin n) (Fin (2 ^ r)),
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G v,
          (D.probeCount G v : ℝ) ≤
            (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε)) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsProperColoringOn G}).toReal := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hΔ4 : 4 ≤ Δ := by
    have h1 : 2 * Real.log (2 : ℝ) ≤ Real.log (Δ : ℝ) := by
      have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      exact (le_div_iff₀ hlog2_pos).mp (hr2_r.trans hr_log)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; ring
    have hΔ_pos_nat : 0 < Δ := by
      by_contra h0
      have hΔ0 : Δ = 0 := by omega
      rw [hΔ0, Nat.cast_zero, Real.log_zero] at h1
      linarith
    have h4le : (4 : ℝ) ≤ (Δ : ℝ) := by
      by_contra hlt
      push Not at hlt
      have := Real.log_lt_log (by exact_mod_cast hΔ_pos_nat) hlt
      linarith
    exact_mod_cast h4le
  have hΔ2 : 2 ≤ Δ := by omega
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
  have hr_lt_Δ : r < Δ := by
    have hlt2 : (Δ : ℝ) < (2 : ℝ) ^ Δ := by exact_mod_cast Nat.lt_two_pow_self (n := Δ)
    have hlog_lt := Real.log_lt_log hΔ_pos hlt2
    rw [Real.log_pow] at hlog_lt
    have hdiv_lt : Real.log (Δ : ℝ) / Real.log (2 : ℝ) < (Δ : ℝ) :=
      (div_lt_iff₀ hlog2_pos).mpr hlog_lt
    exact_mod_cast lt_of_le_of_lt hr_log hdiv_lt
  have hgap_pos : 0 < 1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) := by
    have h1 : Real.log (r : ℝ) < Real.log (Δ : ℝ) :=
      Real.log_lt_log hr_pos (by exact_mod_cast hr_lt_Δ)
    have h2 : Real.log (r : ℝ) / Real.log (Δ : ℝ) < 1 := (div_lt_one hlogΔ_pos).mpr h1
    linarith
  let ε' : ℝ := min (ε / 2) (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ))
  have hε'_pos : 0 < ε' := lt_min (by positivity) hgap_pos
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  have hp_low : (Δ : ℝ) ^ (-1 + ε') ≤ 1 / (r : ℝ) := by
    have hε'_gap : ε' ≤ 1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) := min_le_right _ _
    have hlog_ineq : Real.log (Δ : ℝ) * (-1 + ε') ≤ Real.log (1 / (r : ℝ)) := by
      have h1 : (-1 + ε') * Real.log (Δ : ℝ) ≤ -Real.log (r : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right
          (show -1 + ε' ≤ -(Real.log (r : ℝ) / Real.log (Δ : ℝ)) by linarith) hlogΔ_pos.le
        have h3 : -(Real.log (r : ℝ) / Real.log (Δ : ℝ)) * Real.log (Δ : ℝ) =
            -Real.log (r : ℝ) := by
          field_simp
        linarith
      rw [one_div, Real.log_inv]
      linarith
    rw [Real.rpow_def_of_pos hΔ_pos]
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rwa [Real.exp_log (by positivity)] at hexp
  obtain ⟨N₁, hN₁⟩ := prop_tree_chernoff_exp hε'_pos
  obtain ⟨N₂, hN₂⟩ := mul_exp_neg_rpow_le_rpow_neg (c := c + 1) hε'_pos
  let N₃ : ℕ := Nat.ceil (((r * Δ : ℕ) : ℝ) ^ (2 / ε))
  let _ : NeZero r := ⟨by omega⟩
  refine ⟨max (max r 2) (max (max N₁ N₂) N₃), fun n hn ↦ ?_⟩
  have hrn : r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hN1 : N₁ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hN2 : N₂ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hN3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrΔ_le_n : ((r * Δ : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have hbase_pos : (0 : ℝ) < ((r * Δ : ℕ) : ℝ) := by positivity
    have hle : ((r * Δ : ℕ) : ℝ) ^ (2 / ε) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN3)
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le hle
      (by positivity : 0 ≤ ε / 2)
    rw [← Real.rpow_mul hbase_pos.le] at h1
    have hprod : 2 / ε * (ε / 2) = 1 := by field_simp
    rwa [hprod, Real.rpow_one] at h1
  let B : ℕ := Nat.floor ((n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε))
  have hB_le : (B : ℝ) ≤ (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) :=
    Nat.floor_le (by positivity)
  refine ⟨randBoundedColor Δ r B, ?_, ?_, ?_⟩
  · intro D hD
    rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
    exact detBoundedColor_usesOnlyListAndDegree Δ r B col
  · intro D hD G v
    rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
    exact (Nat.cast_le.mpr (DetLCA.probeCount_truncate_le _ _ _ _ _)).trans hB_le
  · intro G hG hdeg
    classical
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (randBoundedColor (n := n) Δ r B)
      {D : DetLCA n (Fin n) (Fin (2 ^ r)) | D.IsProperColoringOn G}
    suffices hfail : ((randBoundedColor (n := n) Δ r B).toOuterMeasure
        {D : DetLCA n (Fin n) (Fin (2 ^ r)) | D.IsProperColoringOn G}ᶜ).toReal ≤
        (n : ℝ) ^ (-c) by linarith
    rw [randBoundedColor, PMF.toOuterMeasure_map_apply]
    have hsub : detBoundedColor Δ r B ⁻¹'
        {D : DetLCA n (Fin n) (Fin (2 ^ r)) | D.IsProperColoringOn G}ᶜ ⊆
        {col : EdgeQuery n → Fin r | ∃ (c₀ : Fin r) (v : Fin n),
          (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') ≤
            ((compVerts (percolatedGraph G.graph (fun q ↦ decide (col q = c₀))) v).card : ℝ)} := by
      intro col hcol
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnot
      apply hcol
      refine detBoundedColor_isProperColoringOn_of_comp_le G hG hdeg col fun v ↦ ?_
      have hsum_r : ((∑ i : Fin r, Δ *
          (compVerts (percolatedGraph G.graph (fun q ↦ decide (col q = i))) v).card : ℕ) : ℝ) ≤
          (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) := by
        push_cast
        calc ∑ i : Fin r, (Δ : ℝ) *
                ((compVerts (percolatedGraph G.graph (fun q ↦ decide (col q = i))) v).card : ℝ)
            ≤ ∑ _i : Fin r, (Δ : ℝ) *
                (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hnot i v).le hΔ_pos.le
          _ = ((r * Δ : ℕ) : ℝ) *
                (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε') := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ (n : ℝ) ^ (ε / 2) *
                (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε / 2) := by
              have hpow := Real.rpow_le_rpow_of_exponent_le hn_ge1
                (show 1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε' ≤
                  1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε / 2 by linarith)
              exact mul_le_mul hrΔ_le_n hpow (by positivity) (by positivity)
          _ = (n : ℝ) ^ (1 - Real.log (r : ℝ) / Real.log (Δ : ℝ) + ε) := by
              rw [← Real.rpow_add hn_pos]
              congr 1; ring
      exact Nat.le_floor hsum_r
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure.mono hsub)
    have hdeg' : ∀ v, G.graph.degree v ≤ Δ := fun v ↦ by rw [← G.deg_eq_degree]; exact hdeg v
    have htail := uniform_color_all_components_tail_le (n := n) (Δ := Δ) (r := r) G.graph
      hp_low (fun p hp ↦ hN₁ n hN1 Δ hΔ2 G.graph hG hdeg' p hp)
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    calc ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).toOuterMeasure
            (detBoundedColor Δ r B ⁻¹' {D | D.IsProperColoringOn G}ᶜ)).toReal
        ≤ (r : ℝ) * ((n : ℝ) * Real.exp (-((n : ℝ) ^ (ε' / 5)))) := hmono.trans htail
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) :=
            mul_le_mul hr_le_n (hN₂ n hN2) (by positivity) hn_pos.le
      _ = (n : ℝ) ^ (-c) := by
            have h1 : (n : ℝ) * (n : ℝ) ^ (-(c + 1)) =
                (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_add hn_pos]
            congr 1; ring

/-- **Theorem 1.4** (`arXiv:2501.02136`, Section 1.2): for every constant maximum degree `Δ : ℕ`,
there exists a constant `β > 0` depending only on `Δ` such that for any confidence exponent
`c : ℝ` and all sufficiently large `n`, there is an adjacency-list-only randomized LCA that
properly `4`-colors every `n`-vertex forest of maximum degree at most `Δ` with probability at least
`1 - n^{-c}` using at most `n^{1 - β}` probes per vertex query. -/
theorem thm_four_coloring (Δ : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∀ (c : ℝ),
      ∃ N : ℕ, ∀ n ≥ N,
        ∃ A : RandLCA n (Fin n) (Fin 4),
          (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
          (∀ D ∈ A.support, ∀ G v, (D.probeCount G v : ℝ) ≤ (n : ℝ) ^ (1 - β)) ∧
          ∀ G : GraphInput n, G.graph.IsAcyclic → (∀ v, G.deg v ≤ Δ) →
            1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsProperColoringOn G}).toReal := by
  let Δ' : ℕ := max Δ 4
  have hΔ'4 : 4 ≤ Δ' := le_max_right Δ 4
  have hΔ_le : Δ ≤ Δ' := le_max_left Δ 4
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogΔ'_pos : 0 < Real.log (Δ' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Δ'))
  let β : ℝ := Real.log (2 : ℝ) / Real.log (Δ' : ℝ) / 2
  have hβ_pos : 0 < β := by positivity
  have h2_le_log : ((2 : ℕ) : ℝ) ≤ Real.log (Δ' : ℝ) / Real.log (2 : ℝ) := by
    rw [Nat.cast_ofNat, le_div_iff₀ hlog2_pos]
    have hlog4 : 2 * Real.log (2 : ℝ) = Real.log (4 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; ring
    rw [hlog4]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hΔ'4)
  refine ⟨β, hβ_pos, fun c ↦ ?_⟩
  obtain ⟨N, hN⟩ := thm_color (r := 2) (Δ := Δ') (ε := β) (c := c) (le_refl 2) h2_le_log hβ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨A, huse, hpc, hsucc⟩ := hN n hn
  have hexp_eq : 1 - Real.log (2 : ℝ) / Real.log (Δ' : ℝ) + β = 1 - β := by
    dsimp only [β]
    ring
  refine ⟨A, huse, ?_, ?_⟩
  · intro D hD G v
    simpa only [Nat.cast_ofNat, hexp_eq] using hpc D hD G v
  · intro G hG hdeg
    exact hsucc G hG fun v ↦ (hdeg v).trans hΔ_le

end Papers.arxiv_2501_02136
