module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.GraphTools
public import Papers.arxiv_2511_04775.MinPlus
public import Papers.arxiv_2511_04775.PlusTwoCommon
public import Papers.arxiv_2511_04775.RectMatMul
public import Papers.arxiv_2511_04775.SparseAPSP
import Papers.arxiv_2511_04775.CoppersmithWinogradBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warm-Up Deterministic $+2$-Approximate APSP (Lemmas 4.1, 3.1 & Corollary 3.2)

Formalizes the deterministic cluster-based bounded-degree $+2$-APSP algorithms and the warm-up
deterministic $+2$-APSP algorithm of `arXiv:2511.04775`:

* **Lemma 4.1** (`lem:newgeneral`, `main.tex:713-720`): deterministic subset-`U` bounded-degree
  $+2$-APSP in time $\widetilde{O}(n^2 + |U| n d + (n / d) \mathrm{MM}(|U|, \lceil n/D \rceil, d))$.
* **Lemma 3.1** (`lem:new`, `main.tex:403-409`): full-graph specialization ($U = V$) in time
  $\widetilde{O}(n^2 d + (n / d) \mathrm{MM}(n, \lceil n/D \rceil, d))$.
* **Corollary 3.2** (`cor:warmup`, `main.tex:415-433`): deterministic $+2$-approximate APSP in
  general rectangular time, square-MM time $O(n^{2 + 1/(6 - \omega) + \varepsilon})$, and
  unconditional $O(n^{2.2548})$ time via Coppersmith–Winograd rectangular bounds.

## Main definitions

* `Papers.arxiv_2511_04775.plusTwoSubsetProg`: deterministic subset-`U` bounded-degree $+2$-APSP
  program (Lemma 4.1).
* `Papers.arxiv_2511_04775.plusTwoDegProg`: deterministic bounded-degree $+2$-APSP program
  (Lemma 3.1).
* `Papers.arxiv_2511_04775.warmupPlusTwoProg`: deterministic $+2$-APSP program combining
  `corSparseProg` and `plusTwoDegProg` across dyadic degree scales (Corollary 3.2).

## Main results

* `Papers.arxiv_2511_04775.hittingSet_card_le_ceil_mul_log`, `rectMatMulSize_tiling_mul`:
  reusable hitting-set size and rectangular-tiling scaling lemmas.
* `Papers.arxiv_2511_04775.lem_newgeneral`: Lemma 4.1 (`lem:newgeneral`).
* `Papers.arxiv_2511_04775.lem_new`: Lemma 3.1 (`lem:new`).
* `Papers.arxiv_2511_04775.cor_warmup_general`, `cor_warmup_square_omega`, `cor_warmup`:
  Corollary 3.2 (`cor:warmup`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Hitting-set size bound and rectangular tiling scaling -/

section ScalingHelpers

/-- Hitting-set size bound in terms of `⌈n / D⌉` and `Nat.log 2 (n + 2) + 2`. -/
theorem hittingSet_card_le_ceil_mul_log {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) :
    ⌊((n : ℝ) / D) * Real.log n⌋₊ + 1 ≤ ((n + D - 1) / D) * (Nat.log 2 (n + 2) + 2) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s0 := (n + D - 1) / D
  have hs0_ge1 : 1 ≤ s0 := Nat.div_pos (by omega) hD
  have hs0_mul : n ≤ s0 * D := by
    have hlt := Nat.lt_div_mul_add (a := n + D - 1) (b := D) (by omega)
    dsimp only [s0]
    omega
  have hdiv_le : (n : ℝ) / D ≤ (s0 : ℝ) := by
    rw [div_le_iff₀ hD0]
    exact_mod_cast hs0_mul
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hn0 hltR.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hmono : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have hmonoR : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmono 1
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
    calc Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := h1
      _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hnn
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
      _ ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := hmonoR
  have hprod : ((n : ℝ) / D) * Real.log n ≤
      ((s0 * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by
    have h1 := mul_le_mul hdiv_le hlog_le (Real.log_nonneg (by exact_mod_cast hn))
      (Nat.cast_nonneg s0)
    push_cast at h1 ⊢
    exact h1
  have hfl : ⌊((n : ℝ) / D) * Real.log n⌋₊ ≤ s0 * (Nat.log 2 (n + 2) + 1) :=
    Nat.floor_le_of_le hprod
  have hring : s0 * (Nat.log 2 (n + 2) + 2) = s0 * (Nat.log 2 (n + 2) + 1) + s0 := by ring
  omega

/-- Multiplicative tiling bound on `rectMatMulSize ℂ`: scaling dimensions by `(p₁, p₂, p₃)`
increases circuit size by at most a factor of `7 * p₁ * p₂ * p₃`. -/
theorem rectMatMulSize_tiling_mul {p₁ p₂ p₃ a b c : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    rectMatMulSize ℂ (p₁ * a) (p₂ * b) (p₃ * c) ≤
      7 * p₁ * p₂ * p₃ * rectMatMulSize ℂ a b c := by
  have htile := rectMatMulSize_tiling_tight (K := ℂ) p₁ p₂ p₃ a b c
  have hio := io_le_five_mul_rectMatMulSize (K := ℂ) ha hb hc
  set R := rectMatMulSize ℂ a b c
  have hR1 : 1 ≤ R := by
    have : 1 ≤ a * b + b * c + a * c := by nlinarith
    omega
  have hac : a * c ≤ 5 * R := by omega
  have hmid : p₁ * p₃ * (a * c) * p₂ ≤ 5 * (p₁ * p₂ * p₃ * R) := by
    calc p₁ * p₃ * (a * c) * p₂ = p₁ * p₂ * p₃ * (a * c) := by ring
      _ ≤ p₁ * p₂ * p₃ * (5 * R) := Nat.mul_le_mul_left _ hac
      _ = 5 * (p₁ * p₂ * p₃ * R) := by ring
  have h1le : 1 ≤ p₁ * p₂ * p₃ * R :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp₁ hp₂) hp₃) hR1
  have h7 : 7 * p₁ * p₂ * p₃ * R = 7 * (p₁ * p₂ * p₃ * R) := by ring
  omega

end ScalingHelpers

/-! ### Lemma 4.1 (`lem:newgeneral`) and Lemma 3.1 (`lem:new`) -/

section BoundedDegPlusTwo

/-- Deterministic subset-`U` bounded-degree $+2$-APSP algorithm (**Lemma 4.1**, `lem:newgeneral`,
`main.tex:713-720`):
1. builds `lowDegGraph G (2 * D)` via `lowDegAdjProg`,
2. computes a degree-`D` hitting set `S` on `H` and runs BFS from all `s ∈ S`,
3. runs `clusterDecompOnAdj n d` and splits clusters into size-`d` blocks of weak diameter `≤ 4`,
4. computes the $(\min,+)$-product of `d_H[U, S]` and `d_H[S, f]` for each block `f` using
   `boundedDiffMinPlusProg` (`L = 4`),
5. extends each `u ∈ U` from `V \ R` to all of `V` via `extendToAllOnAdjProg` (Lemma 3.3). -/
noncomputable def plusTwoSubsetProg (n D d : ℕ) (U : Finset (Fin n)) :
    GraphProg n (Fin n → Fin n → ℕ∞) :=
  if hcond : 1 ≤ n ∧ 1 ≤ d ∧ d < D ∧ D ≤ n ∧ U.Nonempty then do
    let adjH ← lowDegAdjProg n (2 * D)
    GraphProg.charge (n * n + 2 * n * min (2 * D) n + 1)
    let S := detHittingSetOnAdj n D adjH
    let edgesH := fullGraphEdges n adjH
    let distS ← runOnFinset S fun s => FreeM.lift (.dijkstra n s edgesH)
    GraphProg.charge (2 * n + 4 * n * min (2 * D) n + 1)
    let decomp := clusterDecompOnAdj n d adjH
    let R := decomp.1
    let clusters := decomp.2
    let blocks := clusterBlocks d clusters
    let sList := S.toList
    if hs : 1 ≤ sList.length then do
      let uList := U.toList
      let uLen := uList.length
      let sLen := sList.length
      let uAt : Fin uLen → Fin n := fun i => uList[i.val]
      let sAt : Fin sLen → Fin n := fun k => sList[k.val]
      let A_uS : Matrix (Fin uLen) (Fin sLen) (WithTop ℤ) :=
        Matrix.of fun i k => WithTop.some (edistToInt n (distS (sAt k) (uAt i)))
      let blkProds ← runGraphProgList (blocks.map fun f =>
        let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
          Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
        liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))
      GraphProg.charge (uLen * n + 1)
      let est0 : Fin n → Fin n → ℕ∞ := fun u w =>
        match (List.finRange uLen).find? fun i => decide (uAt i = u) with
        | none => ⊤
        | some i =>
          match (List.finRange blocks.length).find? fun bi =>
              decide (∃ j : Fin d, blocks[bi.val] j = w) with
          | none => ⊤
          | some bi =>
            match (List.finRange d).find? fun j => decide (blocks[bi.val] j = w) with
            | none => ⊤
            | some j => intToEdist n ((blkProds.getD bi.val 0) i j)
      runOnFinset U fun u => extendToAllOnAdjProg n adjH R (est0 u) u
    else
      pure fun _ _ => ⊤
  else
    pure fun _ _ => ⊤

/-- Stronger low-degree subgraph form of **Lemma 4.1** (`lem:newgeneral`):
for `H = lowDegGraph G (2 * D)`, `plusTwoSubsetProg n D d U` satisfies
`H.edist u v ≤ d̃ u v ≤ distAtLeastDeg H D u v + 2` for all `u ∈ U` and `v : Fin n`. -/
theorem lem_newgeneral_lowDeg {n D d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hn : 1 ≤ n) (hd : 1 ≤ d) (hdD : d < D) (hDn : D ≤ n) :
    let H := lowDegGraph G (2 * D)
    let dtilde := (plusTwoSubsetProg n D d U).eval (graphOracle G)
    (∀ u ∈ U, ∀ v : Fin n, H.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distAtLeastDeg H D u v + 2) ∧
    (plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) ≤
      60 * n * n * (Nat.log 2 (n + 2) + 1) ^ 2 +
      10 * U.card * n * d * (Nat.log 2 (n + 2) + 1) +
      26000 * (n / d) * (Nat.log 2 (n + 2) + 1) *
        rectMatMulSize ℂ U.card ((n + D - 1) / D) d := by
  classical
  by_cases hU : U.Nonempty
  · have hcond : 1 ≤ n ∧ 1 ≤ d ∧ d < D ∧ D ≤ n ∧ U.Nonempty := ⟨hn, hd, hdD, hDn, hU⟩
    set H := lowDegGraph G (2 * D)
    have hlowSpec := lowDegAdjProg_spec G (2 * D)
    set adjH := (lowDegAdjProg n (2 * D)).eval (graphOracle G)
    have hnodupH : ∀ u, (adjH u).Nodup := hlowSpec.1
    have hadjH : ∀ u v, v ∈ adjH u ↔ H.Adj u v := hlowSpec.2.1
    have hcostLow : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) ≤
        n + 5 * n * (min (2 * D) n + 1) + 1 := hlowSpec.2.2
    set S := detHittingSetOnAdj n D adjH
    have hS_spec := detHittingSetOnAdj_spec H adjH hnodupH hadjH (by omega) hDn
    have hS_hit : IsHittingSet H D S := hS_spec.1
    have hS_card : S.card ≤ ⌊((n : ℝ) / D) * Real.log n⌋₊ + 1 := hS_spec.2
    set edgesH := fullGraphEdges n adjH
    set distS := (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).eval
      (graphOracle G)
    have hdistS_eq : ∀ s ∈ S, ∀ v : Fin n, distS s v = H.edist s v := by
      intro s hs v
      dsimp only [distS]
      rw [eval_runOnFinset_of_mem G S _ hs]
      simp only [FreeM.eval_lift, graphOracle_dijkstra, edgesH]
      exact dijkstra_fullGraphEdges_adj_eq_edist H adjH hadjH s v
    set decomp := clusterDecompOnAdj n d adjH
    set R := decomp.1
    set clusters := decomp.2
    have hdecomp := clusterDecompOnAdj_spec (d := d) H adjH hadjH
    set blocks := clusterBlocks d clusters
    have hblocks := clusterBlocks_spec H hd clusters hdecomp.1 hdecomp.2.2.2.1
    set sList := S.toList
    set s0 := (n + D - 1) / D
    set lg := Nat.log 2 (n + 2) + 1
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hS_card_le : S.card ≤ s0 * (lg + 1) :=
      hS_card.trans (hittingSet_card_le_ceil_mul_log hn (by omega))
    have hH_edges_min : H.edgeFinset.card ≤ n * min (2 * D) n := by
      have heq : H = lowDegGraph G (min (2 * D) n) := (lowDegGraph_eq_min G (2 * D)).symm
      have hset : H.edgeFinset = (lowDegGraph G (min (2 * D) n)).edgeFinset := by
        ext e; simp [SimpleGraph.mem_edgeFinset, heq]
      rw [hset]
      exact lowDegGraph_edgeCard_le G (min (2 * D) n)
    have hH_edges_le : H.edgeFinset.card ≤ 2 * D * n := by
      have h1 : n * min (2 * D) n ≤ n * (2 * D) := Nat.mul_le_mul_left n (min_le_left _ _)
      have h2 : n * (2 * D) = 2 * D * n := by ring
      omega
    have hcostBFS : (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
        (graphOracle G) (graphWeight G) ≤ 24 * n * n * lg ^ 2 := by
      rw [cost_runOnFinset]
      have hper : ∀ s ∈ S, (FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
          (graphOracle G) (graphWeight G) ≤ 6 * D * n * lg := by
        intro s _
        simp only [FreeM.cost_lift, graphWeight_dijkstra, edgesH]
        rw [fullGraphEdges_length_eq H adjH hnodupH hadjH]
        have hinner : n + 2 * H.edgeFinset.card + 1 ≤ 6 * D * n := by
          have h1 : 1 ≤ D * n := Nat.mul_pos (by omega) hn
          have h2 : n ≤ D * n := Nat.le_mul_of_pos_left n (by omega)
          have h6 : 6 * D * n = 2 * (2 * D * n) + D * n + D * n := by ring
          omega
        exact Nat.mul_le_mul_right lg hinner
      have hsum := Finset.sum_le_sum hper
      rw [Finset.sum_const, smul_eq_mul] at hsum
      have hs0D : s0 * D ≤ 2 * n := by
        have h1 : s0 * D ≤ n + D - 1 := Nat.div_mul_le_self (n + D - 1) D
        omega
      have hlg2 : lg + 1 ≤ 2 * lg := by omega
      calc ∑ u ∈ S, (FreeM.lift (GraphOp.dijkstra n u edgesH)).cost
            (graphOracle G) (graphWeight G)
          ≤ S.card * (6 * D * n * lg) := hsum
        _ ≤ (s0 * (lg + 1)) * (6 * D * n * lg) := Nat.mul_le_mul_right _ hS_card_le
        _ ≤ (s0 * (2 * lg)) * (6 * D * n * lg) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s0 hlg2)
        _ = 12 * (s0 * D) * n * lg ^ 2 := by ring
        _ ≤ 12 * (2 * n) * n * lg ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hs0D))
        _ = 24 * n * n * lg ^ 2 := by ring
    have hpre_cost : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
        (n * n + 2 * n * min (2 * D) n + 1) +
        (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
          (graphOracle G) (graphWeight G) +
        (2 * n + 4 * n * min (2 * D) n + 1) ≤ 57 * n * n * lg ^ 2 := by
      have hmin_le : min (2 * D) n ≤ n := min_le_right _ _
      have h1 : n * (min (2 * D) n + 1) ≤ 2 * (n * n) := by nlinarith only [hmin_le, hn]
      have h2 : n * min (2 * D) n ≤ n * n := Nat.mul_le_mul_left n hmin_le
      have h3 : n ≤ n * n := Nat.le_mul_self n
      have h4 : 1 ≤ n * n := Nat.mul_pos hn hn
      have hlg2 : 1 ≤ lg ^ 2 := Nat.one_le_pow 2 lg hlg1
      have hnn : 33 * (n * n) ≤ 33 * (n * n) * lg ^ 2 := Nat.le_mul_of_pos_right _ hlg2
      have h5 : 5 * n * (min (2 * D) n + 1) = 5 * (n * (min (2 * D) n + 1)) := by ring
      have h2m : 2 * n * min (2 * D) n = 2 * (n * min (2 * D) n) := by ring
      have h4m : 4 * n * min (2 * D) n = 4 * (n * min (2 * D) n) := by ring
      have hring : 33 * (n * n) * lg ^ 2 + 24 * n * n * lg ^ 2 = 57 * n * n * lg ^ 2 := by ring
      omega
    by_cases hs : 1 ≤ sList.length
    · set uList := U.toList
      set uLen := uList.length
      set sLen := sList.length
      have huLen_eq : uLen = U.card := Finset.length_toList U
      have huLen1 : 1 ≤ uLen := by rw [huLen_eq]; exact Finset.card_pos.mpr hU
      have hsLen_eq : sLen = S.card := Finset.length_toList S
      set uAt : Fin uLen → Fin n := fun i => uList[i.val]
      set sAt : Fin sLen → Fin n := fun k => sList[k.val]
      set A_int : Matrix (Fin uLen) (Fin sLen) ℤ :=
        Matrix.of fun i k => edistToInt n (H.edist (uAt i) (sAt k))
      set A_uS : Matrix (Fin uLen) (Fin sLen) (WithTop ℤ) :=
        Matrix.of fun i k => WithTop.some (edistToInt n (distS (sAt k) (uAt i)))
      have hA_eq : A_uS = A_int.map WithTop.some := by
        ext i k
        simp only [A_uS, A_int, Matrix.of_apply, Matrix.map_apply]
        have hsk : sAt k ∈ S := Finset.mem_toList.mp (List.getElem_mem k.isLt)
        rw [hdistS_eq (sAt k) hsk (uAt i), SimpleGraph.edist_comm]
      have hblk_eval_cost : ∀ (f : Fin d → Fin n), f ∈ blocks →
          let B_int : Matrix (Fin sLen) (Fin d) ℤ :=
            Matrix.of fun k j => edistToInt n (H.edist (sAt k) (f j))
          let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
            Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
          have : Nonempty (Fin sLen) := ⟨⟨0, hs⟩⟩
          (liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4)).eval
              (graphOracle G) = minPlusMulInt A_int B_int ∧
          (liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4)).cost
              (graphOracle G) (graphWeight G) ≤
            16 * (2 * 4 + 1) * (Nat.log 2 (2 * 4 + 3) + 1) *
              rectMatMulSize ℂ uLen sLen d := by
        intro f hf
        have : Nonempty (Fin sLen) := ⟨⟨0, hs⟩⟩
        set B_int : Matrix (Fin sLen) (Fin d) ℤ :=
          Matrix.of fun k j => edistToInt n (H.edist (sAt k) (f j))
        set B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
          Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
        have hB_eq : B_Sf = B_int.map WithTop.some := by
          ext k j
          simp only [B_Sf, B_int, Matrix.of_apply, Matrix.map_apply]
          have hsk : sAt k ∈ S := Finset.mem_toList.mp (List.getElem_mem k.isLt)
          rw [hdistS_eq (sAt k) hsk (f j)]
        have hdiffB : ∀ (k : Fin sLen) (j j' : Fin d), |B_int k j - B_int k j'| ≤ 4 := by
          intro k j j'
          exact edistToInt_abs_sub_le H (sAt k) (f j) (f j') (hblocks.2.1 f hf j j')
        have hmp := lem_minplus (L := 4) huLen1 hs hd A_int B_int hdiffB
        dsimp only
        rw [eval_liftMatrixProg, cost_liftMatrixProg, hA_eq, hB_eq]
        exact hmp
      set blkProds := (runGraphProgList (blocks.map fun f =>
        let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
          Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
        liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))).eval (graphOracle G)
      set est0 : Fin n → Fin n → ℕ∞ := fun u w =>
        match (List.finRange uLen).find? fun i => decide (uAt i = u) with
        | none => ⊤
        | some i =>
          match (List.finRange blocks.length).find? fun bi =>
              decide (∃ j : Fin d, blocks[bi.val] j = w) with
          | none => ⊤
          | some bi =>
            match (List.finRange d).find? fun j => decide (blocks[bi.val] j = w) with
            | none => ⊤
            | some j => intToEdist n ((blkProds.getD bi.val 0) i j)
      have hest0_spec : ∀ u ∈ U, ∀ w : Fin n, w ∉ R →
          H.edist u w ≤ est0 u w ∧ est0 u w ≤ distAtLeastDeg H D u w + 2 := by
        intro u hu w hwR
        have hu_mem : u ∈ uList := Finset.mem_toList.mpr hu
        obtain ⟨iu, hiu_lt, hiu_eq⟩ := List.getElem_of_mem hu_mem
        have hex_i : ∃ i ∈ List.finRange uLen, decide (uAt i = u) = true :=
          ⟨⟨iu, hiu_lt⟩, List.mem_finRange _, decide_eq_true hiu_eq⟩
        obtain ⟨i, hi_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_i)
        have hi_eq : uAt i = u :=
          of_decide_eq_true (List.find?_some (p := fun i : Fin uLen => decide (uAt i = u)) hi_find)
        have hw_cl : ∃ C ∈ clusters, w ∈ C := by
          have hw_u : w ∈ R ∪ clusters.foldr (fun C acc => C ∪ acc) ∅ := by
            rw [hdecomp.2.2.2.2.1]; exact Finset.mem_univ w
          have hw_f : w ∈ clusters.foldr (fun C acc => C ∪ acc) ∅ :=
            (Finset.mem_union.mp hw_u).resolve_left hwR
          have hmem : ∀ (cs : List (Finset (Fin n))),
              w ∈ cs.foldr (fun C acc => C ∪ acc) ∅ → ∃ C ∈ cs, w ∈ C := by
            intro cs
            induction cs with
            | nil => intro h; simp at h
            | cons C rest ih =>
              intro h
              simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with hC | hrest
              · exact ⟨C, List.mem_cons_self, hC⟩
              · obtain ⟨C', hC', hwC'⟩ := ih hrest
                exact ⟨C', List.mem_cons_of_mem _ hC', hwC'⟩
          exact hmem clusters hw_f
        obtain ⟨C, hC, hwC⟩ := hw_cl
        obtain ⟨f0, hf0, j0, hj0⟩ := hblocks.2.2.1 C hC w hwC
        obtain ⟨bi0, hbi0_lt, hbi0_eq⟩ := List.getElem_of_mem hf0
        have hex_bi : ∃ bi ∈ List.finRange blocks.length,
            decide (∃ j : Fin d, blocks[bi.val] j = w) = true :=
          ⟨⟨bi0, hbi0_lt⟩, List.mem_finRange _, decide_eq_true ⟨j0, hbi0_eq.symm ▸ hj0⟩⟩
        obtain ⟨bi, hbi_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_bi)
        have hbi_ex : ∃ j : Fin d, blocks[bi.val] j = w :=
          of_decide_eq_true (List.find?_some (p := fun bi : Fin blocks.length =>
            decide (∃ j : Fin d, blocks[bi.val] j = w)) hbi_find)
        have hex_j : ∃ j ∈ List.finRange d, decide (blocks[bi.val] j = w) = true := by
          obtain ⟨j', hj'⟩ := hbi_ex
          exact ⟨j', List.mem_finRange _, decide_eq_true hj'⟩
        obtain ⟨j, hj_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_j)
        have hj_eq : blocks[bi.val] j = w :=
          of_decide_eq_true (List.find?_some (p := fun j : Fin d =>
            decide (blocks[bi.val] j = w)) hj_find)
        have hval : est0 u w = intToEdist n ((blkProds.getD bi.val 0) i j) := by
          simp only [est0, hi_find, hbi_find, hj_find]
        rw [hval]
        have hget : blkProds.getD bi.val 0 =
            (let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
              Matrix.of fun k j' => WithTop.some (edistToInt n (distS (sAt k) (blocks[bi.val] j')))
             (liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4)).eval
               (graphOracle G)) := by
          simp only [blkProds, eval_runGraphProgList, List.map_map, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem bi.isLt, Option.map_some, Option.getD_some,
            Function.comp_apply]
        rw [hget]
        have hf_mem : blocks[bi.val] ∈ blocks := List.getElem_mem bi.isLt
        have heq_mp := (hblk_eval_cost (blocks[bi.val]) hf_mem).1
        rw [heq_mp]
        have : Nonempty (Fin sLen) := ⟨⟨0, hs⟩⟩
        have hsf : ∀ x ∈ S, ∃ k : Fin sLen, sAt k = x := by
          intro x hx
          obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
          exact ⟨⟨k, hk_lt⟩, hk_eq⟩
        have hhit := hittingSet_min_edistToInt_spec H S hS_hit hs sAt hsf u w
        have hentry : minPlusMulInt A_int
            (Matrix.of fun k j' => edistToInt n (H.edist (sAt k) (blocks[bi.val] j'))) i j =
            Finset.univ.inf' Finset.univ_nonempty fun k : Fin sLen =>
              edistToInt n (H.edist u (sAt k)) + edistToInt n (H.edist (sAt k) w) := by
          simp only [minPlusMulInt_apply, Matrix.of_apply, A_int, hi_eq, hj_eq]
        rw [hentry]
        exact hhit
      have hs_raw : 1 ≤ (detHittingSetOnAdj n D
          ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).toList.length := hs
      have hplus_eval : (plusTwoSubsetProg n D d U).eval (graphOracle G) =
          (runOnFinset U fun u => extendToAllOnAdjProg n adjH R (est0 u) u).eval
            (graphOracle G) := by
        simp only [plusTwoSubsetProg, dite_eq_left hcond, FreeM.eval_bind, dite_eq_left hs_raw]
        rfl
      constructor
      · intro u hu v
        rw [hplus_eval, eval_runOnFinset_of_mem G U _ hu]
        exact (lem_extendtoall_on_adj H G adjH hnodupH hadjH R hdecomp.2.1 hdD u (est0 u)
          (hest0_spec u hu)).1 v
      · have hplus_cost : (plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) =
            (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
            ((n * n + 2 * n * min (2 * D) n + 1) +
              ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                  (graphOracle G) (graphWeight G) +
                ((2 * n + 4 * n * min (2 * D) n + 1) +
                  ((runGraphProgList (blocks.map fun f =>
                      let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
                        Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
                      liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))).cost
                      (graphOracle G) (graphWeight G) +
                    ((uLen * n + 1) +
                      (runOnFinset U fun u => extendToAllOnAdjProg n adjH R (est0 u) u).cost
                        (graphOracle G) (graphWeight G)))))) := by
          simp only [plusTwoSubsetProg, dite_eq_left hcond, FreeM.cost_bind, cost_graphCharge,
            dite_eq_left hs_raw]
          rfl
        rw [hplus_cost]
        have hcost_blks : (runGraphProgList (blocks.map fun f =>
            let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
              Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
            liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))).cost
              (graphOracle G) (graphWeight G) ≤
            26000 * (n / d) * lg * rectMatMulSize ℂ U.card s0 d := by
          rw [cost_runGraphProgList, List.map_map]
          have hlog11 : Nat.log 2 (2 * 4 + 3) + 1 = 4 := by decide
          have hle_list : ∀ (l : List (Fin d → Fin n)), (∀ f ∈ l, f ∈ blocks) →
              (l.map ((fun p => p.cost (graphOracle G) (graphWeight G)) ∘ fun f =>
                let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
                  Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
                liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))).sum ≤
                l.length * (576 * rectMatMulSize ℂ uLen sLen d) := by
            intro l hl
            induction l with
            | nil => simp
            | cons f fs ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons]
              have hf := (hblk_eval_cost f (hl f List.mem_cons_self)).2
              rw [hlog11] at hf
              dsimp only [Function.comp_apply]
              have hfs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
              have hring : (fs.length + 1) * (576 * rectMatMulSize ℂ uLen sLen d) =
                  576 * rectMatMulSize ℂ uLen sLen d +
                  fs.length * (576 * rectMatMulSize ℂ uLen sLen d) := by ring
              exact (Nat.add_le_add hf hfs).trans_eq hring.symm
          have hsum_b := hle_list blocks fun _ h => h
          have hs0_pos : 1 ≤ s0 := Nat.div_pos (by omega) (by omega)
          have hlen_blks : blocks.length ≤ 3 * (n / d) := by
            have h1 : blocks.length * d ≤ 2 * n := hblocks.2.2.2
            have h2 : n < (n / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
              linarith
            have h3 : 1 ≤ n / d := Nat.div_pos (by omega) hd
            have h4 : blocks.length * d < (3 * (n / d) + 1) * d := by nlinarith only [h1, h2, h3]
            have h5 : blocks.length < 3 * (n / d) + 1 := Nat.lt_of_mul_lt_mul_right h4
            omega
          have hMM_scale : rectMatMulSize ℂ uLen sLen d ≤
              15 * lg * rectMatMulSize ℂ U.card s0 d := by
            have hs_le : sLen ≤ (2 * lg) * s0 := by
              rw [hsLen_eq]
              have h2 : lg + 1 ≤ 2 * lg := by omega
              calc S.card ≤ s0 * (lg + 1) := hS_card_le
                _ ≤ s0 * (2 * lg) := Nat.mul_le_mul_left s0 h2
                _ = (2 * lg) * s0 := mul_comm _ _
            have hmono : rectMatMulSize ℂ uLen sLen d ≤
                rectMatMulSize ℂ (1 * U.card) ((2 * lg) * s0) (1 * d) + 1 := by
              rw [one_mul, one_mul, huLen_eq]
              exact rectMatMulSize_mono le_rfl hs_le le_rfl
            have htile := rectMatMulSize_tiling_mul (p₁ := 1) (p₂ := 2 * lg) (p₃ := 1)
              le_rfl (by omega) le_rfl (Finset.card_pos.mpr hU) hs0_pos hd
            have hR1 : 1 ≤ rectMatMulSize ℂ U.card s0 d := by
              have hio := io_le_five_mul_rectMatMulSize (K := ℂ)
                (Finset.card_pos.mpr hU) hs0_pos hd
              have hpos : 1 ≤ U.card * s0 + s0 * d + U.card * d := by
                have := Nat.mul_pos (Finset.card_pos.mpr hU) hs0_pos; omega
              omega
            have h1le : 1 ≤ lg * rectMatMulSize ℂ U.card s0 d := Nat.mul_pos hlg1 hR1
            have h14 : 7 * 1 * (2 * lg) * 1 * rectMatMulSize ℂ U.card s0 d =
                14 * (lg * rectMatMulSize ℂ U.card s0 d) := by ring
            have h15 : 15 * lg * rectMatMulSize ℂ U.card s0 d =
                15 * (lg * rectMatMulSize ℂ U.card s0 d) := by ring
            have hcomb := hmono.trans (Nat.add_le_add_right htile 1)
            omega
          calc _ ≤ blocks.length * (576 * rectMatMulSize ℂ uLen sLen d) := hsum_b
            _ ≤ (3 * (n / d)) * (576 * (15 * lg * rectMatMulSize ℂ U.card s0 d)) :=
                Nat.mul_le_mul hlen_blks (Nat.mul_le_mul_left 576 hMM_scale)
            _ = 25920 * ((n / d) * lg * rectMatMulSize ℂ U.card s0 d) := by ring
            _ ≤ 26000 * ((n / d) * lg * rectMatMulSize ℂ U.card s0 d) :=
                Nat.mul_le_mul_right _ (by norm_num)
            _ = 26000 * (n / d) * lg * rectMatMulSize ℂ U.card s0 d := by ring
        have hcost_ext : (runOnFinset U fun u => extendToAllOnAdjProg n adjH R (est0 u) u).cost
            (graphOracle G) (graphWeight G) ≤ 10 * U.card * n * d * lg := by
          rw [cost_runOnFinset]
          have hper : ∀ u ∈ U, (extendToAllOnAdjProg n adjH R (est0 u) u).cost
              (graphOracle G) (graphWeight G) ≤ 10 * n * d * lg := by
            intro u hu
            have h := (lem_extendtoall_on_adj H G adjH hnodupH hadjH R hdecomp.2.1 hdD u (est0 u)
              (hest0_spec u hu)).2
            have hnd1 : 1 ≤ n * d := Nat.mul_pos hn hd
            have hn_nd : n ≤ n * d := Nat.le_mul_of_pos_right n hd
            have h1 : (2 * n * d + 2 * n + 1) * lg ≤ 5 * n * d * lg := by
              have hinner : 2 * n * d + 2 * n + 1 ≤ 5 * (n * d) := by
                have h2nd : 2 * n * d = 2 * (n * d) := by ring
                omega
              calc (2 * n * d + 2 * n + 1) * lg ≤ (5 * (n * d)) * lg :=
                    Nat.mul_le_mul_right lg hinner
                _ = 5 * n * d * lg := by ring
            have h2 : 2 * n * d + 2 * n + 1 ≤ 5 * n * d * lg := by
              have hinner : 2 * n * d + 2 * n + 1 ≤ 5 * (n * d) := by
                have h2nd : 2 * n * d = 2 * (n * d) := by ring
                omega
              calc 2 * n * d + 2 * n + 1 ≤ 5 * (n * d) := hinner
                _ = 5 * n * d * 1 := by ring
                _ ≤ 5 * n * d * lg := Nat.mul_le_mul_left _ hlg1
            have hlg_def : Nat.log 2 (n + 2) + 1 = lg := rfl
            rw [hlg_def] at h
            have h10 : 5 * n * d * lg + 5 * n * d * lg = 10 * n * d * lg := by ring
            calc (extendToAllOnAdjProg n adjH R (est0 u) u).cost (graphOracle G) (graphWeight G)
                ≤ (2 * n * d + 2 * n + 1) * lg + (2 * n * d + 2 * n + 1) := by omega
              _ ≤ 5 * n * d * lg + 5 * n * d * lg := Nat.add_le_add h1 h2
              _ = 10 * n * d * lg := h10
          calc ∑ u ∈ U, (extendToAllOnAdjProg n adjH R (est0 u) u).cost
                (graphOracle G) (graphWeight G)
              ≤ ∑ _u ∈ U, (10 * n * d * lg) := Finset.sum_le_sum hper
            _ = U.card * (10 * n * d * lg) := by simp
            _ = 10 * U.card * n * d * lg := by ring
        have hu_le : uLen * n + 1 ≤ 3 * n * n * lg ^ 2 := by
          have hUle : uLen ≤ n := by
            rw [huLen_eq]; exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
          have h1 : uLen * n ≤ n * n := Nat.mul_le_mul_right n hUle
          have h2 : 1 ≤ n * n := Nat.mul_pos hn hn
          have h3 : 1 ≤ lg ^ 2 := Nat.one_le_pow 2 lg hlg1
          calc uLen * n + 1 ≤ n * n + n * n := Nat.add_le_add h1 h2
            _ = 2 * (n * n) := by ring
            _ ≤ 3 * (n * n) := by omega
            _ = 3 * n * n * 1 := by ring
            _ ≤ 3 * n * n * lg ^ 2 := Nat.mul_le_mul_left _ h3
        have hring : 57 * n * n * lg ^ 2 + 3 * n * n * lg ^ 2 = 60 * n * n * lg ^ 2 := by ring
        calc _ = ((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
                (n * n + 2 * n * min (2 * D) n + 1) +
                (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                  (graphOracle G) (graphWeight G) +
                (2 * n + 4 * n * min (2 * D) n + 1)) +
              (uLen * n + 1) +
              (runOnFinset U fun u => extendToAllOnAdjProg n adjH R (est0 u) u).cost
                (graphOracle G) (graphWeight G) +
              (runGraphProgList (blocks.map fun f =>
                  let B_Sf : Matrix (Fin sLen) (Fin d) (WithTop ℤ) :=
                    Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (f j)))
                  liftMatrixProg A_uS B_Sf (boundedDiffMinPlusProg uLen sLen d 4))).cost
                  (graphOracle G) (graphWeight G) := by ring
          _ ≤ (57 * n * n * lg ^ 2 + 3 * n * n * lg ^ 2) + 10 * U.card * n * d * lg +
                26000 * (n / d) * lg * rectMatMulSize ℂ U.card s0 d :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpre_cost hu_le) hcost_ext) hcost_blks
          _ = 60 * n * n * lg ^ 2 + 10 * U.card * n * d * lg +
                26000 * (n / d) * lg * rectMatMulSize ℂ U.card s0 d := by rw [hring]
    · -- Case `S = ∅`: no vertex in `H` has degree `≥ D`, so `distDegRange G D u v = ⊤`.
      have hs_raw : ¬ 1 ≤ (detHittingSetOnAdj n D
          ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).toList.length := hs
      have hS_empty : S = ∅ := by
        have hlen := Finset.length_toList S
        dsimp only [sList] at hs
        exact Finset.card_eq_zero.mp (by omega)
      have hev_top : (plusTwoSubsetProg n D d U).eval (graphOracle G) = fun _ _ => ⊤ := by
        simp only [plusTwoSubsetProg, dite_eq_left hcond, FreeM.eval_bind,
          dite_eq_right hs_raw, FreeM.eval_pure]
      constructor
      · intro u _ v
        rw [hev_top]
        refine ⟨le_top, ?_⟩
        have htopH : distAtLeastDeg H D u v = ⊤ := by
          by_contra hne
          obtain ⟨p, hpD, _⟩ := exists_walk_of_distAtLeastDeg_ne_top hne
          obtain ⟨x, _, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
          obtain ⟨s0, hs0, _⟩ := hS_hit x hdx
          rw [hS_empty] at hs0
          exact Finset.notMem_empty s0 hs0
        rw [htopH]
        exact le_top
      · have hcost_eq : (plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) =
            (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
            ((n * n + 2 * n * min (2 * D) n + 1) +
              ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                  (graphOracle G) (graphWeight G) +
                ((2 * n + 4 * n * min (2 * D) n + 1) + 0))) := by
          simp only [plusTwoSubsetProg, dite_eq_left hcond, FreeM.cost_bind, cost_graphCharge,
            dite_eq_right hs_raw, FreeM.cost_pure]
          rfl
        rw [hcost_eq]
        have hle57 : 57 * n * n * lg ^ 2 ≤ 60 * n * n * lg ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
        calc _ = (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
              (n * n + 2 * n * min (2 * D) n + 1) +
              (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              (2 * n + 4 * n * min (2 * D) n + 1) := by ring
          _ ≤ 57 * n * n * lg ^ 2 := hpre_cost
          _ ≤ 60 * n * n * lg ^ 2 := hle57
          _ ≤ _ := by omega
  · -- Case `U = ∅`
    have hnot : ¬ (1 ≤ n ∧ 1 ≤ d ∧ d < D ∧ D ≤ n ∧ U.Nonempty) := fun h => hU h.2.2.2.2
    have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    constructor
    · intro u hu; rw [hUempty] at hu; exact absurd hu (Finset.notMem_empty u)
    · simp only [plusTwoSubsetProg, dite_eq_right hnot, FreeM.cost_pure]
      exact Nat.zero_le _

/-- **Lemma 4.1** (`lem:newgeneral`, `main.tex:713-720`):
for any `n ≥ 1`, `1 ≤ d < D ≤ n`, `U : Finset (Fin n)`, and unweighted undirected graph `G` on
`Fin n`, `plusTwoSubsetProg n D d U` deterministically computes distance estimates `d̃` satisfying
`G.edist u v ≤ d̃ u v ≤ distDegRange G D u v + 2` for all `u ∈ U` and `v : Fin n`, in time
$\widetilde{O}(n^2 + |U| n d + (n / d) \mathrm{MM}(|U|, \lceil n / D \rceil, d))$. -/
theorem lem_newgeneral {n D d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hn : 1 ≤ n) (hd : 1 ≤ d) (hdD : d < D) (hDn : D ≤ n) :
    let dtilde := (plusTwoSubsetProg n D d U).eval (graphOracle G)
    (∀ u ∈ U, ∀ v : Fin n, G.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distDegRange G D u v + 2) ∧
    (plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) ≤
      60 * n * n * (Nat.log 2 (n + 2) + 1) ^ 2 +
      10 * U.card * n * d * (Nat.log 2 (n + 2) + 1) +
      26000 * (n / d) * (Nat.log 2 (n + 2) + 1) *
        rectMatMulSize ℂ U.card ((n + D - 1) / D) d := by
  have h := lem_newgeneral_lowDeg G U hn hd hdD hDn
  refine ⟨fun u hu v => ?_, h.2⟩
  have h1 := h.1 u hu v
  exact ⟨(edist_le_lowDegGraph_edist G (2 * D) u v).trans h1.1,
    h1.2.trans (add_le_add (lowDegGraph_distAtLeastDeg_le_distDegRange G D u v) le_rfl)⟩

/-- Deterministic bounded-degree $+2$-APSP algorithm (**Lemma 3.1**, `lem:new`,
`main.tex:403-409`): full-graph specialization `U = Finset.univ` of `plusTwoSubsetProg`. -/
noncomputable def plusTwoDegProg (n D d : ℕ) : GraphProg n (Fin n → Fin n → ℕ∞) :=
  plusTwoSubsetProg n D d Finset.univ

/-- **Lemma 3.1** (`lem:new`, `main.tex:403-409`):
for any `n ≥ 1`, `1 ≤ d < D ≤ n`, and unweighted undirected graph `G` on `Fin n`,
`plusTwoDegProg n D d` deterministically computes distance estimates `d̃` satisfying
`IsBoundedDegApprox G D 2 d̃` (`G.edist u v ≤ d̃ u v ≤ distDegRange G D u v + 2` for all `u, v`),
in time $\widetilde{O}(n^2 d + (n / d) \mathrm{MM}(n, \lceil n / D \rceil, d))$. -/
theorem lem_new {n D d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdD : d < D) (hDn : D ≤ n) :
    IsBoundedDegApprox G D 2 ((plusTwoDegProg n D d).eval (graphOracle G)) ∧
    (plusTwoDegProg n D d).cost (graphOracle G) (graphWeight G) ≤
      70 * n * n * d * (Nat.log 2 (n + 2) + 1) ^ 2 +
      26000 * (n / d) * (Nat.log 2 (n + 2) + 1) *
        rectMatMulSize ℂ n ((n + D - 1) / D) d := by
  have hgen := lem_newgeneral G Finset.univ hn hd hdD hDn
  refine ⟨fun u v => hgen.1 u (Finset.mem_univ u) v, ?_⟩
  have hcost := hgen.2
  simp only [Finset.card_univ, Fintype.card_fin] at hcost
  set lg := Nat.log 2 (n + 2) + 1
  have h1 : 60 * n * n * lg ^ 2 ≤ 60 * n * n * d * lg ^ 2 := by
    have : 60 * n * n * lg ^ 2 * 1 ≤ 60 * n * n * lg ^ 2 * d :=
      Nat.mul_le_mul_left _ hd
    linarith
  have h2 : 10 * n * n * d * lg ≤ 10 * n * n * d * lg ^ 2 := by
    have : 10 * n * n * d * lg * 1 ≤ 10 * n * n * d * lg * lg :=
      Nat.mul_le_mul_left _ (Nat.succ_pos _)
    linarith
  have h3 : 60 * n * n * d * lg ^ 2 + 10 * n * n * d * lg ^ 2 = 70 * n * n * d * lg ^ 2 := by
    ring
  dsimp only [plusTwoDegProg]
  omega

end BoundedDegPlusTwo

/-! ### Corollary 3.2 (`cor:warmup`): Warm-up deterministic $+2$-APSP -/

section WarmupPlusTwo

/-- Warm-up deterministic $+2$-APSP algorithm parameterized by exponent thresholds `(b, δ)`:
at dyadic degree scale `D`, uses `corSparseProg n 1 (2 * D)` when `D ≤ ⌈n^b⌉` and
`plusTwoDegProg n D ⌊n^δ⌋` when `D > ⌈n^b⌉`. -/
noncomputable def warmupPlusTwoProg (b δ : ℝ) (n : ℕ) : GraphProg n (Fin n → Fin n → ℕ∞) :=
  dyadicCombineProg n 1 fun D =>
    if D ≤ ⌈(n : ℝ) ^ b⌉₊ then corSparseProg n 1 (2 * D)
    else plusTwoDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))

/-- **Corollary 3.2 (general rectangular exponent form)** (`cor:warmup`, `main.tex:415-423`):
for any `0 < δ < b ≤ 1`, any strict upper bound `rectOmega ℂ 1 (1 - b) δ < τ`, and any `ε > 0`,
`warmupPlusTwoProg b δ` computes a deterministic $+2$-approximation to APSP in time
$O(n^{\max(2 + b/2,\; 2 + \delta,\; 1 - \delta + \tau) + \varepsilon})$. -/
theorem cor_warmup_general {b δ τ ε : ℝ} (hδ0 : 0 < δ) (hδb : δ < b) (hb1 : b ≤ 1)
    (hτ : rectOmega ℂ 1 (1 - b) δ < τ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
      IsAdditiveApprox G 2 ((warmupPlusTwoProg b δ n).eval (graphOracle G)) ∧
      (((warmupPlusTwoProg b δ n).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (max (2 + b / 2) (max (2 + δ) (1 - δ + τ)) + ε) := by
  set α := max (2 + b / 2) (max (2 + δ) (1 - δ + τ))
  have h1mb : 0 ≤ 1 - b := by linarith
  have hτ_gap : 0 < τ - rectOmega ℂ 1 (1 - b) δ := sub_pos.mpr hτ
  set τ' := (rectOmega ℂ 1 (1 - b) δ + τ) / 2
  have hτ'_gt : rectOmega ℂ 1 (1 - b) δ < τ' := by dsimp only [τ']; linarith
  have hτ'_lt : τ' < τ := by dsimp only [τ']; linarith
  obtain ⟨cMM, hcMM, hMM⟩ := exists_rectMatMulSize_le_of_rectOmega_lt (K := ℂ)
    (by norm_num : (0 : ℝ) ≤ 1) h1mb hδ0.le hτ'_gt
  obtain ⟨cLog, hcLog, hLog⟩ := exists_polylog_le_rpow 3 hε
  have hα_ge2 : 2 ≤ α :=
    (show (2 : ℝ) ≤ 2 + b / 2 by linarith).trans (le_max_left _ _)
  have hα_b : 2 + b / 2 ≤ α := le_max_left _ _
  have hα_δ : 2 + δ ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have hα_mm : 1 - δ + τ ≤ α := (le_max_right _ _).trans (le_max_right _ _)
  set C0 : ℝ := 200 + 250 + 70 + 780000 * cMM
  refine ⟨C0 * cLog, by positivity, fun n G _ hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set scaleProg : ℕ → GraphProg n (Fin n → Fin n → ℕ∞) := fun D =>
    if D ≤ ⌈(n : ℝ) ^ b⌉₊ then corSparseProg n 1 (2 * D)
    else plusTwoDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))
  have hscale_ok : ∀ j < Nat.log 2 n,
      IsBoundedDegApprox G (2 ^ (j + 1)) (2 * 1)
        ((scaleProg (2 ^ (j + 1))).eval (graphOracle G)) := by
    intro j hj
    set D := 2 ^ (j + 1)
    have hD2 : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hDn : D ≤ n := by
      have hpow : 2 ^ (j + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hpow.trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only [scaleProg]
    split_ifs with hDle
    · intro u v
      have hcs := (cor_sparse (k := 1) G hn (by omega : 1 ≤ 2 * D)).1 u v
      have hsub : distMaxDegLe G (2 * D) u v ≤ distDegRange G D u v :=
        le_iInf fun p => le_iInf fun hp => distMaxDegLe_le_of_walk p hp.2
      exact ⟨hcs.1, hcs.2.trans (add_le_add hsub le_rfl)⟩
    · set d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
      have hd1 : 1 ≤ d := le_min (le_max_left _ _) (by omega)
      have hdD : d < D := lt_of_le_of_lt (min_le_right _ _) (by omega)
      simpa using (lem_new G hn hd1 hdD hDn).1
  have hcomb := dyadicCombineProg_spec (k := 1) G hn scaleProg hscale_ok
  refine ⟨by simpa [warmupPlusTwoProg] using hcomb.1, ?_⟩
  set lg : ℝ := ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
  have hlg1 : 1 ≤ lg := by
    dsimp only [lg]
    exact_mod_cast Nat.succ_pos (Nat.log 2 (n + 2))
  have hscale_cost : ∀ j < Nat.log 2 n,
      (((scaleProg (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        (250 + 70 + 780000 * cMM) * lg ^ 2 * (n : ℝ) ^ α := by
    intro j hj
    set D := 2 ^ (j + 1)
    have hD2 : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hDn : D ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only [scaleProg]
    split_ifs with hDle
    · have hcs := (cor_sparse (k := 1) G hn (by omega : 1 ≤ 2 * D)).2
      have hDR : (D : ℝ) ≤ 2 * (n : ℝ) ^ b := by
        have h1 : (D : ℝ) ≤ (⌈(n : ℝ) ^ b⌉₊ : ℝ) := by exact_mod_cast hDle
        have h2 : (⌈(n : ℝ) ^ b⌉₊ : ℝ) < (n : ℝ) ^ b + 1 := Nat.ceil_lt_add_one (by positivity)
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ b := Real.one_le_rpow hn1 (by linarith)
        linarith
      have h2D_pow : ((2 * D : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ (b / 2) := by
        have h4 : ((2 * D : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ b := by push_cast; linarith
        have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
          ← Real.rpow_mul hn0.le] at hpow
        have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hexp : b * (1 / 2 : ℝ) = b / 2 := by ring
        have hhalf : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
        rw [hsqrt4, hexp] at hpow
        rw [hhalf]
        exact hpow
      have hprod : (n : ℝ) ^ 2 * (n : ℝ) ^ (b / 2) ≤ (n : ℝ) ^ α := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hα_b)
      have h80 : 40 * ((1 + 1 : ℕ) : ℝ) = 80 := by norm_num
      have hlg_eq : (Nat.log 2 (n + 2) + 1 : ℝ) = lg := by push_cast [lg]; rfl
      rw [h80, hlg_eq] at hcs
      have hstep : 80 * lg ^ 2 * (n : ℝ) ^ 2 * ((2 * D : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤
          160 * lg ^ 2 * (n : ℝ) ^ α := by
        calc 80 * lg ^ 2 * (n : ℝ) ^ 2 * ((2 * D : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ))
            ≤ 80 * lg ^ 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ (b / 2)) :=
              mul_le_mul_of_nonneg_left h2D_pow (by positivity)
          _ = 160 * lg ^ 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (b / 2)) := by ring
          _ ≤ 160 * lg ^ 2 * (n : ℝ) ^ α :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      have hcoeff : (160 : ℝ) ≤ 250 + 70 + 780000 * cMM := by linarith
      exact hcs.trans (hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)))
    · have hDgt : ⌈(n : ℝ) ^ b⌉₊ < D := Nat.lt_of_not_le hDle
      have hnδ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ0.le
      have hfl_ge1 : 1 ≤ ⌊(n : ℝ) ^ δ⌋₊ := Nat.le_floor (by simpa using hnδ_ge1)
      have hfl_lt_D : ⌊(n : ℝ) ^ δ⌋₊ ≤ D - 1 := by
        have h1 : (⌊(n : ℝ) ^ δ⌋₊ : ℝ) ≤ (n : ℝ) ^ δ := Nat.floor_le (by positivity)
        have h2 : (n : ℝ) ^ δ ≤ (n : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hn1 hδb.le
        have h3 : (n : ℝ) ^ b ≤ (⌈(n : ℝ) ^ b⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : ⌊(n : ℝ) ^ δ⌋₊ ≤ ⌈(n : ℝ) ^ b⌉₊ := by exact_mod_cast h1.trans (h2.trans h3)
        omega
      set d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
      have hd_eq : d = ⌊(n : ℝ) ^ δ⌋₊ := by
        dsimp only [d]; rw [max_eq_right hfl_ge1, min_eq_left hfl_lt_D]
      have hd1 : 1 ≤ d := by rw [hd_eq]; exact hfl_ge1
      have hdD : d < D := by omega
      have hln := (lem_new G hn hd1 hdD hDn).2
      have hd_leR : (d : ℝ) ≤ (n : ℝ) ^ δ := by rw [hd_eq]; exact Nat.floor_le (by positivity)
      have hd_geR : (n : ℝ) ^ δ / 2 ≤ (d : ℝ) := by
        have hlt : (n : ℝ) ^ δ < (d : ℝ) + 1 := by rw [hd_eq]; exact Nat.lt_floor_add_one _
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      have hD_geR : (n : ℝ) ^ b ≤ (D : ℝ) :=
        (Nat.le_ceil ((n : ℝ) ^ b)).trans (by exact_mod_cast hDgt.le)
      have hs0_le : (n + D - 1) / D ≤ 2 * ⌈(n : ℝ) ^ (1 - b)⌉₊ := by
        have hdiv : (n : ℝ) / D ≤ (n : ℝ) ^ (1 - b) := by
          rw [Real.rpow_sub hn0, Real.rpow_one]
          exact div_le_div_of_nonneg_left hn0.le (by positivity) hD_geR
        have hnat_div : (n + D - 1) / D ≤ ⌈(n : ℝ) ^ (1 - b)⌉₊ + 1 := by
          have hmul : ((n + D - 1) / D) * D ≤ n + D - 1 := Nat.div_mul_le_self _ _
          have hR : (((n + D - 1) / D : ℕ) : ℝ) ≤ (n : ℝ) / D + 1 := by
            have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
            have : (((n + D - 1) / D : ℕ) : ℝ) * D ≤ n + D := by
              have : ((n + D - 1) / D) * D ≤ n + D := by omega
              exact_mod_cast this
            have hdiv2 : (((n + D - 1) / D : ℕ) : ℝ) ≤ ((n : ℝ) + D) / D :=
              (le_div_iff₀ hD0).mpr this
            have heq : ((n : ℝ) + D) / D = (n : ℝ) / D + 1 := by field_simp
            linarith
          have hceil := Nat.le_ceil ((n : ℝ) ^ (1 - b))
          have hR2 : (((n + D - 1) / D : ℕ) : ℝ) ≤ ((⌈(n : ℝ) ^ (1 - b)⌉₊ + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR2
        have hceil1 : 1 ≤ ⌈(n : ℝ) ^ (1 - b)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        omega
      have hd_le_ceil : d ≤ ⌈(n : ℝ) ^ δ⌉₊ := by
        exact_mod_cast hd_leR.trans (Nat.le_ceil _)
      have hn_eq_ceil : n = ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ := by simp [Real.rpow_one]
      have hMM_le : (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ) ≤
          15 * cMM * (n : ℝ) ^ τ := by
        have h1 : rectMatMulSize ℂ n ((n + D - 1) / D) d ≤
            rectMatMulSize ℂ (1 * ⌈(n : ℝ) ^ (1 : ℝ)⌉₊) (2 * ⌈(n : ℝ) ^ (1 - b)⌉₊)
              (1 * ⌈(n : ℝ) ^ δ⌉₊) + 1 := by
          rw [one_mul, one_mul, ← hn_eq_ceil]
          exact rectMatMulSize_mono le_rfl hs0_le hd_le_ceil
        have hceil_1b : 1 ≤ ⌈(n : ℝ) ^ (1 - b)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have hceil_δ : 1 ≤ ⌈(n : ℝ) ^ δ⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have htile := rectMatMulSize_tiling_mul (p₁ := 1) (p₂ := 2) (p₃ := 1)
          le_rfl (by norm_num) le_rfl (hn_eq_ceil ▸ hn) hceil_1b hceil_δ
        have hR1 : 1 ≤ rectMatMulSize ℂ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ ⌈(n : ℝ) ^ (1 - b)⌉₊
            ⌈(n : ℝ) ^ δ⌉₊ := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) (hn_eq_ceil ▸ hn) hceil_1b hceil_δ
          have hpos : 1 ≤ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ * ⌈(n : ℝ) ^ (1 - b)⌉₊ :=
            Nat.mul_pos (hn_eq_ceil ▸ hn) hceil_1b
          omega
        have hnat : rectMatMulSize ℂ n ((n + D - 1) / D) d ≤
            15 * rectMatMulSize ℂ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ ⌈(n : ℝ) ^ (1 - b)⌉₊ ⌈(n : ℝ) ^ δ⌉₊ := by
          have hc := h1.trans (Nat.add_le_add_right htile 1)
          have h14 : 7 * 1 * 2 * 1 = 14 := by norm_num
          rw [h14] at hc
          omega
        have hR : (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ) ≤
            15 * (rectMatMulSize ℂ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ ⌈(n : ℝ) ^ (1 - b)⌉₊
              ⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by exact_mod_cast hnat
        have hτ_le : (n : ℝ) ^ τ' ≤ (n : ℝ) ^ τ :=
          Real.rpow_le_rpow_of_exponent_le hn1 hτ'_lt.le
        calc (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ)
            ≤ 15 * (cMM * (n : ℝ) ^ τ') :=
              hR.trans (mul_le_mul_of_nonneg_left (hMM n hn) (by norm_num))
          _ ≤ 15 * (cMM * (n : ℝ) ^ τ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_le hcMM.le) (by norm_num)
          _ = 15 * cMM * (n : ℝ) ^ τ := by ring
      have hnd_le : ((n / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ) := by
        have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          rw [le_div_iff₀ hd0]
          exact_mod_cast Nat.div_mul_le_self n d
        have h1 : (n : ℝ) / d ≤ (n : ℝ) / ((n : ℝ) ^ δ / 2) :=
          div_le_div_of_nonneg_left hn0.le (by positivity) hd_geR
        have h2 : (n : ℝ) / ((n : ℝ) ^ δ / 2) = 2 * (n : ℝ) ^ (1 - δ) := by
          rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
        linarith
      have hterm1 : 70 * (n : ℝ) * (n : ℝ) * (d : ℝ) * lg ^ 2 ≤ 70 * lg ^ 2 * (n : ℝ) ^ α := by
        have hpow : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ δ ≤ (n : ℝ) ^ α := by
          have heq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [heq, ← Real.rpow_add hn0]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hα_δ
        calc 70 * (n : ℝ) * (n : ℝ) * (d : ℝ) * lg ^ 2
            ≤ 70 * (n : ℝ) * (n : ℝ) * (n : ℝ) ^ δ * lg ^ 2 := by gcongr
          _ = 70 * lg ^ 2 * ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ δ) := by ring
          _ ≤ 70 * lg ^ 2 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)
      have hterm2 : 26000 * ((n / d : ℕ) : ℝ) * lg *
          (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ) ≤
          780000 * cMM * lg ^ 2 * (n : ℝ) ^ α := by
        have hlg_sq : lg ≤ lg ^ 2 := by nlinarith only [hlg1]
        have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ τ ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_add hn0]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hα_mm
        calc 26000 * ((n / d : ℕ) : ℝ) * lg *
              (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ)
            ≤ 26000 * (2 * (n : ℝ) ^ (1 - δ)) * lg ^ 2 * (15 * cMM * (n : ℝ) ^ τ) := by
              gcongr
          _ = 780000 * cMM * lg ^ 2 * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ τ) := by ring
          _ ≤ 780000 * cMM * lg ^ 2 * (n : ℝ) ^ α :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      have hlnR : (((plusTwoDegProg n D d).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          70 * (n : ℝ) * (n : ℝ) * (d : ℝ) * lg ^ 2 +
          26000 * ((n / d : ℕ) : ℝ) * lg *
            (rectMatMulSize ℂ n ((n + D - 1) / D) d : ℝ) := by
        dsimp only [lg]
        exact_mod_cast hln
      have hnn250 : (0 : ℝ) ≤ 250 * lg ^ 2 * (n : ℝ) ^ α := by positivity
      linarith
  -- Combine all dyadic scales via `hcomb.2`
  have hcost_comb : (((warmupPlusTwoProg b δ n).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) =
      (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) +
      (((List.range (Nat.log 2 n)).map fun j =>
        (scaleProg (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum : ℕ) +
      ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) := by
    have h := hcomb.2
    dsimp only [warmupPlusTwoProg]
    rw [h]
    push_cast
    ring
  rw [hcost_comb]
  have hn2_le_α : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ α := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hα_ge2)
  have hcor0 : (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      160 * lg ^ 3 * (n : ℝ) ^ α := by
    have hcs := (cor_sparse (k := 1) G hn (by norm_num : 1 ≤ 2)).2
    have h2pow : ((2 : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ 2 := by
      have : ((2 : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ ((2 : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have h80 : 40 * ((1 + 1 : ℕ) : ℝ) = 80 := by norm_num
    have hlg_eq : (Nat.log 2 (n + 2) + 1 : ℝ) = lg := by push_cast [lg]; rfl
    rw [h80, hlg_eq] at hcs
    have hlg3 : lg ^ 2 ≤ lg ^ 3 := by nlinarith only [hlg1]
    calc (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
        ≤ 80 * lg ^ 2 * (n : ℝ) ^ 2 * 2 :=
          hcs.trans (mul_le_mul_of_nonneg_left h2pow (by positivity))
      _ = 160 * lg ^ 2 * (n : ℝ) ^ 2 := by ring
      _ ≤ 160 * lg ^ 3 * (n : ℝ) ^ α := by gcongr
  have hsum_scales : ((((List.range (Nat.log 2 n)).map fun j =>
      (scaleProg (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum : ℕ) : ℝ) ≤
      (250 + 70 + 780000 * cMM) * lg ^ 3 * (n : ℝ) ^ α := by
    have hle_list : ∀ (l : List ℕ), (∀ j ∈ l, j < Nat.log 2 n) →
        (((l.map fun j => (scaleProg (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum :
          ℕ) : ℝ) ≤ (l.length : ℝ) * ((250 + 70 + 780000 * cMM) * lg ^ 2 * (n : ℝ) ^ α) := by
      intro l hl
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hj := hscale_cost j (hl j List.mem_cons_self)
        have hjs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        linarith
    have h1 := hle_list (List.range (Nat.log 2 n)) fun j hj => List.mem_range.mp hj
    rw [List.length_range] at h1
    have hlog_le : (Nat.log 2 n : ℝ) ≤ lg := by
      dsimp only [lg]
      have : Nat.log 2 n ≤ Nat.log 2 (n + 2) + 1 :=
        (Nat.log_mono_right (by omega)).trans (Nat.le_succ _)
      exact_mod_cast this
    calc _ ≤ (Nat.log 2 n : ℝ) * ((250 + 70 + 780000 * cMM) * lg ^ 2 * (n : ℝ) ^ α) := h1
      _ ≤ lg * ((250 + 70 + 780000 * cMM) * lg ^ 2 * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (250 + 70 + 780000 * cMM) * lg ^ 3 * (n : ℝ) ^ α := by ring
  have hover : ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) ≤ 40 * lg ^ 3 * (n : ℝ) ^ α := by
    have hlog_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ lg := by
      dsimp only [lg]
      have : Nat.log 2 n + 1 ≤ Nat.log 2 (n + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      exact_mod_cast this
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
    have hlg3 : lg ≤ lg ^ 3 := by simpa using pow_le_pow_right₀ hlg1 (by norm_num : 1 ≤ 3)
    have hlg3_1 : (1 : ℝ) ≤ lg ^ 3 := one_le_pow₀ hlg1
    push_cast
    have hmul : (n : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ 2 * lg := by
      have h' : (Nat.log 2 n : ℝ) + 1 ≤ lg := by push_cast at hlog_le; exact hlog_le
      calc (n : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1)
          = (n : ℝ) ^ 2 * ((Nat.log 2 n : ℝ) + 1) := by ring
        _ ≤ (n : ℝ) ^ 2 * lg := mul_le_mul_of_nonneg_left h' (by positivity)
    have hstep1 : (n : ℝ) ^ 2 * lg ≤ lg ^ 3 * (n : ℝ) ^ α := by
      calc (n : ℝ) ^ 2 * lg ≤ (n : ℝ) ^ α * lg ^ 3 := by gcongr
        _ = lg ^ 3 * (n : ℝ) ^ α := mul_comm _ _
    have hstep2 : (1 : ℝ) ≤ lg ^ 3 * (n : ℝ) ^ α := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ α := h1n.trans hn2_le_α
      nlinarith only [hlg3_1, this]
    linarith
  have htot : 160 * lg ^ 3 * (n : ℝ) ^ α + (250 + 70 + 780000 * cMM) * lg ^ 3 * (n : ℝ) ^ α +
      40 * lg ^ 3 * (n : ℝ) ^ α = C0 * lg ^ 3 * (n : ℝ) ^ α := by
    dsimp only [C0]; ring
  have habsorb : C0 * lg ^ 3 * (n : ℝ) ^ α ≤ C0 * cLog * (n : ℝ) ^ (α + ε) := by
    have hL := hLog n hn
    calc C0 * lg ^ 3 * (n : ℝ) ^ α
        ≤ C0 * (cLog * (n : ℝ) ^ ε) * (n : ℝ) ^ α := by gcongr
      _ = C0 * cLog * ((n : ℝ) ^ α * (n : ℝ) ^ ε) := by ring
      _ = C0 * cLog * (n : ℝ) ^ (α + ε) := by rw [← Real.rpow_add hn0]
  linarith

/-- **Corollary 3.2 (square matrix multiplication form)** (`cor:warmup`, `main.tex:427`):
using any admissible square matrix multiplication exponent `ω ∈ (ω(ℂ), 3]`, deterministic
$+2$-approximate APSP runs in time $O(n^{2 + \frac{1}{6 - \omega} + \varepsilon})$ for every
$\varepsilon > 0$. -/
theorem cor_warmup_square_omega {ω ε : ℝ}
    (hω : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ < ω) (hω3 : ω ≤ 3)
    (hε : 0 < ε) :
    ∃ (prog : ∀ n : ℕ, GraphProg n (Fin n → Fin n → ℕ∞)) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
        IsAdditiveApprox G 2 ((prog n).eval (graphOracle G)) ∧
        (((prog n).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ (2 + 1 / (6 - ω) + ε) := by
  have hω2 : 2 ≤ Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ := by
    have h1 := left_add_le_rectOmega (K := ℂ) (γ₁ := 1) (γ₂ := 1) (γ₃ := 1)
      (by norm_num) (by norm_num) (by norm_num)
    rw [rectOmega_one_one_one] at h1
    linarith
  have hω_gt2 : 2 < ω := lt_of_le_of_lt hω2 hω
  set ω' := (Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ + ω) / 2
  have hω'_gt : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ < ω' := by
    dsimp only [ω']; linarith
  have hω'_lt : ω' < ω := by dsimp only [ω']; linarith
  set b : ℝ := 2 / (6 - ω)
  set δ : ℝ := 1 / (6 - ω)
  have h6ω : 0 < 6 - ω := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδb : δ < b := by
    dsimp only [δ, b]; rw [div_lt_div_iff_of_pos_right h6ω]; norm_num
  have hb1 : b ≤ 1 := by
    dsimp only [b]; rw [div_le_one h6ω]; linarith
  have hδ_le_1mb : δ ≤ 1 - b := by
    dsimp only [δ, b]
    rw [show (1 : ℝ) - 2 / (6 - ω) = (4 - ω) / (6 - ω) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) h6ω.le
  have hrect_le : rectOmega ℂ 1 (1 - b) δ ≤ 2 - b + (ω' - 2) * δ := by
    have htile := rectOmega_add_le_tiling (K := ℂ) (a₁ := δ) (a₂ := δ) (a₃ := δ)
      (δ₁ := 1 - δ) (δ₂ := 1 - b - δ) (δ₃ := 0)
      hδ0.le hδ0.le hδ0.le (by linarith) (by linarith) le_rfl
    have heq1 : δ + (1 - δ) = 1 := by ring
    have heq2 : δ + (1 - b - δ) = 1 - b := by ring
    have heq3 : δ + 0 = δ := by ring
    rw [heq1, heq2, heq3] at htile
    have hsm : rectOmega ℂ δ δ δ ≤ ω' * δ := by
      have hsq := exists_rectMatMulSize_le_square_omega (F := ℂ) hω'_gt
      obtain ⟨c, hc, hC⟩ := hsq
      refine rectOmega_le_of_admissible fun ε' hε' => ?_
      refine ⟨c * 2 ^ ω', by positivity, fun n hn => ?_⟩
      have h1 := hC ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ δ⌉₊
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
      simp only [min_self] at h1
      have hceil_pos : (0 : ℝ) < (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by
        exact_mod_cast Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) ^ δ)
      have hdiv1 : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) * (⌈(n : ℝ) ^ δ⌉₊ : ℝ) * (⌈(n : ℝ) ^ δ⌉₊ : ℝ) /
          (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ^ 3 = 1 := by field_simp
      rw [hdiv1, mul_one] at h1
      have hceil_le : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ δ := by
        have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ δ)
        have hge : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ0.le
        linarith
      have hω'0 : 0 ≤ ω' := by linarith
      have hpow : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ^ ω' ≤ 2 ^ ω' * (n : ℝ) ^ (ω' * δ) := by
        calc (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ^ ω'
            ≤ (2 * (n : ℝ) ^ δ) ^ ω' := Real.rpow_le_rpow hceil_pos.le hceil_le hω'0
          _ = 2 ^ ω' * ((n : ℝ) ^ δ) ^ ω' := Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 ^ ω' * (n : ℝ) ^ (ω' * δ) := by
              rw [← Real.rpow_mul (by positivity), mul_comm δ ω']
      have hpow2 : (n : ℝ) ^ (ω' * δ) ≤ (n : ℝ) ^ (ω' * δ + ε') :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      calc (rectMatMulSize ℂ ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ δ⌉₊ : ℝ)
          ≤ c * (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ^ ω' := h1
        _ ≤ c * (2 ^ ω' * (n : ℝ) ^ (ω' * δ)) := mul_le_mul_of_nonneg_left hpow hc.le
        _ ≤ c * (2 ^ ω' * (n : ℝ) ^ (ω' * δ + ε')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hc.le
        _ = c * 2 ^ ω' * (n : ℝ) ^ (ω' * δ + ε') := by ring
    linarith
  set τ : ℝ := 2 - b + (ω - 2) * δ
  have hτ_lt : rectOmega ℂ 1 (1 - b) δ < τ := by
    have : (ω' - 2) * δ < (ω - 2) * δ := mul_lt_mul_of_pos_right (by linarith) hδ0
    linarith
  obtain ⟨C, hC, hspec⟩ := cor_warmup_general hδ0 hδb hb1 hτ_lt hε
  have hmax_eq : max (2 + b / 2) (max (2 + δ) (1 - δ + τ)) = 2 + 1 / (6 - ω) := by
    have h1 : 2 + b / 2 = 2 + 1 / (6 - ω) := by dsimp only [b]; ring
    have h2 : 2 + δ = 2 + 1 / (6 - ω) := rfl
    have h3 : 1 - δ + τ = 2 + 1 / (6 - ω) := by
      dsimp only [τ, b, δ]; field_simp; ring
    rw [h1, h2, h3, max_self, max_self]
  refine ⟨warmupPlusTwoProg b δ, C, hC, fun n G _ hn => ?_⟩
  rw [← hmax_eq]
  exact hspec n G hn

/-- **Corollary 3.2** (`cor:warmup`, `main.tex:415-418`):
unconditional deterministic $+2$-approximate APSP in $O(n^{2.2548})$ time (under standard Lean
axioms, via our verified Coppersmith–Winograd bound `rectOmega_warmup_lt`). -/
theorem cor_warmup :
    ∃ (prog : ∀ n : ℕ, GraphProg n (Fin n → Fin n → ℕ∞)) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
        IsAdditiveApprox G 2 ((prog n).eval (graphOracle G)) ∧
        (((prog n).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ (22548 / 10000 : ℝ) := by
  have hrect : rectOmega ℂ 1 (1 - 509 / 1000) (2545 / 10000) < (1509 / 1000 : ℝ) := by
    convert rectOmega_warmup_lt using 1
    norm_num
  obtain ⟨C, hC, hspec⟩ := cor_warmup_general (b := 509 / 1000) (δ := 2545 / 10000)
    (τ := 1509 / 1000) (ε := 3 / 10000) (by norm_num) (by norm_num) (by norm_num) hrect
    (by norm_num)
  refine ⟨warmupPlusTwoProg (509 / 1000) (2545 / 10000), C, hC, fun n G _ hn => ?_⟩
  have h := hspec n G hn
  have hexp : max (2 + (509 / 1000 : ℝ) / 2)
      (max (2 + 2545 / 10000) (1 - 2545 / 10000 + 1509 / 1000)) + 3 / 10000 =
      (22548 / 10000 : ℝ) := by norm_num
  rw [hexp] at h
  exact h

end WarmupPlusTwo

end Papers.arxiv_2511_04775
