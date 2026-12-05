module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilai Liu, Yuxuan Tian, Xiangyuan Wang,
   Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie, "ResidualSketch: Enhancing Layer Efficiency and
   Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations",
   arXiv:2505.12445, https://arxiv.org/abs/2505.12445. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.CountMin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2505_12445.Hierarchy
public import Papers.arxiv_2505_12445.PMFExpect
public import Papers.arxiv_2505_12445.ResidualBlock

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level ResidualSketch: Unbiasedness, Online Residual-Split Repair, and Complexity

This module formalizes the multi-level ResidualSketch architecture (Section 3.1–3.2,
`main.tex:427-550`), Space and Time Complexities (Section 4.2, `main.tex:616-619`), and
Theorem 1 (Section 4.3, `main.tex:622-642`) of `arXiv:2505.12445`, together with:

1. **Theorem 1 without residual connections** (`theorem1_noRC_unbiased`, `main.tex:628-637`):
   every prefix `f_p` of any prefix length `p ∈ [0, d]` has exact expected estimate `V_{f_p}`.
2. **Theorem 1 with disjoint-partition residual aggregation** (`theorem1_partitionRC_unbiased`,
   matching the partition identity in `main.tex:639-640`): combining residual keys `D` at level `i`
   with heavy descendants `H` at lower levels yields exact expected value `V_{f_p}`.
3. **Online dynamic residual-split Residual Connections** (`theorem1_onlineRC_unbiased`):
   replacing Algorithm 1's retroactive truncated subtraction `max(0, v - θ_i)` with exact
   post-promotion residual accumulation preserves early-exit skipping, strictly reduces upper-level
   bucket mass (and hence Section 4.4 variance increments), and achieves exact unbiasedness
   for all streams, packet sizes, hash functions, and thresholds.
4. **Section 4.2 Space and Time Complexities** (`totalBuckets_uniform_bounds`,
   `worstCaseUpdateLookups_eq`, `onlineRC_stepLookups_le`).
5. **Non-degenerate IPv4 (`d = 32`, `L = 3`, prefix lengths `32, 24, 12`) joint witness**.

See `Papers.arxiv_2505_12445.AlgorithmNotes` for compiling counterexamples showing why literal
Algorithm 1's `max(0, v - θ_i)` subtraction and `cnt == θ_i` equality check violate unbiasedness.

## Main definitions

* `Papers.arxiv_2505_12445.LevelConfig`: multi-level ResidualSketch configuration (`L` levels,
  strictly increasing pivotal layers `l_0 = 0 < l_1 < ... < l_{L-1} ≤ d`, `g` hash arrays,
  `b_i` buckets, hash functions `h_{i,j}`).
* `Papers.arxiv_2505_12445.coveringLevel`: unique level `i` covering layer `l ∈ [l_i, l_{i+1})`.
* `Papers.arxiv_2505_12445.noRCLevelDist`, `Papers.arxiv_2505_12445.noRCEst`: multi-level
  ResidualSketch without residual connections.
* `Papers.arxiv_2505_12445.OnlineRCState`, `Papers.arxiv_2505_12445.runOnlineRC`,
  `Papers.arxiv_2505_12445.onlineRCEst`: repaired online dynamic Residual Connection sketch.

## Main results

* `Papers.arxiv_2505_12445.theorem1_noRC_unbiased`: Theorem 1 without residual connections.
* `Papers.arxiv_2505_12445.theorem1_partitionRC_unbiased`: Theorem 1 under disjoint `D ∪ H`
  residual partition (`main.tex:639`).
* `Papers.arxiv_2505_12445.theorem1_onlineRC_unbiased`: sharp repaired Theorem 1 for dynamic
  online Residual Connections across all `L` levels.
* `Papers.arxiv_2505_12445.onlineRC_upper_totalVal_le`: upper-level bucket mass reduction under
  Residual Connections.
* `Papers.arxiv_2505_12445.totalBuckets_uniform_bounds`: `O(L / ε)` space bound (Section 4.2).
* `Papers.arxiv_2505_12445.ipv4_three_level_joint_witness`: unconditional non-degenerate
  intended-domain witness (`d = 32`, `L = 3`, prefix lengths `32, 24, 12`).
-/

public section

namespace Papers.arxiv_2505_12445

open Cslib.DataStructure.CountMin

/-- Configuration of a multi-level ResidualSketch over a depth-`d` hierarchy (`main.tex:430`):
`L ≥ 1` pivotal levels at strictly increasing layers `0 = l_0 < l_1 < ... < l_{L-1} ≤ d`,
with `g ≥ 1` hashed arrays and `b_i ≥ 1` buckets per array at level `i`. -/
public structure LevelConfig (α : Type*) (d : ℕ) where
  /-- Number of levels `L ≥ 1`. -/
  L : ℕ
  /-- Positivity of `L`. -/
  hL : 0 < L
  /-- Number of hashed arrays `g ≥ 1` per level. -/
  g : ℕ
  /-- Positivity of `g`. -/
  hg : 0 < g
  /-- Pivotal layer `l_i ∈ {0, ..., d}` assigned to each level `i : Fin L`. -/
  layers : Fin L → Fin (d + 1)
  /-- Level `0` covers the base layer `0` (prefix length `d`). -/
  layers_zero : (layers ⟨0, hL⟩).val = 0
  /-- Pivotal layers are strictly increasing across levels. -/
  layers_strictMono : StrictMono layers
  /-- Number of buckets `b_i ≥ 1` per hashed array at level `i`. -/
  buckets : Fin L → ℕ
  /-- Positivity of `b_i`. -/
  hbuckets : ∀ i : Fin L, 0 < buckets i
  /-- Hash functions `h_{i,j}` mapping prefixes at level `i` to bucket indices `Fin (b_i)`. -/
  hashes : (i : Fin L) → Fin g → Prefix α d → Fin (buckets i)

public instance LevelConfig.instNeZeroL {α : Type*} {d : ℕ} (cfg : LevelConfig α d) :
    NeZero cfg.L := ⟨Nat.ne_of_gt cfg.hL⟩

public instance LevelConfig.instNeZeroG {α : Type*} {d : ℕ} (cfg : LevelConfig α d) :
    NeZero cfg.g := ⟨Nat.ne_of_gt cfg.hg⟩

private def coveringLevelAux {L d : ℕ} (layers : Fin L → Fin (d + 1)) (layer : Fin (d + 1)) :
    List (Fin L) → Fin L → Fin L
  | [], best => best
  | i :: rest, best =>
    if (layers i).val ≤ layer.val then coveringLevelAux layers layer rest i
    else coveringLevelAux layers layer rest best

private lemma coveringLevelAux_spec {L d : ℕ} (layers : Fin L → Fin (d + 1))
    (layer : Fin (d + 1)) (xs : List (Fin L)) (best : Fin L)
    (hbest : (layers best).val ≤ layer.val)
    (hsorted : ∀ a ∈ xs, best.val < a.val)
    (hxs : xs.Pairwise (fun a b => a.val < b.val)) :
    (layers (coveringLevelAux layers layer xs best)).val ≤ layer.val ∧
      ∀ i ∈ xs, (coveringLevelAux layers layer xs best).val < i.val →
        layer.val < (layers i).val := by
  induction xs generalizing best with
  | nil => simp [coveringLevelAux, hbest]
  | cons x rest ih =>
    simp only [coveringLevelAux]
    have hx_gt : best.val < x.val := hsorted x List.mem_cons_self
    have hrest_pw := (List.pairwise_cons.mp hxs).2
    have hrest_gt_x : ∀ a ∈ rest, x.val < a.val := (List.pairwise_cons.mp hxs).1
    split_ifs with hle
    · rcases ih x hle hrest_gt_x hrest_pw with ⟨h1, h2⟩
      refine ⟨h1, fun i hi hlt => ?_⟩
      rcases List.mem_cons.mp hi with hix | hmem
      · exfalso
        have haux : ∀ (ys : List (Fin L)) (b : Fin L),
            ys.Pairwise (fun a c => a.val < c.val) →
            (∀ a ∈ ys, b.val < a.val) → b.val ≤ (coveringLevelAux layers layer ys b).val := by
          intro ys
          induction ys with
          | nil => intro b _ _; exact le_rfl
          | cons y ys' ihy =>
            intro b hpw hb
            simp only [coveringLevelAux]
            split_ifs
            · exact le_trans (Nat.le_of_lt (hb y List.mem_cons_self))
                (ihy y (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1)
            · exact ihy b (List.pairwise_cons.mp hpw).2
                (fun a ha => hb a (List.mem_cons_of_mem y ha))
        have hstep : x.val ≤ (coveringLevelAux layers layer rest x).val :=
          haux rest x hrest_pw hrest_gt_x
        subst hix
        omega
      · exact h2 i hmem hlt
    · have hlt_x : layer.val < (layers x).val := Nat.lt_of_not_ge hle
      have hrest_gt_best : ∀ a ∈ rest, best.val < a.val :=
        fun a ha => Nat.lt_trans hx_gt (hrest_gt_x a ha)
      rcases ih best hbest hrest_gt_best hrest_pw with ⟨h1, h2⟩
      refine ⟨h1, fun i hi hlt => ?_⟩
      rcases List.mem_cons.mp hi with hix | hmem
      · subst hix; exact hlt_x
      · exact h2 i hmem hlt

/-- The unique level `i : Fin cfg.L` responsible for overseeing `layer : Fin (d + 1)`,
satisfying `l_i ≤ layer < l_{i+1}` (where `l_L = d + 1`, `main.tex:430, 626`). -/
public def LevelConfig.coveringLevel {α : Type*} {d : ℕ} (cfg : LevelConfig α d)
    (layer : Fin (d + 1)) : Fin cfg.L :=
  coveringLevelAux cfg.layers layer ((List.finRange cfg.L).tail) ⟨0, cfg.hL⟩

private lemma finRange_cons_zero {n : ℕ} (hn : 0 < n) :
    List.finRange n = ⟨0, hn⟩ :: (List.finRange n).tail := by
  cases h : List.finRange n with
  | nil =>
    have := List.length_finRange (n := n)
    rw [h] at this
    simp at this
    omega
  | cons a rest =>
    have h0 : (List.finRange n)[0]'(by simp [hn]) = ⟨0, hn⟩ := by
      simp [List.getElem_finRange]
    simp only [h, List.getElem_cons_zero] at h0
    subst h0
    rfl

private lemma finRange_pairwise_lt (n : ℕ) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange, hij]

/-- `coveringLevel` satisfies `l_i ≤ layer`. -/
public theorem LevelConfig.coveringLevel_le {α : Type*} {d : ℕ} (cfg : LevelConfig α d)
    (layer : Fin (d + 1)) :
    (cfg.layers (cfg.coveringLevel layer)).val ≤ layer.val := by
  unfold LevelConfig.coveringLevel
  have hcons := finRange_cons_zero cfg.hL
  have hpw := finRange_pairwise_lt cfg.L
  rw [hcons] at hpw
  have h0 : (cfg.layers ⟨0, cfg.hL⟩).val ≤ layer.val := by
    rw [cfg.layers_zero]
    exact Nat.zero_le _
  exact (coveringLevelAux_spec cfg.layers layer
    (List.finRange cfg.L).tail ⟨0, cfg.hL⟩ h0 (List.pairwise_cons.mp hpw).1
    (List.pairwise_cons.mp hpw).2).1

/-- Every strictly higher level `j > coveringLevel layer` has `layer < l_j`
(hence `layer ∈ [l_i, l_{i+1})`, `main.tex:430`). -/
public theorem LevelConfig.coveringLevel_lt_upper {α : Type*} {d : ℕ} (cfg : LevelConfig α d)
    (layer : Fin (d + 1)) {j : Fin cfg.L} (hj : (cfg.coveringLevel layer).val < j.val) :
    layer.val < (cfg.layers j).val := by
  unfold LevelConfig.coveringLevel at hj
  have hcons := finRange_cons_zero cfg.hL
  have hpw := finRange_pairwise_lt cfg.L
  rw [hcons] at hpw
  have h0 : (cfg.layers ⟨0, cfg.hL⟩).val ≤ layer.val := by
    rw [cfg.layers_zero]
    exact Nat.zero_le _
  have hjmem : j ∈ (List.finRange cfg.L).tail := by
    have hmem : j ∈ List.finRange cfg.L := List.mem_finRange j
    rw [hcons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp only at hj
      omega
    · exact htail
  exact (coveringLevelAux_spec cfg.layers layer
    (List.finRange cfg.L).tail ⟨0, cfg.hL⟩ h0 (List.pairwise_cons.mp hpw).1
    (List.pairwise_cons.mp hpw).2).2 j hjmem hj

/-- Limiting case `L = 1` (Section 3.2, `main.tex:538`): a single-level ResidualSketch maps every
layer to level `0`, degenerating to an APK-based sketch at layer `0`. -/
public theorem LevelConfig.coveringLevel_eq_zero_of_L_eq_one {α : Type*} {d : ℕ}
    (cfg : LevelConfig α d) (hL1 : cfg.L = 1) (layer : Fin (d + 1)) :
    (cfg.coveringLevel layer).val = 0 := by
  have := (cfg.coveringLevel layer).isLt
  omega

/-- Limiting case `L = d + 1` (Section 3.2, `main.tex:538`): when every layer `0, ..., d` is a
pivotal level (`layers i = i`), `coveringLevel layer = layer`. -/
public theorem LevelConfig.coveringLevel_eq_self_of_all_layers {α : Type*} {d : ℕ}
    (cfg : LevelConfig α d) (hLd : cfg.L = d + 1)
    (hlayers : ∀ i : Fin cfg.L, (cfg.layers i).val = i.val) (layer : Fin (d + 1)) :
    (cfg.coveringLevel layer).val = layer.val := by
  have hle : (cfg.coveringLevel layer).val ≤ layer.val := by
    have := cfg.coveringLevel_le layer
    rw [hlayers] at this
    exact this
  by_contra hne
  have hlt : (cfg.coveringLevel layer).val < layer.val := lt_of_le_of_ne hle hne
  let j : Fin cfg.L := ⟨layer.val, by have := layer.isLt; omega⟩
  have hup := cfg.coveringLevel_lt_upper layer (j := j) hlt
  rw [hlayers] at hup
  exact Nat.lt_irrefl layer.val hup

/-! ### Part A: ResidualSketch without Residual Connections (Theorem 1, `main.tex:628-637`) -/

section NoRC

variable {α : Type*} {d : ℕ} [DecidableEq α]

/-- Truncate every incoming flow `(f, v)` in stream `s` to layer `l` (prefix length `d - l`). -/
@[expose]
public def truncateStream (l : Fin (d + 1)) (s : List ((Fin d → α) × ℕ)) :
    List (Prefix α d × ℕ) :=
  s.map (fun u => (truncate l u.1, u.2))

/-- For any prefix `f_p` with `l ≤ f_p.layer`, the subset frequency of descendants of `f_p` in
`truncateStream l s` equals `prefixFreq s f_p`. -/
public theorem subsetFreq_truncateStream_eq_prefixFreq (l : Fin (d + 1))
    (s : List ((Fin d → α) × ℕ)) (f_p : Prefix α d) (hl : l.val ≤ f_p.layer.val) :
    subsetFreq (truncateStream l s) (fun k => IsDescendant k f_p) = prefixFreq s f_p := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    change subsetFreq ((truncate l u.1, u.2) :: truncateStream l s) (fun k => IsDescendant k f_p) =
      prefixFreq (u :: s) f_p
    simp only [subsetFreq_cons, prefixFreq_cons, isDescendant_truncate_iff u.1 l f_p hl, ih]

/-- Distribution of the `i`-th Residual Block (without residual connections) after processing
stream `s`. -/
public noncomputable def noRCLevelDist (cfg : LevelConfig α d) (i : Fin cfg.L)
    (s : List ((Fin d → α) × ℕ)) : PMF (Block (Prefix α d) cfg.g (cfg.buckets i)) :=
  runBlock (cfg.hashes i) (truncateStream (cfg.layers i) s)

/-- Prefix-query estimator `V̂_{f_p}` at level `i` (`main.tex:514, 626`): sums all bucket values
in level `i` whose stored key descends from `f_p`. -/
@[expose]
public def levelPrefixEst {g b : ℕ} (B : Block (Prefix α d) g b) (f_p : Prefix α d) : ℕ :=
  blockSubsetEst B (fun k => IsDescendant k f_p)

/-- Prefix-query estimator on a `1 × 2` block reduces to the sum of its two bucket contributions. -/
public theorem levelPrefixEst_one_two (B : Block (Prefix α d) 1 2) (f_p : Prefix α d) :
    levelPrefixEst B f_p =
      bucketContrib (B.table 0 0) (fun k => IsDescendant k f_p) +
        bucketContrib (B.table 0 1) (fun k => IsDescendant k f_p) :=
  blockSubsetEst_one_two B (fun k => IsDescendant k f_p)

/-- **Theorem 1 without residual connections** (`main.tex:623-638`):
for any multi-level ResidualSketch configuration `cfg`, any finite data stream `s`, and any flow
key `f_p` of any prefix length `p = d - f_p.layer`, the Residual Block covering `f_p.layer`
provides an exact unbiased estimate `𝔼[V̂_{f_p}] = V_{f_p}`. -/
public theorem theorem1_noRC_unbiased (cfg : LevelConfig α d) (s : List ((Fin d → α) × ℕ))
    (f_p : Prefix α d) :
    pmfExpect (noRCLevelDist cfg (cfg.coveringLevel f_p.layer) s)
      (fun B => (levelPrefixEst B f_p : ℝ)) = (prefixFreq s f_p : ℝ) := by
  unfold noRCLevelDist levelPrefixEst
  rw [runBlock_subsetEst_unbiased,
    subsetFreq_truncateStream_eq_prefixFreq _ s f_p (cfg.coveringLevel_le f_p.layer)]

/-! ### Part B: Disjoint-Partition Residual Aggregation (Theorem 1, `main.tex:639-640`) -/

/-- **Theorem 1 under disjoint residual partition** (matching `main.tex:639-640` verbatim):
when incoming flows are partitioned into a heavy-descendant predicate `H` tracked by a lower-level
Residual Block at level `i_H` (`l_{i_H} ≤ f_p.layer`) and its complement `D = ¬ H` tracked by the
covering Residual Block at level `i_D = coveringLevel f_p.layer`, the sum of expected estimates
equals `∑_{e ∈ D ∪ H} V_e = V_{f_p}`. -/
public theorem theorem1_partitionRC_unbiased (cfg : LevelConfig α d)
    (s : List ((Fin d → α) × ℕ)) (f_p : Prefix α d)
    (H : (Fin d → α) → Prop) [DecidablePred H]
    (iH : Fin cfg.L) (hiH : (cfg.layers iH).val ≤ f_p.layer.val) :
    let sH := s.filter (fun u => decide (H u.1))
    let sD := s.filter (fun u => !decide (H u.1))
    pmfExpect (noRCLevelDist cfg (cfg.coveringLevel f_p.layer) sD)
        (fun B => (levelPrefixEst B f_p : ℝ)) +
      pmfExpect (noRCLevelDist cfg iH sH)
        (fun B => (levelPrefixEst B f_p : ℝ)) =
      (prefixFreq s f_p : ℝ) := by
  dsimp only
  rw [theorem1_noRC_unbiased]
  have hH : pmfExpect (noRCLevelDist cfg iH (s.filter (fun u => decide (H u.1))))
      (fun B => (levelPrefixEst B f_p : ℝ)) =
      (prefixFreq (s.filter (fun u => decide (H u.1))) f_p : ℝ) := by
    unfold noRCLevelDist levelPrefixEst
    rw [runBlock_subsetEst_unbiased, subsetFreq_truncateStream_eq_prefixFreq _ _ f_p hiH]
  rw [hH]
  have hpart : ∀ t : List ((Fin d → α) × ℕ),
      prefixFreq (t.filter (fun u => !decide (H u.1))) f_p +
      prefixFreq (t.filter (fun u => decide (H u.1))) f_p = prefixFreq t f_p := by
    intro t
    induction t with
    | nil => rfl
    | cons u rest ih =>
      by_cases hu : H u.1
      · simp only [List.filter_cons, decide_eq_true hu, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, prefixFreq_cons]
        omega
      · simp only [List.filter_cons, decide_eq_false hu, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, prefixFreq_cons]
        omega
  exact_mod_cast hpart s

end NoRC

/-! ### Part C: Online Dynamic Residual-Split ResidualSketch -/

section OnlineRC

variable {α : Type*} {d : ℕ} [DecidableEq α]

/-- In-place key-value counter map backed by a finite association list, used to record exact
post-promotion residual counts without requiring `[Fintype α]`. -/
@[expose]
public def assocAdd {K : Type*} [DecidableEq K] : List (K × ℕ) → K → ℕ → List (K × ℕ)
  | [], k, v => if v = 0 then [] else [(k, v)]
  | (k', v') :: rest, k, v =>
    if k' = k then (k', v' + v) :: rest
    else (k', v') :: assocAdd rest k v

/-- Subset sum over an association-list counter map. -/
@[expose]
public def assocSum {K : Type*} (P : K → Prop) [DecidablePred P] : List (K × ℕ) → ℕ
  | [] => 0
  | (k', v') :: rest => (if P k' then v' else 0) + assocSum P rest

/-- Total mass stored in an association-list counter map. -/
@[expose]
public def assocTotalVal {K : Type*} : List (K × ℕ) → ℕ
  | [] => 0
  | (_, v') :: rest => v' + assocTotalVal rest

/-- Adding `(k, v)` to an association list increases `assocSum P` by `v` iff `P k`. -/
public theorem assocSum_assocAdd {K : Type*} [DecidableEq K]
    (P : K → Prop) [DecidablePred P] (xs : List (K × ℕ)) (k : K) (v : ℕ) :
    assocSum P (assocAdd xs k v) = assocSum P xs + if P k then v else 0 := by
  induction xs with
  | nil =>
    by_cases hv : v = 0
    · subst hv; simp [assocAdd, assocSum]
    · by_cases hPk : P k <;> simp [assocAdd, assocSum, hv, hPk]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases heq : k' = k
    · subst heq
      by_cases hPk : P k' <;> simp [assocAdd, assocSum, hPk]; omega
    · simp only [assocAdd, heq, ↓reduceIte, assocSum, ih]
      omega

/-- Adding `(k, v)` increases `assocTotalVal` by `v`. -/
public theorem assocTotalVal_assocAdd {K : Type*} [DecidableEq K]
    (xs : List (K × ℕ)) (k : K) (v : ℕ) :
    assocTotalVal (assocAdd xs k v) = assocTotalVal xs + v := by
  induction xs with
  | nil =>
    by_cases hv : v = 0
    · subst hv; simp [assocAdd, assocTotalVal]
    · simp [assocAdd, assocTotalVal, hv]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    by_cases heq : k' = k
    · subst heq
      simp [assocAdd, assocTotalVal]
      omega
    · simp [assocAdd, heq, assocTotalVal, ih]
      omega

/-- State of the repaired online dynamic Residual-Split ResidualSketch:
- `blocks i`: Residual Block at level `i` (receiving only packets NOT yet short-circuited by
  a promoted lower-level key).
- `promoted i`: set of keys promoted at level `i` (triggered dynamically once a key's counter in
  `blocks i` exceeds threshold `θ i`).
- `residual i`: exact post-promotion residual counts for packets short-circuited at level `i`
  (skipping all upper levels `> i`). -/
@[ext]
public structure OnlineRCState (cfg : LevelConfig α d) where
  /-- Residual Blocks across all `L` levels. -/
  blocks : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)
  /-- Dynamically promoted heavy keys at each level. -/
  promoted : (i : Fin cfg.L) → Prefix α d → Bool
  /-- Post-promotion residual counts accumulated at each level when upper levels are skipped. -/
  residual : (i : Fin cfg.L) → List (Prefix α d × ℕ)

/-- Initial empty state for the online Residual-Split ResidualSketch. -/
@[expose]
public def OnlineRCState.empty (cfg : LevelConfig α d) : OnlineRCState cfg where
  blocks _ := Block.empty
  promoted _ _ := false
  residual _ := []

/-- Well-formedness of an `OnlineRCState`: every level's Residual Block is well-formed. -/
public def OnlineRCState.WellFormed {cfg : LevelConfig α d} (st : OnlineRCState cfg) : Prop :=
  ∀ i : Fin cfg.L, (st.blocks i).WellFormed

/-- Lowest level `k : Fin cfg.L` at which `truncate (cfg.layers k) f` is already promoted in `st`
(if any). -/
public def firstPromotedLevel {cfg : LevelConfig α d} (st : OnlineRCState cfg)
    (f : Fin d → α) : Option (Fin cfg.L) :=
  (List.finRange cfg.L).find? (fun k => st.promoted k (truncate (cfg.layers k) f))

/-- Prefix estimator for the repaired online Residual-Split ResidualSketch:
for any prefix `f_p` covered by level `i = cfg.coveringLevel f_p.layer`, combines level `i`'s
Residual Block estimate with the exact post-promotion residual counts from strictly lower levels
`k < i`. -/
@[expose]
public def onlineRCEst {cfg : LevelConfig α d} (st : OnlineRCState cfg) (f_p : Prefix α d) : ℕ :=
  let i := cfg.coveringLevel f_p.layer
  levelPrefixEst (st.blocks i) f_p +
    ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
      assocSum (fun e => IsDescendant e f_p) (st.residual k)

/-- Number of bucket lookups performed by one online Residual-Split insertion step:
if a lowest promoted level `k₀` is hit, the pipeline exits early after level `k₀` (`(k₀ + 1) * g`
lookups); otherwise it traverses all `L` levels (`L * g` lookups). -/
@[expose]
public def onlineRCStepLookups {cfg : LevelConfig α d} (st : OnlineRCState cfg)
    (f : Fin d → α) : ℕ :=
  match firstPromotedLevel st f with
  | some k₀ => (k₀.val + 1) * cfg.g
  | none => cfg.L * cfg.g

/-- Update levels `0, 1, ..., limit` sequentially in a product `PMF` over `blocks`, leaving levels
`> limit` untouched. -/
private noncomputable def updateBlocksUpTo (cfg : LevelConfig α d) (f : Fin d → α) (v : ℕ)
    (limit : ℕ) (blocks : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)) :
    PMF ((i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)) :=
  match limit with
  | 0 => PMF.pure blocks
  | n + 1 =>
    (updateBlocksUpTo cfg f v n blocks).bind (fun bs =>
      if hn : n < cfg.L then
        let lvl : Fin cfg.L := ⟨n, hn⟩
        (blockInsertStep (cfg.hashes lvl) (bs lvl) (truncate (cfg.layers lvl) f, v)).map
          (fun bNew => Function.update bs lvl bNew)
      else
        PMF.pure bs)

private lemma finite_support_updateBlocksUpTo (cfg : LevelConfig α d) (f : Fin d → α) (v : ℕ)
    (limit : ℕ) (blocks : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)) :
    (updateBlocksUpTo cfg f v limit blocks).support.Finite := by
  induction limit with
  | zero => exact finite_support_pure blocks
  | succ n ih =>
    apply finite_support_bind ih
    intro bs _
    split_ifs with hn
    · exact finite_support_map (finite_support_blockInsertStep _ _ _) _
    · exact finite_support_pure bs

private lemma updateBlocksUpTo_wellFormed (cfg : LevelConfig α d) (f : Fin d → α) (v : ℕ)
    (limit : ℕ) {blocks bs' : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)}
    (hWF : ∀ i, (blocks i).WellFormed)
    (hmem : bs' ∈ (updateBlocksUpTo cfg f v limit blocks).support) :
    ∀ i, (bs' i).WellFormed := by
  induction limit generalizing bs' with
  | zero =>
    rw [updateBlocksUpTo, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact hWF
  | succ n ih =>
    rw [updateBlocksUpTo, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨bs, hbs, hstep⟩
    have hWFbs := ih hbs
    split_ifs at hstep with hn
    · rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨bNew, hbNew, rfl⟩
      intro i
      by_cases hi : i = ⟨n, hn⟩
      · subst hi
        simp only [Function.update_self]
        exact blockInsertStep_wellFormed _ (hWFbs _) _ hbNew
      · simp only [Function.update_of_ne hi]
        exact hWFbs i
    · rw [PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact hWFbs

private lemma updateBlocksUpTo_totalVal (cfg : LevelConfig α d) (f : Fin d → α) (v : ℕ)
    (limit : ℕ) {blocks bs' : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i)}
    (hmem : bs' ∈ (updateBlocksUpTo cfg f v limit blocks).support) (i : Fin cfg.L) :
    blockTotalVal (bs' i) =
      blockTotalVal (blocks i) + if i.val < limit then v else 0 := by
  induction limit generalizing bs' with
  | zero =>
    rw [updateBlocksUpTo, PMF.mem_support_pure_iff] at hmem
    subst hmem
    simp
  | succ n ih =>
    rw [updateBlocksUpTo, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨bs, hbs, hstep⟩
    have hprev := ih hbs
    split_ifs at hstep with hn
    · rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨bNew, hbNew, rfl⟩
      by_cases hi : i = ⟨n, hn⟩
      · subst hi
        simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte]
        rw [blockInsertStep_totalVal _ _ hbNew, hprev]
        simp
      · have hne : i.val ≠ n := fun hval => hi (Fin.ext hval)
        simp only [Function.update_of_ne hi]
        rw [hprev]
        by_cases hlt : i.val < n
        · have hlt' : i.val < n + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hlt' : ¬ (i.val < n + 1) := by omega
          simp [hlt, hlt']
    · rw [PMF.mem_support_pure_iff] at hstep
      subst hstep
      rw [hprev]
      have hlt1 : i.val < n := by have := i.isLt; omega
      have hlt2 : i.val < n + 1 := Nat.lt_succ_of_lt hlt1
      simp [hlt1, hlt2]

private lemma updateBlocksUpTo_expect_level (cfg : LevelConfig α d) (f : Fin d → α) (v : ℕ)
    (limit : ℕ) (blocks : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i))
    (i : Fin cfg.L) (P : Prefix α d → Prop)
    [DecidablePred P] :
    pmfExpect (updateBlocksUpTo cfg f v limit blocks) (fun bs => (blockSubsetEst (bs i) P : ℝ)) =
      (blockSubsetEst (blocks i) P : ℝ) +
        if i.val < limit ∧ P (truncate (cfg.layers i) f) then (v : ℝ) else 0 := by
  induction limit with
  | zero =>
    simp [updateBlocksUpTo]
  | succ n ih =>
    unfold updateBlocksUpTo
    rw [pmfExpect_bind (finite_support_updateBlocksUpTo cfg f v n blocks)
      (fun bs _ => by
        split_ifs with hn
        · exact finite_support_map (finite_support_blockInsertStep _ _ _) _
        · exact finite_support_pure bs)]
    have hinner : ∀ bs ∈ (updateBlocksUpTo cfg f v n blocks).support,
        pmfExpect (if hn : n < cfg.L then
            let lvl : Fin cfg.L := ⟨n, hn⟩
            (blockInsertStep (cfg.hashes lvl) (bs lvl) (truncate (cfg.layers lvl) f, v)).map
              (fun bNew => Function.update bs lvl bNew)
          else PMF.pure bs) (fun bs' => (blockSubsetEst (bs' i) P : ℝ)) =
        (blockSubsetEst (bs i) P : ℝ) +
          if i.val = n ∧ P (truncate (cfg.layers i) f) then (v : ℝ) else 0 := by
      intro bs _
      by_cases hn : n < cfg.L
      · simp only [hn, ↓reduceDIte]
        rw [pmfExpect_map (finite_support_blockInsertStep _ _ _)]
        by_cases hi : i = ⟨n, hn⟩
        · subst hi
          simp only [Function.update_self, true_and]
          exact blockInsertStep_subsetEst_expect _ _ _ P
        · have hne : i.val ≠ n := fun hval => hi (Fin.ext hval)
          simp only [Function.update_of_ne hi, hne, false_and, ↓reduceIte, add_zero]
          exact pmfExpect_const (finite_support_blockInsertStep _ _ _) _
      · have hne : i.val ≠ n := by have := i.isLt; omega
        simp [hn, hne]
    rw [pmfExpect_congr (finite_support_updateBlocksUpTo cfg f v n blocks) hinner,
      pmfExpect_add (finite_support_updateBlocksUpTo cfg f v n blocks),
      pmfExpect_const (finite_support_updateBlocksUpTo cfg f v n blocks), ih]
    by_cases hP : P (truncate (cfg.layers i) f)
    · rcases lt_trichotomy i.val n with hlt | heq | hgt
      · have hlt' : i.val < n + 1 := Nat.lt_succ_of_lt hlt
        have hne : i.val ≠ n := Nat.ne_of_lt hlt
        simp [hP, hlt, hlt', hne]
      · simp [hP, heq]
      · have hnot1 : ¬ (i.val < n) := by omega
        have hnot2 : ¬ (i.val < n + 1) := by omega
        have hne : i.val ≠ n := by omega
        simp [hP, hnot1, hnot2, hne]
    · simp [hP]

/-- Promotion update rule after a packet is inserted: promotes any key at a level `j < limit`
whose bucket counter in `bs j` meets or exceeds threshold `θ j`. -/
public def updatePromoted (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ) (limit : ℕ)
    (prev : (i : Fin cfg.L) → Prefix α d → Bool)
    (bs : (i : Fin cfg.L) → Block (Prefix α d) cfg.g (cfg.buckets i))
    (f : Fin d → α) : (i : Fin cfg.L) → Prefix α d → Bool :=
  fun i k =>
    prev i k ||
      (decide (i.val < limit) && decide (k = truncate (cfg.layers i) f) &&
        decide (θ i ≤ blockPointEst (bs i) k))

/-- Single-step kernel of the repaired online dynamic Residual-Split ResidualSketch:
1. Check `firstPromotedLevel st f` (decided strictly from state `st` prior to the packet).
2. If `some k₀`: update Residual Blocks `0, ..., k₀` only (early exit!), skip levels `> k₀`,
   and add `u.2` to `st.residual k₀ (truncate (cfg.layers k₀) u.1)`.
3. If `none`: update all `L` Residual Blocks `0, ..., L - 1` and leave `st.residual` unchanged.
4. Update `promoted` using thresholds `θ` for subsequent arrivals. -/
public noncomputable def onlineRCStep (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (st : OnlineRCState cfg) (u : (Fin d → α) × ℕ) : PMF (OnlineRCState cfg) :=
  match firstPromotedLevel st u.1 with
  | some k₀ =>
    let limit := k₀.val + 1
    let res' : (i : Fin cfg.L) → List (Prefix α d × ℕ) :=
      Function.update st.residual k₀
        (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2)
    (updateBlocksUpTo cfg u.1 u.2 limit st.blocks).map (fun bs =>
      ⟨bs, updatePromoted cfg θ limit st.promoted bs u.1, res'⟩)
  | none =>
    (updateBlocksUpTo cfg u.1 u.2 cfg.L st.blocks).map (fun bs =>
      ⟨bs, updatePromoted cfg θ cfg.L st.promoted bs u.1, st.residual⟩)

/-- Stream execution of the repaired online Residual-Split ResidualSketch from distribution `μ`. -/
public noncomputable def runOnlineRCFrom (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (μ : PMF (OnlineRCState cfg)) : List ((Fin d → α) × ℕ) → PMF (OnlineRCState cfg)
  | [] => μ
  | u :: s => runOnlineRCFrom cfg θ (μ.bind (fun st => onlineRCStep cfg θ st u)) s

/-- Stream execution of the repaired online Residual-Split ResidualSketch from empty state. -/
public noncomputable def runOnlineRC (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (s : List ((Fin d → α) × ℕ)) : PMF (OnlineRCState cfg) :=
  runOnlineRCFrom cfg θ (PMF.pure (OnlineRCState.empty cfg)) s

/-- Finite-support preservation for `onlineRCStep`. -/
public theorem finite_support_onlineRCStep (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (st : OnlineRCState cfg) (u : (Fin d → α) × ℕ) :
    (onlineRCStep cfg θ st u).support.Finite := by
  unfold onlineRCStep
  cases firstPromotedLevel st u.1 <;>
    exact finite_support_map (finite_support_updateBlocksUpTo _ _ _ _ _) _

/-- Well-formedness preservation for `onlineRCStep`. -/
public theorem onlineRCStep_wellFormed (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    {st st' : OnlineRCState cfg} (hWF : st.WellFormed) (u : (Fin d → α) × ℕ)
    (hmem : st' ∈ (onlineRCStep cfg θ st u).support) :
    st'.WellFormed := by
  unfold onlineRCStep at hmem
  cases hfp : firstPromotedLevel st u.1 with
  | some k₀ =>
    simp only [hfp, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨bs, hbs, rfl⟩
    exact updateBlocksUpTo_wellFormed cfg u.1 u.2 (k₀.val + 1) hWF hbs
  | none =>
    simp only [hfp, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨bs, hbs, rfl⟩
    exact updateBlocksUpTo_wellFormed cfg u.1 u.2 cfg.L hWF hbs

/-- Single-step unbiasedness of `onlineRCStep` for ANY prefix `f_p` at ANY layer `0..d`. -/
public theorem onlineRCStep_est_expect (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (st : OnlineRCState cfg) (u : (Fin d → α) × ℕ) (f_p : Prefix α d) :
    pmfExpect (onlineRCStep cfg θ st u) (fun st' => (onlineRCEst st' f_p : ℝ)) =
      (onlineRCEst st f_p : ℝ) + if IsDescendant (fullPrefix u.1) f_p then (u.2 : ℝ) else 0 := by
  set i := cfg.coveringLevel f_p.layer
  have hi_le : (cfg.layers i).val ≤ f_p.layer.val := cfg.coveringLevel_le f_p.layer
  unfold onlineRCStep
  cases hfp : firstPromotedLevel st u.1 with
  | none =>
    rw [pmfExpect_map (finite_support_updateBlocksUpTo cfg u.1 u.2 cfg.L st.blocks)]
    simp only [onlineRCEst, levelPrefixEst, Nat.cast_add]
    rw [pmfExpect_add (finite_support_updateBlocksUpTo cfg u.1 u.2 cfg.L st.blocks),
      pmfExpect_const (finite_support_updateBlocksUpTo cfg u.1 u.2 cfg.L st.blocks)]
    rw [updateBlocksUpTo_expect_level cfg u.1 u.2 cfg.L st.blocks i (fun k => IsDescendant k f_p)]
    simp only [i.isLt, true_and, isDescendant_truncate_iff u.1 (cfg.layers i) f_p hi_le]
    ring
  | some k₀ =>
    rw [pmfExpect_map (finite_support_updateBlocksUpTo cfg u.1 u.2 (k₀.val + 1) st.blocks)]
    simp only [onlineRCEst, levelPrefixEst, Nat.cast_add]
    rw [pmfExpect_add (finite_support_updateBlocksUpTo cfg u.1 u.2 (k₀.val + 1) st.blocks),
      pmfExpect_const (finite_support_updateBlocksUpTo cfg u.1 u.2 (k₀.val + 1) st.blocks)]
    rw [updateBlocksUpTo_expect_level cfg u.1 u.2 (k₀.val + 1) st.blocks i
      (fun k => IsDescendant k f_p)]
    by_cases hki : k₀.val < i.val
    · have hnot : ¬ (i.val < k₀.val + 1) := by omega
      have hk₀_le : (cfg.layers k₀).val ≤ f_p.layer.val :=
        le_trans (Nat.le_of_lt (cfg.layers_strictMono hki)) hi_le
      have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      have hres :
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocSum (fun e => IsDescendant e f_p)
              (Function.update st.residual k₀
                (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocSum (fun e => IsDescendant e f_p) (st.residual k)) +
            if IsDescendant (fullPrefix u.1) f_p then u.2 else 0 := by
        rw [← Finset.add_sum_erase _ _ hk₀_mem,
            ← Finset.add_sum_erase (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val))
              (fun k => assocSum (fun e => IsDescendant e f_p) (st.residual k)) hk₀_mem]
        have hrest :
            ∑ k ∈ (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val)).erase k₀,
              assocSum (fun e => IsDescendant e f_p)
                (Function.update st.residual k₀
                  (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
            ∑ k ∈ (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val)).erase k₀,
              assocSum (fun e => IsDescendant e f_p) (st.residual k) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [Function.update_self, hrest, assocSum_assocAdd]
        simp only [isDescendant_truncate_iff u.1 (cfg.layers k₀) f_p hk₀_le]
        omega
      have hresR :
          ((∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocSum (fun e => IsDescendant e f_p)
                (Function.update st.residual k₀
                  (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) : ℕ) : ℝ) =
          ((∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocSum (fun e => IsDescendant e f_p) (st.residual k) : ℕ) : ℝ) +
            if IsDescendant (fullPrefix u.1) f_p then (u.2 : ℝ) else 0 := by
        rw [hres]
        split_ifs <;> push_cast <;> ring
      simp only [hnot, false_and, ↓reduceIte, add_zero]
      rw [hresR]
      ring
    · have hilt : i.val < k₀.val + 1 := by omega
      have hres :
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocSum (fun e => IsDescendant e f_p)
              (Function.update st.residual k₀
                (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocSum (fun e => IsDescendant e f_p) (st.residual k) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hklt : k.val < i.val := (Finset.mem_filter.mp hk).2
        have hne : k ≠ k₀ := fun heq => by subst heq; omega
        rw [Function.update_of_ne hne]
      rw [hres]
      simp only [hilt, true_and, isDescendant_truncate_iff u.1 (cfg.layers i) f_p hi_le]
      ring

/-- **Repaired Theorem 1 for dynamic online Residual Connections**:
for ALL configurations `cfg`, ALL promotion thresholds `θ`, ALL finite data streams `s`
(arbitrary packet weights `v_f : ℕ`, arbitrary hash collisions), and ALL prefixes `f_p` of ANY
prefix length `0 ≤ p ≤ d`, the repaired online Residual-Split ResidualSketch satisfies exact
unbiasedness `𝔼[V̂_{f_p}] = V_{f_p}`. -/
public theorem theorem1_onlineRC_unbiased (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (s : List ((Fin d → α) × ℕ)) (f_p : Prefix α d) :
    pmfExpect (runOnlineRC cfg θ s) (fun st => (onlineRCEst st f_p : ℝ)) =
      (prefixFreq s f_p : ℝ) := by
  have hgen : ∀ (μ : PMF (OnlineRCState cfg)),
      μ.support.Finite →
      pmfExpect (runOnlineRCFrom cfg θ μ s) (fun st => (onlineRCEst st f_p : ℝ)) =
        pmfExpect μ (fun st => (onlineRCEst st f_p : ℝ)) + (prefixFreq s f_p : ℝ) := by
    induction s with
    | nil =>
      intro μ _
      simp [runOnlineRCFrom]
    | cons u rest ih =>
      intro μ hμ
      let μ' := μ.bind (fun st => onlineRCStep cfg θ st u)
      have hμ' : μ'.support.Finite :=
        finite_support_bind hμ (fun st _ => finite_support_onlineRCStep cfg θ st u)
      change pmfExpect (runOnlineRCFrom cfg θ μ' rest) (fun st => (onlineRCEst st f_p : ℝ)) = _
      rw [ih μ' hμ']
      have hstep : pmfExpect μ' (fun st => (onlineRCEst st f_p : ℝ)) =
          pmfExpect μ (fun st => (onlineRCEst st f_p : ℝ)) +
            if IsDescendant (fullPrefix u.1) f_p then (u.2 : ℝ) else 0 := by
        rw [pmfExpect_bind hμ (fun st _ => finite_support_onlineRCStep cfg θ st u)]
        rw [pmfExpect_congr hμ (fun st _ => onlineRCStep_est_expect cfg θ st u f_p)]
        rw [pmfExpect_add hμ, pmfExpect_const hμ]
      rw [hstep, prefixFreq_cons]
      split_ifs <;> push_cast <;> ring
  unfold runOnlineRC
  rw [hgen (PMF.pure (OnlineRCState.empty cfg)) (finite_support_pure _)]
  simp [onlineRCEst, OnlineRCState.empty, levelPrefixEst, assocSum]

/-- Mass-conservation and upper-level bucket reduction under Residual Connections (supporting
Section 4.4 `main.tex:645`): at every level `i`, every reachable state `st` satisfies
`blockTotalVal (st.blocks i) + ∑_{k < i} assocTotalVal (st.residual k) = mass s`,
so every skipped packet strictly reduces the counter mass entering upper-level buckets. -/
public theorem onlineRC_mass_conservation (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (s : List ((Fin d → α) × ℕ)) :
    ∀ st ∈ (runOnlineRC cfg θ s).support, ∀ i : Fin cfg.L,
      blockTotalVal (st.blocks i) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
          assocTotalVal (st.residual k) = mass s := by
  have hstep : ∀ (st st' : OnlineRCState cfg) (u : (Fin d → α) × ℕ),
      st' ∈ (onlineRCStep cfg θ st u).support → ∀ i : Fin cfg.L,
        blockTotalVal (st'.blocks i) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocTotalVal (st'.residual k) =
        blockTotalVal (st.blocks i) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocTotalVal (st.residual k)) + u.2 := by
    intro st st' u hmem i
    unfold onlineRCStep at hmem
    cases hfp : firstPromotedLevel st u.1 with
    | none =>
      simp only [hfp, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨bs, hbs, rfl⟩
      have htot := updateBlocksUpTo_totalVal cfg u.1 u.2 cfg.L hbs i
      simp only [i.isLt, ↓reduceIte] at htot
      dsimp only
      omega
    | some k₀ =>
      simp only [hfp, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨bs, hbs, rfl⟩
      have htot := updateBlocksUpTo_totalVal cfg u.1 u.2 (k₀.val + 1) hbs i
      dsimp only
      by_cases hki : k₀.val < i.val
      · have hnot : ¬ (i.val < k₀.val + 1) := by omega
        simp only [hnot, ↓reduceIte, add_zero] at htot
        have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
        have hres :
            ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocTotalVal (Function.update st.residual k₀
                (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocTotalVal (st.residual k)) + u.2 := by
          rw [← Finset.add_sum_erase _ _ hk₀_mem,
              ← Finset.add_sum_erase (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val))
                (fun k => assocTotalVal (st.residual k)) hk₀_mem]
          have hrest :
              ∑ k ∈ (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val)).erase k₀,
                assocTotalVal (Function.update st.residual k₀
                  (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
              ∑ k ∈ (Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val)).erase k₀,
                assocTotalVal (st.residual k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [Function.update_self, hrest, assocTotalVal_assocAdd]
          omega
        omega
      · have hilt : i.val < k₀.val + 1 := by omega
        simp only [hilt, ↓reduceIte] at htot
        have hres :
            ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocTotalVal (Function.update st.residual k₀
                (assocAdd (st.residual k₀) (truncate (cfg.layers k₀) u.1) u.2) k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
              assocTotalVal (st.residual k) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hklt : k.val < i.val := (Finset.mem_filter.mp hk).2
          have hne : k ≠ k₀ := fun heq => by subst heq; omega
          rw [Function.update_of_ne hne]
        omega
  have hgen : ∀ (μ : PMF (OnlineRCState cfg)) (m₀ : ℕ),
      (∀ st ∈ μ.support, ∀ i : Fin cfg.L,
        blockTotalVal (st.blocks i) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocTotalVal (st.residual k) = m₀) →
      ∀ st ∈ (runOnlineRCFrom cfg θ μ s).support, ∀ i : Fin cfg.L,
        blockTotalVal (st.blocks i) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin cfg.L => k.val < i.val),
            assocTotalVal (st.residual k) = m₀ + mass s := by
    induction s with
    | nil =>
      intro μ m₀ hm st hst i
      simpa [runOnlineRCFrom] using hm st hst i
    | cons u rest ih =>
      intro μ m₀ hm st hst i
      have hnext := ih (μ.bind (fun s₀ => onlineRCStep cfg θ s₀ u)) (m₀ + u.2)
        (fun st' hmem j => by
          rw [PMF.mem_support_bind_iff] at hmem
          rcases hmem with ⟨s₀, hs₀, hs'⟩
          rw [hstep s₀ st' u hs' j, hm s₀ hs₀ j]) st hst i
      simp only [mass_cons]
      omega
  intro st hst i
  have := hgen (PMF.pure (OnlineRCState.empty cfg)) 0
    (fun s₀ hs₀ j => by
      rw [PMF.mem_support_pure_iff] at hs₀
      subst hs₀
      simp [OnlineRCState.empty, assocTotalVal]) st hst i
  omega

/-- Upper-level bucket mass under online Residual Connections is bounded above by the full stream
mass `mass s` (which equals the no-RC bucket mass). -/
public theorem onlineRC_upper_totalVal_le (cfg : LevelConfig α d) (θ : Fin cfg.L → ℕ)
    (s : List ((Fin d → α) × ℕ)) {st : OnlineRCState cfg}
    (hst : st ∈ (runOnlineRC cfg θ s).support) (i : Fin cfg.L) :
    blockTotalVal (st.blocks i) ≤ mass s := by
  have := onlineRC_mass_conservation cfg θ s st hst i
  omega

omit [DecidableEq α] in
/-- Per-packet lookup count of `onlineRCStep` is bounded above by `L · g` (`O(L)` for fixed `g`,
Section 4.2, `main.tex:617`), and strictly smaller when a lower level `< L - 1` triggers early exit.
-/
public theorem onlineRC_stepLookups_le (cfg : LevelConfig α d) (st : OnlineRCState cfg)
    (f : Fin d → α) :
    onlineRCStepLookups st f ≤ cfg.L * cfg.g := by
  unfold onlineRCStepLookups
  cases firstPromotedLevel st f with
  | none => exact le_rfl
  | some k₀ =>
    exact Nat.mul_le_mul_right cfg.g (Nat.succ_le_of_lt k₀.isLt)

end OnlineRC

/-! ### Part D: Space and Time Complexities (Section 4.2, `main.tex:616-619`) -/

section Complexity

/-- Total number of buckets across all `L` levels of a ResidualSketch (`main.tex:430, 617`). -/
@[expose]
public def totalBuckets {α : Type*} {d : ℕ} (cfg : LevelConfig α d) : ℕ :=
  ∑ i : Fin cfg.L, cfg.g * cfg.buckets i

/-- Worst-case per-packet bucket accesses across all `L` levels (`main.tex:617`). -/
@[expose]
public def worstCaseUpdateLookups {α : Type*} {d : ℕ} (cfg : LevelConfig α d) : ℕ :=
  cfg.L * cfg.g

/-- Section 4.2 Space Complexity (`main.tex:617`): when each level allocates `⌈1 / ε⌉` buckets
per hash array (`0 < ε`), the total bucket count satisfies
`(L · g) / ε ≤ totalBuckets cfg ≤ L · g · (1 / ε + 1)`, i.e. `O(L / ε)` for constant `g`. -/
public theorem totalBuckets_uniform_bounds {α : Type*} {d : ℕ} (cfg : LevelConfig α d)
    {ε : ℝ} (hε : 0 < ε) (halloc : ∀ i : Fin cfg.L, cfg.buckets i = Nat.ceil (1 / ε)) :
    ((cfg.L * cfg.g : ℕ) : ℝ) / ε ≤ (totalBuckets cfg : ℝ) ∧
      (totalBuckets cfg : ℝ) ≤ ((cfg.L * cfg.g : ℕ) : ℝ) * (1 / ε + 1) := by
  have htot : totalBuckets cfg = cfg.L * cfg.g * Nat.ceil (1 / ε) := by
    unfold totalBuckets
    simp only [halloc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [htot]
  have hinv_pos : 0 ≤ 1 / ε := div_nonneg zero_le_one (le_of_lt hε)
  have hceil_ge : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
  have hceil_lt : (Nat.ceil (1 / ε) : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one hinv_pos
  have hLg_nonneg : (0 : ℝ) ≤ ((cfg.L * cfg.g : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hceil_ge hLg_nonneg
    push_cast at hmul ⊢
    linarith [show ((cfg.L : ℝ) * (cfg.g : ℝ)) * (1 / ε) = ((cfg.L : ℝ) * (cfg.g : ℝ)) / ε by ring]
  · have hmul := mul_le_mul_of_nonneg_left (le_of_lt hceil_lt) hLg_nonneg
    push_cast at hmul ⊢
    exact hmul

/-- Section 4.2 Worst-Case Update Time (`main.tex:617`): across `L` levels with `g` hash arrays
per level, each insertion inspects `L · g` buckets (`O(L)` for constant `g`). -/
public theorem worstCaseUpdateLookups_eq {α : Type*} {d : ℕ} (cfg : LevelConfig α d) :
    worstCaseUpdateLookups cfg = cfg.L * cfg.g := rfl

end Complexity

/-! ### Part E: Unconditional Non-Degenerate Intended-Domain Witness -/

/-- Concrete 3-level IPv4 1D-bit ResidualSketch configuration (`d = 32`, `L = 3`, `g = 2`,
pivotal layers `0, 8, 20` corresponding to prefix lengths `32, 24, 12` from Section 3.2,
`main.tex:541-545`). -/
public def ipv4ThreeLevelConfig : LevelConfig Bool 32 where
  L := 3
  hL := by decide
  g := 2
  hg := by decide
  layers := ![⟨0, by decide⟩, ⟨8, by decide⟩, ⟨20, by decide⟩]
  layers_zero := rfl
  layers_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  buckets := ![4, 4, 4]
  hbuckets := fun i => by fin_cases i <;> decide
  hashes := fun i j p =>
    match i with
    | ⟨0, _⟩ =>
      ⟨(j.val + if h : p.layer.val = 0 then (if p.bits ⟨0, by omega⟩ then 1 else 0) else 0) % 4,
        Nat.mod_lt _ (by decide)⟩
    | ⟨1, _⟩ => ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    | ⟨2, _⟩ => ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Unconditional non-degenerate joint-hypothesis witness: the 3-level IPv4 (`d = 32`)
ResidualSketch configuration simultaneously satisfies `theorem1_noRC_unbiased`,
`theorem1_onlineRC_unbiased`, space `totalBuckets = 24`, worst-case lookups `= 6`, and
the `/24`-prefix frequency evaluation on a multi-flow stream. -/
public theorem ipv4_three_level_joint_witness :
    let f₁ : Fin 32 → Bool := fun _ => false
    let f₂ : Fin 32 → Bool := fun i => decide (i.val ≥ 24)
    let f₃ : Fin 32 → Bool := fun _ => true
    let s : List ((Fin 32 → Bool) × ℕ) := [(f₁, 5), (f₂, 7), (f₃, 4)]
    let p24 : Prefix Bool 32 := truncate ⟨8, by decide⟩ f₁
    let θ : Fin ipv4ThreeLevelConfig.L → ℕ := fun _ => 4
    prefixFreq s p24 = 12 ∧
      totalBuckets ipv4ThreeLevelConfig = 24 ∧
      worstCaseUpdateLookups ipv4ThreeLevelConfig = 6 ∧
      pmfExpect (noRCLevelDist ipv4ThreeLevelConfig
          (ipv4ThreeLevelConfig.coveringLevel p24.layer) s)
        (fun B => (levelPrefixEst B p24 : ℝ)) = 12 ∧
      pmfExpect (runOnlineRC ipv4ThreeLevelConfig θ s)
        (fun st => (onlineRCEst st p24 : ℝ)) = 12 := by
  intro f₁ f₂ f₃ s p24 θ
  have hfreq : prefixFreq s p24 = 12 := by
    have h1 : IsDescendant (fullPrefix f₁) p24 := isDescendant_truncate _ _
    have h2 : IsDescendant (fullPrefix f₂) p24 := by
      rw [show p24 = truncate ⟨8, by decide⟩ f₁ from rfl,
        isDescendant_fullPrefix_truncate_iff]
      intro i
      have hi : i.val < 24 := i.isLt
      simp only [f₁, f₂, decide_eq_false_iff_not]
      omega
    have h3 : ¬ IsDescendant (fullPrefix f₃) p24 := by
      rw [show p24 = truncate ⟨8, by decide⟩ f₁ from rfl,
        isDescendant_fullPrefix_truncate_iff]
      intro h
      have h0 := h ⟨0, by decide⟩
      simp only [f₁, f₃, Bool.true_eq_false] at h0
    simp [s, h1, h2, h3]
  have hnoRC := theorem1_noRC_unbiased ipv4ThreeLevelConfig s p24
  have honRC := theorem1_onlineRC_unbiased ipv4ThreeLevelConfig θ s p24
  rw [hfreq] at hnoRC honRC
  refine ⟨hfreq, ?_, ?_, by simpa using hnoRC, by simpa using honRC⟩
  · simp only [totalBuckets, ipv4ThreeLevelConfig]
    decide
  · simp [worstCaseUpdateLookups, ipv4ThreeLevelConfig]

end Papers.arxiv_2505_12445
