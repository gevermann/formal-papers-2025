module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22486.Defs
public import Papers.arxiv_2507_22486.PatienceLIS
public import Papers.arxiv_2507_22486.AugAVLTree
public import Papers.arxiv_2507_22486.OccDS
public import Papers.arxiv_2507_22486.Warmup
public import Papers.arxiv_2507_22486.MainAlgorithm
public import Papers.arxiv_2507_22486.TimedSubroutines
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Timed Algorithms, Dynamic LDS Realization, and Theorem `thm:main`

Wires the verified `OccIndex` data structure (`lem:occ-ds`), balanced-tree subroutines
(`TimedSubroutines`), and patience sorting (`PatienceLIS`) into fully timed implementations
of `Approx-LCS` (`alg:warmup`), `Better-Approx-LCS` (`alg:better`), and the unit-constant
main algorithm (`thm:main`) in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

* `DynamicLDS`: specification and resource-bounded realization of a dynamic `2`-approx LDS
  data structure supporting initialization, index deletion, and `O(|τ| + 1)` witness reporting
  (capturing the interface of Lemma `lem:dynamic-lis`, `[GJ21]`, `main.tex:268-271`).
* `patienceDynamicLDS`: concrete unconditional inhabitant of `DynamicLDS` backed by
  `ldsByTimed` (`O(m log m)` initialization/deletion, `O(|τ| + 1)` witness reporting).
* `approxLCSTimed`: timed Algorithm 1 (`Approx-LCS`, `main.tex:396-407`).
* `betterApproxLCSTimed`: timed Algorithm 2 (`Better-Approx-LCS`, `main.tex:584-589`).
* `exactLCSTimed`, `mainApproxLCSTimed`: bounded-input exact DP combined with
  `betterApproxLCSTimed` for literal Theorem `thm:main` (`main.tex:214-216`).

## Main results

* `approxLCSTimed_spec`: correctness, `4 n^{4/5}` approximation, and exact `O(I(2n) + n ·
  (U(2n) + C + log₂(n + 1)))` operation count for `approxLCSTimed`.
* `betterApproxLCSTimed_spec`: correctness, `max(200, log₂ n) · n^{3/4}` approximation, and
  `O((log₂(n + 1) + 1) · (I(2n) + n · (U(2n) + C + log₂(n + 1))))` operation count.
* `thm_main_of_polylog_dynamicLDS`: **Theorem `thm:main`** (`main.tex:214-216`) — given any
  `DynamicLDS` with polylogarithmic initialization and deletion time (`lem:dynamic-lis`,
  `[GJ21]`), `mainApproxLCSTimed` deterministically returns a common subsequence `L` with
  `|L| ≥ |LCS(x, y)| / (n^{3/4} log₂ n)` in `Õ(n)` (`O(n · (log₂(n + 1) + 1)^(d + 2))`) time.
* `mainApproxLCSTimed_patience_spec`: concrete unconditional instantiation via
  `patienceDynamicLDS`.
* `nonvacuity_witness`: unconditional joint non-vacuity witness on non-degenerate sequences.
-/

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.EditDistance
open scoped List

public section

/-! ### Dynamic `2`-Approx LDS Interface (`lem:dynamic-lis`) and Unconditional Inhabitant -/

/-- Dynamic `2`-approximation LDS data structure interface (`lem:dynamic-lis`, `[GJ21]`,
`main.tex:268-271`) supporting initialization on `(π, x)`, single-index deletion `delete i`,
and `2`-approximate LDS witness reporting `query` in `O(|τ| + 1)` counted operations. -/
structure DynamicLDS (α : Type*) [LinearOrder α] where
  /-- Concrete internal state type. -/
  State : Type*
  /-- Representation invariant `Rep π cur s` linking state `s` to reference order `π` and
  current sequence `cur`. -/
  Rep : List α → List α → State → Prop
  /-- Upper bound on initialization time as a function of `|π| + |x|`. -/
  initBound : ℕ → ℕ
  /-- Upper bound on single-deletion time as a function of `|π| + |cur|`. -/
  deleteBound : ℕ → ℕ
  /-- Reporting constant factor: `query` runs in at most `queryFactor * (|τ| + 1)` steps. -/
  queryFactor : ℕ
  /-- Monotonicity of `initBound`. -/
  initBound_mono : Monotone initBound
  /-- Monotonicity of `deleteBound`. -/
  deleteBound_mono : Monotone deleteBound
  /-- Initialize the dynamic LDS structure for sequence `x` under reference order `π`. -/
  initTimed : List α → List α → TimeM ℕ State
  /-- Delete the `i`-th element of the current sequence. -/
  deleteTimed : State → ℕ → TimeM ℕ State
  /-- Report a `2`-approximate `π`-decreasing subsequence witness `τ` of the current sequence. -/
  queryTimed : State → TimeM ℕ (List α)
  /-- Initialization preserves `Rep` and respects `initBound (|π| + |x|)`. -/
  initTimed_spec : ∀ π x, π.Nodup → (∀ a ∈ x, a ∈ π) →
    Rep π x (initTimed π x).ret ∧ (initTimed π x).time ≤ initBound (π.length + x.length)
  /-- Deletion updates the represented sequence to `cur.eraseIdx i` within
  `deleteBound (|π| + |cur|)` operations. -/
  deleteTimed_spec : ∀ π cur s i, Rep π cur s →
    Rep π (cur.eraseIdx i) (deleteTimed s i).ret ∧
    (deleteTimed s i).time ≤ deleteBound (π.length + cur.length)
  /-- Witness query reports a `2`-approximation of `LDS_π(cur)` in
  `queryFactor * (|τ| + 1)` operations. -/
  queryTimed_spec : ∀ π cur s, Rep π cur s →
    let res := queryTimed s
    res.ret <+ cur ∧
    (∀ a ∈ res.ret, a ∈ π) ∧
    res.ret.Pairwise (fun a b => orderBy π b a) ∧
    ldsLengthBy π cur ≤ 2 * res.ret.length ∧
    res.time ≤ queryFactor * (res.ret.length + 1)

variable {α : Type*} [LinearOrder α]

/-- Concrete unconditional `DynamicLDS` inhabitant backed by `ldsByTimed`, caching the exact
LDS witness after each update (`O(m log m)` initialization/deletion, `O(|τ| + 1)` reporting). -/
def patienceDynamicLDS : DynamicLDS α where
  State := List α × List α × List α
  Rep π cur s :=
    s.1 = π ∧ s.2.1 = cur ∧ π.Nodup ∧ (∀ a ∈ cur, a ∈ π) ∧
    s.2.2 <+ cur ∧ (∀ a ∈ s.2.2, a ∈ π) ∧
    s.2.2.Pairwise (fun a b => orderBy π b a) ∧ s.2.2.length = ldsLengthBy π cur
  initBound m := m * (3 * Nat.log 2 (m + 1) + 8) + 6
  deleteBound m := m * (3 * Nat.log 2 (m + 1) + 9) + 7
  queryFactor := 1
  initBound_mono a b hab := by
    dsimp only
    have hlog : Nat.log 2 (a + 1) ≤ Nat.log 2 (b + 1) := Nat.log_mono_right (by omega)
    have hmul := Nat.mul_le_mul hab (show 3 * Nat.log 2 (a + 1) + 8 ≤
      3 * Nat.log 2 (b + 1) + 8 by omega)
    omega
  deleteBound_mono a b hab := by
    dsimp only
    have hlog : Nat.log 2 (a + 1) ≤ Nat.log 2 (b + 1) := Nat.log_mono_right (by omega)
    have hmul := Nat.mul_le_mul hab (show 3 * Nat.log 2 (a + 1) + 9 ≤
      3 * Nat.log 2 (b + 1) + 9 by omega)
    omega
  initTimed π x :=
    let res := ldsByTimed π x
    ⟨(π, x, res.ret), res.time + 1⟩
  deleteTimed s i :=
    let cur' := s.2.1.eraseIdx i
    let res := ldsByTimed s.1 cur'
    ⟨(s.1, cur', res.ret), s.2.1.length + 1 + res.time⟩
  queryTimed s := ⟨s.2.2, s.2.2.length + 1⟩
  initTimed_spec π x hnd hsub := by
    obtain ⟨h1, h2, h3, ht⟩ := ldsByTimed_spec hnd x
    refine ⟨⟨rfl, rfl, hnd, hsub, h1.trans (project_sublist x _),
      fun a ha => List.mem_toFinset.mp (mem_project.mp (h1.subset ha)).2, h2, h3⟩, ?_⟩
    dsimp only
    omega
  deleteTimed_spec π cur s i hr := by
    rcases hr with ⟨hπ, hcur, hnd, hsub, _, _, _, _⟩
    have hsub' : ∀ a ∈ cur.eraseIdx i, a ∈ π := fun a ha =>
      hsub a ((List.eraseIdx_sublist cur i).subset ha)
    obtain ⟨h1, h2, h3, ht⟩ := ldsByTimed_spec hnd (cur.eraseIdx i)
    have hlen_le : (cur.eraseIdx i).length ≤ cur.length := (List.eraseIdx_sublist cur i).length_le
    have hlog : Nat.log 2 (π.length + (cur.eraseIdx i).length + 1) ≤
        Nat.log 2 (π.length + cur.length + 1) := Nat.log_mono_right (by omega)
    have hmul :
        (π.length + (cur.eraseIdx i).length) *
          (3 * Nat.log 2 (π.length + (cur.eraseIdx i).length + 1) + 8) ≤
        (π.length + cur.length) * (3 * Nat.log 2 (π.length + cur.length + 1) + 8) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hadd : (π.length + cur.length) * (3 * Nat.log 2 (π.length + cur.length + 1) + 9) =
        (π.length + cur.length) * (3 * Nat.log 2 (π.length + cur.length + 1) + 8) +
          (π.length + cur.length) := by ring
    dsimp only
    rw [hπ, hcur]
    exact ⟨⟨rfl, rfl, hnd, hsub', h1.trans (project_sublist _ _),
      fun a ha => List.mem_toFinset.mp (mem_project.mp (h1.subset ha)).2, h2, h3⟩, by omega⟩
  queryTimed_spec π cur s hr := by
    rcases hr with ⟨hπ, hcur, _, _, h1, h2, h3, h4⟩
    dsimp only
    exact ⟨h1, h2, h3, by omega, by simp⟩

/-! ### Synchronized Deletion on `OccIndex` and `DynamicLDS` -/

private def deleteIdxsBothTimed (D : DynamicLDS α) :
    List ℕ → OccIndex α → D.State → TimeM ℕ (OccIndex α × D.State)
  | [], occX, s => ⟨(occX, s), 1⟩
  | i :: rest, occX, s =>
    let d1 := occX.deleteTimed i
    let d2 := D.deleteTimed s i
    let tail := deleteIdxsBothTimed D rest d1.ret d2.ret
    ⟨tail.ret, d1.time + d2.time + tail.time⟩

private theorem deleteIdxsBothTimed_spec (D : DynamicLDS α) {π : List α} :
    ∀ (idxs : List ℕ) (cur : List α) (occX : OccIndex α) (s : D.State),
      OccIndex.Rep cur occX →
      D.Rep π cur s →
      let res := deleteIdxsBothTimed D idxs occX s
      OccIndex.Rep (idxs.foldl List.eraseIdx cur) res.ret.1 ∧
      D.Rep π (idxs.foldl List.eraseIdx cur) res.ret.2 ∧
      res.time ≤ idxs.length *
        (16 * Nat.log 2 (cur.length + 1) + D.deleteBound (π.length + cur.length) + 10) + 1 := by
  intro idxs
  induction idxs with
  | nil =>
    intro cur occX s hocc hs
    exact ⟨hocc, hs, by simp [deleteIdxsBothTimed]⟩
  | cons i rest ih =>
    intro cur occX s hocc hs
    obtain ⟨hocc1, ht1⟩ := OccIndex.deleteTimed_spec hocc i
    obtain ⟨hs1, ht2⟩ := D.deleteTimed_spec π cur s i hs
    obtain ⟨hocc_f, hs_f, ht_f⟩ := ih (cur.eraseIdx i) _ _ hocc1 hs1
    have hlen_le : (cur.eraseIdx i).length ≤ cur.length := (List.eraseIdx_sublist cur i).length_le
    have hlog : Nat.log 2 ((cur.eraseIdx i).length + 1) ≤ Nat.log 2 (cur.length + 1) :=
      Nat.log_mono_right (by omega)
    have hdel : D.deleteBound (π.length + (cur.eraseIdx i).length) ≤
        D.deleteBound (π.length + cur.length) := D.deleteBound_mono (by omega)
    have hmul :
        rest.length * (16 * Nat.log 2 ((cur.eraseIdx i).length + 1) +
          D.deleteBound (π.length + (cur.eraseIdx i).length) + 10) ≤
        rest.length * (16 * Nat.log 2 (cur.length + 1) +
          D.deleteBound (π.length + cur.length) + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    refine ⟨hocc_f, hs_f, ?_⟩
    dsimp only [deleteIdxsBothTimed]
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Delete all occurrences of every symbol in `τ` from both `occX` and `s` (`main.tex:402-404`). -/
def excludeSymbolsTimed (D : DynamicLDS α) :
    List α → OccIndex α → D.State → TimeM ℕ (OccIndex α × D.State)
  | [], occX, s => ⟨(occX, s), 1⟩
  | σ :: rest, occX, s =>
    let occ := occX.occTimed σ
    let revIdxs := occ.ret.reverse
    let del := deleteIdxsBothTimed D revIdxs occX s
    let tail := excludeSymbolsTimed D rest del.ret.1 del.ret.2
    ⟨tail.ret, occ.time + occ.ret.length + 1 + del.time + tail.time⟩

private theorem excludeSymbolsTimed_spec (D : DynamicLDS α) {π : List α} :
    ∀ (τ : List α) (cur : List α) (occX : OccIndex α) (s : D.State),
      τ.Nodup →
      OccIndex.Rep cur occX →
      D.Rep π cur s →
      let res := excludeSymbolsTimed D τ occX s
      OccIndex.Rep (exclude cur τ.toFinset) res.ret.1 ∧
      D.Rep π (exclude cur τ.toFinset) res.ret.2 ∧
      res.time ≤
        τ.length * (2 * Nat.log 2 (cur.length + 1) + 7) +
        (project cur τ.toFinset).length *
          (18 * Nat.log 2 (cur.length + 1) + D.deleteBound (π.length + cur.length) + 16) + 1 := by
  intro τ
  induction τ with
  | nil =>
    intro cur occX s _ hocc hs
    refine ⟨?_, ?_, by simp [excludeSymbolsTimed]⟩
    · simpa [exclude_empty, excludeSymbolsTimed] using hocc
    · simpa [exclude_empty, excludeSymbolsTimed] using hs
  | cons σ rest ih =>
    intro cur occX s hnd hocc hs
    rw [List.nodup_cons] at hnd
    obtain ⟨hoccR, hoccT⟩ := OccIndex.occTimed_spec hocc σ
    have hidxs_len : (occX.occTimed σ).ret.length = cur.count σ := by
      rw [hoccR]
      clear hoccR hoccT
      have hgen : ∀ l : List α,
          ((List.range l.length).filter fun i => decide (l[i]? = some σ)).length = l.count σ := by
        intro l
        induction l with
        | nil => simp
        | cons b tl ihl =>
          rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
          simp only [List.getElem?_cons_zero, Option.some.injEq, Function.comp_def,
            List.getElem?_cons_succ]
          by_cases hb : b = σ
          · subst hb; simp [List.count_cons_self, ihl]
          · simp [List.count_cons_of_ne hb, hb, ihl]
      exact hgen cur
    have hfold_eq : ((occX.occTimed σ).ret.reverse).foldl List.eraseIdx cur =
        exclude cur {σ} := by
      rw [hoccR, foldl_eraseIdx_reverse_occ, exclude_singleton]
    obtain ⟨hocc1, hs1, hdelT⟩ :=
      deleteIdxsBothTimed_spec D (occX.occTimed σ).ret.reverse cur occX s hocc hs
    rw [hfold_eq] at hocc1 hs1
    obtain ⟨hocc_f, hs_f, htailT⟩ := ih (exclude cur {σ}) _ _ hnd.2 hocc1 hs1
    have hexcl_eq : exclude (exclude cur {σ}) rest.toFinset = exclude cur (σ :: rest).toFinset := by
      rw [exclude_exclude]
      congr 1
      ext a; simp
    rw [hexcl_eq] at hocc_f hs_f
    have hlen_le : (exclude cur {σ}).length ≤ cur.length := (exclude_sublist cur _).length_le
    have hlog : Nat.log 2 ((exclude cur {σ}).length + 1) ≤ Nat.log 2 (cur.length + 1) :=
      Nat.log_mono_right (by omega)
    have hdel : D.deleteBound (π.length + (exclude cur {σ}).length) ≤
        D.deleteBound (π.length + cur.length) := D.deleteBound_mono (by omega)
    have hproj_eq : (project cur (σ :: rest).toFinset).length =
        cur.count σ + (project (exclude cur {σ}) rest.toFinset).length := by
      have h2 : project (exclude cur {σ}) rest.toFinset = project cur rest.toFinset :=
        project_exclude_of_disjoint cur (Finset.disjoint_singleton_left.mpr (by simpa using hnd.1))
      rw [h2, length_project_eq_sum_count, length_project_eq_sum_count]
      by_cases hσ : σ ∈ cur
      · have hnot : σ ∉ cur.toFinset.filter (· ∈ rest.toFinset) := by simp [hnd.1]
        have hfin : cur.toFinset.filter (· ∈ (σ :: rest).toFinset) =
            insert σ (cur.toFinset.filter (· ∈ rest.toFinset)) := by
          ext a
          simp only [Finset.mem_filter, List.mem_toFinset, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨h1, rfl | hr⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, hr⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hσ, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
        rw [hfin, Finset.sum_insert hnot]
      · have hfin : cur.toFinset.filter (· ∈ (σ :: rest).toFinset) =
            cur.toFinset.filter (· ∈ rest.toFinset) := by
          ext a
          simp only [Finset.mem_filter, List.mem_toFinset, List.toFinset_cons, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left fun heq => hσ (heq ▸ h1)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        rw [hfin, List.count_eq_zero.mpr hσ, Nat.zero_add]
    refine ⟨hocc_f, hs_f, ?_⟩
    dsimp only [excludeSymbolsTimed]
    rw [List.length_reverse, hidxs_len] at hdelT
    have hmul_rest1 : rest.length * (2 * Nat.log 2 ((exclude cur {σ}).length + 1) + 7) ≤
        rest.length * (2 * Nat.log 2 (cur.length + 1) + 7) := Nat.mul_le_mul_left _ (by omega)
    have hmul_rest2 :
        (project (exclude cur {σ}) rest.toFinset).length *
          (18 * Nat.log 2 ((exclude cur {σ}).length + 1) +
            D.deleteBound (π.length + (exclude cur {σ}).length) + 16) ≤
        (project (exclude cur {σ}) rest.toFinset).length *
          (18 * Nat.log 2 (cur.length + 1) + D.deleteBound (π.length + cur.length) + 16) :=
      Nat.mul_le_mul_left _ (by omega)
    have hocc_split : (cur.count σ + 1) * (2 * Nat.log 2 (cur.length + 1) + 5) =
        cur.count σ * (2 * Nat.log 2 (cur.length + 1) + 5) +
          (2 * Nat.log 2 (cur.length + 1) + 5) := by rw [Nat.add_mul, Nat.one_mul]
    have hcnt_sum :
        cur.count σ * (2 * Nat.log 2 (cur.length + 1) + 5) + cur.count σ +
        cur.count σ * (16 * Nat.log 2 (cur.length + 1) +
          D.deleteBound (π.length + cur.length) + 10) =
        cur.count σ * (18 * Nat.log 2 (cur.length + 1) +
          D.deleteBound (π.length + cur.length) + 16) := by ring
    have hτ_split : (σ :: rest).length * (2 * Nat.log 2 (cur.length + 1) + 7) =
        rest.length * (2 * Nat.log 2 (cur.length + 1) + 7) +
          (2 * Nat.log 2 (cur.length + 1) + 7) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hproj_mul :
        (project cur (σ :: rest).toFinset).length *
          (18 * Nat.log 2 (cur.length + 1) + D.deleteBound (π.length + cur.length) + 16) =
        cur.count σ * (18 * Nat.log 2 (cur.length + 1) +
          D.deleteBound (π.length + cur.length) + 16) +
        (project (exclude cur {σ}) rest.toFinset).length *
          (18 * Nat.log 2 (cur.length + 1) + D.deleteBound (π.length + cur.length) + 16) := by
      rw [hproj_eq, Nat.add_mul]
    omega

/-! ### Timed Peeling Loop and `approxLCSTimed` (`alg:warmup`, `main.tex:396-407`) -/

private def peelLoopTimed (D : DynamicLDS α) (occY : OccIndex α) :
    ℕ → OccIndex α → D.State → List α → ℕ → TimeM ℕ (List α)
  | 0, _, _, best, _ => ⟨best, 1⟩
  | fuel + 1, occX, sX, best, bestLen =>
    if occX.orderTree.cachedSize = 0 then
      ⟨best, 1⟩
    else
      let q := D.queryTimed sX
      let lis := lisByOccTimed q.ret occY
      let candLen := lis.ret.length
      let best' := if bestLen < candLen then lis.ret else best
      let bestLen' := if bestLen < candLen then candLen else bestLen
      let exc := excludeSymbolsTimed D q.ret occX sX
      let tail := peelLoopTimed D occY fuel exc.ret.1 exc.ret.2 best' bestLen'
      ⟨tail.ret, q.time + lis.time + candLen + 1 + exc.time + tail.time⟩

private theorem length_project_union_exclude_disjoint (y xCur τ : List α)
    (hτ_sub : τ <+ xCur) :
    (project y τ.toFinset).length + (project y (exclude xCur τ.toFinset).toFinset).length =
      (project y xCur.toFinset).length := by
  rw [length_project_eq_sum_count, length_project_eq_sum_count, length_project_eq_sum_count]
  have hdisj : Disjoint (y.toFinset.filter (· ∈ τ.toFinset))
      (y.toFinset.filter (· ∈ (exclude xCur τ.toFinset).toFinset)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter, List.mem_toFinset, mem_exclude] at ha1 ha2
    exact ha2.2.2 ha1.2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, mem_exclude]
  constructor
  · rintro (⟨hay, haτ⟩ | ⟨hay, hax, _⟩)
    · exact ⟨hay, hτ_sub.subset haτ⟩
    · exact ⟨hay, hax⟩
  · rintro ⟨hay, hax⟩
    by_cases haτ : a ∈ τ
    · exact Or.inl ⟨hay, haτ⟩
    · exact Or.inr ⟨hay, hax, by simpa using haτ⟩

private theorem peelLoopTimed_spec (D : DynamicLDS α) {π x₀ y : List α} {occY : OccIndex α}
    (hrY : OccIndex.Rep y occY) :
    ∀ (fuel : ℕ) (xCur : List α) (occX : OccIndex α) (sX : D.State)
      (best : List α) (bestLen : ℕ),
      xCur.length ≤ fuel →
      OccIndex.Rep xCur occX →
      D.Rep π xCur sX →
      (∀ a ∈ xCur, a ∈ π) →
      xCur <+ x₀ →
      best <+ x₀ →
      best <+ y →
      bestLen = best.length →
      ∃ alds : List α → List α, IsTwoApproxLDS π alds ∧
        (peelLoopTimed D occY fuel occX sX best bestLen).ret <+ x₀ ∧
        (peelLoopTimed D occY fuel occX sX best bestLen).ret <+ y ∧
        (peelLoop alds y xCur best).length ≤
          (peelLoopTimed D occY fuel occX sX best bestLen).ret.length ∧
        (peelLoopTimed D occY fuel occX sX best bestLen).time ≤
          xCur.length *
            (2 * D.queryFactor + D.deleteBound (π.length + xCur.length) +
              20 * Nat.log 2 (xCur.length + 1) + 2 * Nat.log 2 (y.length + 1) + 39) +
          (project y xCur.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xCur occX sX best bestLen hfuel _ _ _ _ hbx hby _
    have hxnil : xCur = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxnil
    refine ⟨patienceLDSBy π, isTwoApproxLDS_patienceLDSBy π, hbx, hby, ?_, by simp [peelLoopTimed]⟩
    rw [peelLoop_nil]; simp [peelLoopTimed]
  | succ fuel ih =>
    intro xCur occX sX best bestLen hfuel hrX hsX hsub_π hx₀ hbx hby hblen
    have hsz_eq : occX.orderTree.cachedSize = xCur.length := hrX.orderSize_eq
    dsimp only [peelLoopTimed]
    by_cases hzero : occX.orderTree.cachedSize = 0
    · simp only [hzero, ↓reduceIte]
      have hxnil : xCur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxnil
      refine ⟨patienceLDSBy π, isTwoApproxLDS_patienceLDSBy π, hbx, hby, ?_, by simp⟩
      rw [peelLoop_nil]
    · simp only [hzero, ↓reduceIte]
      have hxne : xCur ≠ [] := fun h => hzero (by rw [hsz_eq, h, List.length_nil])
      obtain ⟨hτ_sub, hτ_mem, hτ_dec, hτ_approx, hqT⟩ := D.queryTimed_spec π xCur sX hsX
      set τ := (D.queryTimed sX).ret
      have hτ_nd : τ.Nodup := nodup_of_pairwise_rev_orderBy hτ_dec
      have hτ_pos : 1 ≤ τ.length := by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xCur hxne
        have h1 := one_le_ldsLengthBy_of_mem ha (hsub_π a ha)
        omega
      have hprojX_ge_τ : τ.length ≤ (project xCur τ.toFinset).length := by
        have hcnt : ∀ σ ∈ τ, 1 ≤ xCur.count σ := fun σ hσ =>
          List.count_pos_iff.mpr (hτ_sub.subset hσ)
        simpa using mul_le_length_project_of_forall_le_count hτ_nd hcnt
      set xNext := exclude xCur τ.toFinset
      have hsplitX : (project xCur τ.toFinset).length + xNext.length = xCur.length :=
        length_project_add_length_exclude xCur τ.toFinset
      have hxNext_lt : xNext.length < xCur.length := by omega
      obtain ⟨hlis_sub, hlis_pw, hlis_len, hlisT⟩ := lisByOccTimed_spec hrY hτ_nd
      set cand := (lisByOccTimed τ occY).ret
      have hcand_sub_x₀ : cand <+ x₀ := by
        have hmem_τ : ∀ a ∈ cand, a ∈ τ := fun a ha =>
          List.mem_toFinset.mp (mem_project.mp (hlis_sub.subset ha)).2
        exact ((sublist_of_pairwise_orderBy hτ_nd hmem_τ hlis_pw).trans hτ_sub).trans hx₀
      have hcand_sub_y : cand <+ y := hlis_sub.trans (project_sublist y _)
      have hcand_le_projY : cand.length ≤ (project y τ.toFinset).length := hlis_sub.length_le
      obtain ⟨hrX', hsX', hexcT⟩ := excludeSymbolsTimed_spec D τ xCur occX sX hτ_nd hrX hsX
      set best' := if bestLen < cand.length then cand else best
      set bestLen' := if bestLen < cand.length then cand.length else bestLen
      have hbx' : best' <+ x₀ := by dsimp only [best']; split_ifs <;> assumption
      have hby' : best' <+ y := by dsimp only [best']; split_ifs <;> assumption
      have hblen' : bestLen' = best'.length := by
        dsimp only [best', bestLen']; split_ifs <;> simp [hblen]
      have hsub_π' : ∀ a ∈ xNext, a ∈ π := fun a ha => hsub_π a ((exclude_sublist xCur _).subset ha)
      obtain ⟨aldsNext, haldsNext, hretX, hretY, hpeel_le, htailT⟩ :=
        ih xNext (excludeSymbolsTimed D τ occX sX).ret.1 (excludeSymbolsTimed D τ occX sX).ret.2
          best' bestLen' (by omega) hrX' hsX' hsub_π' ((exclude_sublist xCur _).trans hx₀)
          hbx' hby' hblen'
      let alds : List α → List α := fun z => if z = xCur then τ else aldsNext z
      have halds : IsTwoApproxLDS π alds := by
        intro z
        dsimp only [alds]
        split_ifs with hz
        · subst hz; exact ⟨hτ_sub, hτ_mem, hτ_dec, hτ_approx⟩
        · exact haldsNext z
      have hpeel_le_next : (peelLoop alds y xCur best).length ≤
          (peelLoop aldsNext y xNext best').length := by
        have halds_x : alds xCur = τ := by simp [alds]
        rw [peelLoop_step alds (by rw [halds_x]; exact hxNext_lt), halds_x]
        have hcongr : peelLoop alds y xNext (pickLonger best (patienceLISBy τ y)) =
            peelLoop aldsNext y xNext (pickLonger best (patienceLISBy τ y)) := by
          refine peelLoop_congr_alds_of_le y xNext _ fun z hz => ?_
          have hne : z ≠ xCur := fun heq => by rw [heq] at hz; omega
          simp [alds, hne]
        rw [hcongr]
        refine peelLoop_length_mono_best aldsNext y xNext _ _ ?_
        have hpat_len : (patienceLISBy τ y).length = cand.length := by
          rw [(patienceLISBy_spec τ y).2.2, hlis_len]
        rw [length_pickLonger, hpat_len]
        dsimp only [best']
        rw [hblen]
        split_ifs <;> omega
      refine ⟨alds, halds, hretX, hretY, hpeel_le_next.trans hpeel_le, ?_⟩
      -- Time accounting: `|xCur| = |Project(xCur, τ)| + |xNext|` and
      -- `|Project(y, xCur)| = |Project(y, τ)| + |Project(y, xNext)|`.
      have hsplitY : (project y τ.toFinset).length + (project y xNext.toFinset).length =
          (project y xCur.toFinset).length :=
        length_project_union_exclude_disjoint y xCur τ hτ_sub
      have hlogX : Nat.log 2 (xNext.length + 1) ≤ Nat.log 2 (xCur.length + 1) :=
        Nat.log_mono_right (by omega)
      have hdelM : D.deleteBound (π.length + xNext.length) ≤
          D.deleteBound (π.length + xCur.length) := D.deleteBound_mono (by omega)
      set P := (project xCur τ.toFinset).length
      set K := 2 * D.queryFactor + D.deleteBound (π.length + xCur.length) +
        20 * Nat.log 2 (xCur.length + 1) + 2 * Nat.log 2 (y.length + 1) + 39
      have htailX :
          xNext.length * (2 * D.queryFactor + D.deleteBound (π.length + xNext.length) +
            20 * Nat.log 2 (xNext.length + 1) + 2 * Nat.log 2 (y.length + 1) + 39) ≤
          xNext.length * K := Nat.mul_le_mul_left _ (by omega)
      have hstepX :
          D.queryFactor * (τ.length + 1) +
          τ.length * (2 * Nat.log 2 (y.length + 1) + 6) + 6 + 1 +
          τ.length * (2 * Nat.log 2 (xCur.length + 1) + 7) +
          P * (18 * Nat.log 2 (xCur.length + 1) + D.deleteBound (π.length + xCur.length) + 16) + 1 ≤
          P * K := by
        have hq : D.queryFactor * (τ.length + 1) ≤ P * (2 * D.queryFactor) := by
          have h1 : τ.length + 1 ≤ 2 * P := by omega
          calc
            D.queryFactor * (τ.length + 1) ≤ D.queryFactor * (2 * P) := Nat.mul_le_mul_left _ h1
            _ = P * (2 * D.queryFactor) := by ring
        have hτ1 : τ.length * (2 * Nat.log 2 (y.length + 1) + 6) ≤
            P * (2 * Nat.log 2 (y.length + 1) + 6) := Nat.mul_le_mul_right _ hprojX_ge_τ
        have hτ2 : τ.length * (2 * Nat.log 2 (xCur.length + 1) + 7) ≤
            P * (2 * Nat.log 2 (xCur.length + 1) + 7) := Nat.mul_le_mul_right _ hprojX_ge_τ
        have hconst : 8 ≤ P * 10 := by omega
        have hPK : P * K =
            P * (2 * D.queryFactor) +
            P * (2 * Nat.log 2 (y.length + 1) + 6) +
            P * (2 * Nat.log 2 (xCur.length + 1) + 7) +
            P * (18 * Nat.log 2 (xCur.length + 1) +
              D.deleteBound (π.length + xCur.length) + 16) +
            P * 10 := by
          dsimp only [K]; ring
        omega
      have hXsum : xCur.length * K = P * K + xNext.length * K := by
        rw [← hsplitX, Nat.add_mul]
      have hYsum :
          (project y xCur.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) =
          (project y τ.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) +
          (project y xNext.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) := by
        rw [← hsplitY, Nat.add_mul]
      have hYstep :
          (project y τ.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 15) + cand.length ≤
          (project y τ.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) := by
        have : (project y τ.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) =
            (project y τ.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 15) +
              (project y τ.toFinset).length := by ring
        omega
      dsimp only [cand, τ, xNext, best', bestLen'] at *
      omega

/-- Fully timed Algorithm 1 (`Approx-LCS(x, y)`, `alg:warmup`, `main.tex:396-407`) wired to
`OccIndex` (`lem:occ-ds`), `bestMatchTimed`, `rfTimed`, `lisByTimed`, `lisByOccTimed`, and
any `DynamicLDS` implementation `D`. -/
def approxLCSTimed (D : DynamicLDS α) (x y : List α) : TimeM ℕ (List α) :=
  let bm := bestMatchTimed x y
  let π := rfTimed x
  let lis0 := lisByTimed π.ret y
  let best0 := if bm.ret.length < lis0.ret.length then lis0.ret else bm.ret
  let best0Len := max bm.ret.length lis0.ret.length
  let occX := OccIndex.initTimed x
  let occY := OccIndex.initTimed y
  let sX := D.initTimed π.ret x
  let loop := peelLoopTimed D occY.ret x.length occX.ret sX.ret best0 best0Len
  ⟨loop.ret,
    bm.time + π.time + lis0.time + bm.ret.length + lis0.ret.length + 1 +
    occX.time + occY.time + sX.time + loop.time⟩

/-- Correctness, `4 n^{4/5}` approximation, and exact operation-count bound for
`approxLCSTimed D x y` (also returning the realizing `IsTwoApproxLDS` function `alds`). -/
theorem approxLCSTimed_spec (D : DynamicLDS α) (x y : List α) :
    let res := approxLCSTimed D x y
    res.ret <+ x ∧ res.ret <+ y ∧
    (∃ alds : List α → List α → List α, (∀ π, IsTwoApproxLDS π (alds π)) ∧
      (approxLCSWith alds x y).length ≤ res.ret.length) ∧
    (lcsLength x y : ℝ) ≤
      4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) * (res.ret.length : ℝ) ∧
    res.time ≤
      D.initBound (2 * (x.length + y.length)) +
      (x.length + y.length) *
        (2 * D.queryFactor + D.deleteBound (2 * (x.length + y.length)) +
          48 * Nat.log 2 (x.length + y.length + 1) + 92) + 20 := by
  set n := x.length + y.length
  obtain ⟨hbmX, hbmY, hbmMax, hbmT⟩ := bestMatchTimed_spec x y
  obtain ⟨hπEq, hπT⟩ := rfTimed_spec x
  have hπNd : (rfTimed x).ret.Nodup := hπEq ▸ nodup_rf x
  have hπSub : ∀ a ∈ x, a ∈ (rfTimed x).ret := fun a ha => hπEq ▸ mem_rf.mpr ha
  have hπLen : (rfTimed x).ret.length ≤ x.length := hπEq ▸ (rf_sublist x).length_le
  obtain ⟨hlis0_sub, hlis0_pw, hlis0_len, hlis0T⟩ := lisByTimed_spec hπNd y
  have hlis0_x : (lisByTimed (rfTimed x).ret y).ret <+ x := by
    have hmem : ∀ a ∈ (lisByTimed (rfTimed x).ret y).ret, a ∈ (rfTimed x).ret := fun a ha =>
      List.mem_toFinset.mp (mem_project.mp (hlis0_sub.subset ha)).2
    exact (sublist_of_pairwise_orderBy hπNd hmem hlis0_pw).trans (hπEq ▸ rf_sublist x)
  have hlis0_y : (lisByTimed (rfTimed x).ret y).ret <+ y :=
    hlis0_sub.trans (project_sublist y _)
  obtain ⟨hrX, hoccXT⟩ := OccIndex.initTimed_spec x
  obtain ⟨hrY, hoccYT⟩ := OccIndex.initTimed_spec y
  obtain ⟨hsX, hsXT⟩ := D.initTimed_spec (rfTimed x).ret x hπNd hπSub
  set best0 := if (bestMatchTimed x y).ret.length < (lisByTimed (rfTimed x).ret y).ret.length
    then (lisByTimed (rfTimed x).ret y).ret else (bestMatchTimed x y).ret
  have hbest0X : best0 <+ x := by dsimp only [best0]; split_ifs <;> assumption
  have hbest0Y : best0 <+ y := by dsimp only [best0]; split_ifs <;> assumption
  have hbest0Len : max (bestMatchTimed x y).ret.length (lisByTimed (rfTimed x).ret y).ret.length =
      best0.length := by dsimp only [best0]; split_ifs <;> omega
  obtain ⟨alds0, halds0, hretX, hretY, hpeel_le, hloopT⟩ :=
    peelLoopTimed_spec D hrY x.length x (OccIndex.initTimed x).ret
      (D.initTimed (rfTimed x).ret x).ret best0 _ le_rfl hrX hsX hπSub
      (List.Sublist.refl x) hbest0X hbest0Y hbest0Len
  -- Construct global `alds : List α → List α → List α` agreeing with `alds0` at `rf x`.
  let alds : List α → List α → List α := fun π => if π = rf x then alds0 else patienceLDSBy π
  have halds : ∀ π, IsTwoApproxLDS π (alds π) := by
    intro π
    dsimp only [alds]
    split_ifs with h
    · subst h; exact hπEq ▸ halds0
    · exact isTwoApproxLDS_patienceLDSBy π
  have hbm_ge : (bestMatch x y).length ≤ (bestMatchTimed x y).ret.length :=
    length_bestMatch_le_of_forall_matchCount_le hbmMax
  have hinit_le : (pickLonger (bestMatch x y) (patienceLISBy (rf x) y)).length ≤ best0.length := by
    have hpat : (patienceLISBy (rf x) y).length = (lisByTimed (rfTimed x).ret y).ret.length := by
      rw [(patienceLISBy_spec (rf x) y).2.2, hlis0_len, hπEq]
    rw [length_pickLonger, ← hbest0Len, ← hpat]
    exact max_le_max hbm_ge le_rfl
  have happrox_le : (approxLCSWith alds x y).length ≤ (approxLCSTimed D x y).ret.length := by
    rw [approxLCSWith_eq_peelLoop]
    have halds_rf : alds (rf x) = alds0 := by simp [alds]
    rw [halds_rf]
    exact (peelLoop_length_mono_best alds0 y x _ _ hinit_le).trans hpeel_le
  have happrox_bound : (lcsLength x y : ℝ) ≤
      4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) *
        ((approxLCSTimed D x y).ret.length : ℝ) := by
    have h1 := approxLCSWith_approx halds x y
    have h2 : ((approxLCSWith alds x y).length : ℝ) ≤ ((approxLCSTimed D x y).ret.length : ℝ) := by
      exact_mod_cast happrox_le
    have hpow_nn : (0 : ℝ) ≤ 4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hpow_nn)
  refine ⟨hretX, hretY, ⟨alds, halds, happrox_le⟩, happrox_bound, ?_⟩
  dsimp only [approxLCSTimed]
  have hlogX : Nat.log 2 (x.length + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  have hlogY : Nat.log 2 (y.length + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  have hlogπY : Nat.log 2 ((rfTimed x).ret.length + y.length + 1) ≤ Nat.log 2 (n + 1) :=
    Nat.log_mono_right (by omega)
  have hinitD : D.initBound ((rfTimed x).ret.length + x.length) ≤ D.initBound (2 * n) :=
    D.initBound_mono (by omega)
  have hdelD : D.deleteBound ((rfTimed x).ret.length + x.length) ≤ D.deleteBound (2 * n) :=
    D.deleteBound_mono (by omega)
  have hbm_len_le : (bestMatchTimed x y).ret.length ≤ x.length := hbmX.length_le
  have hlis0_len_le : (lisByTimed (rfTimed x).ret y).ret.length ≤ y.length := hlis0_y.length_le
  have hprojY_le : (project y x.toFinset).length ≤ y.length := (project_sublist y _).length_le
  have hπT' : (rfTimed x).time ≤ x.length * (4 * Nat.log 2 (n + 1) + 5) + 1 := by
    have := Nat.mul_le_mul_left x.length (show 4 * Nat.log 2 (x.length + 1) + 5 ≤
      4 * Nat.log 2 (n + 1) + 5 by omega)
    omega
  have hlis0T' : (lisByTimed (rfTimed x).ret y).time ≤ n * (3 * Nat.log 2 (n + 1) + 8) + 5 := by
    have := Nat.mul_le_mul (show (rfTimed x).ret.length + y.length ≤ n by omega)
      (show 3 * Nat.log 2 ((rfTimed x).ret.length + y.length + 1) + 8 ≤
        3 * Nat.log 2 (n + 1) + 8 by omega)
    omega
  have hoccXT' : (OccIndex.initTimed x).time ≤ x.length * (10 * Nat.log 2 (n + 1) + 4) + 1 := by
    have := Nat.mul_le_mul_left x.length (show 8 * Nat.log 2 (x.length + 1) + 4 ≤
      10 * Nat.log 2 (n + 1) + 4 by omega)
    omega
  have hoccYT' : (OccIndex.initTimed y).time ≤ y.length * (10 * Nat.log 2 (n + 1) + 4) + 1 := by
    have := Nat.mul_le_mul_left y.length (show 8 * Nat.log 2 (y.length + 1) + 4 ≤
      10 * Nat.log 2 (n + 1) + 4 by omega)
    omega
  have hloopX' :
      x.length * (2 * D.queryFactor + D.deleteBound ((rfTimed x).ret.length + x.length) +
        20 * Nat.log 2 (x.length + 1) + 2 * Nat.log 2 (y.length + 1) + 39) ≤
      x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 22 * Nat.log 2 (n + 1) + 39) :=
    Nat.mul_le_mul_left _ (by omega)
  have hloopY' :
      (project y x.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 16) ≤
      y.length * (5 * Nat.log 2 (n + 1) + 16) :=
    Nat.mul_le_mul hprojY_le (by omega)
  have hx_bound :
      x.length * (4 * Nat.log 2 (n + 1) + 5) + x.length * (10 * Nat.log 2 (n + 1) + 4) +
      x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 22 * Nat.log 2 (n + 1) + 39) +
      x.length ≤
      x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) := by
    have : x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) =
        x.length * (4 * Nat.log 2 (n + 1) + 5) + x.length * (10 * Nat.log 2 (n + 1) + 4) +
        x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 22 * Nat.log 2 (n + 1) + 39) +
        x.length + x.length * (3 * Nat.log 2 (n + 1) + 25) := by ring
    omega
  have hy_bound :
      y.length * (10 * Nat.log 2 (n + 1) + 4) + y.length * (5 * Nat.log 2 (n + 1) + 16) +
      y.length ≤
      y.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) := by
    have : y.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) =
        y.length * (10 * Nat.log 2 (n + 1) + 4) + y.length * (5 * Nat.log 2 (n + 1) + 16) +
        y.length + y.length * (2 * D.queryFactor + D.deleteBound (2 * n) +
          24 * Nat.log 2 (n + 1) + 53) := by ring
    omega
  have htotal :
      n * (6 * Nat.log 2 (n + 1) + 10) + n * (3 * Nat.log 2 (n + 1) + 8) +
      x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) +
      y.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) =
      n * (2 * D.queryFactor + D.deleteBound (2 * n) + 48 * Nat.log 2 (n + 1) + 92) := by
    have hxy : x.length + y.length = n := rfl
    have h1 : (x.length + y.length) *
        (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) =
        x.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) +
        y.length * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) :=
      Nat.add_mul _ _ _
    rw [hxy] at h1
    have h2 : n * (6 * Nat.log 2 (n + 1) + 10) + n * (3 * Nat.log 2 (n + 1) + 8) +
        n * (2 * D.queryFactor + D.deleteBound (2 * n) + 39 * Nat.log 2 (n + 1) + 74) =
        n * (2 * D.queryFactor + D.deleteBound (2 * n) + 48 * Nat.log 2 (n + 1) + 92) := by ring
    omega
  dsimp only [best0, n] at *
  omega

/-! ### Timed Algorithm 2 (`betterApproxLCSTimed`, `alg:better`, `main.tex:584-589`) -/

private def betterLoopTimed (D : DynamicLDS α) (x y : List α) :
    List ℕ → List α → ℕ → TimeM ℕ (List α)
  | [], best, _ => ⟨best, 1⟩
  | i :: rest, best, bestLen =>
    let x' := filterFreqAtLeastTimed x (2 ^ i)
    let cand := approxLCSTimed D x'.ret y
    let candLen := cand.ret.length
    let best' := if bestLen < candLen then cand.ret else best
    let bestLen' := if bestLen < candLen then candLen else bestLen
    let tail := betterLoopTimed D x y rest best' bestLen'
    ⟨tail.ret, x'.time + cand.time + candLen + 1 + tail.time⟩

private theorem betterLoopTimed_spec (D : DynamicLDS α) (x y : List α) :
    ∀ (is : List ℕ) (best : List α) (bestLen : ℕ),
      best <+ x → best <+ y → bestLen = best.length →
      let res := betterLoopTimed D x y is best bestLen
      res.ret <+ x ∧ res.ret <+ y ∧
      best.length ≤ res.ret.length ∧
      (∀ i ∈ is, ∃ alds : List α → List α → List α, (∀ π, IsTwoApproxLDS π (alds π)) ∧
        (approxLCSWith alds (project x (freqAtLeast x (2 ^ i))) y).length ≤ res.ret.length) ∧
      res.time ≤
        is.length *
          (D.initBound (2 * (x.length + y.length)) +
            (x.length + y.length) *
              (2 * D.queryFactor + D.deleteBound (2 * (x.length + y.length)) +
                54 * Nat.log 2 (x.length + y.length + 1) + 97) + 23) + 1 := by
  intro is
  induction is with
  | nil =>
    intro best bestLen hbx hby _
    exact ⟨hbx, hby, le_rfl, (fun _ h => nomatch h), by simp [betterLoopTimed]⟩
  | cons i rest ih =>
    intro best bestLen hbx hby hblen
    set n := x.length + y.length
    obtain ⟨hx'Eq, hx'T⟩ := filterFreqAtLeastTimed_spec x (2 ^ i)
    set x' := (filterFreqAtLeastTimed x (2 ^ i)).ret
    obtain ⟨hcandX', hcandY, ⟨alds_i, halds_i, hcandGe⟩, _, hcandT⟩ := approxLCSTimed_spec D x' y
    have hcandX : (approxLCSTimed D x' y).ret <+ x :=
      hcandX'.trans (hx'Eq ▸ project_sublist x _)
    set best' := if bestLen < (approxLCSTimed D x' y).ret.length
      then (approxLCSTimed D x' y).ret else best
    set bestLen' := if bestLen < (approxLCSTimed D x' y).ret.length
      then (approxLCSTimed D x' y).ret.length else bestLen
    have hbx' : best' <+ x := by dsimp only [best']; split_ifs <;> assumption
    have hby' : best' <+ y := by dsimp only [best']; split_ifs <;> assumption
    have hblen' : bestLen' = best'.length := by
      dsimp only [best', bestLen']; split_ifs <;> simp [hblen]
    obtain ⟨hretX, hretY, hbest'_le, hrest_mem, htailT⟩ := ih best' bestLen' hbx' hby' hblen'
    have hbest_le_best' : best.length ≤ best'.length := by
      dsimp only [best']; split_ifs <;> omega
    have hcand_le_best' : (approxLCSTimed D x' y).ret.length ≤ best'.length := by
      dsimp only [best']; split_ifs <;> omega
    refine ⟨hretX, hretY, hbest_le_best'.trans hbest'_le, ?_, ?_⟩
    · intro j hj
      dsimp only [betterLoopTimed]
      rcases List.mem_cons.mp hj with rfl | hrest
      · refine ⟨alds_i, halds_i, ?_⟩
        rw [← hx'Eq]
        exact hcandGe.trans (hcand_le_best'.trans hbest'_le)
      · exact hrest_mem j hrest
    · have hx'_len : x'.length ≤ x.length := hx'Eq ▸ (project_sublist x _).length_le
      have hcand_len_le : (approxLCSTimed D x' y).ret.length ≤ x.length := hcandX.length_le
      have hlogX : Nat.log 2 (x.length + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
      have hlog' : Nat.log 2 (x'.length + y.length + 1) ≤ Nat.log 2 (n + 1) :=
        Nat.log_mono_right (by omega)
      have hinitM : D.initBound (2 * (x'.length + y.length)) ≤ D.initBound (2 * n) :=
        D.initBound_mono (by omega)
      have hdelM : D.deleteBound (2 * (x'.length + y.length)) ≤ D.deleteBound (2 * n) :=
        D.deleteBound_mono (by omega)
      have hx'T' : (filterFreqAtLeastTimed x (2 ^ i)).time ≤
          n * (6 * Nat.log 2 (n + 1) + 4) + 2 := by
        have := Nat.mul_le_mul (show x.length ≤ n by omega)
          (show 6 * Nat.log 2 (x.length + 1) + 4 ≤ 6 * Nat.log 2 (n + 1) + 4 by omega)
        omega
      have hcandT' : (approxLCSTimed D x' y).time ≤
          D.initBound (2 * n) +
            n * (2 * D.queryFactor + D.deleteBound (2 * n) + 48 * Nat.log 2 (n + 1) + 92) + 20 := by
        have := Nat.mul_le_mul (show x'.length + y.length ≤ n by omega)
          (show 2 * D.queryFactor + D.deleteBound (2 * (x'.length + y.length)) +
              48 * Nat.log 2 (x'.length + y.length + 1) + 92 ≤
            2 * D.queryFactor + D.deleteBound (2 * n) + 48 * Nat.log 2 (n + 1) + 92 by omega)
        omega
      have hstep :
          n * (6 * Nat.log 2 (n + 1) + 4) +
          n * (2 * D.queryFactor + D.deleteBound (2 * n) + 48 * Nat.log 2 (n + 1) + 92) +
          n =
          n * (2 * D.queryFactor + D.deleteBound (2 * n) + 54 * Nat.log 2 (n + 1) + 97) := by ring
      dsimp only [betterLoopTimed]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [x', best', bestLen'] at hx'T' hcandT' hcand_len_le htailT
      omega

/-- Fully timed Algorithm 2 (`Better-Approx-LCS(x, y)`, `alg:better`, `main.tex:569-589`). -/
def betterApproxLCSTimed (D : DynamicLDS α) (x y : List α) : TimeM ℕ (List α) :=
  betterLoopTimed D x y (List.range (Nat.log 2 (x.length + y.length) + 1)) [] 0

/-- Correctness, `max(200, log₂ n) · n^{3/4}` approximation, and exact operation-count bound
for `betterApproxLCSTimed D x y` (`main.tex:584-593, 628-675`). -/
theorem betterApproxLCSTimed_spec (D : DynamicLDS α) {x y : List α}
    (hn : 2 ≤ x.length + y.length) :
    let res := betterApproxLCSTimed D x y
    res.ret <+ x ∧ res.ret <+ y ∧
    (lcsLength x y : ℝ) ≤
      max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
        ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (res.ret.length : ℝ) ∧
    res.time ≤
      (Nat.log 2 (x.length + y.length) + 1) *
        (D.initBound (2 * (x.length + y.length)) +
          (x.length + y.length) *
            (2 * D.queryFactor + D.deleteBound (2 * (x.length + y.length)) +
              54 * Nat.log 2 (x.length + y.length + 1) + 97) + 23) + 1 := by
  obtain ⟨hretX, hretY, _, hmem, ht⟩ :=
    betterLoopTimed_spec D x y (List.range (Nat.log 2 (x.length + y.length) + 1)) [] 0
      (List.nil_sublist x) (List.nil_sublist y) rfl
  obtain ⟨i, hi_le, hbound⟩ := exists_dyadic_approxLCSWith_approx (x := x) (y := y) hn
  obtain ⟨alds, halds, hle⟩ := hmem i (List.mem_range.mpr (Nat.lt_succ_of_le hi_le))
  have happrox :
      (lcsLength x y : ℝ) ≤
        max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
          ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
          ((betterApproxLCSTimed D x y).ret.length : ℝ) := by
    have hnonneg :
        (0 : ℝ) ≤ max 200 (Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) *
          ((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
      mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (hbound alds halds).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hnonneg)
  refine ⟨hretX, hretY, happrox, ?_⟩
  simpa [betterApproxLCSTimed] using ht

/-! ### Timed Exact DP for Small Inputs and Theorem `thm:main` -/

/-- Exact bottom-up DP step updating one suffix row of the LCS table in `O(|y|)` steps. -/
private def dpRowStepTimed (a : α) :
    List α → List (List α) → TimeM ℕ (List (List α))
  | [], _ => ⟨[[]], 1⟩
  | b :: ys, prevRow =>
    let tail := dpRowStepTimed a ys prevRow.tail
    let diag := prevRow.tail.headD []
    let down := prevRow.headD []
    let right := tail.ret.headD []
    let cell :=
      if a = b then a :: diag
      else if down.length ≤ right.length then right else down
    ⟨cell :: tail.ret, tail.time + 1⟩

private def dpTableTimed (y : List α) : List α → TimeM ℕ (List (List α))
  | [] => ⟨List.replicate (y.length + 1) [], y.length + 1⟩
  | a :: xs =>
    let prev := dpTableTimed y xs
    let row := dpRowStepTimed a y prev.ret
    ⟨row.ret, prev.time + row.time⟩

/-- Exact bottom-up dynamic-programming LCS returning an optimal common subsequence in
`O((|x| + 1) * (|y| + 1))` counted cell evaluations. -/
def exactLCSTimed (x y : List α) : TimeM ℕ (List α) :=
  let tbl := dpTableTimed y x
  ⟨tbl.ret.headD [], tbl.time + 1⟩

private theorem dpRowStepTimed_spec (a : α) (xs : List α) :
    ∀ (ys : List α) (prevRow : List (List α)),
      prevRow.length = ys.length + 1 →
      (∀ j ≤ ys.length,
        let w := prevRow.getD j []
        w <+ xs ∧ w <+ ys.drop j ∧ w.length = lcsLength xs (ys.drop j)) →
      let res := dpRowStepTimed a ys prevRow
      res.ret.length = ys.length + 1 ∧
      (∀ j ≤ ys.length,
        let w := res.ret.getD j []
        w <+ a :: xs ∧ w <+ ys.drop j ∧ w.length = lcsLength (a :: xs) (ys.drop j)) ∧
      res.time ≤ ys.length + 1 := by
  intro ys
  induction ys with
  | nil =>
    intro prevRow _ _
    refine ⟨rfl, fun j hj => ?_, by simp [dpRowStepTimed]⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [dpRowStepTimed, lcsLength_nil_right]
  | cons b rest ih =>
    intro prevRow hlen hinv
    have hprev_cons : ∃ d pr, prevRow = d :: pr := by
      cases prevRow with
      | nil => simp at hlen
      | cons d pr => exact ⟨d, pr, rfl⟩
    rcases hprev_cons with ⟨d, pr, rfl⟩
    have hpr_len : pr.length = rest.length + 1 := by simpa using hlen
    have hpr_inv : ∀ j ≤ rest.length,
        let w := pr.getD j []
        w <+ xs ∧ w <+ rest.drop j ∧ w.length = lcsLength xs (rest.drop j) := by
      intro j hj
      have := hinv (j + 1) (by simp; omega)
      simpa using this
    obtain ⟨htLen, htInv, htT⟩ := ih pr hpr_len hpr_inv
    have htail_cons : ∃ r0 tr, (dpRowStepTimed a rest pr).ret = r0 :: tr := by
      cases h : (dpRowStepTimed a rest pr).ret with
      | nil => rw [h] at htLen; simp at htLen
      | cons r0 tr => exact ⟨r0, tr, rfl⟩
    rcases htail_cons with ⟨r0, tr, htr⟩
    have hd_spec := hinv 0 (Nat.zero_le _)
    have hdiag_spec := hpr_inv 0 (Nat.zero_le _)
    have hr0_spec := htInv 0 (Nat.zero_le _)
    simp only [List.drop_zero, List.getD_cons_zero] at hd_spec
    simp only [List.drop_zero] at hdiag_spec hr0_spec
    have hdiag_eq : pr.headD [] = pr.getD 0 [] := by
      cases pr <;> rfl
    have hr0_eq : (dpRowStepTimed a rest pr).ret.headD [] = r0 := by rw [htr]; rfl
    have hr0_get : (dpRowStepTimed a rest pr).ret.getD 0 [] = r0 := by simp [htr]
    rw [hr0_get] at hr0_spec
    refine ⟨by simp [dpRowStepTimed, htLen], ?_, by simp [dpRowStepTimed]; omega⟩
    intro j hj
    cases j with
    | zero =>
      simp only [dpRowStepTimed, List.tail_cons, List.headD_cons, hdiag_eq, hr0_eq,
        List.getD_cons_zero, List.drop_zero, lcsLength_cons_cons]
      split_ifs with hab hle
      · subst hab
        exact ⟨hdiag_spec.1.cons_cons a, hdiag_spec.2.1.cons_cons a,
          by rw [List.length_cons, hdiag_spec.2.2]⟩
      · exact ⟨hr0_spec.1, hr0_spec.2.1.cons b, by
          rw [hr0_spec.2.2, max_eq_right (by rw [← hd_spec.2.2, ← hr0_spec.2.2]; exact hle)]⟩
      · exact ⟨hd_spec.1.cons a, hd_spec.2.1, by
          rw [hd_spec.2.2, max_eq_left (by rw [← hd_spec.2.2, ← hr0_spec.2.2]; omega)]⟩
    | succ k =>
      have hk : k ≤ rest.length := by simp at hj; omega
      simpa [dpRowStepTimed] using htInv k hk

private theorem dpTableTimed_spec (y : List α) :
    ∀ x : List α,
      let res := dpTableTimed y x
      res.ret.length = y.length + 1 ∧
      (∀ j ≤ y.length,
        let w := res.ret.getD j []
        w <+ x ∧ w <+ y.drop j ∧ w.length = lcsLength x (y.drop j)) ∧
      res.time ≤ (x.length + 1) * (y.length + 1) := by
  intro x
  induction x with
  | nil =>
    refine ⟨by simp [dpTableTimed], fun j hj => ?_, by simp [dpTableTimed]⟩
    simp [dpTableTimed, show j < y.length + 1 by omega, lcsLength_nil_left]
  | cons a rest ih =>
    obtain ⟨hplen, hpinv, hpt⟩ := ih
    obtain ⟨hrlen, hrinv, hrt⟩ := dpRowStepTimed_spec a rest y _ hplen hpinv
    refine ⟨hrlen, hrinv, ?_⟩
    dsimp only [dpTableTimed]
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Exactness and `O((|x| + 1) * (|y| + 1))` operation-count bound for `exactLCSTimed`. -/
theorem exactLCSTimed_spec (x y : List α) :
    (exactLCSTimed x y).ret <+ x ∧
    (exactLCSTimed x y).ret <+ y ∧
    (exactLCSTimed x y).ret.length = lcsLength x y ∧
    (exactLCSTimed x y).time ≤ (x.length + 1) * (y.length + 1) + 1 := by
  obtain ⟨_, hinv, ht⟩ := dpTableTimed_spec y x
  have h0 := hinv 0 (Nat.zero_le _)
  have hhead : (dpTableTimed y x).ret.headD [] = (dpTableTimed y x).ret.getD 0 [] := by
    cases (dpTableTimed y x).ret <;> rfl
  simp only [exactLCSTimed, hhead]
  simpa using ⟨h0.1, h0.2.1, h0.2.2, by omega⟩

/-- Timed main algorithm matching literal Theorem `thm:main` (`main.tex:214-216`): executes
`exactLCSTimed` for bounded small inputs `|x| + |y| < 2 ^ 200` and `betterApproxLCSTimed D`
for `|x| + |y| ≥ 2 ^ 200`. -/
def mainApproxLCSTimed (D : DynamicLDS α) (x y : List α) : TimeM ℕ (List α) :=
  if x.length + y.length < 2 ^ 200 then
    exactLCSTimed x y
  else
    betterApproxLCSTimed D x y

/-- **Theorem `thm:main`** (`main.tex:214-216`): given any `DynamicLDS` implementation `D`
with polylogarithmic initialization and deletion bounds (`lem:dynamic-lis`, `[GJ21]`), there
is a constant `K` (independent of `x, y`) such that for all sequences `x, y` with
`n = |x| + |y| ≥ 2`, `mainApproxLCSTimed D x y` deterministically returns a common
subsequence `L` of `x` and `y` satisfying `|L| ≥ |LCS(x, y)| / (n^{3/4} log₂ n)` in
`O(n · (log₂(n + 1) + 1)^(d + 2))` (`Õ(n)`) counted operations. -/
theorem thm_main_of_polylog_dynamicLDS (D : DynamicLDS α) {C₀ C₁ d : ℕ}
    (hinit : ∀ m, D.initBound m ≤ C₀ * m * (Nat.log 2 (m + 1) + 1) ^ d + C₀)
    (hdel : ∀ m, D.deleteBound m ≤ C₁ * (Nat.log 2 (m + 1) + 1) ^ d + C₁) :
    ∃ K : ℕ, ∀ x y : List α, 2 ≤ x.length + y.length →
      let res := mainApproxLCSTimed D x y
      res.ret <+ x ∧ res.ret <+ y ∧
      (lcsLength x y : ℝ) /
        (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
          Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤ (res.ret.length : ℝ) ∧
      res.time ≤ K * (x.length + y.length) *
        (Nat.log 2 (x.length + y.length + 1) + 1) ^ (d + 2) := by
  let K : ℕ :=
    (2 ^ 200 + 1) ^ 2 + 2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 180
  refine ⟨K, fun x y hn => ?_⟩
  set n := x.length + y.length
  have hlog_ge_one : 1 ≤ Nat.log 2 (n + 1) + 1 := Nat.succ_pos _
  have hpow_ge_one : 1 ≤ (Nat.log 2 (n + 1) + 1) ^ (d + 2) := Nat.one_le_pow _ _ hlog_ge_one
  unfold mainApproxLCSTimed
  split_ifs with hsmall
  · obtain ⟨hx, hy, hlen, ht⟩ := exactLCSTimed_spec x y
    refine ⟨hx, hy, ?_, ?_⟩
    · rw [hlen]
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h34_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow hn_ge_one (by norm_num)
      have hlog2_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      exact div_le_self (Nat.cast_nonneg _) (by nlinarith)
    · have ht_small : (x.length + 1) * (y.length + 1) + 1 ≤ (2 ^ 200 + 1) ^ 2 := by
        have hxlt : x.length + 1 ≤ 2 ^ 200 := by omega
        have hylt : y.length + 1 ≤ 2 ^ 200 := by omega
        have hmul : (x.length + 1) * (y.length + 1) ≤ 2 ^ 200 * 2 ^ 200 :=
          Nat.mul_le_mul hxlt hylt
        have hsq : (2 ^ 200 + 1) ^ 2 = 2 ^ 200 * 2 ^ 200 + 2 * 2 ^ 200 + 1 := by ring
        omega
      have h1 : (2 ^ 200 + 1) ^ 2 ≤ K := by dsimp only [K]; omega
      have h2 : K ≤ K * n * (Nat.log 2 (n + 1) + 1) ^ (d + 2) := by
        calc
          K = K * 1 * 1 := by ring
          _ ≤ K * n * (Nat.log 2 (n + 1) + 1) ^ (d + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left K (by omega)) hpow_ge_one
      exact (ht.trans ht_small).trans (h1.trans h2)
  · have hlarge : 2 ^ 200 ≤ n := Nat.le_of_not_lt hsmall
    obtain ⟨hx, hy, happrox, ht⟩ := betterApproxLCSTimed_spec D hn
    refine ⟨hx, hy, ?_, ?_⟩
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog200 : (200 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have hpowR : (2 : ℝ) ^ (200 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hlarge
        have hlogpow : Real.logb 2 ((2 : ℝ) ^ (200 : ℕ)) = (200 : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        rw [← hlogpow]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
      have hden_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) (by linarith)
      rw [div_le_iff₀ hden_pos]
      rw [max_eq_right hlog200] at happrox
      linarith
    · -- Bound `Nat.log 2 (2 * n + 1) + 1 ≤ 2 * (Nat.log 2 (n + 1) + 1)`.
      set L := Nat.log 2 (n + 1) + 1
      have hL_ge : 1 ≤ L := Nat.succ_pos _
      have hlog2n : Nat.log 2 (2 * n + 1) + 1 ≤ 2 * L := by
        have hle : 2 * n + 1 ≤ 2 * (n + 1) := by omega
        have h1 : Nat.log 2 (2 * n + 1) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right hle
        have h2 : Nat.log 2 (2 * (n + 1)) = Nat.log 2 (n + 1) + 1 := by
          rw [Nat.mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega : n + 1 ≠ 0)]
        omega
      have hpow2n : (Nat.log 2 (2 * n + 1) + 1) ^ d ≤ 2 ^ d * L ^ d := by
        calc
          (Nat.log 2 (2 * n + 1) + 1) ^ d ≤ (2 * L) ^ d := Nat.pow_le_pow_left hlog2n d
          _ = 2 ^ d * L ^ d := Nat.mul_pow 2 L d
      have hinit_le : D.initBound (2 * n) ≤ (2 ^ d * (2 * C₀) + C₀) * n * L ^ d := by
        have h1 := hinit (2 * n)
        have hmul1 : C₀ * (2 * n) * (Nat.log 2 (2 * n + 1) + 1) ^ d ≤
            C₀ * (2 * n) * (2 ^ d * L ^ d) := Nat.mul_le_mul_left _ hpow2n
        have hC0 : C₀ ≤ C₀ * n * L ^ d := by
          have : 1 ≤ n * L ^ d := Nat.mul_pos (by omega) (Nat.pow_pos hL_ge)
          calc C₀ = C₀ * 1 := (Nat.mul_one _).symm
            _ ≤ C₀ * (n * L ^ d) := Nat.mul_le_mul_left _ this
            _ = C₀ * n * L ^ d := (Nat.mul_assoc _ _ _).symm
        have heq : C₀ * (2 * n) * (2 ^ d * L ^ d) + C₀ * n * L ^ d =
            (2 ^ d * (2 * C₀) + C₀) * n * L ^ d := by ring
        omega
      have hdel_le : D.deleteBound (2 * n) ≤ (2 ^ d * C₁ + C₁) * L ^ d := by
        have h1 := hdel (2 * n)
        have hmul1 : C₁ * (Nat.log 2 (2 * n + 1) + 1) ^ d ≤ C₁ * (2 ^ d * L ^ d) :=
          Nat.mul_le_mul_left _ hpow2n
        have hC1 : C₁ ≤ C₁ * L ^ d := by
          calc C₁ = C₁ * 1 := (Nat.mul_one _).symm
            _ ≤ C₁ * L ^ d := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hL_ge)
        have heq : C₁ * (2 ^ d * L ^ d) + C₁ * L ^ d = (2 ^ d * C₁ + C₁) * L ^ d := by ring
        omega
      have hLd_le_Ld1 : L ^ d ≤ L ^ (d + 1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_right _ hL_ge
      have hL_le_Ld1 : L ≤ L ^ (d + 1) := by
        calc
          L = 1 * L := (Nat.one_mul L).symm
          _ ≤ L ^ d * L := Nat.mul_le_mul_right L (Nat.one_le_pow _ _ hL_ge)
          _ = L ^ (d + 1) := (pow_succ L d).symm
      have h1_le_Ld1 : 1 ≤ L ^ (d + 1) := Nat.one_le_pow _ _ hL_ge
      have hlog_n_le : Nat.log 2 n + 1 ≤ L := by
        have := Nat.log_mono_right (b := 2) (show n ≤ n + 1 by omega); omega
      have hinner :
          D.initBound (2 * n) +
            n * (2 * D.queryFactor + D.deleteBound (2 * n) + 54 * Nat.log 2 (n + 1) + 97) + 23 ≤
          (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 1) := by
        have hA : D.initBound (2 * n) ≤ (2 ^ d * (2 * C₀) + C₀) * n * L ^ (d + 1) :=
          hinit_le.trans (Nat.mul_le_mul_left _ hLd_le_Ld1)
        have hB : n * D.deleteBound (2 * n) ≤ (2 ^ d * C₁ + C₁) * n * L ^ (d + 1) := by
          calc
            n * D.deleteBound (2 * n) ≤ n * ((2 ^ d * C₁ + C₁) * L ^ d) :=
              Nat.mul_le_mul_left _ hdel_le
            _ = (2 ^ d * C₁ + C₁) * n * L ^ d := by ring
            _ ≤ (2 ^ d * C₁ + C₁) * n * L ^ (d + 1) := Nat.mul_le_mul_left _ hLd_le_Ld1
        have hC : n * (54 * Nat.log 2 (n + 1)) ≤ 54 * n * L ^ (d + 1) := by
          have : Nat.log 2 (n + 1) ≤ L ^ (d + 1) := (Nat.le_succ _).trans hL_le_Ld1
          calc
            n * (54 * Nat.log 2 (n + 1)) = 54 * n * Nat.log 2 (n + 1) := by ring
            _ ≤ 54 * n * L ^ (d + 1) := Nat.mul_le_mul_left _ this
        have hD : n * (2 * D.queryFactor + 97) + 23 ≤
            (2 * D.queryFactor + 120) * n * L ^ (d + 1) := by
          have h23 : 23 ≤ 23 * n := by omega
          have h1 : n * (2 * D.queryFactor + 97) + 23 ≤ (2 * D.queryFactor + 120) * n := by
            have : (2 * D.queryFactor + 120) * n = n * (2 * D.queryFactor + 97) + 23 * n := by ring
            omega
          calc
            n * (2 * D.queryFactor + 97) + 23 ≤ (2 * D.queryFactor + 120) * n * 1 := by omega
            _ ≤ (2 * D.queryFactor + 120) * n * L ^ (d + 1) := Nat.mul_le_mul_left _ h1_le_Ld1
        have hC0_le : C₀ ≤ 2 ^ d * C₀ :=
          Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
        have hC1_le : C₁ ≤ 2 ^ d * C₁ :=
          Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
        have hcoef :
            (2 ^ d * (2 * C₀) + C₀) + (2 ^ d * C₁ + C₁) + 54 + (2 * D.queryFactor + 120) ≤
            2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174 := by
          have : 2 ^ d * (3 * C₀ + 2 * C₁) =
              2 ^ d * (2 * C₀) + 2 ^ d * C₀ + 2 ^ d * C₁ + 2 ^ d * C₁ := by ring
          omega
        have hdist :
            n * (2 * D.queryFactor + D.deleteBound (2 * n) + 54 * Nat.log 2 (n + 1) + 97) =
            n * D.deleteBound (2 * n) + n * (54 * Nat.log 2 (n + 1)) +
              n * (2 * D.queryFactor + 97) := by ring
        have hsum_coef :
            ((2 ^ d * (2 * C₀) + C₀) + (2 ^ d * C₁ + C₁) + 54 + (2 * D.queryFactor + 120)) *
              (n * L ^ (d + 1)) =
            (2 ^ d * (2 * C₀) + C₀) * n * L ^ (d + 1) +
            (2 ^ d * C₁ + C₁) * n * L ^ (d + 1) +
            54 * n * L ^ (d + 1) +
            (2 * D.queryFactor + 120) * n * L ^ (d + 1) := by ring
        have hmul_coef :
            ((2 ^ d * (2 * C₀) + C₀) + (2 ^ d * C₁ + C₁) + 54 + (2 * D.queryFactor + 120)) *
              (n * L ^ (d + 1)) ≤
            (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * (n * L ^ (d + 1)) :=
          Nat.mul_le_mul_right _ hcoef
        have hassoc :
            (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * (n * L ^ (d + 1)) =
            (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 1) := by ring
        omega
      have hmul_outer :
          (Nat.log 2 n + 1) *
            (D.initBound (2 * n) +
              n * (2 * D.queryFactor + D.deleteBound (2 * n) + 54 * Nat.log 2 (n + 1) + 97) + 23) ≤
          L * ((2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 1)) :=
        Nat.mul_le_mul hlog_n_le hinner
      have hpow_eq :
          L * ((2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 1)) =
          (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 2) := by
        rw [pow_succ]; ring
      have hK_step :
          (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 2) + 1 ≤
          K * n * L ^ (d + 2) := by
        have h1 : 1 ≤ n * L ^ (d + 2) := Nat.mul_pos (by omega) hpow_ge_one
        have hK_ge : (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) + 1 ≤ K := by
          dsimp only [K]; omega
        have hmul := Nat.mul_le_mul_right (n * L ^ (d + 2)) hK_ge
        have hleft :
            ((2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) + 1) * (n * L ^ (d + 2)) =
            (2 ^ d * (3 * C₀ + 2 * C₁) + 2 * D.queryFactor + 174) * n * L ^ (d + 2) +
              n * L ^ (d + 2) := by ring
        have hright : K * (n * L ^ (d + 2)) = K * n * L ^ (d + 2) := by ring
        omega
      dsimp only [n] at hmul_outer hpow_eq hK_step ⊢
      omega

/-- Concrete unconditional instantiation of `mainApproxLCSTimed` using `patienceDynamicLDS`:
produces a common subsequence meeting the literal `n^{3/4} log₂ n` approximation ratio of
Theorem `thm:main` unconditionally under standard Lean axioms. -/
theorem mainApproxLCSTimed_patience_spec {x y : List α} (hn : 2 ≤ x.length + y.length) :
    let res := mainApproxLCSTimed (patienceDynamicLDS (α := α)) x y
    res.ret <+ x ∧ res.ret <+ y ∧
    (lcsLength x y : ℝ) /
      (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤ (res.ret.length : ℝ) := by
  unfold mainApproxLCSTimed
  split_ifs with hsmall
  · obtain ⟨hx, hy, hlen, _⟩ := exactLCSTimed_spec x y
    refine ⟨hx, hy, ?_⟩
    rw [hlen]
    set n := x.length + y.length
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h34_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hn_ge_one (by norm_num)
    have hlog2_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    exact div_le_self (Nat.cast_nonneg _) (by nlinarith)
  · have hlarge : 2 ^ 200 ≤ x.length + y.length := Nat.le_of_not_lt hsmall
    obtain ⟨hx, hy, happrox, _⟩ :=
      betterApproxLCSTimed_spec (patienceDynamicLDS (α := α)) hn
    refine ⟨hx, hy, ?_⟩
    set n := x.length + y.length
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog200 : (200 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hpowR : (2 : ℝ) ^ (200 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hlarge
      have hlogpow : Real.logb 2 ((2 : ℝ) ^ (200 : ℕ)) = (200 : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      rw [← hlogpow]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hn_pos _) (by linarith)
    rw [div_le_iff₀ hden_pos]
    rw [max_eq_right hlog200] at happrox
    linarith

/-! ### Unconditional Joint Non-Vacuity Witness -/

/-- Concrete unconditional joint non-vacuity witness on non-degenerate sequences of length `8`
over `ℕ`, simultaneously instantiating `OccIndex` (`lem:occ-ds`), `patienceDynamicLDS`,
`approxLCS`, `betterApproxLCS`, `mainApproxLCS`, and `mainApproxLCSTimed`. -/
theorem nonvacuity_witness :
    let x : List ℕ := [3, 1, 4, 1, 5, 9, 2, 6]
    let y : List ℕ := [2, 3, 5, 4, 1, 6, 9, 1]
    3 ≤ lcsLength x y ∧
    OccIndex.Rep x (OccIndex.initTimed x).ret ∧
    (patienceDynamicLDS (α := ℕ)).Rep (rf x) x
      ((patienceDynamicLDS (α := ℕ)).initTimed (rf x) x).ret ∧
    approxLCS x y <+ x ∧ approxLCS x y <+ y ∧
    betterApproxLCS x y <+ x ∧ betterApproxLCS x y <+ y ∧
    (mainApproxLCSTimed (patienceDynamicLDS (α := ℕ)) x y).ret <+ x ∧
    (mainApproxLCSTimed (patienceDynamicLDS (α := ℕ)) x y).ret <+ y ∧
    (lcsLength x y : ℝ) /
      (((x.length + y.length : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        Real.logb 2 ((x.length + y.length : ℕ) : ℝ)) ≤
      ((mainApproxLCSTimed (patienceDynamicLDS (α := ℕ)) x y).ret.length : ℝ) := by
  let x : List ℕ := [3, 1, 4, 1, 5, 9, 2, 6]
  let y : List ℕ := [2, 3, 5, 4, 1, 6, 9, 1]
  have hw_sub_x : ([3, 4, 1, 6] : List ℕ) <+ x := by decide
  have hw_sub_y : ([3, 4, 1, 6] : List ℕ) <+ y := by decide
  have hlcs3 : 3 ≤ lcsLength x y := by
    have h4 : ([3, 4, 1, 6] : List ℕ).length ≤ lcsLength x y :=
      length_le_lcsLength hw_sub_x hw_sub_y
    simp at h4
    omega
  have hocc := (OccIndex.initTimed_spec x).1
  have hdyn := ((patienceDynamicLDS (α := ℕ)).initTimed_spec (rf x) x (nodup_rf x)
    (fun _ ha => mem_rf.mpr ha)).1
  have ha := approxLCS_correct x y
  have hb := betterApproxLCS_correct x y
  have hm := mainApproxLCSTimed_patience_spec (x := x) (y := y) (by decide)
  exact ⟨hlcs3, hocc, hdyn, ha.1, ha.2, hb.1, hb.2, hm.1, hm.2.1, hm.2.2⟩

end

end Papers.arxiv_2507_22486
