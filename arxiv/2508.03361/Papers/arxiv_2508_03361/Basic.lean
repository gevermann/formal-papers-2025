module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Order
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Temporal Graphs, Random Spanning Tree Models, and Exploration Basics

Core definitions and elementary properties for the formalization of Baguley, Göbel, Klodt,
Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`).

## Main declarations

- `TemporalGraph`: infinite sequence `ℕ → SimpleGraph V` of static snapshots on vertex set `V`.
- `AlwaysConnected`, `shift`, `reversePrefix`: temporal graph predicates and snapshot operations.
- `TemporalWalk`, `ReachableIn`, `reachableSet`: chronological walks and reachability sets $R_t(S)$.
- `alwaysConnected_reachable_of_card_le`: any vertex reaches any other vertex in $n - 1$ (hence $n$)
  snapshots of an always-connected $n$-vertex temporal graph (`lem:EHKwalk`).
- `visitTimeFrom`, `visitTime`, `texpFrom`, `texp`, `texpMin`: offline exploration times
  $T_{\mathcal{G}}(R)$ and $\mathrm{Texp}(\mathcal{G})$.
- `rstMeasure`, `uniformOnFinset`: i.i.d. snapshot product measure for Random Spanning Tree (RST)
  models $(\mathcal{T}, \mu)$, with shift-invariance and prefix-reversal invariance.
- `StochDom`: stochastic dominance $X \succeq Y$.
- `OnlineExplorer`, `OnlineExplorer.oexp`: online exploration algorithms and
  $\mathrm{Oexp}_A(\mathcal{G})$.
- `DegreeUpperConjecture`, `GreedyApproxConjecture`, `HalfStarsConjecture`: open conjectures stated
  in the paper (`con:degree-upper`, `con:greedy-approx`, `conj:half-stars`).

## Source correspondence

- Section 1 (`arXiv:2508.03361v1`, `main.tex` L106–112, L277–284, L337–343): RST model,
  `con:degree-upper`, `con:greedy-approx`.
- Section 2 (`arXiv:2508.03361v1`, `main.tex` L356–395): temporal graphs, temporal walks,
  reachability, exploration time, online exploration, `lem:EHKwalk`, stochastic dominance.
- Section 5.2 (`arXiv:2508.03361v1`, `main.tex` L1534–1537): `conj:half-stars`.
-/

@[expose] public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Temporal graphs and snapshot transformations -/

/-- A temporal graph on vertex set `V` is an infinite sequence of static simple graphs
(snapshots) indexed by time steps `t : ℕ` (0-indexed; snapshot `t` corresponds to the
`(t + 1)`-th snapshot in 1-indexed notation). -/
abbrev TemporalGraph (V : Type*) : Type _ := ℕ → SimpleGraph V

/-- A temporal graph is *always-connected* if every snapshot is a connected graph. -/
def AlwaysConnected {V : Type*} (G : TemporalGraph V) : Prop :=
  ∀ t : ℕ, (G t).Connected

theorem alwaysConnected_def {V : Type*} (G : TemporalGraph V) :
    AlwaysConnected G = ∀ t : ℕ, (G t).Connected := rfl

@[simp]
theorem alwaysConnected_iff {V : Type*} (G : TemporalGraph V) :
    AlwaysConnected G ↔ ∀ t : ℕ, (G t).Connected := Iff.rfl

/-- Shift a temporal graph forward by `k` snapshots, corresponding to
$\mathcal{G}_{[k+1,\infty)}$. -/
def shift {V : Type*} (G : TemporalGraph V) (k : ℕ) : TemporalGraph V :=
  fun t ↦ G (k + t)

theorem shift_def {V : Type*} (G : TemporalGraph V) (k : ℕ) :
    shift G k = fun t ↦ G (k + t) := rfl

@[simp]
theorem shift_apply {V : Type*} (G : TemporalGraph V) (k t : ℕ) :
    shift G k t = G (k + t) := rfl

@[simp]
theorem shift_zero {V : Type*} (G : TemporalGraph V) : shift G 0 = G := by
  ext t u v
  simp [shift]

theorem shift_shift {V : Type*} (G : TemporalGraph V) (k₁ k₂ : ℕ) :
    shift (shift G k₁) k₂ = shift G (k₁ + k₂) := by
  ext t u v
  simp [shift, Nat.add_assoc]

theorem AlwaysConnected.shift {V : Type*} {G : TemporalGraph V} (hG : AlwaysConnected G) (k : ℕ) :
    AlwaysConnected (shift G k) :=
  fun t ↦ hG (k + t)

/-- Involution on `ℕ` reversing `{0, ..., T - 1}` and fixing all `t ≥ T`. -/
def reversePrefixEquiv (T : ℕ) : ℕ ≃ ℕ where
  toFun t := if t < T then T - 1 - t else t
  invFun t := if t < T then T - 1 - t else t
  left_inv t := by
    by_cases ht : t < T
    · have h1 : T - 1 - t < T := by omega
      simp [ht, h1]
      omega
    · simp [ht]
  right_inv t := by
    by_cases ht : t < T
    · have h1 : T - 1 - t < T := by omega
      simp [ht, h1]
      omega
    · simp [ht]

@[simp]
theorem reversePrefixEquiv_apply_of_lt {T t : ℕ} (ht : t < T) :
    reversePrefixEquiv T t = T - 1 - t := by
  simp [reversePrefixEquiv, ht]

@[simp]
theorem reversePrefixEquiv_apply_of_ge {T t : ℕ} (ht : T ≤ t) :
    reversePrefixEquiv T t = t := by
  simp [reversePrefixEquiv, Nat.not_lt.mpr ht]

@[simp]
theorem reversePrefixEquiv_involutive (T t : ℕ) :
    reversePrefixEquiv T (reversePrefixEquiv T t) = t :=
  (reversePrefixEquiv T).left_inv t

/-- Reverse the first `T` snapshots of a temporal graph, leaving later snapshots unchanged. -/
def reversePrefix {V : Type*} (G : TemporalGraph V) (T : ℕ) : TemporalGraph V :=
  fun t ↦ G (reversePrefixEquiv T t)

theorem reversePrefix_def {V : Type*} (G : TemporalGraph V) (T : ℕ) :
    reversePrefix G T = fun t ↦ G (reversePrefixEquiv T t) := rfl

@[simp]
theorem reversePrefix_apply {V : Type*} (G : TemporalGraph V) (T t : ℕ) :
    reversePrefix G T t = G (reversePrefixEquiv T t) := rfl

@[simp]
theorem reversePrefix_reversePrefix {V : Type*} (G : TemporalGraph V) (T : ℕ) :
    reversePrefix (reversePrefix G T) T = G := by
  ext t u v
  simp [reversePrefix]

theorem AlwaysConnected.reversePrefix {V : Type*} {G : TemporalGraph V}
    (hG : AlwaysConnected G) (T : ℕ) : AlwaysConnected (reversePrefix G T) :=
  fun t ↦ hG (reversePrefixEquiv T t)

/-! ### Temporal walks and reachability -/

/-- A temporal walk from `u` to `v` in `G` using only edges from the first `T` snapshots
(at strictly increasing time steps `< T`). -/
structure TemporalWalk {V : Type*} (G : TemporalGraph V) (T : ℕ) (u v : V) where
  /-- Number of time-edges traversed. -/
  length : ℕ
  /-- Sequence of visited vertices. -/
  verts : Fin (length + 1) → V
  /-- Strictly increasing sequence of snapshot indices `< T`. -/
  times : Fin length → ℕ
  /-- The walk starts at `u`. -/
  start_eq : verts 0 = u
  /-- The walk ends at `v`. -/
  end_eq : verts (Fin.last length) = v
  /-- Every time-edge lies within the first `T` snapshots. -/
  times_lt : ∀ i, times i < T
  /-- Time-edges are traversed in strictly increasing chronological order. -/
  times_strictMono : StrictMono times
  /-- Each step uses an edge present in the corresponding snapshot. -/
  adj : ∀ i : Fin length, (G (times i)).Adj (verts i.castSucc) (verts i.succ)

namespace TemporalWalk

/-- The set of vertices visited by a temporal walk. -/
def visited {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v : V}
    (w : TemporalWalk G T u v) : Set V :=
  Set.range w.verts

theorem visited_def {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v : V}
    (w : TemporalWalk G T u v) : w.visited = Set.range w.verts := rfl

theorem start_mem_visited {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v : V}
    (w : TemporalWalk G T u v) : u ∈ w.visited :=
  ⟨0, w.start_eq⟩

theorem end_mem_visited {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v : V}
    (w : TemporalWalk G T u v) : v ∈ w.visited :=
  ⟨Fin.last w.length, w.end_eq⟩

/-- The zero-length temporal walk staying at vertex `u`. -/
def nil {V : Type*} (G : TemporalGraph V) (T : ℕ) (u : V) : TemporalWalk G T u u where
  length := 0
  verts _ := u
  times i := Fin.elim0 i
  start_eq := rfl
  end_eq := rfl
  times_lt i := Fin.elim0 i
  times_strictMono i := Fin.elim0 i
  adj i := Fin.elim0 i

@[simp]
theorem visited_nil {V : Type*} (G : TemporalGraph V) (T : ℕ) (u : V) :
    (nil G T u).visited = {u} := by
  ext x
  simp [visited, nil, eq_comm]

/-- A single-edge temporal walk using an edge at snapshot `t < T`. -/
def single {V : Type*} {G : TemporalGraph V} {T t : ℕ} (ht : t < T) {u v : V}
    (h : (G t).Adj u v) : TemporalWalk G T u v where
  length := 1
  verts i := if i.1 = 0 then u else v
  times _ := t
  start_eq := rfl
  end_eq := rfl
  times_lt _ := ht
  times_strictMono i j hij := by omega
  adj i := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h

/-- Monotonicity of a temporal walk with respect to increasing the time horizon `T`. -/
def mono {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) {u v : V}
    (w : TemporalWalk G T₁ u v) : TemporalWalk G T₂ u v where
  length := w.length
  verts := w.verts
  times := w.times
  start_eq := w.start_eq
  end_eq := w.end_eq
  times_lt i := lt_of_lt_of_le (w.times_lt i) h
  times_strictMono := w.times_strictMono
  adj := w.adj

@[simp]
theorem visited_mono {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) {u v : V}
    (w : TemporalWalk G T₁ u v) : (w.mono h).visited = w.visited := rfl

/-- Concatenate a walk in the first `T₁` snapshots with a walk in the next `T₂` snapshots. -/
def appendShift {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} {u v x : V}
    (w₁ : TemporalWalk G T₁ u v) (w₂ : TemporalWalk (shift G T₁) T₂ v x) :
    TemporalWalk G (T₁ + T₂) u x where
  length := w₁.length + w₂.length
  verts i :=
    if h : i.1 ≤ w₁.length then
      w₁.verts ⟨i.1, Nat.lt_succ_of_le h⟩
    else
      w₂.verts ⟨i.1 - w₁.length, by omega⟩
  times i :=
    if h : i.1 < w₁.length then
      w₁.times ⟨i.1, h⟩
    else
      T₁ + w₂.times ⟨i.1 - w₁.length, by omega⟩
  start_eq := by simp [w₁.start_eq]
  end_eq := by
    by_cases h2 : w₂.length = 0
    · simp only [Fin.val_last, h2, Nat.add_zero, le_refl, ↓reduceDIte]
      have h0 : (0 : Fin (w₂.length + 1)) = Fin.last w₂.length := by ext; simp [h2]
      have hvx : v = x := by rw [← w₂.start_eq, h0, w₂.end_eq]
      exact w₁.end_eq.trans hvx
    · have hnot : ¬ (w₁.length + w₂.length ≤ w₁.length) := by omega
      simp only [Fin.val_last, hnot, ↓reduceDIte]
      have hidx : (⟨w₁.length + w₂.length - w₁.length, by omega⟩ : Fin (w₂.length + 1)) =
          Fin.last w₂.length := by
        ext; simp
      rw [hidx, w₂.end_eq]
  times_lt i := by
    by_cases h : i.1 < w₁.length
    · simp only [h, ↓reduceDIte]
      exact Nat.lt_add_right T₂ (w₁.times_lt ⟨i.1, h⟩)
    · simp only [h, ↓reduceDIte]
      exact Nat.add_lt_add_left (w₂.times_lt ⟨i.1 - w₁.length, by omega⟩) T₁
  times_strictMono i j hij := by
    by_cases hi : i.1 < w₁.length <;> by_cases hj : j.1 < w₁.length
    · simp only [hi, hj, ↓reduceDIte]
      exact w₁.times_strictMono (Fin.mk_lt_mk.mpr hij)
    · simp only [hi, hj, ↓reduceDIte]
      exact lt_of_lt_of_le (w₁.times_lt ⟨i.1, hi⟩) (Nat.le_add_right T₁ _)
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      exact Nat.add_lt_add_left (w₂.times_strictMono (Fin.mk_lt_mk.mpr (by omega))) T₁
  adj i := by
    by_cases h : i.1 < w₁.length
    · have h1 : i.castSucc.1 ≤ w₁.length := le_of_lt h
      have h2 : i.succ.1 ≤ w₁.length := h
      simp only [h, h1, h2, ↓reduceDIte]
      exact w₁.adj ⟨i.1, h⟩
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ i.succ.1 ≤ w₁.length := by simp; omega
      by_cases heq : i.1 = w₁.length
      · have h1 : i.castSucc.1 ≤ w₁.length := by simp [heq]
        simp only [h1, h2, ↓reduceDIte]
        have he1 : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (w₁.length + 1)) =
            Fin.last w₁.length := by ext; simp [heq]
        have he2 : (⟨i.succ.1 - w₁.length, by omega⟩ : Fin (w₂.length + 1)) =
            (⟨0, by omega⟩ : Fin w₂.length).succ := by ext; simp [heq]
        have he3 : (⟨i.1 - w₁.length, by omega⟩ : Fin w₂.length) = ⟨0, by omega⟩ := by
          ext; simp [heq]
        have h0 := w₂.adj ⟨0, by omega⟩
        have h0c : (⟨0, by omega⟩ : Fin w₂.length).castSucc = 0 := by ext; rfl
        rw [h0c, w₂.start_eq, shift_apply] at h0
        rw [he1, w₁.end_eq, he2, he3]
        exact h0
      · have h1 : ¬ i.castSucc.1 ≤ w₁.length := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have ha := w₂.adj ⟨i.1 - w₁.length, by omega⟩
        have hc1 : (⟨i.1 - w₁.length, by omega⟩ : Fin w₂.length).castSucc =
            ⟨i.castSucc.1 - w₁.length, by omega⟩ := by ext; simp
        have hc2 : (⟨i.1 - w₁.length, by omega⟩ : Fin w₂.length).succ =
            ⟨i.succ.1 - w₁.length, by omega⟩ := by ext; simp; omega
        rw [← hc1, ← hc2]
        exact ha

theorem visited_appendShift {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} {u v x : V}
    (w₁ : TemporalWalk G T₁ u v) (w₂ : TemporalWalk (shift G T₁) T₂ v x) :
    (w₁.appendShift w₂).visited = w₁.visited ∪ w₂.visited := by
  ext z
  simp only [visited, Set.mem_range, Set.mem_union, appendShift]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.1 ≤ w₁.length
    · left; exact ⟨⟨i.1, Nat.lt_succ_of_le h⟩, by simp [h]⟩
    · right; exact ⟨⟨i.1 - w₁.length, by omega⟩, by simp [h]⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      have hi : i.1 ≤ w₁.length := Nat.le_of_lt_succ i.2
      simp [hi]
    · by_cases hj : j.1 = 0
      · refine ⟨⟨w₁.length, by omega⟩, ?_⟩
        simp only [le_refl, ↓reduceDIte]
        have hj0 : j = 0 := Fin.ext hj
        subst hj0
        exact w₁.end_eq.trans w₂.start_eq.symm
      · refine ⟨⟨w₁.length + j.1, by omega⟩, ?_⟩
        have hnot : ¬ (w₁.length + j.1 ≤ w₁.length) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : (⟨w₁.length + j.1 - w₁.length, by omega⟩ : Fin (w₂.length + 1)) = j := by
          ext; simp
        rw [hidx]

/-- Reverse a temporal walk in `G` over the first `T` snapshots into a temporal walk in
`reversePrefix G T`. -/
def reverse {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v : V}
    (w : TemporalWalk G T u v) : TemporalWalk (reversePrefix G T) T v u where
  length := w.length
  verts i := w.verts i.rev
  times i := T - 1 - w.times i.rev
  start_eq := by simp [w.end_eq]
  end_eq := by simp [w.start_eq]
  times_lt i := by
    have := w.times_lt i.rev
    omega
  times_strictMono i j hij := by
    dsimp only
    have hlt : w.times j.rev < w.times i.rev := w.times_strictMono (Fin.rev_lt_rev.mpr hij)
    have hltT : w.times i.rev < T := w.times_lt i.rev
    omega
  adj i := by
    have ht : w.times i.rev < T := w.times_lt i.rev
    have hrev_t : T - 1 - w.times i.rev < T := by omega
    rw [reversePrefix_apply, reversePrefixEquiv_apply_of_lt hrev_t]
    have hcancel : T - 1 - (T - 1 - w.times i.rev) = w.times i.rev := by omega
    rw [hcancel]
    have h1 : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    have h2 : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    rw [h1, h2]
    exact (w.adj i.rev).symm

/-- Extend a temporal walk by a single edge at snapshot `T`. -/
def snoc {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v x : V}
    (w : TemporalWalk G T u v) (h : (G T).Adj v x) : TemporalWalk G (T + 1) u x :=
  w.appendShift (single (T := 1) (t := 0) Nat.zero_lt_one (by simpa [shift] using h))

theorem visited_snoc {V : Type*} {G : TemporalGraph V} {T : ℕ} {u v x : V}
    (w : TemporalWalk G T u v) (h : (G T).Adj v x) :
    (w.snoc h).visited = w.visited ∪ {x} := by
  rw [snoc, visited_appendShift]
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, visited, single, Set.mem_range]
  constructor
  · rintro (hz | ⟨i, rfl⟩)
    · exact Or.inl hz
    · split_ifs
      · left; exact ⟨Fin.last w.length, w.end_eq⟩
      · right; rfl
  · rintro (hz | rfl)
    · exact Or.inl hz
    · right; exact ⟨1, by simp⟩

/-- Split a temporal walk in `T₁ + T₂` snapshots at time `T₁` into a walk in the first `T₁`
snapshots and a walk in `shift G T₁` of duration `T₂`. -/
theorem splitAt {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} {u v : V}
    (w : TemporalWalk G (T₁ + T₂) u v) :
    ∃ x, Nonempty (TemporalWalk G T₁ u x) ∧ Nonempty (TemporalWalk (shift G T₁) T₂ x v) := by
  classical
  let S : Finset (Fin w.length) := Finset.univ.filter (fun i ↦ w.times i < T₁)
  let m : ℕ := S.card
  have hm_le : m ≤ w.length := by
    calc S.card ≤ (Finset.univ : Finset (Fin w.length)).card := Finset.card_le_univ S
      _ = w.length := Fintype.card_fin w.length
  have hprefix : ∀ i : Fin w.length, w.times i < T₁ ↔ i.1 < m := by
    have hdown : ∀ i j : Fin w.length, i ≤ j → w.times j < T₁ → w.times i < T₁ :=
      fun i j hij hj ↦ lt_of_le_of_lt (w.times_strictMono.monotone hij) hj
    have hS_eq : S = Finset.univ.filter (fun i : Fin w.length ↦ i.1 < m) := by
      by_cases hne : S.Nonempty
      · let imax := S.max' hne
        have himax : ∀ i : Fin w.length, i ∈ S ↔ i ≤ imax := by
          intro i
          constructor
          · exact fun hi ↦ S.le_max' i hi
          · intro hi
            have hm_mem : w.times imax < T₁ := (Finset.mem_filter.mp (S.max'_mem hne)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdown i imax hi hm_mem⟩
        have hm_eq : m = imax.1 + 1 := by
          have hcard : S = Finset.Iic imax := by
            ext i; simp [himax]
          rw [show m = S.card from rfl, hcard, Fin.card_Iic]
        ext i
        rw [himax, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Fin.le_iff_val_le_val, hm_eq, Nat.lt_succ_iff]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hm0 : m = 0 := by simp [m, hne]
        ext i
        simp [hne, hm0]
    intro i
    have hmem : i ∈ S ↔ i.1 < m := by
      rw [hS_eq, Finset.mem_filter]
      simp
    simpa [S] using hmem
  have hge_of_add : ∀ i : Fin (w.length - m), T₁ ≤ w.times ⟨m + i.1, by omega⟩ := by
    intro i
    have hnot : ¬ (⟨m + i.1, by omega⟩ : Fin w.length).1 < m := by simp
    exact Nat.not_lt.mp ((hprefix ⟨m + i.1, by omega⟩).not.mpr hnot)
  refine ⟨w.verts ⟨m, Nat.lt_succ_of_le hm_le⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { length := m
        verts := fun i ↦ w.verts ⟨i.1, by omega⟩
        times := fun i ↦ w.times ⟨i.1, by omega⟩
        start_eq := w.start_eq
        end_eq := rfl
        times_lt := fun i ↦ (hprefix ⟨i.1, by omega⟩).mpr i.2
        times_strictMono := fun i j hij ↦ w.times_strictMono (Fin.mk_lt_mk.mpr hij)
        adj := fun i ↦ w.adj ⟨i.1, by omega⟩ }
  · exact
      { length := w.length - m
        verts := fun i ↦ w.verts ⟨m + i.1, by omega⟩
        times := fun i ↦ w.times ⟨m + i.1, by omega⟩ - T₁
        start_eq := by simp
        end_eq := by
          have hlast : (⟨m + (Fin.last (w.length - m)).1, by omega⟩ : Fin (w.length + 1)) =
              Fin.last w.length := by ext; simp; omega
          rw [hlast, w.end_eq]
        times_lt := fun i ↦ by
          have hlt := w.times_lt ⟨m + i.1, by omega⟩
          have hge := hge_of_add i
          omega
        times_strictMono := fun i j hij ↦ by
          dsimp only
          have hge := hge_of_add i
          have hlt := w.times_strictMono (a := ⟨m + i.1, by omega⟩) (b := ⟨m + j.1, by omega⟩)
            (Fin.mk_lt_mk.mpr (by omega))
          omega
        adj := fun i ↦ by
          have hge := hge_of_add i
          simp only [shift_apply]
          rw [Nat.add_sub_of_le hge]
          have ha := w.adj ⟨m + i.1, by omega⟩
          have hc1 : (⟨m + i.1, by omega⟩ : Fin w.length).castSucc =
              ⟨m + i.castSucc.1, by omega⟩ := by ext; simp
          have hc2 : (⟨m + i.1, by omega⟩ : Fin w.length).succ =
              ⟨m + i.succ.1, by omega⟩ := by ext; simp; omega
          rw [← hc1, ← hc2]
          exact ha }

end TemporalWalk

/-- Vertex `v` is reachable from `u` in `G` within the first `T` snapshots. -/
def ReachableIn {V : Type*} (G : TemporalGraph V) (T : ℕ) (u v : V) : Prop :=
  Nonempty (TemporalWalk G T u v)

theorem reachableIn_def {V : Type*} (G : TemporalGraph V) (T : ℕ) (u v : V) :
    ReachableIn G T u v = Nonempty (TemporalWalk G T u v) := rfl

@[simp]
theorem reachableIn_refl {V : Type*} (G : TemporalGraph V) (T : ℕ) (u : V) :
    ReachableIn G T u u :=
  ⟨TemporalWalk.nil G T u⟩

theorem reachableIn_zero_iff {V : Type*} (G : TemporalGraph V) (u v : V) :
    ReachableIn G 0 u v ↔ u = v := by
  constructor
  · rintro ⟨w⟩
    cases h : w.length with
    | zero =>
      have : (0 : Fin (w.length + 1)) = Fin.last w.length := by ext; simp [h]
      rw [← w.start_eq, this, w.end_eq]
    | succ k =>
      exact absurd (w.times_lt ⟨0, by omega⟩) (Nat.not_lt_zero _)
  · rintro rfl; exact reachableIn_refl G 0 u

theorem ReachableIn.mono {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} (h : T₁ ≤ T₂)
    {u v : V} (hw : ReachableIn G T₁ u v) : ReachableIn G T₂ u v :=
  hw.elim fun w ↦ ⟨w.mono h⟩

theorem ReachableIn.trans_shift {V : Type*} {G : TemporalGraph V} {T₁ T₂ : ℕ} {u v x : V}
    (h₁ : ReachableIn G T₁ u v) (h₂ : ReachableIn (shift G T₁) T₂ v x) :
    ReachableIn G (T₁ + T₂) u x :=
  h₁.elim fun w₁ ↦ h₂.elim fun w₂ ↦ ⟨w₁.appendShift w₂⟩

theorem reachableIn_reversePrefix_iff {V : Type*} (G : TemporalGraph V) (T : ℕ) (u v : V) :
    ReachableIn (reversePrefix G T) T u v ↔ ReachableIn G T v u := by
  constructor
  · rintro ⟨w⟩
    have w' := w.reverse
    rw [reversePrefix_reversePrefix] at w'
    exact ⟨w'⟩
  · rintro ⟨w⟩
    exact ⟨w.reverse⟩

/-- The set $R_T^{\mathcal{G}}(S)$ of vertices reachable from `S` within the first `T` snapshots. -/
def reachableSet {V : Type*} (G : TemporalGraph V) (T : ℕ) (S : Set V) : Set V :=
  {v | ∃ u ∈ S, ReachableIn G T u v}

theorem reachableSet_def {V : Type*} (G : TemporalGraph V) (T : ℕ) (S : Set V) :
    reachableSet G T S = {v | ∃ u ∈ S, ReachableIn G T u v} := rfl

@[simp]
theorem mem_reachableSet_iff {V : Type*} {G : TemporalGraph V} {T : ℕ} {S : Set V} {v : V} :
    v ∈ reachableSet G T S ↔ ∃ u ∈ S, ReachableIn G T u v := Iff.rfl

@[simp]
theorem reachableSet_zero {V : Type*} (G : TemporalGraph V) (S : Set V) :
    reachableSet G 0 S = S := by
  ext v
  simp [reachableIn_zero_iff]

theorem subset_reachableSet {V : Type*} (G : TemporalGraph V) (T : ℕ) (S : Set V) :
    S ⊆ reachableSet G T S :=
  fun u hu ↦ ⟨u, hu, reachableIn_refl G T u⟩

theorem reachableSet_mono_time {V : Type*} (G : TemporalGraph V) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂)
    (S : Set V) : reachableSet G T₁ S ⊆ reachableSet G T₂ S :=
  fun _ ⟨u, hu, hw⟩ ↦ ⟨u, hu, hw.mono h⟩

theorem reachableSet_mono_set {V : Type*} (G : TemporalGraph V) (T : ℕ) {S₁ S₂ : Set V}
    (h : S₁ ⊆ S₂) : reachableSet G T S₁ ⊆ reachableSet G T S₂ :=
  fun _ ⟨u, hu, hw⟩ ↦ ⟨u, h hu, hw⟩

theorem reachableSet_add {V : Type*} (G : TemporalGraph V) (T₁ T₂ : ℕ) (S : Set V) :
    reachableSet G (T₁ + T₂) S = reachableSet (shift G T₁) T₂ (reachableSet G T₁ S) := by
  ext v
  simp only [mem_reachableSet_iff]
  constructor
  · rintro ⟨u, hu, ⟨w⟩⟩
    rcases w.splitAt with ⟨x, hw₁, hw₂⟩
    exact ⟨x, ⟨u, hu, hw₁⟩, hw₂⟩
  · rintro ⟨x, ⟨u, hu, hw₁⟩, hw₂⟩
    exact ⟨u, hu, hw₁.trans_shift hw₂⟩

theorem mem_reachableSet_succ_iff {V : Type*} (G : TemporalGraph V) (T : ℕ) (S : Set V) (v : V) :
    v ∈ reachableSet G (T + 1) S ↔
      v ∈ reachableSet G T S ∨ ∃ u ∈ reachableSet G T S, (G T).Adj u v := by
  rw [reachableSet_add]
  constructor
  · rintro ⟨u, hu, ⟨w⟩⟩
    cases h : w.length with
    | zero =>
      left
      have huv : u = v := by
        have h0 : (0 : Fin (w.length + 1)) = Fin.last w.length := by ext; simp [h]
        rw [← w.start_eq, h0, w.end_eq]
      rwa [← huv]
    | succ k =>
      cases k with
      | zero =>
        right
        refine ⟨u, hu, ?_⟩
        have ht0 : w.times ⟨0, by omega⟩ = 0 := Nat.lt_one_iff.mp (w.times_lt ⟨0, by omega⟩)
        have hadj := w.adj ⟨0, by omega⟩
        simp only [shift_apply, ht0, Nat.add_zero] at hadj
        have hst : w.verts (⟨0, by omega⟩ : Fin w.length).castSucc = u := by
          have hc : (⟨0, by omega⟩ : Fin w.length).castSucc = 0 := by ext; rfl
          rw [hc, w.start_eq]
        have hen : w.verts (⟨0, by omega⟩ : Fin w.length).succ = v := by
          have hc : (⟨0, by omega⟩ : Fin w.length).succ = Fin.last w.length := by
            ext; simp [h]
          rw [hc, w.end_eq]
        rwa [hst, hen] at hadj
      | succ k' =>
        have h01 := w.times_strictMono (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
          (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
        have h1lt := w.times_lt ⟨1, by omega⟩
        omega
  · rintro (hv | ⟨u, hu, hadj⟩)
    · exact ⟨v, hv, reachableIn_refl _ 1 v⟩
    · exact ⟨u, hu, ⟨TemporalWalk.single (T := 1) (t := 0) Nat.zero_lt_one
        (by simpa [shift] using hadj)⟩⟩

/-- **Lemma `lem:EHKwalk`** (Erlebach–Hoffmann–Kammer 2021, Lemma 2.1): in an always-connected
temporal graph on a finite vertex set `V`, any vertex `v` reaches every vertex `u` within
`|V| - 1` snapshots starting from any time step `t`. -/
theorem alwaysConnected_reachable_of_card_sub_one {V : Type*} [Fintype V]
    {G : TemporalGraph V} (hG : AlwaysConnected G) (t : ℕ) (v u : V) :
    ReachableIn (shift G t) (Fintype.card V - 1) v u := by
  classical
  have hcard : ∀ k : ℕ,
      min (Fintype.card V) (k + 1) ≤ (reachableSet (shift G t) k {v}).toFinset.card := by
    intro k
    induction k with
    | zero =>
      simp only [reachableSet_zero, Set.toFinset_singleton, Finset.card_singleton]
      exact min_le_right _ _
    | succ k ih =>
      by_cases hfull : (reachableSet (shift G t) k {v}).toFinset.card = Fintype.card V
      · have hsub : (reachableSet (shift G t) k {v}).toFinset ⊆
            (reachableSet (shift G t) (k + 1) {v}).toFinset := by
          intro x hx
          rw [Set.mem_toFinset] at hx ⊢
          exact reachableSet_mono_time _ (Nat.le_succ k) _ hx
        calc min (Fintype.card V) (k + 1 + 1)
            ≤ Fintype.card V := min_le_left _ _
          _ = (reachableSet (shift G t) k {v}).toFinset.card := hfull.symm
          _ ≤ (reachableSet (shift G t) (k + 1) {v}).toFinset.card := Finset.card_le_card hsub
      · have hlt : (reachableSet (shift G t) k {v}).toFinset.card < Fintype.card V :=
          lt_of_le_of_ne (Finset.card_le_univ _) hfull
        have hex_not : ∃ w : V, w ∉ reachableSet (shift G t) k {v} := by
          by_contra hall
          push Not at hall
          have huniv : (reachableSet (shift G t) k {v}).toFinset = Finset.univ := by
            ext x; simp [hall x]
          rw [huniv, Finset.card_univ] at hlt
          exact lt_irrefl _ hlt
        rcases hex_not with ⟨w, hw⟩
        let S := reachableSet (shift G t) k {v}
        have hv_mem : v ∈ S := subset_reachableSet _ _ _ rfl
        have hconn : (shift G t k).Connected := hG.shift t k
        rcases hconn v w with ⟨p⟩
        have hcross_aux : ∀ {u z : V} (q : (shift G t k).Walk u z), u ∈ S → z ∉ S →
            ∃ a ∈ S, ∃ b ∉ S, (shift G t k).Adj a b := by
          intro u z q
          induction q with
          | nil => intro hu hz; exact absurd hu hz
          | @cons a b c hab q' ihq =>
            intro ha hc
            by_cases hb : b ∈ S
            · exact ihq hb hc
            · exact ⟨a, ha, b, hb, hab⟩
        rcases hcross_aux p hv_mem hw with ⟨a, ha, b, hb, hab⟩
        have hb_mem : b ∈ (reachableSet (shift G t) (k + 1) {v}).toFinset := by
          rw [Set.mem_toFinset, mem_reachableSet_succ_iff]
          exact Or.inr ⟨a, ha, hab⟩
        have hsub : insert b (reachableSet (shift G t) k {v}).toFinset ⊆
            (reachableSet (shift G t) (k + 1) {v}).toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hb_mem
          · rw [Set.mem_toFinset] at hx' ⊢
            exact reachableSet_mono_time _ (Nat.le_succ k) _ hx'
        have hb_not : b ∉ (reachableSet (shift G t) k {v}).toFinset := by
          rw [Set.mem_toFinset]
          exact hb
        have hstep : (reachableSet (shift G t) k {v}).toFinset.card + 1 ≤
            (reachableSet (shift G t) (k + 1) {v}).toFinset.card := by
          rw [← Finset.card_insert_of_notMem hb_not]
          exact Finset.card_le_card hsub
        have ih' : k + 1 ≤ (reachableSet (shift G t) k {v}).toFinset.card := by
          rcases le_or_gt (Fintype.card V) (k + 1) with hle | hgt
          · rw [min_eq_left hle] at ih
            omega
          · rwa [min_eq_right (le_of_lt hgt)] at ih
        calc min (Fintype.card V) (k + 1 + 1)
            ≤ k + 1 + 1 := min_le_right _ _
          _ ≤ (reachableSet (shift G t) k {v}).toFinset.card + 1 := by omega
          _ ≤ (reachableSet (shift G t) (k + 1) {v}).toFinset.card := hstep
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hfull : (reachableSet (shift G t) (Fintype.card V - 1) {v}).toFinset.card =
      Fintype.card V := by
    apply le_antisymm (Finset.card_le_univ _)
    have h1 := hcard (Fintype.card V - 1)
    have h2 : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
    simpa [h2] using h1
  have huniv : (reachableSet (shift G t) (Fintype.card V - 1) {v}).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hfull
  have hu_mem : u ∈ reachableSet (shift G t) (Fintype.card V - 1) {v} := by
    have : u ∈ (reachableSet (shift G t) (Fintype.card V - 1) {v}).toFinset := by
      rw [huniv]; exact Finset.mem_univ u
    rwa [Set.mem_toFinset] at this
  rcases hu_mem with ⟨v', hv', hw⟩
  rw [Set.mem_singleton_iff] at hv'
  rwa [hv'] at hw

/-- Corollary of `alwaysConnected_reachable_of_card_sub_one`: any vertex reaches any other vertex
within `|V|` snapshots (`lem:EHKwalk`). -/
theorem alwaysConnected_reachable_of_card_le {V : Type*} [Fintype V]
    {G : TemporalGraph V} (hG : AlwaysConnected G) (t : ℕ) (v u : V) :
    ReachableIn (shift G t) (Fintype.card V) v u :=
  (alwaysConnected_reachable_of_card_sub_one hG t v u).mono (Nat.sub_le _ 1)

/-! ### Offline exploration times -/

/-- There exists a temporal walk in `G` starting at `v` within the first `T` snapshots that visits
every vertex of `R`. -/
def ExploresIn {V : Type*} (G : TemporalGraph V) (R : Set V) (v : V) (T : ℕ) : Prop :=
  ∃ (u : V) (w : TemporalWalk G T v u), R ⊆ w.visited

theorem exploresIn_mono {V : Type*} {G : TemporalGraph V} {R : Set V} {v : V} {T₁ T₂ : ℕ}
    (h : T₁ ≤ T₂) (he : ExploresIn G R v T₁) : ExploresIn G R v T₂ :=
  let ⟨u, w, hw⟩ := he
  ⟨u, w.mono h, hw⟩

/-- Shortest time needed to visit all vertices of `R` in `G` starting from `v`. -/
noncomputable def visitTimeFrom {V : Type*} (G : TemporalGraph V) (R : Set V) (v : V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {T : ℕ | ExploresIn G R v T})

/-- Shortest time $T_{\mathcal{G}}(R)$ needed to visit all vertices of `R` from a worst-case
starting vertex. -/
noncomputable def visitTime {V : Type*} (G : TemporalGraph V) (R : Set V) : ℕ∞ :=
  ⨆ v : V, visitTimeFrom G R v

/-- Shortest time needed to explore all vertices of `G` starting from `v`. -/
noncomputable def texpFrom {V : Type*} (G : TemporalGraph V) (v : V) : ℕ∞ :=
  visitTimeFrom G Set.univ v

/-- Exploration time $\mathrm{Texp}(\mathcal{G})$ from a worst-case starting vertex. -/
noncomputable def texp {V : Type*} (G : TemporalGraph V) : ℕ∞ :=
  visitTime G Set.univ

/-- Best-case exploration time over starting vertices. -/
noncomputable def texpMin {V : Type*} (G : TemporalGraph V) : ℕ∞ :=
  ⨅ v : V, texpFrom G v

theorem visitTimeFrom_le_natCast_iff {V : Type*} (G : TemporalGraph V) (R : Set V) (v : V)
    (T : ℕ) : visitTimeFrom G R v ≤ (T : ℕ∞) ↔ ExploresIn G R v T := by
  constructor
  · intro hle
    by_contra hnot
    have hge : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {T' : ℕ | ExploresIn G R v T'},
        ((T + 1 : ℕ) : ℕ∞) ≤ x := by
      rintro _ ⟨T', hT', rfl⟩
      have hgt : T < T' := by
        by_contra hle'
        exact hnot (exploresIn_mono (Nat.not_lt.mp hle') hT')
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hsInf : ((T + 1 : ℕ) : ℕ∞) ≤ visitTimeFrom G R v := le_sInf hge
    have hcontra : ((T + 1 : ℕ) : ℕ∞) ≤ (T : ℕ∞) := hsInf.trans hle
    exact absurd (Nat.cast_le.mp hcontra) (by omega)
  · intro hT
    exact sInf_le ⟨T, hT, rfl⟩

theorem visitTime_le_natCast_iff {V : Type*} (G : TemporalGraph V) (R : Set V) (T : ℕ) :
    visitTime G R ≤ (T : ℕ∞) ↔ ∀ v : V, ExploresIn G R v T := by
  simp [visitTime, iSup_le_iff, visitTimeFrom_le_natCast_iff]

theorem texpFrom_le_natCast_iff {V : Type*} (G : TemporalGraph V) (v : V) (T : ℕ) :
    texpFrom G v ≤ (T : ℕ∞) ↔ ExploresIn G Set.univ v T :=
  visitTimeFrom_le_natCast_iff G Set.univ v T

theorem texp_le_natCast_iff {V : Type*} (G : TemporalGraph V) (T : ℕ) :
    texp G ≤ (T : ℕ∞) ↔ ∀ v : V, ExploresIn G Set.univ v T :=
  visitTime_le_natCast_iff G Set.univ T

theorem visitTime_mono_set {V : Type*} (G : TemporalGraph V) {R₁ R₂ : Set V} (h : R₁ ⊆ R₂) :
    visitTime G R₁ ≤ visitTime G R₂ := by
  apply iSup_mono
  intro v
  apply sInf_le_sInf
  rintro _ ⟨T, ⟨u, w, hw⟩, rfl⟩
  exact ⟨T, ⟨u, w, h.trans hw⟩, rfl⟩

theorem visitTime_le_texp {V : Type*} (G : TemporalGraph V) (R : Set V) :
    visitTime G R ≤ texp G :=
  visitTime_mono_set G (Set.subset_univ R)

theorem texpMin_le_texp {V : Type*} [Nonempty V] (G : TemporalGraph V) :
    texpMin G ≤ texp G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (iInf_le (texpFrom G) v).trans (le_iSup (texpFrom G) v)

theorem exploresIn_union_shift {V : Type*} {G : TemporalGraph V} {R₁ R₂ : Set V} {v : V}
    {T₁ T₂ : ℕ} (h₁ : ExploresIn G R₁ v T₁)
    (h₂ : ∀ u : V, ExploresIn (shift G T₁) R₂ u T₂) :
    ExploresIn G (R₁ ∪ R₂) v (T₁ + T₂) := by
  rcases h₁ with ⟨u, w₁, hw₁⟩
  rcases h₂ u with ⟨x, w₂, hw₂⟩
  refine ⟨x, w₁.appendShift w₂, ?_⟩
  rw [TemporalWalk.visited_appendShift]
  exact Set.union_subset_union hw₁ hw₂

theorem visitTimeFrom_le_of_alwaysConnected {V : Type*} [Fintype V]
    {G : TemporalGraph V} (hG : AlwaysConnected G) (R : Set V) (v : V) :
    visitTimeFrom G R v ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℕ∞) := by
  classical
  rw [visitTimeFrom_le_natCast_iff]
  suffices ∀ (s : Finset V) (u : V), ExploresIn G (s : Set V) u (s.card * Fintype.card V) by
    have h := this Finset.univ v
    simp only [Finset.coe_univ, Finset.card_univ] at h
    rcases h with ⟨x, w, hw⟩
    exact ⟨x, w, (Set.subset_univ R).trans hw⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    intro u
    simp only [Finset.coe_empty, Finset.card_empty, zero_mul]
    exact ⟨u, TemporalWalk.nil G 0 u, Set.empty_subset _⟩
  | @insert a s ha ih =>
    intro u
    rcases ih u with ⟨x, w₁, hw₁⟩
    rcases alwaysConnected_reachable_of_card_le hG (s.card * Fintype.card V) x a with ⟨w₂⟩
    have hcard : (insert a s).card * Fintype.card V = s.card * Fintype.card V + Fintype.card V := by
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    rw [hcard]
    refine ⟨a, w₁.appendShift w₂, ?_⟩
    rw [TemporalWalk.visited_appendShift, Finset.coe_insert]
    exact Set.insert_subset (Or.inr w₂.end_mem_visited) (hw₁.trans Set.subset_union_left)

theorem texp_le_sq_of_alwaysConnected {V : Type*} [Fintype V]
    {G : TemporalGraph V} (hG : AlwaysConnected G) :
    texp G ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℕ∞) := by
  rw [texp, visitTime]
  exact iSup_le fun v ↦ visitTimeFrom_le_of_alwaysConnected hG Set.univ v

/-! ### Random Spanning Tree (RST) models and product measures -/

/-- Scoped discrete measurable space on `SimpleGraph V` for RST probability measures. -/
scoped instance instMeasurableSpaceSimpleGraph (V : Type*) : MeasurableSpace (SimpleGraph V) := ⊤

/-- Scoped discrete measurable space instance on `SimpleGraph V`. -/
scoped instance instDiscreteMeasurableSpaceSimpleGraph (V : Type*) :
    DiscreteMeasurableSpace (SimpleGraph V) := ⟨fun _ ↦ trivial⟩

/-- The infinite i.i.d. product measure on `TemporalGraph V = ℕ → SimpleGraph V` generated by a
single-snapshot probability measure `μ`. -/
noncomputable def rstMeasure {V : Type*} (μ : Measure (SimpleGraph V)) :
    Measure (TemporalGraph V) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ)

theorem rstMeasure_def {V : Type*} (μ : Measure (SimpleGraph V)) :
    rstMeasure μ = Measure.infinitePi (fun _ : ℕ ↦ μ) := rfl

instance instIsProbabilityMeasureRstMeasure {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (rstMeasure μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ)))

theorem measurable_shift {V : Type*} (k : ℕ) :
    Measurable (fun G : TemporalGraph V ↦ shift G k) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (k + t)

theorem measurable_reversePrefix {V : Type*} (T : ℕ) :
    Measurable (fun G : TemporalGraph V ↦ reversePrefix G T) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (reversePrefixEquiv T t)

theorem rstMeasure_map_shift {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (k : ℕ) :
    (rstMeasure μ).map (fun G ↦ shift G k) = rstMeasure μ := by
  change (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω t ↦ ω (k + t)) =
    Measure.infinitePi (fun _ : ℕ ↦ μ)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ)
    (f := fun t : ℕ ↦ k + t) (fun _ _ h ↦ Nat.add_left_cancel h)

theorem rstMeasure_map_reversePrefix {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (T : ℕ) :
    (rstMeasure μ).map (fun G ↦ reversePrefix G T) = rstMeasure μ := by
  change (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω t ↦ ω (reversePrefixEquiv T t)) =
    Measure.infinitePi (fun _ : ℕ ↦ μ)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ)
    (f := reversePrefixEquiv T) (reversePrefixEquiv T).injective

theorem rstMeasure_ae_mem {V : Type*} {T : Set (SimpleGraph V)} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) :
    ∀ᵐ G ∂(rstMeasure μ), ∀ t : ℕ, G t ∈ T := by
  rw [ae_all_iff]
  intro t
  have heval : (rstMeasure μ).map (fun G : TemporalGraph V ↦ G t) = μ := by
    simpa [rstMeasure] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) (i := t)
  have hmeas : MeasurableSet (Tᶜ) := trivial
  have hzero : rstMeasure μ {G | G t ∉ T} = 0 := by
    have hpre : {G : TemporalGraph V | G t ∉ T} = (fun G : TemporalGraph V ↦ G t) ⁻¹' Tᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply t) hmeas, heval, hμ]
  exact ae_iff.mpr hzero

theorem rstMeasure_ae_alwaysConnected {V : Type*} {T : Set (SimpleGraph V)}
    (hT : ∀ F ∈ T, F.IsTree) (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (hμ : μ Tᶜ = 0) : ∀ᵐ G ∂(rstMeasure μ), AlwaysConnected G :=
  (rstMeasure_ae_mem μ hμ).mono fun _ hG t ↦ (hT _ (hG t)).connected

/-- Uniform probability measure on a nonempty finite set `S` (under discrete measurable space). -/
noncomputable def uniformOnFinset {α : Type*} [MeasurableSpace α] (S : Finset α) : Measure α :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, Measure.dirac x

theorem uniformOnFinset_def {α : Type*} [MeasurableSpace α] (S : Finset α) :
    uniformOnFinset S = (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, Measure.dirac x := rfl

theorem uniformOnFinset_apply {α : Type*} [MeasurableSpace α] (S : Finset α) (A : Set α) :
    uniformOnFinset S A = (S.card : ℝ≥0∞)⁻¹ * ∑ x ∈ S, Measure.dirac x A := by
  classical
  rw [uniformOnFinset, smul_apply, smul_eq_mul]
  congr 1
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

theorem isProbabilityMeasure_uniformOnFinset {α : Type*} [MeasurableSpace α] {S : Finset α}
    (hS : S.Nonempty) : IsProbabilityMeasure (uniformOnFinset S) := by
  constructor
  rw [uniformOnFinset_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
    (ENNReal.natCast_ne_top S.card)

theorem uniformOnFinset_compl_eq_zero {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (S : Finset α) :
    uniformOnFinset S (S : Set α)ᶜ = 0 := by
  rw [uniformOnFinset_apply]
  have hsum : ∑ x ∈ S, Measure.dirac x (S : Set α)ᶜ = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp [hx]
  rw [hsum, mul_zero]

theorem uniformOnFinset_singleton {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {S : Finset α} {x : α} (hx : x ∈ S) :
    uniformOnFinset S {x} = (S.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformOnFinset_apply]
  have hsum : ∑ y ∈ S, Measure.dirac y ({x} : Set α) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      simp [hyx]
    · intro hnot; exact absurd hx hnot
  rw [hsum, mul_one]

/-- Stochastic dominance $X \succeq Y$: $\mathbb{P}[X \ge x] \ge \mathbb{P}[Y \ge x]$ for all
$x \in \mathbb{R}$. -/
def StochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  ∀ x : ℝ, P₂.real {ω | x ≤ Y ω} ≤ P₁.real {ω | x ≤ X ω}

theorem stochDom_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochDom P₁ X P₂ Y = ∀ x : ℝ, P₂.real {ω | x ≤ Y ω} ≤ P₁.real {ω | x ≤ X ω} := rfl

@[simp]
theorem stochDom_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochDom P₁ X P₂ Y ↔ ∀ x : ℝ, P₂.real {ω | x ≤ Y ω} ≤ P₁.real {ω | x ≤ X ω} := Iff.rfl

/-! ### Online exploration algorithms -/

/-- A deterministic online exploration algorithm on vertex set `V`: selects an initial vertex
before observing any snapshots, and at each step `t` observes snapshots `0, ..., t` and moves
from the current vertex to itself or an adjacent vertex in snapshot `t`. -/
structure OnlineExplorer (V : Type*) where
  /-- Initial vertex chosen prior to observing any snapshots. -/
  init : V
  /-- Transition function at step `t` given snapshots `0, ..., t` and current vertex. -/
  step : (t : ℕ) → (Fin (t + 1) → SimpleGraph V) → V → V
  /-- The explorer either stays put or traverses an edge present at step `t`. -/
  step_valid : ∀ (t : ℕ) (H : Fin (t + 1) → SimpleGraph V) (v : V),
    step t H v = v ∨ (H (Fin.last t)).Adj v (step t H v)

namespace OnlineExplorer

/-- Position of online explorer `A` on temporal graph `G` at time `t` (before snapshot `t` is
traversed; `pos A G 0 = A.init`). -/
def pos {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) : ℕ → V
  | 0 => A.init
  | t + 1 => A.step t (fun i ↦ G i.1) (pos A G t)

@[simp]
theorem pos_zero {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) :
    A.pos G 0 = A.init := rfl

@[simp]
theorem pos_succ {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) (t : ℕ) :
    A.pos G (t + 1) = A.step t (fun i ↦ G i.1) (A.pos G t) := rfl

theorem pos_step_valid {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) (t : ℕ) :
    A.pos G (t + 1) = A.pos G t ∨ (G t).Adj (A.pos G t) (A.pos G (t + 1)) := by
  simpa [pos] using A.step_valid t (fun i ↦ G i.1) (A.pos G t)

/-- `A.pos G t` depends only on the first `t` snapshots `G 0, ..., G (t - 1)`. -/
theorem pos_congr {V : Type*} (A : OnlineExplorer V) {G₁ G₂ : TemporalGraph V} {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) : A.pos G₁ t = A.pos G₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pos_succ]
    have hpre : (fun i : Fin (t + 1) ↦ G₁ i.1) = (fun i : Fin (t + 1) ↦ G₂ i.1) := by
      funext i; exact h i.1 i.2
    rw [hpre, ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))]

/-- Set of vertices visited by `A` on `G` by time step `T`. -/
def visitedBy {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) (T : ℕ) : Set V :=
  {v | ∃ t ≤ T, A.pos G t = v}

theorem visitedBy_mono {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V)
    {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) : A.visitedBy G T₁ ⊆ A.visitedBy G T₂ :=
  fun _ ⟨t, ht, hpos⟩ ↦ ⟨t, ht.trans h, hpos⟩

/-- Online exploration time $\mathrm{Oexp}_A(\mathcal{G})$: smallest `T` by which `A` visits all
vertices of `V`. -/
noncomputable def oexp {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {T : ℕ | A.visitedBy G T = Set.univ})

theorem oexp_le_natCast_iff {V : Type*} (A : OnlineExplorer V) (G : TemporalGraph V) (T : ℕ) :
    A.oexp G ≤ (T : ℕ∞) ↔ A.visitedBy G T = Set.univ := by
  constructor
  · intro hle
    by_contra hnot
    have hge : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {T' : ℕ | A.visitedBy G T' = Set.univ},
        ((T + 1 : ℕ) : ℕ∞) ≤ x := by
      rintro _ ⟨T', hT', rfl⟩
      have hgt : T < T' := by
        by_contra hle'
        apply hnot
        exact Set.eq_univ_of_subset (visitedBy_mono A G (Nat.not_lt.mp hle')) hT'
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hsInf : ((T + 1 : ℕ) : ℕ∞) ≤ A.oexp G := le_sInf hge
    exact absurd (Nat.cast_le.mp (hsInf.trans hle)) (by omega)
  · intro hT
    exact sInf_le ⟨T, hT, rfl⟩

end OnlineExplorer

/-! ### Open conjectures stated in the paper -/

/-- **Conjecture `con:degree-upper`** (`arXiv:2508.03361v1`, Section 1.3): there exists a
universal constant $C > 0$ such that for any RST model $(\mathcal{T}, \mu)$ on $n$ vertices whose
snapshots have maximum degree at most $d = d(n) \in [2, n - 1]$, the exploration time satisfies
$\mathrm{Texp}(\mathcal{G}) \le C \sqrt{d}\, n$ with probability tending to $1$ as $n \to \infty$.
-/
def DegreeUpperConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 2 ≤ d → d ≤ n - 1 →
      ∀ (T : Set (SimpleGraph (Fin n))),
        (∀ F ∈ T, F.IsTree ∧ ∀ v : Fin n, Nat.card (F.neighborSet v) ≤ d) →
        ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
        (rstMeasure μ).real
          {G | ENat.toENNReal (texp G) ≤ ENNReal.ofReal (C * Real.sqrt d * n)} ≥ 1 - ε

/-- Recursive helper for `greedyTime`, taking bounded fuel to step to the earliest-reachable
unvisited vertex in `shift G t`. -/
noncomputable def greedyTimeGo {V : Type*} [Fintype V] [DecidableEq V]
    (G : TemporalGraph V) : ℕ → ℕ → Finset V → V → ℕ∞
  | 0, t, S, _ => if S = Finset.univ then (t : ℕ∞) else ⊤
  | fuel + 1, t, S, v =>
    if S = Finset.univ then (t : ℕ∞)
    else
      let Δ : ℕ∞ := ⨅ u ∈ (Finset.univ \ S),
        sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | ReachableIn (shift G t) d v u})
      match Δ with
      | ⊤ => ⊤
      | (d : ℕ) =>
        by
          classical
          exact
            if hex : ∃ u ∈ Finset.univ \ S, ReachableIn (shift G t) d v u then
              let u := Classical.choose hex
              greedyTimeGo G fuel (t + d) (insert u S) u
            else ⊤

/-- Next step of a greedy clairvoyant exploration schedule: from current vertex `v` and visited
set `S`, move to an unvisited vertex minimizing the earliest arrival time in `shift G t`. -/
noncomputable def greedyTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : TemporalGraph V) (v₀ : V) : ℕ∞ :=
  greedyTimeGo G (Fintype.card V) 0 {v₀} v₀

/-- **Conjecture `con:greedy-approx`** (`arXiv:2508.03361v1`, Section 1.3): there exists a universal
constant $C > 0$ such that on any RST model $(\mathcal{T}, \mu)$ on $n$ vertices, the greedy
clairvoyant exploration time is within a factor $C$ of $\mathrm{Texp}(\mathcal{G})$ with
probability tending to $1$ as $n \to \infty$. -/
def GreedyApproxConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (v₀ : Fin n),
      ∀ (T : Set (SimpleGraph (Fin n))), (∀ F ∈ T, F.IsTree) →
        ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
        (rstMeasure μ).real
          {G | ENat.toENNReal (greedyTime G v₀) ≤
            ENNReal.ofReal C * ENat.toENNReal (texp G)} ≥ 1 - ε

/-- **Conjecture `conj:half-stars`** (`arXiv:2508.03361v1`, Section 5.2): the star-model bound
$\sqrt{2\pi / 27}\, n^{3/2}$ is asymptotically worst-case for all RST models. -/
def HalfStarsConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (T : Set (SimpleGraph (Fin n))), (∀ F ∈ T, F.IsTree) →
      ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
      (rstMeasure μ).real
        {G | ENat.toENNReal (texp G) ≤
          ENNReal.ofReal ((1 + ε) * Real.sqrt (2 * Real.pi / 27) * (n : ℝ) ^ ((3 : ℝ) / 2))}
        ≥ 1 - ε

end Papers.arxiv_2508_03361
