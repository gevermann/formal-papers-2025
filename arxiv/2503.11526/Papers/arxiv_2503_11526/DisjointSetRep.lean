module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann

/-!
# Representative-Tracking Disjoint-Set Structure (Remark 3 / `rem:next`)

This module implements the disjoint-set structure used in Remark 3 (`rem:next`, `main.tex:592-600`)
to maintain `next_v(x)` (equivalently the active `H`-heap owner of every vertex `x ∈ win_v`) as
vertices lose `s`-maximality in `Update-s-maximal`.

Built directly on `CslibFrontier.DataStructure.DisjointSet.UnionFind` and
`CslibFrontier.DataStructure.DisjointSet.Tarjan`:

* `RepDS.init`: initializes `n` singleton components with `owner x = x` and Tarjan potential `0`.
* `RepDS.findRep`: returns the stored representative of `x`'s component while performing path
  compression via `UnionFind.step _ (.same x x)`.
* `RepDS.unionInto`: merges the components of `x` and `y` via `UnionFind.step _ (.union x y)` and
  assigns `newRep` to the merged root.

Each operation satisfies BOTH:
1. Worst-case logarithmic step bound `≤ 2 * Nat.log 2 n + 4` (from `UnionFind.uniformStepBound`).
2. Tarjan inverse-Ackermann amortized step inequality
   `res.time + Φ p' d' ≤ Φ p d + (5 * Nat.inverseAckermann n + 3)` (from
   `UnionFind.tarjanUniformAmortized`), yielding `O(n α(n))` total time across `O(n)` operations
   and `≤ O(n log n)` via `inverseAckermann_le_log_add_one`.

## Main definitions

* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.init`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.findRep`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.unionInto`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.Valid`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.potential`

## Main results

* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.valid_init`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.findRep_spec`
* `Papers.arxiv_2503_11526.DisjointSetRep.RepDS.unionInto_spec`
* `Papers.arxiv_2503_11526.DisjointSetRep.inverseAckermann_le_log_add_one`
-/

public section

namespace Papers.arxiv_2503_11526.DisjointSetRep

open Cslib.Algorithms.Lean
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.UnionFind

/-- Representative-tracking union-find state over `Fin n`: pairs a `CslibFrontier` `UnionFind.State`
with a representative label `repOfRoot r` attached to each canonical root `r`. -/
structure RepDS (n : ℕ) where
  /-- Underlying path-compressing, union-by-rank `UnionFind.State n`. -/
  ufState : UnionFind.State n
  /-- Stored representative for each root index `r : Fin n`. -/
  repOfRoot : Fin n → Fin n

/-- Initial representative-tracking disjoint set of `n` singletons (`owner x = x`). -/
def RepDS.init (n : ℕ) : RepDS n where
  ufState := UnionFind.init n
  repOfRoot := id

/-- Tarjan potential `Φ(p, d)` inherited directly from
`CslibFrontier.DataStructure.DisjointSet.Tarjan`. -/
noncomputable def RepDS.potential {n : ℕ} (p : Partition n) (d : RepDS n) : ℕ :=
  UnionFind.tarjanPotential n p d.ufState

/-- Initial Tarjan potential is `0` for every partition `p`. -/
theorem RepDS.potential_init (n : ℕ) (p : Partition n) :
    (RepDS.init n).potential p = 0 :=
  UnionFind.tarjanPotential_init n p

/-- Bound proof that `s.uf.rootD x.1 < n` for any `x : Fin n` and `s : UnionFind.State n`. -/
private theorem rootD_lt_n {n : ℕ} (s : UnionFind.State n) (x : Fin n) :
    s.uf.rootD x.1 < n := by
  have h1 : x.1 < s.uf.size := by have := s.size_eq; omega
  have h2 : s.uf.rootD x.1 < s.uf.size := Batteries.UnionFind.rootD_lt.mpr h1
  have := s.size_eq
  omega

/-- Representation invariant coupling a concrete `RepDS n` with an abstract `Partition n` and a
class-constant representative map `owner : Fin n → Fin n`. -/
def RepDS.Valid {n : ℕ} (d : RepDS n) (p : Partition n) (owner : Fin n → Fin n) : Prop :=
  UnionFind.Rep p d.ufState ∧
    ∀ x : Fin n,
      d.repOfRoot ⟨d.ufState.uf.rootD x.1, rootD_lt_n d.ufState x⟩ = owner x

/-- `RepDS.init n` is valid for the discrete partition and `owner = id`. -/
theorem RepDS.valid_init (n : ℕ) :
    (RepDS.init n).Valid (Partition.discrete n) id := by
  refine ⟨UnionFind.rep_init n, fun x ↦ ?_⟩
  apply Fin.ext
  simp [RepDS.init, UnionFind.init, UnionFind.rootD_ofSize]

/-- Look up the representative of `x`'s component via path compression
(`UnionFind.step _ (.same x x)` plus `1` table lookup tick). -/
def RepDS.findRep {n : ℕ} (d : RepDS n) (x : Fin n) : TimeM ℕ (Fin n × RepDS n) :=
  let s := d.ufState
  let x' : Fin s.uf.size := ⟨x.1, by rw [s.size_eq]; exact x.2⟩
  let c₁ := UnionFind.compressWithSteps s.uf x'
  have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
  let x'' : Fin c₁.1.size := ⟨x.1, by rw [hsz₁]; exact x.2⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 x''
  have hsz₂ : c₂.1.size = n := (UnionFind.compressWithSteps_size c₁.1 x'').trans hsz₁
  let root : Fin n := ⟨c₁.2.1.1, by have := c₁.2.1.2; have := s.size_eq; omega⟩
  let s' : UnionFind.State n := ⟨c₂.1, hsz₂, s.numComp⟩
  ⟨(d.repOfRoot root, ⟨s', d.repOfRoot⟩), c₁.2.2 + c₂.2.2 + 1⟩

/-- Merge the components of `x` and `y` via `UnionFind.step _ (.union x y)` and assign `newRep` as
the representative of the resulting component (`+ 1` table update tick). -/
def RepDS.unionInto {n : ℕ} (d : RepDS n) (x y newRep : Fin n) : TimeM ℕ (RepDS n) :=
  let s := d.ufState
  let x' : Fin s.uf.size := ⟨x.1, by rw [s.size_eq]; exact x.2⟩
  let c₁ := UnionFind.compressWithSteps s.uf x'
  have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
  let y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hsz₂ : c₂.1.size = n := (UnionFind.compressWithSteps_size c₁.1 y').trans hsz₁
  let r₁ := c₁.2.1.1
  let r₂ := c₂.2.1.1
  let rx : Fin c₂.1.size := ⟨r₁, by
    rw [UnionFind.compressWithSteps_size c₁.1 y', UnionFind.compressWithSteps_size s.uf x']
    exact c₁.2.1.2⟩
  let ry : Fin c₂.1.size := ⟨r₂, by
    rw [UnionFind.compressWithSteps_size c₁.1 y']
    exact c₂.2.1.2⟩
  have hyroot : c₂.1.parent ry.1 = ry.1 := by
    have hr : r₂ = c₁.1.rootD y.1 := by
      have := congrArg (fun p ↦ (p.2.1 : ℕ)) (UnionFind.compressWithSteps_eq c₁.1 y')
      simpa [c₂, r₂] using this
    have hf : c₂.1.rootD r₂ = c₁.1.rootD r₂ := UnionFind.rootD_compressWithSteps c₁.1 y' r₂
    change c₂.1.parent r₂ = r₂
    rw [← Batteries.UnionFind.rootD_eq_self, hf, hr, Batteries.UnionFind.rootD_rootD]
  let uf' := c₂.1.link rx ry hyroot
  have hsz' : uf'.size = n := by
    have hl : uf'.size = c₂.1.size := by simp [uf', Batteries.UnionFind.size]
    exact hl.trans hsz₂
  let merged := r₁ != r₂
  let numComp' := if merged then s.numComp - 1 else s.numComp
  let newRoot : Fin n :=
    if uf'.parent rx.1 = rx.1 then ⟨rx.1, by have := rx.2; omega⟩
    else ⟨ry.1, by have := ry.2; omega⟩
  let rep' : Fin n → Fin n := fun r ↦ if r = newRoot then newRep else d.repOfRoot r
  ⟨⟨⟨uf', hsz', numComp'⟩, rep'⟩, c₁.2.2 + c₂.2.2 + 2⟩

private theorem parent_link_of_ne {uf : Batteries.UnionFind} {rx ry : Fin uf.size}
    (hy : uf.parent ry.1 = ry.1) {i : ℕ} (hix : i ≠ rx.1) (hiy : i ≠ ry.1) :
    (uf.link rx ry hy).parent i = uf.parent i := by
  simp only [Batteries.UnionFind.parent, Batteries.UnionFind.arr_link, Batteries.UnionFind.linkAux]
  split_ifs with h1 h2 h3
  · rfl
  · simp [Batteries.UnionFind.parentD_set, Ne.symm hiy]
  · simp [Batteries.UnionFind.parentD_set, Ne.symm hiy, Ne.symm hix]
  · simp [Batteries.UnionFind.parentD_set, Ne.symm hix]

private theorem link_root_cases {uf : Batteries.UnionFind} {rx ry : Fin uf.size}
    (hx : uf.parent rx.1 = rx.1) (hy : uf.parent ry.1 = ry.1) :
    let uf' := uf.link rx ry hy
    let newRoot := if uf'.parent rx.1 = rx.1 then rx.1 else ry.1
    uf'.parent newRoot = newRoot ∧
      uf'.rootD rx.1 = newRoot ∧
      uf'.rootD ry.1 = newRoot := by
  intro uf' newRoot
  have hpar_rx : uf'.parent rx.1 =
      if rx.1 = ry.1 then rx.1
      else if uf.arr[ry.1].rank < uf.arr[rx.1].rank then rx.1 else ry.1 := by
    simp only [uf', Batteries.UnionFind.parent, Batteries.UnionFind.arr_link,
      Batteries.UnionFind.linkAux]
    split_ifs with h1 h2 h3
    · exact hx
    · simp only [Batteries.UnionFind.parentD_set, Ne.symm h1, ↓reduceIte]
      exact hx
    · simp [Batteries.UnionFind.parentD_set, Ne.symm h1]
    · simp [Batteries.UnionFind.parentD_set]
  have hpar_ry : uf'.parent ry.1 =
      if rx.1 = ry.1 then ry.1
      else if uf.arr[ry.1].rank < uf.arr[rx.1].rank then rx.1 else ry.1 := by
    simp only [uf', Batteries.UnionFind.parent, Batteries.UnionFind.arr_link,
      Batteries.UnionFind.linkAux]
    split_ifs with h1 h2 h3
    · exact hy
    · simp [Batteries.UnionFind.parentD_set]
    · simp only [Batteries.UnionFind.parentD_set, ↓reduceIte]
      rw [Batteries.UnionFind.parent, Batteries.UnionFind.parentD_eq ry.2] at hy
      exact hy
    · simp only [Batteries.UnionFind.parentD_set, h1, ↓reduceIte]
      exact hy
  by_cases h1 : rx.1 = ry.1
  · have hpx : uf'.parent rx.1 = rx.1 := by rw [hpar_rx]; simp [h1]
    have hnr : newRoot = rx.1 := by simp [newRoot, hpx]
    rw [hnr]
    exact ⟨hpx, Batteries.UnionFind.rootD_eq_self.mpr hpx,
      by rw [← h1]; exact Batteries.UnionFind.rootD_eq_self.mpr hpx⟩
  · by_cases h2 : uf.arr[ry.1].rank < uf.arr[rx.1].rank
    · have hpx : uf'.parent rx.1 = rx.1 := by rw [hpar_rx]; simp [h1, h2]
      have hpy : uf'.parent ry.1 = rx.1 := by rw [hpar_ry]; simp [h1, h2]
      have hnr : newRoot = rx.1 := by simp [newRoot, hpx]
      rw [hnr]
      refine ⟨hpx, Batteries.UnionFind.rootD_eq_self.mpr hpx, ?_⟩
      rw [← Batteries.UnionFind.rootD_parent, hpy, Batteries.UnionFind.rootD_eq_self.mpr hpx]
    · have hpx : uf'.parent rx.1 = ry.1 := by rw [hpar_rx]; simp [h1, h2]
      have hpy : uf'.parent ry.1 = ry.1 := by rw [hpar_ry]; simp [h1, h2]
      have hne : uf'.parent rx.1 ≠ rx.1 := by rw [hpx]; exact Ne.symm h1
      have hnr : newRoot = ry.1 := by simp [newRoot, hne]
      rw [hnr]
      refine ⟨hpy, ?_, Batteries.UnionFind.rootD_eq_self.mpr hpy⟩
      rw [← Batteries.UnionFind.rootD_parent, hpx, Batteries.UnionFind.rootD_eq_self.mpr hpy]

private theorem rootD_link_eq {uf : Batteries.UnionFind} {rx ry : Fin uf.size}
    (hx : uf.parent rx.1 = rx.1) (hy : uf.parent ry.1 = ry.1) (z : ℕ) :
    let uf' := uf.link rx ry hy
    let newRoot := if uf'.parent rx.1 = rx.1 then rx.1 else ry.1
    uf'.rootD z = if uf.rootD z = rx.1 ∨ uf.rootD z = ry.1 then newRoot else uf.rootD z := by
  intro uf' newRoot
  obtain ⟨hpnr, hrx, hry⟩ := link_root_cases hx hy
  if hz : uf.parent z = z then
    have hrz : uf.rootD z = z := Batteries.UnionFind.rootD_eq_self.mpr hz
    rw [hrz]
    by_cases hzx : z = rx.1
    · subst hzx
      simp only [true_or, ↓reduceIte]
      exact hrx
    · by_cases hzy : z = ry.1
      · subst hzy
        simp only [or_true, ↓reduceIte]
        exact hry
      · simp only [hzx, hzy, or_self, ↓reduceIte]
        exact Batteries.UnionFind.rootD_eq_self.mpr ((parent_link_of_ne hy hzx hzy).trans hz)
  else
    have hzx : z ≠ rx.1 := fun h ↦ hz (h ▸ hx)
    have hzy : z ≠ ry.1 := fun h ↦ hz (h ▸ hy)
    have hlt : uf.rankMax - uf.rank (uf.parent z) < uf.rankMax - uf.rank z :=
      Nat.sub_lt_sub_left (uf.lt_rankMax z) (uf.rank_lt hz)
    have ih := rootD_link_eq hx hy (uf.parent z)
    rw [← Batteries.UnionFind.rootD_parent uf' z, parent_link_of_ne hy hzx hzy]
    rw [Batteries.UnionFind.rootD_parent uf z] at ih
    exact ih
termination_by uf.rankMax - uf.rank z

/-- Exact correctness, worst-case `O(log n)`, and Tarjan `O(α(n))` amortized potential bound for
`RepDS.findRep`. -/
theorem RepDS.findRep_spec {n : ℕ} {d : RepDS n} {p : Partition n} {owner : Fin n → Fin n}
    (hv : d.Valid p owner) (x : Fin n) :
    let res := d.findRep x
    res.ret.1 = owner x ∧
      res.ret.2.Valid p owner ∧
      res.time ≤ 2 * Nat.log 2 n + 4 ∧
      res.time + res.ret.2.potential p ≤ d.potential p + (5 * Nat.inverseAckermann n + 3) := by
  have hst : (d.findRep x).ret.2.ufState = (UnionFind.step d.ufState (.same x x)).state := rfl
  have htr : (d.findRep x).time = (UnionFind.step d.ufState (.same x x)).trace + 1 := rfl
  have hrep_impl : (UnionFind.impl n).rep p d.ufState := by
    rw [UnionFind.impl_rep]; exact hv.1
  have hexec : UnionFind.Exec n d.ufState (.same x x)
      (UnionFind.step d.ufState (.same x x)).answer
      (UnionFind.step d.ufState (.same x x)).state
      (UnionFind.step d.ufState (.same x x)).trace := rfl
  obtain ⟨p', hstep_p, hrep', hpot⟩ :=
    (UnionFind.tarjanUniformAmortized n).step hrep_impl trivial hexec
  have hp'_eq : p' = p := congrArg Prod.fst hstep_p
  subst hp'_eq
  rw [UnionFind.impl_rep] at hrep'
  have hwc : (UnionFind.step d.ufState (.same x x)).trace ≤ 2 * Nat.log 2 n + 3 :=
    UnionFind.uniformStepBound n hrep_impl trivial hexec
  have hroot_eq : ∀ z : Fin n,
      (d.findRep x).ret.2.ufState.uf.rootD z.1 = d.ufState.uf.rootD z.1 := by
    intro z
    dsimp only [RepDS.findRep]
    rw [UnionFind.rootD_compressWithSteps, UnionFind.rootD_compressWithSteps]
  have hret_eq : (d.findRep x).ret.1 = owner x := by
    have hc₁ := congrArg (fun q ↦ (q.2.1 : ℕ))
      (UnionFind.compressWithSteps_eq d.ufState.uf
        ⟨x.1, by rw [d.ufState.size_eq]; exact x.2⟩)
    dsimp only [RepDS.findRep]
    have hfin : (⟨(UnionFind.compressWithSteps d.ufState.uf
        ⟨x.1, by rw [d.ufState.size_eq]; exact x.2⟩).2.1.1,
        by have := (UnionFind.compressWithSteps d.ufState.uf
              ⟨x.1, by rw [d.ufState.size_eq]; exact x.2⟩).2.1.2
           have := d.ufState.size_eq; omega⟩ : Fin n) =
        ⟨d.ufState.uf.rootD x.1, rootD_lt_n d.ufState x⟩ :=
      Fin.ext hc₁
    rw [hfin]
    exact hv.2 x
  refine ⟨hret_eq, ⟨hst ▸ hrep', fun z ↦ ?_⟩, by omega, ?_⟩
  · have hfin : (⟨(d.findRep x).ret.2.ufState.uf.rootD z.1,
        rootD_lt_n (d.findRep x).ret.2.ufState z⟩ : Fin n) =
        ⟨d.ufState.uf.rootD z.1, rootD_lt_n d.ufState z⟩ :=
      Fin.ext (hroot_eq z)
    dsimp only [RepDS.findRep] at hfin ⊢
    rw [hfin]
    exact hv.2 z
  · dsimp only [RepDS.potential]
    rw [hst, htr]
    dsimp only [id] at hpot
    omega

/-- Exact correctness, worst-case `O(log n)`, and Tarjan `O(α(n))` amortized potential bound for
`RepDS.unionInto`. -/
theorem RepDS.unionInto_spec {n : ℕ} {d : RepDS n} {p : Partition n} {owner : Fin n → Fin n}
    (hv : d.Valid p owner) (x y newRep : Fin n) :
    let res := d.unionInto x y newRep
    res.ret.Valid (p.merge x y)
        (fun z ↦ if p.rel z x = true ∨ p.rel z y = true then newRep else owner z) ∧
      res.time ≤ 2 * Nat.log 2 n + 4 ∧
      res.time + res.ret.potential (p.merge x y) ≤
        d.potential p + (5 * Nat.inverseAckermann n + 3) := by
  have hst : (d.unionInto x y newRep).ret.ufState =
      (UnionFind.step d.ufState (.union x y)).state := rfl
  have htr : (d.unionInto x y newRep).time =
      (UnionFind.step d.ufState (.union x y)).trace + 1 := rfl
  have hrep_impl : (UnionFind.impl n).rep p d.ufState := by
    rw [UnionFind.impl_rep]; exact hv.1
  have hexec : UnionFind.Exec n d.ufState (.union x y)
      (UnionFind.step d.ufState (.union x y)).answer
      (UnionFind.step d.ufState (.union x y)).state
      (UnionFind.step d.ufState (.union x y)).trace := rfl
  obtain ⟨p', hstep_p, hrep', hpot⟩ :=
    (UnionFind.tarjanUniformAmortized n).step hrep_impl trivial hexec
  have hp'_eq : p' = p.merge x y := congrArg Prod.fst hstep_p
  subst hp'_eq
  rw [UnionFind.impl_rep] at hrep'
  have hwc : (UnionFind.step d.ufState (.union x y)).trace ≤ 2 * Nat.log 2 n + 3 :=
    UnionFind.uniformStepBound n hrep_impl trivial hexec
  refine ⟨⟨hst ▸ hrep', fun z ↦ ?_⟩, by omega, ?_⟩
  · dsimp only [RepDS.unionInto]
    set x' : Fin d.ufState.uf.size := ⟨x.1, by rw [d.ufState.size_eq]; exact x.2⟩
    set c₁ := UnionFind.compressWithSteps d.ufState.uf x'
    have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size d.ufState.uf x').trans
      d.ufState.size_eq
    set y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
    set c₂ := UnionFind.compressWithSteps c₁.1 y'
    have hsz₂ : c₂.1.size = n := (UnionFind.compressWithSteps_size c₁.1 y').trans hsz₁
    set rx : Fin c₂.1.size := ⟨c₁.2.1.1, by
      rw [UnionFind.compressWithSteps_size c₁.1 y',
        UnionFind.compressWithSteps_size d.ufState.uf x']
      exact c₁.2.1.2⟩
    set ry : Fin c₂.1.size := ⟨c₂.2.1.1, by
      rw [UnionFind.compressWithSteps_size c₁.1 y']; exact c₂.2.1.2⟩
    have hrx_eq : rx.1 = d.ufState.uf.rootD x.1 := by
      have := congrArg (fun q ↦ (q.2.1 : ℕ)) (UnionFind.compressWithSteps_eq d.ufState.uf x')
      simpa [rx, c₁] using this
    have hry_eq : ry.1 = d.ufState.uf.rootD y.1 := by
      have h1 : ry.1 = c₁.1.rootD y.1 := by
        have := congrArg (fun q ↦ (q.2.1 : ℕ)) (UnionFind.compressWithSteps_eq c₁.1 y')
        simpa [ry, c₂, y'] using this
      exact h1.trans (UnionFind.rootD_compressWithSteps d.ufState.uf x' y.1)
    have hc₂_root : ∀ i, c₂.1.rootD i = d.ufState.uf.rootD i := fun i ↦
      (UnionFind.rootD_compressWithSteps c₁.1 y' i).trans
        (UnionFind.rootD_compressWithSteps d.ufState.uf x' i)
    have hxroot : c₂.1.parent rx.1 = rx.1 := by
      rw [← Batteries.UnionFind.rootD_eq_self, hc₂_root, hrx_eq, Batteries.UnionFind.rootD_rootD]
    have hyroot : c₂.1.parent ry.1 = ry.1 := by
      rw [← Batteries.UnionFind.rootD_eq_self, hc₂_root, hry_eq, Batteries.UnionFind.rootD_rootD]
    have hlink_z := rootD_link_eq hxroot hyroot z.1
    rw [hc₂_root z.1] at hlink_z
    set uf' := c₂.1.link rx ry hyroot
    set newRoot : Fin n :=
      if uf'.parent rx.1 = rx.1 then ⟨rx.1, by have := rx.2; omega⟩
      else ⟨ry.1, by have := ry.2; omega⟩
    have hnr_val : newRoot.1 = if uf'.parent rx.1 = rx.1 then rx.1 else ry.1 := by
      dsimp only [newRoot]; split_ifs <;> rfl
    have hrel_x : p.rel z x = true ↔ d.ufState.uf.rootD z.1 = rx.1 := by
      rw [hv.1.rel_iff_equiv z x, hrx_eq]; rfl
    have hrel_y : p.rel z y = true ↔ d.ufState.uf.rootD z.1 = ry.1 := by
      rw [hv.1.rel_iff_equiv z y, hry_eq]; rfl
    by_cases hxy : p.rel z x = true ∨ p.rel z y = true
    · simp only [hxy, ↓reduceIte]
      have hcond : d.ufState.uf.rootD z.1 = rx.1 ∨ d.ufState.uf.rootD z.1 = ry.1 := by
        rwa [← hrel_x, ← hrel_y]
      have hrz : uf'.rootD z.1 = newRoot.1 := by
        rw [hlink_z]; simp only [hcond, ↓reduceIte, hnr_val]
      split_ifs with heq
      · rfl
      · exact (heq (Fin.ext hrz)).elim
    · simp only [hxy, ↓reduceIte]
      have hcond : ¬(d.ufState.uf.rootD z.1 = rx.1 ∨ d.ufState.uf.rootD z.1 = ry.1) := by
        rwa [← hrel_x, ← hrel_y]
      have hrz : uf'.rootD z.1 = d.ufState.uf.rootD z.1 := by
        rw [hlink_z]; simp only [hcond, ↓reduceIte]
      split_ifs with heq
      · exfalso
        have hval : d.ufState.uf.rootD z.1 = newRoot.1 :=
          hrz.symm.trans (congrArg Fin.val heq)
        rw [hnr_val] at hval
        split_ifs at hval
        · exact hcond (Or.inl hval)
        · exact hcond (Or.inr hval)
      · have hfin : (⟨uf'.rootD z.1, rootD_lt_n (d.unionInto x y newRep).ret.ufState z⟩ : Fin n) =
            ⟨d.ufState.uf.rootD z.1, rootD_lt_n d.ufState z⟩ :=
          Fin.ext hrz
        rw [hfin]
        exact hv.2 z
  · dsimp only [RepDS.potential]
    rw [hst, htr]
    dsimp only [id] at hpot
    omega

/-- The inverse Ackermann function is bounded above by `Nat.log 2 n + 1` for every `n : ℕ`. -/
theorem inverseAckermann_le_log_add_one (n : ℕ) :
    Nat.inverseAckermann n ≤ Nat.log 2 n + 1 := by
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have h := Nat.add_lt_ackermann (Nat.log 2 n + 1) (j := 1) (by omega)
  omega

end Papers.arxiv_2503_11526.DisjointSetRep
