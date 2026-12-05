module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvra Kanti Chakraborty, Atanu Manna,
   "Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications",
   arXiv:2507.02874 (v1), https://arxiv.org/abs/2507.02874v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Eulerian
public import Papers.arxiv_2507_02874.ModularSequence
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.ZMod.Basic

/-!
# Directed Eulerian Graph and Closed Hamiltonian Circuit of Hridaya Kolam

This module formalizes Subsection 3.2 (`1MainTEX.tex`, lines 350–367), the discrete closed-walk
structure of Algorithm 1 (`1MainTEX.tex`, lines 374–404), the reversal invariance of Remark 1
(`1MainTEX.tex`, lines 200–205), and the $n$-fold rotational symmetry (Abstract, Section 1,
Subsection 3.4) of Suvra Kanti Chakraborty and Atanu Manna, *Extending Hridaya Kolam to
Even-Ordered Dot Patterns and Their Applications* (`arXiv:2507.02874v1`).

## Main declarations

- `Papers.arxiv_2507_02874.KolamVertex`: the $m \cdot n$ radial dot vertices
  `Finset.Icc 1 m × Fin n`.
- `Papers.arxiv_2507_02874.stepVertexEquiv`: when $m > 0$, $n > 0$, and $\gcd(m, n) = 1$, the
  step assignment $i \mapsto (a_{i \bmod m}, i \bmod n)$ is a bijection
  `Fin (m * n) ≃ KolamVertex m n`.
- `Papers.arxiv_2507_02874.nextVertex`, `Papers.arxiv_2507_02874.nextVertex_fst`, and
  `Papers.arxiv_2507_02874.nextVertex_snd`: directed successor permutation and its explicit local
  transition rule $(d, c) \mapsto ((d + n) \bmod^* m, (c + 1) \bmod n)$.
- `Papers.arxiv_2507_02874.kolamDigraph`, `Papers.arxiv_2507_02874.kolamDigraph_balanced`,
  `Papers.arxiv_2507_02874.kolamDigraph_isBalanced`, and
  `Papers.arxiv_2507_02874.kolamDigraph_isLoopless`: the directed Kolam graph on
  `KolamVertex m n`, its balance (`Digraph.IsBalanced`), and looplessness (`Digraph.IsLoopless`)
  when $m \cdot n > 1$.
- `Papers.arxiv_2507_02874.kolamCircuit`, `Papers.arxiv_2507_02874.kolamCircuit_isCycle`,
  `Papers.arxiv_2507_02874.kolamCircuit_hamiltonian`,
  `Papers.arxiv_2507_02874.kolamCircuit_eulerian`, and
  `Papers.arxiv_2507_02874.kolamCircuit_isEulerianTrail`: explicit closed walk of length
  $m \cdot n$ from `(m, 0)` to `(m, 0)` forming a simple directed Hamiltonian cycle and canonical
  Eulerian trail (`Digraph.IsEulerianTrail`).
- `Papers.arxiv_2507_02874.armRotatePerm`, `Papers.arxiv_2507_02874.nextVertex_armRotatePerm`,
  and `Papers.arxiv_2507_02874.kolamDigraph_rotIso`: $n$-fold rotational automorphism of
  `kolamDigraph`.
- `Papers.arxiv_2507_02874.kolamDigraph_reverse_toSimpleGraphInclusive`: undirected pattern
  invariance under orientation reversal (Remark 1).
- `Papers.arxiv_2507_02874.kolamDigraph_even_witness`: concrete non-vacuity witnesses for
  $(m, n) = (4, 3)$ and $(4, 5)$ (Examples 1 & 2, Figure 5).

## Source correspondence

- Remark 1 (`1MainTEX.tex`, lines 200–205): reversing the traversal orientation preserves the
  underlying undirected Kolam pattern.
- Subsection 3.2 (`1MainTEX.tex`, lines 350–367, Figure 5): directed Eulerian graph model, equal
  in-degree and out-degree at every vertex, existence of a single closed Eulerian circuit, and
  concrete even-ordered examples $(m, n) = (4, 3)$ and $(4, 5)$.
- Algorithm 1 (`1MainTEX.tex`, lines 392–402): step sequence $i = 0, \dots, m n - 1$ closing at
  step $m n$ back to the initial dot $(m, 0)$.
- Abstract, Section 1, and Subsection 3.4: $n$-fold rotational symmetry across the $n$ radial arms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_02874

/-- The vertex set of the $(m, n)$ Hridaya Kolam graph: radial layer $d \in \{1, \dots, m\}$ on
radial arm $c \in \mathrm{Fin}\, n$. -/
abbrev KolamVertex (m n : ℕ) : Type :=
  Finset.Icc 1 m × Fin n

/-- Total number of dot vertices is $m \cdot n$. -/
theorem card_kolamVertex (m n : ℕ) : Fintype.card (KolamVertex m n) = m * n := by
  simp [Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]

/-- The starting dot vertex $(m, 0)$ (radius $m$ on arm $0$). -/
def startVertex {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : KolamVertex m n :=
  (⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩⟩, ⟨0, hn⟩)

/-- At step $i \in \mathrm{Fin}(m \cdot n)$, the visited dot vertex is
$(a_{i \bmod m}, i \bmod n)$. -/
def stepVertex {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) : KolamVertex m n :=
  (⟨modularSeq m n (i.val % m), modularSeq_mem_Icc hm hcop (Nat.mod_lt _ hm)⟩,
   ⟨i.val % n, Nat.mod_lt _ hn⟩)

/-- Radial dot coordinate of `stepVertex hm hn hcop i`. -/
@[simp]
theorem stepVertex_fst {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) :
    (stepVertex hm hn hcop i).1.val = modularSeq m n (i.val % m) := by
  unfold stepVertex
  rfl

/-- Arm index coordinate of `stepVertex hm hn hcop i`. -/
@[simp]
theorem stepVertex_snd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) :
    (stepVertex hm hn hcop i).2.val = i.val % n := by
  unfold stepVertex
  rfl

/-- Step $0$ starts at `startVertex hm hn = (m, 0)`. -/
@[simp]
theorem stepVertex_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    stepVertex hm hn hcop ⟨0, Nat.mul_pos hm hn⟩ = startVertex hm hn := by
  ext <;> simp [stepVertex, startVertex]

/-- By the Chinese Remainder Theorem (`ZMod.chineseRemainder`), when $m > 0$, $n > 0$, and
$\gcd(m, n) = 1$, the step map `stepVertex hm hn hcop` is a bijection
`Fin (m * n) ≃ KolamVertex m n`. -/
noncomputable def stepVertexEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Fin (m * n) ≃ KolamVertex m n := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero (m * n) := ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
  refine Equiv.ofBijective (stepVertex hm hn hcop) ?_
  have hinj : Function.Injective (stepVertex hm hn hcop) := by
    intro i₁ i₂ h
    have h1 : modularSeq m n (i₁.val % m) = modularSeq m n (i₂.val % m) :=
      congrArg (fun v : KolamVertex m n ↦ v.1.val) h
    have h2 : i₁.val % n = i₂.val % n :=
      congrArg (fun v : KolamVertex m n ↦ v.2.val) h
    have hm_eq : i₁.val % m = i₂.val % m :=
      modularSeq_injOn hm hcop (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h1
    have hzm : (i₁.val : ZMod m) = (i₂.val : ZMod m) := by
      simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod m) hm_eq
    have hzn : (i₁.val : ZMod n) = (i₂.val : ZMod n) := by
      simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod n) h2
    have hprod : ZMod.chineseRemainder hcop (i₁.val : ZMod (m * n)) =
        ZMod.chineseRemainder hcop (i₂.val : ZMod (m * n)) := by
      ext <;> simp [hzm, hzn]
    have hzmn : (i₁.val : ZMod (m * n)) = (i₂.val : ZMod (m * n)) :=
      (ZMod.chineseRemainder hcop).injective hprod
    have hval := congrArg ZMod.val hzmn
    rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hval
    exact Fin.ext hval
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin (m * n)) = Fintype.card (KolamVertex m n) := by
    rw [Fintype.card_fin, card_kolamVertex]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

/-- Evaluation of `stepVertexEquiv`. -/
@[simp]
theorem stepVertexEquiv_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) :
    stepVertexEquiv hm hn hcop i = stepVertex hm hn hcop i := by
  unfold stepVertexEquiv
  rfl

private theorem mod_add_sub_one_mod {N x : ℕ} (hx : x < N) :
    ((x + (N - 1)) % N + 1) % N = x := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one)]
    have hsum : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hsum, Nat.mod_self]
  · have hge : N ≤ x + (N - 1) := by omega
    have hlt : x + (N - 1) - N < N := by omega
    have hmod : (x + (N - 1)) % N = x - 1 := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      omega
    rw [hmod]
    have hsum : x - 1 + 1 = x := by omega
    rw [hsum, Nat.mod_eq_of_lt hx]

/-- The cyclic successor permutation on `Fin N` sending $i \mapsto (i + 1) \bmod N$. -/
def stepSuccPerm (N : ℕ) (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.val + (N - 1)) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    ext
    dsimp
    by_cases h : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]
      have hsum : i.val + 1 + (N - 1) = i.val + 1 * N := by omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = N := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one)]
      omega
  right_inv i := by
    ext
    exact mod_add_sub_one_mod i.isLt

/-- The directed successor permutation on `KolamVertex m n` induced by advancing one step along the
Algorithm 1 sequence. -/
noncomputable def nextVertex {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Equiv.Perm (KolamVertex m n) :=
  (stepVertexEquiv hm hn hcop).permCongr (stepSuccPerm (m * n) (Nat.mul_pos hm hn))

/-- Action of `nextVertex` on `stepVertex hm hn hcop i`. -/
theorem nextVertex_stepVertex {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) :
    nextVertex hm hn hcop (stepVertex hm hn hcop i) =
      stepVertex hm hn hcop ⟨(i.val + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ := by
  have hsymm : (stepVertexEquiv hm hn hcop).symm (stepVertex hm hn hcop i) = i :=
    (stepVertexEquiv hm hn hcop).symm_apply_apply i
  simp [nextVertex, stepSuccPerm, hsymm]

/-- Explicit local arm-index transition rule for `nextVertex`: advancing one step moves from
arm $c$ to arm $(c + 1) \bmod n$. -/
theorem nextVertex_snd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (u : KolamVertex m n) :
    (nextVertex hm hn hcop u).2.val = (u.2.val + 1) % n := by
  let i : Fin (m * n) := (stepVertexEquiv hm hn hcop).symm u
  have hu : stepVertex hm hn hcop i = u := (stepVertexEquiv hm hn hcop).apply_symm_apply u
  rw [← hu, nextVertex_stepVertex, stepVertex_snd, stepVertex_snd]
  rw [Nat.mod_mod_of_dvd (i.val + 1) (Nat.dvd_mul_left n m)]
  rw [Nat.add_mod (i.val % n), Nat.mod_mod, ← Nat.add_mod]

/-- Explicit local radial-layer transition rule for `nextVertex`: advancing one step moves
from radial dot $d \in \{1, \dots, m\}$ to $(d + n) \bmod m$ (with residue $0$ represented by
$m$). -/
theorem nextVertex_fst {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (u : KolamVertex m n) :
    (nextVertex hm hn hcop u).1.val =
      if (u.1.val + n) % m = 0 then m else (u.1.val + n) % m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let i : Fin (m * n) := (stepVertexEquiv hm hn hcop).symm u
  have hu : stepVertex hm hn hcop i = u := (stepVertexEquiv hm hn hcop).apply_symm_apply u
  rw [← hu, nextVertex_stepVertex, stepVertex_fst, stepVertex_fst]
  set a := modularSeq m n (((i.val + 1) % (m * n)) % m)
  set b := modularSeq m n (i.val % m)
  have ha_mem : a ∈ Finset.Icc 1 m :=
    modularSeq_mem_Icc hm hcop (Nat.mod_lt _ hm)
  rw [Finset.mem_Icc] at ha_mem
  have hz : (a : ZMod m) = ((b + n : ℕ) : ZMod m) := by
    calc (a : ZMod m)
        = ((((i.val + 1) % (m * n)) % m : ℕ) : ZMod m) * (n : ZMod m) :=
          natCast_modularSeq_zmod m n _
      _ = (((i.val + 1) % m : ℕ) : ZMod m) * (n : ZMod m) := by
          rw [Nat.mod_mod_of_dvd (i.val + 1) (Nat.dvd_mul_right m n)]
      _ = ((i.val + 1 : ℕ) : ZMod m) * (n : ZMod m) := by
          rw [ZMod.natCast_mod]
      _ = ((i.val : ZMod m) + 1) * (n : ZMod m) := by
          rw [Nat.cast_add, Nat.cast_one]
      _ = (i.val : ZMod m) * (n : ZMod m) + (n : ZMod m) := by
          rw [add_mul, one_mul]
      _ = (((i.val % m : ℕ) : ZMod m) * (n : ZMod m)) + (n : ZMod m) := by
          rw [ZMod.natCast_mod]
      _ = (b : ZMod m) + (n : ZMod m) := by
          rw [← natCast_modularSeq_zmod]
      _ = ((b + n : ℕ) : ZMod m) := by
          rw [Nat.cast_add]
  have hmod : a % m = (b + n) % m := by
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  split_ifs with h0
  · have ha0 : a % m = 0 := hmod.trans h0
    by_contra hne
    have hlt : a < m := Nat.lt_of_le_of_ne ha_mem.2 hne
    rw [Nat.mod_eq_of_lt hlt] at ha0
    omega
  · have ha0 : a % m ≠ 0 := by rwa [hmod]
    have hne : a ≠ m := by
      intro h
      apply ha0
      rw [h, Nat.mod_self]
    have hlt : a < m := Nat.lt_of_le_of_ne ha_mem.2 hne
    rwa [Nat.mod_eq_of_lt hlt] at hmod

/-- The directed Hridaya Kolam graph on `KolamVertex m n` (`1MainTEX.tex`, Subsection 3.2): there is
a directed edge $u \to v$ iff $v = \mathrm{nextVertex}(u)$. -/
noncomputable def kolamDigraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Digraph (KolamVertex m n) where
  Adj u v := nextVertex hm hn hcop u = v

/-- Adjacency characterization for `kolamDigraph`. -/
@[simp]
theorem kolamDigraph_adj_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (u v : KolamVertex m n) :
    (kolamDigraph hm hn hcop).Adj u v ↔ nextVertex hm hn hcop u = v := by
  unfold kolamDigraph
  rfl

/-- Every dot vertex has out-degree $1$ in `kolamDigraph hm hn hcop`. -/
theorem kolamDigraph_outDegree {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (v : KolamVertex m n) :
    (kolamDigraph hm hn hcop).outDegree v = 1 := by
  rw [Digraph.outDegree_def]
  have hset : (kolamDigraph hm hn hcop).outNeighborSet v = {nextVertex hm hn hcop v} := by
    ext w
    simp [eq_comm]
  rw [hset, Set.ncard_singleton]

/-- Every dot vertex has in-degree $1$ in `kolamDigraph hm hn hcop`. -/
theorem kolamDigraph_inDegree {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (v : KolamVertex m n) :
    (kolamDigraph hm hn hcop).inDegree v = 1 := by
  rw [Digraph.inDegree_def]
  have hset : (kolamDigraph hm hn hcop).inNeighborSet v = {(nextVertex hm hn hcop).symm v} := by
    ext u
    simp [Equiv.eq_symm_apply]
  rw [hset, Set.ncard_singleton]

/-- Subsection 3.2 (`1MainTEX.tex`, lines 352, 362): every dot vertex in the Kolam directed graph
has equal in-degree and out-degree. -/
theorem kolamDigraph_balanced {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (v : KolamVertex m n) :
    (kolamDigraph hm hn hcop).inDegree v = (kolamDigraph hm hn hcop).outDegree v := by
  rw [kolamDigraph_inDegree, kolamDigraph_outDegree]

/-- `kolamDigraph hm hn hcop` satisfies the canonical `Digraph.IsBalanced` predicate. -/
theorem kolamDigraph_isBalanced {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamDigraph hm hn hcop).IsBalanced :=
  Digraph.isBalanced_iff.mpr (kolamDigraph_balanced hm hn hcop)

/-- The total number of directed edges in `kolamDigraph hm hn hcop` is $m \cdot n$. -/
theorem kolamDigraph_arcCount {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamDigraph hm hn hcop).arcCount = m * n := by
  rw [Digraph.arcCount_def]
  have harc : (kolamDigraph hm hn hcop).arcSet =
      Set.range (fun v : KolamVertex m n ↦ (v, nextVertex hm hn hcop v)) := by
    ext ⟨u, v⟩
    simp
  have hinj : Function.Injective (fun v : KolamVertex m n ↦ (v, nextVertex hm hn hcop v)) := by
    intro v₁ v₂ h
    exact congrArg Prod.fst h
  rw [harc, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_kolamVertex]

private noncomputable def kolamWalkPrefix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (k : ℕ) → TauCeti.ArrowWalk (kolamDigraph hm hn hcop).AdjHom
      (stepVertex hm hn hcop ⟨0, Nat.mul_pos hm hn⟩)
      (stepVertex hm hn hcop ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩)
  | 0 => TauCeti.ArrowWalk.nil _
  | k + 1 =>
      let w := kolamWalkPrefix hm hn hcop k
      let i : Fin (m * n) := ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩
      let j : Fin (m * n) := ⟨(k + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩
      have hadj : (kolamDigraph hm hn hcop).Adj
          (stepVertex hm hn hcop i) (stepVertex hm hn hcop j) := by
        rw [kolamDigraph_adj_iff, nextVertex_stepVertex]
        congr 1
        ext
        simp [i, j, Nat.add_mod]
      w.cons ⟨hadj⟩

private theorem length_kolamWalkPrefix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (k : ℕ) :
    (kolamWalkPrefix hm hn hcop k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [kolamWalkPrefix, ih]

private theorem vertices_tail_kolamWalkPrefix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (k : ℕ) :
    (kolamWalkPrefix hm hn hcop k).vertices.tail =
      (List.range k).map fun t ↦
        stepVertex hm hn hcop ⟨(t + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hv : (kolamWalkPrefix hm hn hcop (k + 1)).vertices =
          (kolamWalkPrefix hm hn hcop k).vertices.concat
            (stepVertex hm hn hcop ⟨(k + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩) := by
        simp [kolamWalkPrefix]
      have hne : (kolamWalkPrefix hm hn hcop k).vertices ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
      rw [hv, List.concat_eq_append, List.tail_append_of_ne_nil hne, ih, List.range_succ,
        List.map_append]
      rfl

private noncomputable def transportArrowWalk {V : Type*} {Q : V → V → Type*}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : TauCeti.ArrowWalk Q u₁ v₁) : TauCeti.ArrowWalk Q u₂ v₂ := by
  subst hu
  subst hv
  exact w

private theorem length_transportArrowWalk {V : Type*} {Q : V → V → Type*}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : TauCeti.ArrowWalk Q u₁ v₁) :
    (transportArrowWalk hu hv w).length = w.length := by
  subst hu
  subst hv
  rfl

private theorem vertices_transportArrowWalk {V : Type*} {Q : V → V → Type*}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : TauCeti.ArrowWalk Q u₁ v₁) :
    (transportArrowWalk hu hv w).vertices = w.vertices := by
  subst hu
  subst hv
  rfl

/-- The closed walk of length $m \cdot n$ produced by Algorithm 1 (`1MainTEX.tex`, lines 392–402),
starting at `startVertex hm hn = (m, 0)` and returning to `(m, 0)`. -/
noncomputable def kolamCircuit {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    TauCeti.ArrowWalk (kolamDigraph hm hn hcop).AdjHom
      (startVertex hm hn) (startVertex hm hn) :=
  transportArrowWalk
    (stepVertex_zero hm hn hcop)
    ((show stepVertex hm hn hcop ⟨(m * n) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ =
        stepVertex hm hn hcop ⟨0, Nat.mul_pos hm hn⟩ by
      congr 1; ext; simp).trans (stepVertex_zero hm hn hcop))
    (kolamWalkPrefix hm hn hcop (m * n))

/-- The closed walk `kolamCircuit hm hn hcop` has length $m \cdot n$. -/
theorem length_kolamCircuit {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).length = m * n := by
  unfold kolamCircuit
  rw [length_transportArrowWalk, length_kolamWalkPrefix]

/-- The tail of the vertex list of `kolamCircuit hm hn hcop` lists all $m \cdot n$ visited dot
vertices in order. -/
theorem vertices_tail_kolamCircuit {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).vertices.tail =
      (List.range (m * n)).map fun t ↦
        stepVertex hm hn hcop ⟨(t + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ := by
  unfold kolamCircuit
  rw [vertices_transportArrowWalk, vertices_tail_kolamWalkPrefix]

/-- `kolamCircuit hm hn hcop` has no repeated vertices in its tail (every dot vertex is visited
at most once before closing at the start). -/
theorem nodup_vertices_tail_kolamCircuit {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).vertices.tail.Nodup := by
  rw [vertices_tail_kolamCircuit, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [List.mem_range] at ht₁ ht₂
  have hidx : (⟨(t₁ + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ : Fin (m * n)) =
      ⟨(t₂ + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ :=
    (stepVertexEquiv hm hn hcop).injective heq
  have hmod : (t₁ + 1) % (m * n) = (t₂ + 1) % (m * n) := congrArg Fin.val hidx
  have hpos : 0 < m * n := Nat.mul_pos hm hn
  by_cases h1 : t₁ + 1 < m * n <;> by_cases h2 : t₂ + 1 < m * n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    omega
  · have ht2 : t₂ + 1 = m * n := by omega
    rw [Nat.mod_eq_of_lt h1, ht2, Nat.mod_self] at hmod
    omega
  · have ht1 : t₁ + 1 = m * n := by omega
    rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod
    omega
  · omega

/-- `kolamCircuit hm hn hcop` is a simple directed cycle in `kolamDigraph hm hn hcop`. -/
theorem kolamCircuit_isCycle {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).IsCycle := by
  rw [TauCeti.ArrowWalk.isCycle_def]
  exact ⟨by rw [length_kolamCircuit]; exact Nat.mul_pos hm hn,
    nodup_vertices_tail_kolamCircuit hm hn hcop⟩

/-- Hamiltonian property (`1MainTEX.tex`, lines 284–287, 352): `kolamCircuit hm hn hcop` visits
every one of the $m \cdot n$ dot vertices in `KolamVertex m n` exactly once. -/
theorem kolamCircuit_hamiltonian {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).vertices.tail.Nodup ∧
    ∀ v : KolamVertex m n, v ∈ (kolamCircuit hm hn hcop).vertices.tail := by
  refine ⟨nodup_vertices_tail_kolamCircuit hm hn hcop, fun v ↦ ?_⟩
  rw [vertices_tail_kolamCircuit, List.mem_map]
  let i : Fin (m * n) := (stepVertexEquiv hm hn hcop).symm v
  let t : ℕ := (i.val + (m * n - 1)) % (m * n)
  have ht_lt : t < m * n := Nat.mod_lt _ (Nat.mul_pos hm hn)
  refine ⟨t, List.mem_range.mpr ht_lt, ?_⟩
  have hfin : (⟨(t + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ : Fin (m * n)) = i :=
    Fin.ext (mod_add_sub_one_mod i.isLt)
  rw [hfin]
  exact (stepVertexEquiv hm hn hcop).apply_symm_apply v

/-- Eulerian circuit property (`1MainTEX.tex`, lines 352, 362): `kolamCircuit hm hn hcop` traverses
every directed edge of `kolamDigraph hm hn hcop` once without repetition. -/
theorem kolamCircuit_eulerian {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (kolamCircuit hm hn hcop).arrows.Nodup ∧
    ∀ a : Σ u v, (kolamDigraph hm hn hcop).AdjHom u v, a ∈ (kolamCircuit hm hn hcop).arrows := by
  have hnodup : (kolamCircuit hm hn hcop).arrows.Nodup :=
    TauCeti.ArrowWalk.nodup_arrows_of_nodup_tail (nodup_vertices_tail_kolamCircuit hm hn hcop)
  refine ⟨hnodup, fun a ↦ ?_⟩
  rcases a with ⟨u, v, ⟨hadj⟩⟩
  rw [kolamDigraph_adj_iff] at hadj
  obtain ⟨_, hmem⟩ := kolamCircuit_hamiltonian hm hn hcop
  have hv_mem : v ∈ (kolamCircuit hm hn hcop).vertices.tail := hmem v
  have hmap := TauCeti.ArrowWalk.map_target_arrows (kolamCircuit hm hn hcop)
  rw [← hmap, List.mem_map] at hv_mem
  rcases hv_mem with ⟨e, he_mem, he_tgt⟩
  rcases e with ⟨u', v', ⟨hadj'⟩⟩
  dsimp at he_tgt
  subst he_tgt
  rw [kolamDigraph_adj_iff] at hadj'
  have hu_eq : u' = u := (nextVertex hm hn hcop).injective (hadj'.trans hadj.symm)
  subst hu_eq
  exact he_mem

/-- `kolamCircuit hm hn hcop` satisfies the canonical `Digraph.IsEulerianTrail` predicate for
`kolamDigraph hm hn hcop`. -/
theorem kolamCircuit_isEulerianTrail {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (kolamDigraph hm hn hcop).IsEulerianTrail (kolamCircuit hm hn hcop) :=
  Digraph.isEulerianTrail_iff.mpr (kolamCircuit_eulerian hm hn hcop)

/-- Whenever there is more than one dot vertex ($m \cdot n > 1$), `kolamDigraph hm hn hcop` has
no self-loops. -/
theorem kolamDigraph_isLoopless {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hmn : 1 < m * n) :
    (kolamDigraph hm hn hcop).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hadj
  rw [kolamDigraph_adj_iff] at hadj
  let i : Fin (m * n) := (stepVertexEquiv hm hn hcop).symm v
  have hv : stepVertex hm hn hcop i = v := (stepVertexEquiv hm hn hcop).apply_symm_apply v
  rw [← hv, nextVertex_stepVertex] at hadj
  have hval : (i.val + 1) % (m * n) = i.val :=
    congrArg Fin.val ((stepVertexEquiv hm hn hcop).injective hadj)
  by_cases hlt : i.val + 1 < m * n
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : i.val + 1 = m * n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

/-- Cyclic rotation of the $n$ radial arms by one step, fixing radial layer indices. -/
def armRotatePerm {m n : ℕ} (hn : 0 < n) : Equiv.Perm (KolamVertex m n) :=
  Equiv.prodCongr (Equiv.refl (Finset.Icc 1 m)) (stepSuccPerm n hn)

/-- `armRotatePerm` fixes the radial layer coordinate. -/
@[simp]
theorem armRotatePerm_fst {m n : ℕ} (hn : 0 < n) (u : KolamVertex m n) :
    (armRotatePerm hn u).1 = u.1 := by
  rfl

/-- `armRotatePerm` advances the arm coordinate by `stepSuccPerm n hn`. -/
@[simp]
theorem armRotatePerm_snd {m n : ℕ} (hn : 0 < n) (u : KolamVertex m n) :
    (armRotatePerm hn u).2 = stepSuccPerm n hn u.2 := by
  rfl

/-- The directed step permutation `nextVertex` commutes with arm rotation `armRotatePerm`. -/
theorem nextVertex_armRotatePerm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (u : KolamVertex m n) :
    nextVertex hm hn hcop (armRotatePerm hn u) =
      armRotatePerm hn (nextVertex hm hn hcop u) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [armRotatePerm_fst, nextVertex_fst, nextVertex_fst, armRotatePerm_fst]
  · apply Fin.ext
    rw [armRotatePerm_snd, nextVertex_snd, armRotatePerm_snd]
    simp [stepSuccPerm, nextVertex_snd]

/-- One-step arm rotation defines a digraph automorphism of `kolamDigraph hm hn hcop`,
witnessing the $n$-fold rotational symmetry of the Kolam pattern. -/
noncomputable def kolamDigraph_rotIso {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (kolamDigraph hm hn hcop).Iso (kolamDigraph hm hn hcop) where
  toEquiv := armRotatePerm hn
  map_rel_iff' {u v} := by
    simp only [kolamDigraph_adj_iff, nextVertex_armRotatePerm]
    exact (armRotatePerm hn).injective.eq_iff

/-- Evaluation of `kolamDigraph_rotIso`. -/
@[simp]
theorem kolamDigraph_rotIso_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (u : KolamVertex m n) :
    kolamDigraph_rotIso hm hn hcop u = armRotatePerm hn u := by
  rfl

/-- Reversing the traversal orientation of `kolamDigraph hm hn hcop` leaves the underlying
undirected simple graph unchanged. -/
theorem kolamDigraph_reverse_toSimpleGraphInclusive {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    (kolamDigraph hm hn hcop).reverse.toSimpleGraphInclusive =
      (kolamDigraph hm hn hcop).toSimpleGraphInclusive :=
  Digraph.toSimpleGraphInclusive_reverse (kolamDigraph hm hn hcop)

/-- Non-vacuity concrete witness for even-ordered Kolam graphs at $(m, n) = (4, 3)$ and
$(4, 5)$: both satisfy `Even m`, positivity, coprimality, balance, looplessness, arc counts
$12$ and $20$, Eulerian trail and cycle lengths $12$ and $20$, and first directed steps
$(4, 0) \to (3, 1)$ and $(4, 0) \to (1, 1)$. -/
theorem kolamDigraph_even_witness :
    (∃ (hm : 0 < 4) (hn : 0 < 3) (hcop : Nat.Coprime 4 3),
      Even (4 : ℕ) ∧
      (kolamDigraph hm hn hcop).IsBalanced ∧
      (kolamDigraph hm hn hcop).IsLoopless ∧
      (kolamDigraph hm hn hcop).arcCount = 12 ∧
      (kolamDigraph hm hn hcop).IsEulerianTrail (kolamCircuit hm hn hcop) ∧
      (kolamCircuit hm hn hcop).IsCycle ∧
      (kolamCircuit hm hn hcop).length = 12 ∧
      (kolamDigraph hm hn hcop).Adj (startVertex hm hn)
        (⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ⟨1, by omega⟩)) ∧
    (∃ (hm : 0 < 4) (hn : 0 < 5) (hcop : Nat.Coprime 4 5),
      Even (4 : ℕ) ∧
      (kolamDigraph hm hn hcop).IsBalanced ∧
      (kolamDigraph hm hn hcop).IsLoopless ∧
      (kolamDigraph hm hn hcop).arcCount = 20 ∧
      (kolamDigraph hm hn hcop).IsEulerianTrail (kolamCircuit hm hn hcop) ∧
      (kolamCircuit hm hn hcop).IsCycle ∧
      (kolamCircuit hm hn hcop).length = 20 ∧
      (kolamDigraph hm hn hcop).Adj (startVertex hm hn)
        (⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ⟨1, by omega⟩)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by omega, by omega, by decide, ⟨2, rfl⟩,
      kolamDigraph_isBalanced _ _ _,
      kolamDigraph_isLoopless _ _ _ (by omega),
      kolamDigraph_arcCount _ _ _,
      kolamCircuit_isEulerianTrail _ _ _,
      kolamCircuit_isCycle _ _ _,
      length_kolamCircuit _ _ _, ?_⟩
    rw [kolamDigraph_adj_iff]
    apply Prod.ext
    · apply Subtype.ext
      rw [nextVertex_fst]
      simp [startVertex]
    · apply Fin.ext
      rw [nextVertex_snd]
      simp [startVertex]
  · refine ⟨by omega, by omega, by decide, ⟨2, rfl⟩,
      kolamDigraph_isBalanced _ _ _,
      kolamDigraph_isLoopless _ _ _ (by omega),
      kolamDigraph_arcCount _ _ _,
      kolamCircuit_isEulerianTrail _ _ _,
      kolamCircuit_isCycle _ _ _,
      length_kolamCircuit _ _ _, ?_⟩
    rw [kolamDigraph_adj_iff]
    apply Prod.ext
    · apply Subtype.ext
      rw [nextVertex_fst]
      simp [startVertex]
    · apply Fin.ext
      rw [nextVertex_snd]
      simp [startVertex]

end Papers.arxiv_2507_02874
