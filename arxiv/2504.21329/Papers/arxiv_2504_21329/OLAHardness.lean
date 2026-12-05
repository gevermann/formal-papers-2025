module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Linear Arrangement (OLA) is NP-Hard (Section 4 Prerequisite)

This module formalizes the Optimal Linear Arrangement (`OLA`) decision problem cited in Section 4
of *Drawing Reeb Graphs* (`main.tex:558-568`) and proves its `NP`-hardness unconditionally under
standard Lean axioms via a polynomial-time many-one reduction from `Cslib.Complexity.SimpleMaxCut`
(already proved `NP`-hard in `CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple`).

## Main definitions

* `OLAInstance`: an instance `(graph, bound)` of Optimal Linear Arrangement.
* `encOLA`: canonical binary encoding of `OLAInstance` as `encPair encGraph encNat`.
* `edgeDist`, `olaCost`: total arrangement cost `∑_{{u,v} ∈ E} |f(u) - f(v)|`.
* `OLA`: the decision language `{ x : OLAInstance | ∃ f, olaCost x.graph.induced f ≤ x.bound }`.
* `simpleMaxCutToOLA`: complement-padding polynomial-time reduction `K_L \ E(G)`.

## Main results

* `computableInPolyTime_simpleMaxCutToOLA`: `simpleMaxCutToOLA` runs in polynomial time.
* `simpleMaxCutToOLA_mem_iff`: `x ∈ SimpleMaxCut ↔ simpleMaxCutToOLA x ∈ OLA`.
* `polyTimeReducible_SimpleMaxCut_OLA`: `PolyTimeReducible encSimpleMaxCut encOLA SimpleMaxCut OLA`.
* `ola_npHard`: `Cslib.Complexity.NPHard encOLA OLA`.
-/

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Papers.arxiv_2504_21329

public section

/-- An instance of the **Optimal Linear Arrangement (OLA)** decision problem
(`main.tex:565-568`): a finite simple graph encoded as a `Cslib.Complexity.Graph` together with
a target cost bound `bound : ℕ`. -/
@[ext]
structure OLAInstance where
  /-- The input graph, interpreted as the simple graph `graph.induced` on its declared vertices. -/
  graph : Cslib.Complexity.Graph
  /-- The target total arrangement cost bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `OLAInstance` as `(graph, bound)` via `encPair encGraph encNat`. -/
def encOLA : OLAInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encGraph encNat (x.graph, x.bound), fun x y h ↦ by
    have hp := (encPair encGraph encNat).injective h
    cases x; cases y
    simp only [Prod.mk.injEq] at hp
    rw [hp.1, hp.2]⟩

/-- The projection `OLAInstance.graph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_olaInstance_graph :
    ComputableInPolyTime OLAInstance.graph encOLA encGraph :=
  (ComputableInPolyTime.fst encGraph encNat).comp
    (ComputableInPolyTime.of_eq (f := fun x : OLAInstance ↦ (x.graph, x.bound)) (fun _ ↦ rfl))

/-- The projection `OLAInstance.bound` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_olaInstance_bound :
    ComputableInPolyTime OLAInstance.bound encOLA encNat :=
  (ComputableInPolyTime.snd encGraph encNat).comp
    (ComputableInPolyTime.of_eq (f := fun x : OLAInstance ↦ (x.graph, x.bound)) (fun _ ↦ rfl))

/-- Constructing an `OLAInstance` from polynomial-time components is polynomial time. -/
theorem computableInPolyTime_olaInstance_mk {α : Type} {encIn : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {b : α → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨g a, b a⟩ : OLAInstance)) encIn encOLA :=
  (ComputableInPolyTime.of_eq (f := fun p : Cslib.Complexity.Graph × ℕ ↦ (⟨p.1, p.2⟩ : OLAInstance))
    (fun _ ↦ rfl)).comp (hg.prod hb)

/-- The length `|f(u) - f(v)|` of an unordered vertex pair under a linear ordering `f`. -/
def edgeDist {V : Type*} {n : ℕ} (f : V → Fin n) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ Nat.dist (f u).val (f v).val, fun _ _ ↦ Nat.dist_comm _ _⟩

/-- Evaluation of `edgeDist` on a pair `s(u, v)`. -/
@[simp] theorem edgeDist_mk {V : Type*} {n : ℕ} (f : V → Fin n) (u v : V) :
    edgeDist f s(u, v) = Nat.dist (f u).val (f v).val := by
  rfl

/-- The total linear-arrangement cost `∑_{e ∈ E(H)} |f(u) - f(v)|` of a bijection
`f : V ≃ Fin (Fintype.card V)` on a finite simple graph `H` (`main.tex:565-568`). -/
noncomputable def olaCost {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) : ℕ := by
  classical
  exact ∑ e ∈ H.edgeFinset, edgeDist f e

/-- **Optimal Linear Arrangement (OLA)** (`main.tex:565-568`): `x ∈ OLA` iff there exists a linear
ordering (bijection) `f : {v // v ∈ x.graph.vertices} ≃ Fin _` of the declared vertices of
`x.graph` whose total edge-length sum `olaCost x.graph.induced f` is at most `x.bound`. -/
def OLA : Set OLAInstance :=
  { x | ∃ f : {v // v ∈ x.graph.vertices} ≃ Fin (Fintype.card {v // v ∈ x.graph.vertices}),
      olaCost x.graph.induced f ≤ x.bound }

/-- Unfolding characterization of `x ∈ OLA`. -/
theorem mem_OLA_iff {x : OLAInstance} :
    x ∈ OLA ↔
      ∃ f : {v // v ∈ x.graph.vertices} ≃ Fin (Fintype.card {v // v ∈ x.graph.vertices}),
        olaCost x.graph.induced f ≤ x.bound := by
  rfl

/-- Total arrangement cost `S(L) = L(L - 1)(L + 1) / 6` of the complete graph `K_L`. -/
@[expose] def completeOLACost (L : ℕ) : ℕ := L * (L - 1) * (L + 1) / 6

/-- `6` divides `L * (L - 1) * (L + 1)` for every `L : ℕ`. -/
private theorem six_dvd_complete_prod (L : ℕ) : 6 ∣ L * (L - 1) * (L + 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hstep : (k + 2) * (k + 1) * (k + 3) =
          (k + 1) * k * (k + 2) + 3 * ((k + 1) * (k + 2)) := by ring
      have h2 : 2 ∣ (k + 1) * (k + 2) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
      obtain ⟨q, hq⟩ := ih
      obtain ⟨r, hr⟩ := h2
      have hq' : (k + 1) * k * (k + 2) = 6 * q := by simpa using hq
      refine ⟨q + r, ?_⟩
      change (k + 2) * (k + 1) * (k + 3) = 6 * (q + r)
      rw [hstep, hq', hr]; ring

/-- Closed form `6 * completeOLACost L = L * (L - 1) * (L + 1)`. -/
private theorem six_mul_completeOLACost (L : ℕ) :
    6 * completeOLACost L = L * (L - 1) * (L + 1) :=
  Nat.mul_div_cancel' (six_dvd_complete_prod L)

/-- Helper: double-sum formula `2 * olaCost H f = ∑ u, ∑ v, if H.Adj u v then |f u - f v| else 0`.
-/
theorem two_mul_olaCost {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V ≃ Fin (Fintype.card V)) :
    2 * olaCost H f =
      ∑ u : V, ∑ v : V, if H.Adj u v then Nat.dist (f u).val (f v).val else 0 := by
  classical
  have hcost : olaCost H f = ∑ e ∈ H.edgeFinset, edgeDist f e := by
    unfold olaCost
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [hcost]
  -- Map ordered adjacent pairs `(u, v)` to undirected edges `s(u, v)` with fiber size `2`.
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2
  have hsum_P :
      (∑ u : V, ∑ v : V, if H.Adj u v then Nat.dist (f u).val (f v).val else 0) =
      ∑ p ∈ P, edgeDist f s(p.1, p.2) := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [edgeDist_mk]
  rw [hsum_P]
  have hfib : (∑ p ∈ P, edgeDist f s(p.1, p.2)) =
      ∑ e ∈ H.edgeFinset, ∑ p ∈ P.filter (fun p ↦ s(p.1, p.2) = e), edgeDist f s(p.1, p.2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
    rw [SimpleGraph.mem_edgeFinset]
    exact (Finset.mem_filter.mp hp).2
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : u ≠ v := huv.ne
    have hfilt : P.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_pair (by intro h; exact hne (congrArg Prod.fst h))]
    simp [edgeDist_mk, Nat.dist_comm, two_mul]

/-- Helper: sum of `|i - j|` over `(i, j) : Fin L × Fin L` equals `2 * completeOLACost L`. -/
private theorem sum_dist_fin_eq (L : ℕ) :
    (∑ i : Fin L, ∑ j : Fin L, Nat.dist i.val j.val) = 2 * completeOLACost L := by
  suffices h : 3 * (∑ i : Fin L, ∑ j : Fin L, Nat.dist i.val j.val) = L * (L - 1) * (L + 1) by
    have h6 := six_mul_completeOLACost L
    omega
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), Nat.dist i.val j.val) =
        (∑ i : Fin k, ∑ j : Fin k, Nat.dist i.val j.val) +
        2 * (∑ i : Fin k, (k - i.val)) := by
      rw [Fin.sum_univ_castSucc]
      have hinner : ∀ i : Fin k,
          (∑ j : Fin (k + 1), Nat.dist i.castSucc.val j.val) =
          (∑ j : Fin k, Nat.dist i.val j.val) + (k - i.val) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hi : i.val ≤ k := i.isLt.le
        congr 1
        rw [Nat.dist_eq_sub_of_le hi]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.dist_self, add_zero]
      have hlast : (∑ j : Fin k, Nat.dist k j.val) = ∑ j : Fin k, (k - j.val) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le j.isLt.le]
      rw [hlast]
      ring
    have hlin : 2 * (∑ i : Fin k, (k - i.val)) = k * (k + 1) := by
      clear ih hsplit
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hshift : ∀ i : Fin m, m + 1 - i.val = (m - i.val) + 1 := by
          intro i; have := i.isLt; omega
        simp_rw [hshift]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [smul_eq_mul, mul_one, show m + 1 - m = 1 by omega]
        linarith
    rw [hsplit, mul_add, ih]
    rcases k with _ | m
    · simp
    · have h2 : 3 * (2 * ∑ i : Fin (m + 1), (m + 1 - i.val)) = 3 * ((m + 1) * (m + 2)) := by
        rw [hlin]
      rw [h2]
      simp only [Nat.add_sub_cancel]
      ring

/-- Helper: under any bijection `f : Fin L ≃ Fin L`, the sum of `Nat.dist (f i) (f j)` over all
pairs `(i, j)` equals `2 * completeOLACost L`. -/
private theorem sum_dist_equiv_eq {L : ℕ} (f : Fin L ≃ Fin L) :
    (∑ i : Fin L, ∑ j : Fin L, Nat.dist (f i).val (f j).val) = 2 * completeOLACost L := by
  have h1 : (∑ i : Fin L, ∑ j : Fin L, Nat.dist (f i).val (f j).val) =
      ∑ i : Fin L, ∑ j : Fin L, Nat.dist i.val j.val := by
    rw [Fintype.sum_equiv f _ (fun i ↦ ∑ j : Fin L, Nat.dist i.val j.val) (fun i ↦ ?_)]
    exact Fintype.sum_equiv f _ (fun j ↦ Nat.dist (f i).val j.val) (fun _ ↦ rfl)
  rw [h1, sum_dist_fin_eq]

/-- Helper: threshold-counting representation of `Nat.dist a b` for `a, b < L`. -/
private theorem nat_dist_eq_sum_thresholds {L a b : ℕ} (ha : a < L) (hb : b < L) :
    Nat.dist a b =
      ∑ t ∈ Finset.range (L - 1), if (a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a) then 1 else 0 := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    have hfilt : (Finset.range (L - 1)).filter (fun t ↦ (a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a)) =
        Finset.Ico a b := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    have hfilt : (Finset.range (L - 1)).filter (fun t ↦ (a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a)) =
        Finset.Ico b a := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]

/-- Helper: `M * W ≤ completeOLACost L` when `n ≥ 1`, `W ≤ n * n`, `M = n^3 + 1`, `L = n + M`. -/
private theorem mul_bound_le_completeOLACost {n W : ℕ} (hn : 1 ≤ n) (hW : W ≤ n * n) :
    (n * n * n + 1) * W ≤ completeOLACost (n + (n * n * n + 1)) := by
  set M := n * n * n + 1
  set L := n + M
  have h6 := six_mul_completeOLACost L
  suffices h : 6 * (M * W) ≤ L * (L - 1) * (L + 1) by omega
  have hMW : 6 * (M * W) ≤ 6 * (M * (n * n)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left M hW)
  refine hMW.trans ?_
  have hLsub : L - 1 = n + n * n * n := rfl
  rw [hLsub]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · dsimp [L, M]; decide
  · have hge2 : 2 ≤ n := hn2
    have h1 : M ≤ L := by dsimp [L, M]; omega
    have h2 : n * n ≤ n + n * n * n := by nlinarith
    have h3 : 6 ≤ L + 1 := by dsimp [L, M]; nlinarith
    calc 6 * (M * (n * n))
        = M * (n * n) * 6 := by ring
      _ ≤ L * (n + n * n * n) * (L + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- Trivial YES instance of `OLA` (empty graph with bound `0`). -/
@[expose] def olaYesInstance : OLAInstance := ⟨⟨[], []⟩, 0⟩

/-- Trivial NO instance of `OLA` (single edge with bound `0`). -/
@[expose] def olaNoInstance : OLAInstance := ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

/-- `olaYesInstance ∈ OLA`. -/
private theorem olaYesInstance_mem : olaYesInstance ∈ OLA := by
  rw [mem_OLA_iff]
  have hcard : Fintype.card {v // v ∈ olaYesInstance.graph.vertices} = 0 := by
    rw [Graph.card_vertexSubtype]
    simp [olaYesInstance]
  refine ⟨(Fintype.equivFin _).trans (finCongr hcard), ?_⟩
  have h2 := two_mul_olaCost olaYesInstance.graph.induced
    ((Fintype.equivFin _).trans (finCongr hcard))
  rw [Finset.sum_eq_zero (fun u _ ↦ absurd u.2 List.not_mem_nil)] at h2
  change olaCost olaYesInstance.graph.induced _ ≤ 0
  omega

/-- `olaNoInstance ∉ OLA`. -/
private theorem olaNoInstance_not_mem : olaNoInstance ∉ OLA := by
  rw [mem_OLA_iff]
  rintro ⟨f, hf⟩
  have h2 := two_mul_olaCost olaNoInstance.graph.induced f
  have h0 : (0 : ℕ) ∈ olaNoInstance.graph.vertices := by simp [olaNoInstance]
  have h1 : (1 : ℕ) ∈ olaNoInstance.graph.vertices := by simp [olaNoInstance]
  let u0 : {v // v ∈ olaNoInstance.graph.vertices} := ⟨0, h0⟩
  let u1 : {v // v ∈ olaNoInstance.graph.vertices} := ⟨1, h1⟩
  have hne01 : (0 : ℕ) ≠ 1 := by omega
  have hadj : olaNoInstance.graph.induced.Adj u0 u1 := by
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, olaNoInstance, u0, u1]
    exact ⟨hne01, Or.inl (List.mem_singleton.mpr rfl)⟩
  have hne : f u0 ≠ f u1 := fun h ↦ hne01 (congrArg Subtype.val (f.injective h))
  have hpos : 0 < Nat.dist (f u0).val (f u1).val := by
    have hval : (f u0).val ≠ (f u1).val := fun h ↦ hne (Fin.ext h)
    exact Nat.dist_pos_of_ne hval
  have hge : Nat.dist (f u0).val (f u1).val ≤
      ∑ u : {v // v ∈ olaNoInstance.graph.vertices},
        ∑ v : {v // v ∈ olaNoInstance.graph.vertices},
          if olaNoInstance.graph.induced.Adj u v then Nat.dist (f u).val (f v).val else 0 := by
    calc Nat.dist (f u0).val (f u1).val
        = if olaNoInstance.graph.induced.Adj u0 u1 then
            Nat.dist (f u0).val (f u1).val else 0 := by
          simp only [hadj, ↓reduceIte]
      _ ≤ ∑ v : {v // v ∈ olaNoInstance.graph.vertices},
            if olaNoInstance.graph.induced.Adj u0 v then Nat.dist (f u0).val (f v).val else 0 :=
          Finset.single_le_sum (f := fun v ↦ if olaNoInstance.graph.induced.Adj u0 v then
            Nat.dist (f u0).val (f v).val else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u1)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun u ↦ ∑ v, if olaNoInstance.graph.induced.Adj u v then
            Nat.dist (f u).val (f v).val else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u0)
  change olaCost olaNoInstance.graph.induced f ≤ 0 at hf
  omega

/-- Complement-padding edge list of `K_L \ E(G)` on vertices `0, ..., L - 1`, where `0, ..., n - 1`
represent `G.distinctVertices` and `n, ..., L - 1` are `M = n^3 + 1` dummy padding vertices. -/
def complementPadEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  let L := n + (n * n * n + 1)
  (List.range L).flatMap fun i ↦
    ((List.range L).filter fun j ↦
      decide (i < j) &&
        !(decide (i < n) && decide (j < n) && G.adjBool (vs.getD i 0) (vs.getD j 0))).map
      fun j ↦ (i, j)

/-- **Complement-padding reduction from `SimpleMaxCut` to `OLA`**: given `(G, W)` with `n` distinct
vertices, returns trivial YES if `W = 0`, trivial NO if `W > n^2`, and otherwise constructs
`K_L \ E(G)` on `L = n + n^3 + 1` vertices with OLA threshold `S(L) - (n^3 + 1) * W`. -/
def simpleMaxCutToOLA (x : SimpleMaxCutInstance) : OLAInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let M := n * n * n + 1
  let L := n + M
  if x.bound == 0 then
    olaYesInstance
  else if n * n < x.bound then
    olaNoInstance
  else
    ⟨⟨List.range L, complementPadEdges x.graph⟩, completeOLACost L - M * x.bound⟩

/-- Polynomial-time computability of `complementPadEdges`. -/
private theorem computableInPolyTime_complementPadEdges :
    ComputableInPolyTime complementPadEdges encGraph (encList (encPair encNat encNat)) := by
  unfold complementPadEdges
  have hvs : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices)
      encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hL : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length; n + (n * n * n + 1))
      encGraph encUnary := by
    dsimp only; fun_prop
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        List.range (G.distinctVertices.length +
          (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1)))
      encGraph (encList encUnary) :=
    ComputableInPolyTime.unary_range' hL
  have hbody : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        let vs := p.1.distinctVertices
        let n := vs.length
        let L := n + (n * n * n + 1)
        ((List.range L).filter fun j ↦
          decide (p.2 < j) &&
            !(decide (p.2 < n) && decide (j < n) &&
              p.1.adjBool (vs.getD p.2 0) (vs.getD j 0))).map fun j ↦ (p.2, j))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hrange_p : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          List.range (p.1.distinctVertices.length +
            (p.1.distinctVertices.length * p.1.distinctVertices.length *
              p.1.distinctVertices.length + 1)))
        (encPair encGraph encUnary) (encList encUnary) :=
      hrange.comp (ComputableInPolyTime.fst encGraph encUnary)
    have hpred : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          decide (q.1.2 < q.2) &&
            !(decide (q.1.2 < q.1.1.distinctVertices.length) &&
              decide (q.2 < q.1.1.distinctVertices.length) &&
              q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
                (q.1.1.distinctVertices.getD q.2 0)))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by
      have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have hi : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hj : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hvs_q : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
          (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
        hvs.comp hG
      have hn_q : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        hn.comp hG
      have hvi : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
          (hvs_q.prod hi)
      have hvj : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
          (hvs_q.prod hj)
      have hadj : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0))
          (encPair (encPair encGraph encUnary) encUnary) encBool :=
        Graph.computableInPolyTime_adjBool_comp hG hvi hvj
      have h1 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
          (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
      have h2 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            decide (q.1.2 < q.1.1.distinctVertices.length))
          (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
      have h3 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (q.2 < q.1.1.distinctVertices.length))
          (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
      fun_prop
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          (List.range (p.1.distinctVertices.length +
            (p.1.distinctVertices.length * p.1.distinctVertices.length *
              p.1.distinctVertices.length + 1))).filter fun j ↦
            decide (p.2 < j) &&
              !(decide (p.2 < p.1.distinctVertices.length) &&
                decide (j < p.1.distinctVertices.length) &&
                p.1.adjBool (p.1.distinctVertices.getD p.2 0)
                  (p.1.distinctVertices.getD j 0)))
        (encPair encGraph encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrange_p hpred
    have hpair : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ (q.1.2, q.2))
        (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
      have hi_bin : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hj_bin : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact hi_bin.prod hj_bin
    exact ComputableInPolyTime.mapWithInput hfilt hpair
  exact ComputableInPolyTime.flatMapWithInput hrange hbody

/-- `simpleMaxCutToOLA` is computable in polynomial time. -/
theorem computableInPolyTime_simpleMaxCutToOLA :
    ComputableInPolyTime simpleMaxCutToOLA encSimpleMaxCut encOLA := by
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph)
      encSimpleMaxCut encGraph := by fun_prop
  have hW : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hn_u : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hM_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let n := x.graph.distinctVertices.length; n * n * n + 1)
      encSimpleMaxCut encUnary := by dsimp only; fun_prop
  have hM_b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let n := x.graph.distinctVertices.length; n * n * n + 1)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp hM_u
  have hL_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let n := x.graph.distinctVertices.length; n + (n * n * n + 1))
      encSimpleMaxCut encUnary := by dsimp only; fun_prop
  have hL_b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let n := x.graph.distinctVertices.length; n + (n * n * n + 1))
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp hL_u
  have hverts : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        List.range (let n := x.graph.distinctVertices.length; n + (n * n * n + 1)))
      encSimpleMaxCut (encList encNat) := by
    have hr := ComputableInPolyTime.unary_range' hL_u
    have hm := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hr
    simpa [List.map_id] using hm
  have hedges : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ complementPadEdges x.graph)
      encSimpleMaxCut (encList (encPair encNat encNat)) :=
    computableInPolyTime_complementPadEdges.comp hG
  have hgraph_main : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        ({ vertices := List.range (let n := x.graph.distinctVertices.length; n + (n * n * n + 1))
           edges := complementPadEdges x.graph } : Cslib.Complexity.Graph))
      encSimpleMaxCut encGraph := by
    dsimp only; fun_prop
  have hbound_main : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let n := x.graph.distinctVertices.length
        let M := n * n * n + 1
        let L := n + M
        completeOLACost L - M * x.bound)
      encSimpleMaxCut encNat := by
    dsimp only [completeOLACost]
    have hLsub : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          (x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) - 1)
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_sub' hL_b (ComputableInPolyTime.const 1)
    have hLadd : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          (x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) + 1)
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_add' hL_b (ComputableInPolyTime.const 1)
    have hprod : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          (x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) *
          ((x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) - 1) *
          ((x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) + 1))
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' hL_b hLsub) hLadd
    have hdiv : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          ((x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) *
          ((x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) - 1) *
          ((x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length + 1)) + 1)) / 6)
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_div' hprod (ComputableInPolyTime.const 6)
    have hMW : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
            x.graph.distinctVertices.length + 1) * x.bound)
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_mul' hM_b hW
    exact ComputableInPolyTime.binary_sub' hdiv hMW
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        (⟨⟨List.range (let n := x.graph.distinctVertices.length; n + (n * n * n + 1)),
          complementPadEdges x.graph⟩,
          let n := x.graph.distinctVertices.length
          let M := n * n * n + 1
          let L := n + M
          completeOLACost L - M * x.bound⟩ : OLAInstance))
      encSimpleMaxCut encOLA :=
    computableInPolyTime_olaInstance_mk hgraph_main hbound_main
  have hc1 : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.bound == 0)
      encSimpleMaxCut encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound))
      encSimpleMaxCut encBool := by
    have hsq : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance ↦
          x.graph.distinctVertices.length * x.graph.distinctVertices.length)
        encSimpleMaxCut encNat :=
      ComputableInPolyTime.binary_mul' hn_b hn_b
    exact ComputableInPolyTime.binary_lt' hsq hW
  have hinner : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        if decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound)
        then olaNoInstance
        else
          ⟨⟨List.range (let n := x.graph.distinctVertices.length; n + (n * n * n + 1)),
            complementPadEdges x.graph⟩,
            let n := x.graph.distinctVertices.length
            let M := n * n * n + 1
            let L := n + M
            completeOLACost L - M * x.bound⟩)
      encSimpleMaxCut encOLA :=
    ComputableInPolyTime.ite' hc2 (ComputableInPolyTime.const olaNoInstance) hmain
  have hfull : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        if (x.bound == 0) then olaYesInstance
        else if decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound)
        then olaNoInstance
        else
          ⟨⟨List.range (let n := x.graph.distinctVertices.length; n + (n * n * n + 1)),
            complementPadEdges x.graph⟩,
            let n := x.graph.distinctVertices.length
            let M := n * n * n + 1
            let L := n + M
            completeOLACost L - M * x.bound⟩)
      encSimpleMaxCut encOLA :=
    ComputableInPolyTime.ite' hc1 (ComputableInPolyTime.const olaYesInstance) hinner
  convert hfull using 1
  funext x
  simp only [simpleMaxCutToOLA, decide_eq_true_eq]

/-- Adjacency characterization of the complement-padded graph `H = K_L \ E(G)` on `Fin L`. -/
private theorem complementPad_adj_iff (G : Cslib.Complexity.Graph)
    (i j : Fin (G.distinctVertices.length + (G.distinctVertices.length *
      G.distinctVertices.length * G.distinctVertices.length + 1))) :
    let n := G.distinctVertices.length
    let L := n + (n * n * n + 1)
    let H : Cslib.Complexity.Graph := ⟨List.range L, complementPadEdges G⟩
    H.toSimpleGraph.Adj i.val j.val ↔
      i ≠ j ∧ ¬ (∃ (hi : i.val < n) (hj : j.val < n),
        G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv ⟨j.val, hj⟩)) := by
  intro n L H
  have hmem : ∀ a b : ℕ, (a, b) ∈ complementPadEdges G ↔
      a < L ∧ b < L ∧ a < b ∧
      ¬ (∃ (ha : a < n) (hb : b < n),
        G.induced.Adj (G.vertexEquiv ⟨a, ha⟩) (G.vertexEquiv ⟨b, hb⟩)) := by
    intro a b
    simp only [complementPadEdges, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Graph.adjBool_eq_false_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', ⟨hb', hlt, hcond⟩, rfl, rfl⟩
      refine ⟨ha', hb', hlt, ?_⟩
      rintro ⟨ha, hb, hadj⟩
      rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at hadj
      rcases hcond with (h | h) | h
      · exact h ha
      · exact h hb
      · exact h hadj
    · rintro ⟨haL, hbL, hlt, hnot⟩
      refine ⟨a, haL, b, ⟨hbL, hlt, ?_⟩, rfl, rfl⟩
      by_cases ha : a < n
      · by_cases hb : b < n
        · right
          intro hadj
          apply hnot
          refine ⟨ha, hb, ?_⟩
          rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
          exact hadj
        · exact Or.inl (Or.inr hb)
      · exact Or.inl (Or.inl ha)
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨_, _, _, hnot⟩ := (hmem i.val j.val).mp h
      exact ⟨fun heq ↦ hne (congrArg Fin.val heq), hnot⟩
    · obtain ⟨_, _, _, hnot⟩ := (hmem j.val i.val).mp h
      refine ⟨fun heq ↦ hne (congrArg Fin.val heq), fun ⟨hi, hj, hadj⟩ ↦ hnot ⟨hj, hi, hadj.symm⟩⟩
  · rintro ⟨hne, hnot⟩
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    refine ⟨hval_ne, ?_⟩
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Or.inl ((hmem i.val j.val).mpr ⟨i.isLt, j.isLt, hlt, hnot⟩)
    · exact Or.inr ((hmem j.val i.val).mpr ⟨j.isLt, i.isLt, hgt,
        fun ⟨hj, hi, hadj⟩ ↦ hnot ⟨hi, hj, hadj.symm⟩⟩)

/-- Vertex-subtype cardinality for a graph whose vertex list is `List.range L`. -/
private theorem card_rangeGraph_vertices (L : ℕ) (es : List (ℕ × ℕ)) :
    Fintype.card {v // v ∈ ({ vertices := List.range L, edges := es } :
      Cslib.Complexity.Graph).vertices} = L := by
  rw [Graph.card_vertexSubtype]
  change (List.range L).toFinset.card = L
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]

/-- Canonical vertex equivalence `Fin L ≃ {v // v ∈ (List.range L)}` for a range-vertex graph. -/
private def rangeGraphEquiv (L : ℕ) (es : List (ℕ × ℕ)) :
    Fin L ≃ {v // v ∈ ({ vertices := List.range L, edges := es } :
      Cslib.Complexity.Graph).vertices} where
  toFun i := ⟨i.val, List.mem_range.mpr i.isLt⟩
  invFun v := ⟨v.val, List.mem_range.mp v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Helper: complementary-sum identity for `H = K_L \ E(G)` under `π : Fin L ≃ Fin L`. -/
private theorem complementPad_olaCost_sum (G : Cslib.Complexity.Graph)
    (π : Fin (G.distinctVertices.length +
      (G.distinctVertices.length * G.distinctVertices.length *
        G.distinctVertices.length + 1)) ≃
      Fin (G.distinctVertices.length +
        (G.distinctVertices.length * G.distinctVertices.length *
          G.distinctVertices.length + 1))) :
    let n := G.distinctVertices.length
    let L := n + (n * n * n + 1)
    let H : Cslib.Complexity.Graph := ⟨List.range L, complementPadEdges G⟩
    let hcardH : Fintype.card {v // v ∈ H.vertices} = L :=
      card_rangeGraph_vertices L (complementPadEdges G)
    let eH : Fin L ≃ {v // v ∈ H.vertices} := rangeGraphEquiv L (complementPadEdges G)
    let emb : Fin n → Fin L := fun i ↦ ⟨i.val, by omega⟩
    let f : {v // v ∈ H.vertices} ≃ Fin (Fintype.card {v // v ∈ H.vertices}) :=
      (eH.symm.trans π).trans (finCongr hcardH.symm)
    2 * olaCost H.induced f +
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
          Nat.dist (π (emb u)).val (π (emb v)).val else 0) = 2 * completeOLACost L := by
  classical
  intro n L H hcardH eH emb f
  rw [two_mul_olaCost]
  have h1 : (∑ u : {v // v ∈ H.vertices}, ∑ v : {v // v ∈ H.vertices},
      if H.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) =
      ∑ i : Fin L, ∑ j : Fin L,
        if H.toSimpleGraph.Adj i.val j.val then Nat.dist (π i).val (π j).val else 0 := by
    rw [Fintype.sum_equiv eH.symm _
      (fun i ↦ ∑ j : Fin L, if H.toSimpleGraph.Adj i.val j.val then
        Nat.dist (π i).val (π j).val else 0) (fun u ↦ ?_)]
    rw [Fintype.sum_equiv eH.symm _
      (fun j ↦ if H.toSimpleGraph.Adj (eH.symm u).val j.val then
        Nat.dist (π (eH.symm u)).val (π j).val else 0) (fun v ↦ ?_)]
    simp [f, eH, rangeGraphEquiv, Graph.induced_adj]
  rw [h1]
  have h2 : (∑ u : Fin n, ∑ v : Fin n,
      if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
        Nat.dist (π (emb u)).val (π (emb v)).val else 0) =
      ∑ i : Fin L, ∑ j : Fin L,
        if (∃ (hi : i.val < n) (hj : j.val < n),
          G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv ⟨j.val, hj⟩))
        then Nat.dist (π i).val (π j).val else 0 := by
    symm
    have hsub : ∀ i : Fin L,
        (∑ j : Fin L,
          if (∃ (hi : i.val < n) (hj : j.val < n),
            G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv ⟨j.val, hj⟩))
          then Nat.dist (π i).val (π j).val else 0) =
        if hi : i.val < n then
          ∑ v : Fin n,
            if G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv v) then
              Nat.dist (π i).val (π (emb v)).val else 0
        else 0 := by
      intro i
      by_cases hi : i.val < n
      · trans ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < n),
            if (∃ (hj : j.val < n),
              G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv ⟨j.val, hj⟩))
            then Nat.dist (π i).val (π j).val else 0
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.val < n
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
            exact if_congr ⟨fun ⟨_, hj', h⟩ ↦ ⟨hj', h⟩, fun ⟨hj', h⟩ ↦ ⟨hi, hj', h⟩⟩ rfl rfl
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
            exact ite_eq_right_iff.mpr (fun ⟨_, hj', _⟩ ↦ absurd hj' hj)
        · simp only [hi, ↓reduceDIte]
          symm
          refine Finset.sum_bij (fun v _ ↦ emb v) (fun v _ ↦ by simp [emb, v.isLt])
            (fun v₁ _ v₂ _ h ↦ Fin.ext (congrArg (fun x : Fin L ↦ x.val) h))
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun v _ ↦ by simp [emb, v.isLt])
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        exact ite_eq_right_iff.mpr (fun ⟨hi', _, _⟩ ↦ hi'.elim)
    simp_rw [hsub]
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin L ↦ i.val < n) (fun i _ hne ↦ by
      by_contra h; simp [h] at hne)]
    symm
    refine Finset.sum_bij (fun u _ ↦ emb u) (fun u _ ↦ by simp [emb, u.isLt])
      (fun u₁ _ u₂ _ h ↦ Fin.ext (congrArg (fun x : Fin L ↦ x.val) h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ by simp [emb, u.isLt])
  rw [h2, ← Finset.sum_add_distrib]
  have hpoint : ∀ i : Fin L,
      (∑ j : Fin L,
        if H.toSimpleGraph.Adj i.val j.val then Nat.dist (π i).val (π j).val else 0) +
      (∑ j : Fin L,
        if (∃ (hi : i.val < n) (hj : j.val < n),
          G.induced.Adj (G.vertexEquiv ⟨i.val, hi⟩) (G.vertexEquiv ⟨j.val, hj⟩))
        then Nat.dist (π i).val (π j).val else 0) =
      ∑ j : Fin L, Nat.dist (π i).val (π j).val := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpad := complementPad_adj_iff G i j
    dsimp only at hpad
    rw [show H.toSimpleGraph.Adj i.val j.val ↔ _ from hpad]
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.dist_self, zero_add]
      split_ifs <;> rfl
    · split_ifs with h1' h2' h3'
      · exact absurd h2' h1'.2
      · omega
      · omega
      · exact absurd ⟨hij, h3'⟩ h1'
  simp_rw [hpoint]
  exact sum_dist_equiv_eq π

/-- Forward direction of the complement-padding reduction in the nontrivial regime. -/
private theorem ola_of_simpleMaxCut_main (G : Cslib.Complexity.Graph) {W : ℕ}
    (hn_pos : 1 ≤ G.distinctVertices.length)
    (hW_le : W ≤ G.distinctVertices.length * G.distinctVertices.length)
    (hcut : ∃ S : Finset {v // v ∈ G.vertices}, W ≤ (G.induced.interedges S Sᶜ).card) :
    let n := G.distinctVertices.length
    let M := n * n * n + 1
    let L := n + M
    (⟨⟨List.range L, complementPadEdges G⟩, completeOLACost L - M * W⟩ : OLAInstance) ∈ OLA := by
  classical
  intro n M L
  set H : Cslib.Complexity.Graph := ⟨List.range L, complementPadEdges G⟩
  have hcardH : Fintype.card {v // v ∈ H.vertices} = L :=
    card_rangeGraph_vertices L (complementPadEdges G)
  let eH : Fin L ≃ {v // v ∈ H.vertices} := rangeGraphEquiv L (complementPadEdges G)
  let emb : Fin n → Fin L := fun i ↦ ⟨i.val, by omega⟩
  have hMW_le : M * W ≤ completeOLACost L := mul_bound_le_completeOLACost hn_pos hW_le
  obtain ⟨S, hS⟩ := hcut
  rw [mem_OLA_iff]
  let SA : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ G.vertexEquiv u ∈ S
  let SB : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ G.vertexEquiv u ∉ S
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [SA, SB, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : SA ∪ SB = Finset.univ := by
    ext u; simp only [SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact em _
  have hcard_sum : SA.card + SB.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let eA : SA ≃ Fin SA.card := Fintype.equivFinOfCardEq (Fintype.card_coe SA)
  let eB : SB ≃ Fin SB.card := Fintype.equivFinOfCardEq (Fintype.card_coe SB)
  let πFun : Fin L → Fin L := fun i ↦
    if hi : i.val < n then
      if hA : (⟨i.val, hi⟩ : Fin n) ∈ SA then
        ⟨(eA ⟨⟨i.val, hi⟩, hA⟩).val, by
          have := (eA ⟨⟨i.val, hi⟩, hA⟩).isLt; dsimp only [L]; omega⟩
      else
        have hB : (⟨i.val, hi⟩ : Fin n) ∈ SB := by
          have hmem : (⟨i.val, hi⟩ : Fin n) ∈ SA ∪ SB := by rw [hunion]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp hmem).resolve_left hA
        ⟨SA.card + M + (eB ⟨⟨i.val, hi⟩, hB⟩).val, by
          have := (eB ⟨⟨i.val, hi⟩, hB⟩).isLt; dsimp only [L]; omega⟩
    else
      ⟨SA.card + (i.val - n), by have := i.isLt; dsimp only [L]; omega⟩
  have hπ_inj : Function.Injective πFun := by
    intro i j hij
    have hval : (πFun i).val = (πFun j).val := congrArg Fin.val hij
    dsimp only [πFun] at hval
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte] at hval
      by_cases hAi : (⟨i.val, hi⟩ : Fin n) ∈ SA <;>
        by_cases hAj : (⟨j.val, hj⟩ : Fin n) ∈ SA
      · simp only [hAi, hAj, ↓reduceDIte] at hval
        have heq := eA.injective (Fin.ext hval)
        exact Fin.ext (congrArg (fun x : SA ↦ x.1.val) heq)
      · simp only [hAi, hAj, ↓reduceDIte] at hval
        have := (eA ⟨⟨i.val, hi⟩, hAi⟩).isLt; omega
      · simp only [hAi, hAj, ↓reduceDIte] at hval
        have := (eA ⟨⟨j.val, hj⟩, hAj⟩).isLt; omega
      · simp only [hAi, hAj, ↓reduceDIte] at hval
        have heq := eB.injective (Fin.ext (Nat.add_left_cancel hval))
        exact Fin.ext (congrArg (fun x : SB ↦ x.1.val) heq)
    · simp only [hi, hj, ↓reduceDIte] at hval
      by_cases hAi : (⟨i.val, hi⟩ : Fin n) ∈ SA
      · simp only [hAi, ↓reduceDIte] at hval
        have := (eA ⟨⟨i.val, hi⟩, hAi⟩).isLt; omega
      · simp only [hAi, ↓reduceDIte] at hval
        have := j.isLt; dsimp only [L] at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hval
      by_cases hAj : (⟨j.val, hj⟩ : Fin n) ∈ SA
      · simp only [hAj, ↓reduceDIte] at hval
        have := (eA ⟨⟨j.val, hj⟩, hAj⟩).isLt; omega
      · simp only [hAj, ↓reduceDIte] at hval
        have := i.isLt; dsimp only [L] at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact Fin.ext (by omega)
  let π : Fin L ≃ Fin L := Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj)
  let f : {v // v ∈ H.vertices} ≃ Fin (Fintype.card {v // v ∈ H.vertices}) :=
    (eH.symm.trans π).trans (finCongr hcardH.symm)
  refine ⟨f, ?_⟩
  have hcs := complementPad_olaCost_sum G π
  dsimp only at hcs
  have hcross_ge : 2 * (M * (G.induced.interedges S Sᶜ).card) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
          Nat.dist (π (emb u)).val (π (emb v)).val else 0 := by
    have hpair_ge : ∀ u v : Fin n,
        G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) →
        ((u ∈ SA ∧ v ∈ SB) ∨ (u ∈ SB ∧ v ∈ SA)) →
        M ≤ Nat.dist (π (emb u)).val (π (emb v)).val := by
      intro u v _ hor
      have huA : ∀ x : Fin n, x ∈ SA → (π (emb x)).val < SA.card := by
        intro x hx
        change (πFun (emb x)).val < SA.card
        simp only [πFun, emb, x.isLt, hx, ↓reduceDIte]
        exact (eA ⟨x, hx⟩).isLt
      have hvB : ∀ x : Fin n, x ∈ SB → SA.card + M ≤ (π (emb x)).val := by
        intro x hx
        have hxnot : x ∉ SA := fun h ↦ Finset.disjoint_left.mp hdisj h hx
        change SA.card + M ≤ (πFun (emb x)).val
        simp only [πFun, emb, x.isLt, hxnot, ↓reduceDIte]
        omega
      rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h1 := huA u hu; have h2 := hvB v hv
        rw [Nat.dist_eq_sub_of_le (by omega)]; omega
      · have h1 := hvB u hu; have h2 := huA v hv
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
    have hsum_ge :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
            ((u ∈ SA ∧ v ∈ SB) ∨ (u ∈ SB ∧ v ∈ SA))
          then M else 0) ≤
        ∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
            Nat.dist (π (emb u)).val (π (emb v)).val else 0 := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)
      · by_cases hor : (u ∈ SA ∧ v ∈ SB) ∨ (u ∈ SB ∧ v ∈ SA)
        · simp only [hadj, hor, and_self, ↓reduceIte]; exact hpair_ge u v hadj hor
        · simp only [hadj, hor, and_false, ↓reduceIte, Nat.zero_le]
      · simp only [hadj, false_and, ↓reduceIte, le_refl]
    refine le_trans ?_ hsum_ge
    have hsplit_AB :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
            ((u ∈ SA ∧ v ∈ SB) ∨ (u ∈ SB ∧ v ∈ SA))
          then M else 0) =
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧ u ∈ SA ∧ v ∈ SB
          then M else 0) +
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧ u ∈ SB ∧ v ∈ SA
          then M else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : u ∈ SA <;> by_cases h2 : v ∈ SA
      · have hn1 : u ∉ SB := fun h ↦ Finset.disjoint_left.mp hdisj h1 h
        have hn2 : v ∉ SB := fun h ↦ Finset.disjoint_left.mp hdisj h2 h
        simp only [h1, h2, hn1, hn2, and_false, false_and, or_self, ↓reduceIte, add_zero]
      · have hn1 : u ∉ SB := fun h ↦ Finset.disjoint_left.mp hdisj h1 h
        have h2B : v ∈ SB :=
          (Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ v)).resolve_left h2
        by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) <;>
          simp only [hadj, h1, h2, hn1, h2B, and_true, and_false, or_false, ↓reduceIte, add_zero]
      · have h1B : u ∈ SB :=
          (Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ u)).resolve_left h1
        have hn2 : v ∉ SB := fun h ↦ Finset.disjoint_left.mp hdisj h2 h
        by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) <;>
          simp only [hadj, h1, h2, h1B, hn2, and_true, and_false, false_or, ↓reduceIte, zero_add]
      · have h1B : u ∈ SB :=
          (Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ u)).resolve_left h1
        have h2B : v ∈ SB :=
          (Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ v)).resolve_left h2
        simp only [h1, h2, h1B, h2B, and_false, false_and, or_self, ↓reduceIte, add_zero]
    have hcard_AB :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧ u ∈ SA ∧ v ∈ SB
          then M else 0) = M * (G.induced.interedges S Sᶜ).card := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        mul_comm]
      congr 1
      refine Finset.card_bij (fun p _ ↦ (G.vertexEquiv p.1, G.vertexEquiv p.2))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SA, SB] at hp
        rw [SimpleGraph.mem_interedges_iff]
        exact ⟨hp.2.1, Finset.mem_compl.mpr hp.2.2, hp.1⟩
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext (G.vertexEquiv.injective h.1) (G.vertexEquiv.injective h.2)
      · rw [SimpleGraph.mem_interedges_iff] at hq
        refine ⟨(G.vertexEquiv.symm q.1, G.vertexEquiv.symm q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SA, SB, Equiv.apply_symm_apply]
        exact ⟨hq.2.2, hq.1, Finset.mem_compl.mp hq.2.1⟩
    have hcard_BA :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧ u ∈ SB ∧ v ∈ SA
          then M else 0) = M * (G.induced.interedges S Sᶜ).card := by
      rw [Finset.sum_comm]
      have hsym : ∀ v u : Fin n,
          (if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧ u ∈ SB ∧ v ∈ SA
            then M else 0) =
          (if G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u) ∧ v ∈ SA ∧ u ∈ SB
            then M else 0) := by
        intro v u
        by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)
        · simp only [hadj, hadj.symm, true_and, and_comm]
        · have hna : ¬ G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u) := fun h ↦ hadj h.symm
          simp only [hadj, hna, false_and, ↓reduceIte]
      simp_rw [hsym]
      exact hcard_AB
    rw [hsplit_AB, hcard_AB, hcard_BA]; omega
  have hMW_le_cross : M * W ≤ M * (G.induced.interedges S Sᶜ).card :=
    Nat.mul_le_mul_left M hS
  change olaCost H.induced f ≤ completeOLACost L - M * W
  have hcs' : 2 * olaCost H.induced f +
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
          Nat.dist (π (emb u)).val (π (emb v)).val else 0) = 2 * completeOLACost L := hcs
  omega

/-- Cut-averaging identity: the double sum of distances of `G`-edges under an embedding into `Fin L`
equals twice the sum of threshold-cut sizes over `t ∈ {0, ..., L - 2}`. -/
private theorem sum_dist_eq_two_mul_sum_threshold_cuts (G : Cslib.Complexity.Graph) {L : ℕ}
    (pos : Fin G.distinctVertices.length → Fin L) :
    let St (t : ℕ) : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun w ↦ (pos (G.vertexEquiv.symm w)).val ≤ t
    (∑ u : Fin G.distinctVertices.length, ∑ v : Fin G.distinctVertices.length,
      if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
        Nat.dist (pos u).val (pos v).val else 0) =
    2 * ∑ t ∈ Finset.range (L - 1), (G.induced.interedges (St t) (St t)ᶜ).card := by
  classical
  intro St
  let n := G.distinctVertices.length
  have hexp : ∀ u v : Fin n,
      (if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
        Nat.dist (pos u).val (pos v).val else 0) =
      ∑ t ∈ Finset.range (L - 1),
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (((pos u).val ≤ t ∧ t < (pos v).val) ∨ ((pos v).val ≤ t ∧ t < (pos u).val))
        then 1 else 0 := by
    intro u v
    by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)
    · simp only [hadj, true_and, ↓reduceIte]
      exact nat_dist_eq_sum_thresholds (pos u).isLt (pos v).isLt
    · simp only [hadj, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hexp u v]
  have hcomm1 :
      (∑ u : Fin n, ∑ v : Fin n, ∑ t ∈ Finset.range (L - 1),
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (((pos u).val ≤ t ∧ t < (pos v).val) ∨ ((pos v).val ≤ t ∧ t < (pos u).val))
        then 1 else 0) =
      ∑ t ∈ Finset.range (L - 1), ∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (((pos u).val ≤ t ∧ t < (pos v).val) ∨ ((pos v).val ≤ t ∧ t < (pos u).val))
        then 1 else 0 := by
    trans ∑ u : Fin n, ∑ t ∈ Finset.range (L - 1), ∑ v : Fin n,
      if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
        (((pos u).val ≤ t ∧ t < (pos v).val) ∨ ((pos v).val ≤ t ∧ t < (pos u).val))
      then 1 else 0
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hcomm1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsplit_t :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (((pos u).val ≤ t ∧ t < (pos v).val) ∨ ((pos v).val ≤ t ∧ t < (pos u).val))
        then 1 else 0) =
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos u).val ≤ t ∧ t < (pos v).val
        then 1 else 0) +
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos v).val ≤ t ∧ t < (pos u).val
        then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)
    · by_cases h1 : (pos u).val ≤ t <;> by_cases h2 : (pos v).val ≤ t
      · simp only [hadj, h1, h2, not_lt.mpr h1, not_lt.mpr h2, and_false, or_self, ↓reduceIte,
          add_zero]
      · have h2' : t < (pos v).val := not_le.mp h2
        simp only [hadj, h1, h2, h2', not_lt.mpr h1, and_true, and_false, or_false, ↓reduceIte,
          add_zero]
      · have h1' : t < (pos u).val := not_le.mp h1
        simp only [hadj, h1, h2, h1', not_lt.mpr h2, and_true, and_false, false_or, ↓reduceIte,
          zero_add]
      · simp only [hadj, h1, h2, false_and, and_false, or_self, ↓reduceIte, add_zero]
    · simp only [hadj, false_and, ↓reduceIte, add_zero]
  have hhalf :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos u).val ≤ t ∧ t < (pos v).val
        then 1 else 0) = (G.induced.interedges (St t) (St t)ᶜ).card := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun p _ ↦ (G.vertexEquiv p.1, G.vertexEquiv p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [SimpleGraph.mem_interedges_iff]
      refine ⟨?_, ?_, hp.1⟩
      · simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hp.2.1
      · simp only [St, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, not_le]
        exact hp.2.2
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (G.vertexEquiv.injective h.1) (G.vertexEquiv.injective h.2)
    · rw [SimpleGraph.mem_interedges_iff] at hq
      refine ⟨(G.vertexEquiv.symm q.1, G.vertexEquiv.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      have h1 : (pos (G.vertexEquiv.symm q.1)).val ≤ t := by
        simpa only [St, Finset.mem_filter, Finset.mem_univ, true_and] using hq.1
      have h2 : t < (pos (G.vertexEquiv.symm q.2)).val := by
        have hnot := Finset.mem_compl.mp hq.2.1
        simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      exact ⟨hq.2.2, h1, h2⟩
  have hhalf2 :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos v).val ≤ t ∧ t < (pos u).val
        then 1 else 0) = (G.induced.interedges (St t) (St t)ᶜ).card := by
    rw [Finset.sum_comm]
    have hsym : ∀ v u : Fin n,
        (if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos v).val ≤ t ∧ t < (pos u).val
          then (1 : ℕ) else 0) =
        (if G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u) ∧
          (pos v).val ≤ t ∧ t < (pos u).val
          then 1 else 0) := by
      intro v u
      by_cases hadj : G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)
      · simp only [hadj, hadj.symm, true_and]
      · have hna : ¬ G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u) := fun h ↦ hadj h.symm
        simp only [hadj, hna, false_and, ↓reduceIte]
    have hcongr : (∑ v : Fin n, ∑ u : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ∧
          (pos v).val ≤ t ∧ t < (pos u).val
        then (1 : ℕ) else 0) =
        ∑ v : Fin n, ∑ u : Fin n,
          if G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u) ∧
            (pos v).val ≤ t ∧ t < (pos u).val
          then 1 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hsym v u
    rw [hcongr]
    exact hhalf
  rw [hsplit_t, hhalf, hhalf2]; omega

/-- Backward direction of the complement-padding reduction in the nontrivial regime. -/
private theorem simpleMaxCut_of_ola_main (G : Cslib.Complexity.Graph) {W : ℕ}
    (hW_pos : 1 ≤ W) (hW_le : W ≤ G.distinctVertices.length * G.distinctVertices.length)
    (hn_pos : 1 ≤ G.distinctVertices.length)
    (hola : (⟨⟨List.range (G.distinctVertices.length +
        (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1)),
      complementPadEdges G⟩,
      completeOLACost (G.distinctVertices.length +
        (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1)) -
        (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1) *
          W⟩ : OLAInstance) ∈ OLA) :
    ∃ S : Finset {v // v ∈ G.vertices}, W ≤ (G.induced.interedges S Sᶜ).card := by
  classical
  set n := G.distinctVertices.length
  set M := n * n * n + 1
  set L := n + M
  set H : Cslib.Complexity.Graph := ⟨List.range L, complementPadEdges G⟩
  have hcardH : Fintype.card {v // v ∈ H.vertices} = L :=
    card_rangeGraph_vertices L (complementPadEdges G)
  let eH : Fin L ≃ {v // v ∈ H.vertices} := rangeGraphEquiv L (complementPadEdges G)
  let emb : Fin n → Fin L := fun i ↦ ⟨i.val, by omega⟩
  have hMW_le : M * W ≤ completeOLACost L := mul_bound_le_completeOLACost hn_pos hW_le
  rw [mem_OLA_iff] at hola
  rcases hola with ⟨f, hf⟩
  let π : Fin L ≃ Fin L := (eH.trans f).trans (finCongr hcardH)
  have hf_eq : ((eH.symm.trans π).trans (finCongr hcardH.symm)) = f := by
    ext v; simp [π]
  have hcs := complementPad_olaCost_sum G π
  dsimp only at hcs
  have hcs' : 2 * olaCost H.induced f +
      (∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
          Nat.dist (π (emb u)).val (π (emb v)).val else 0) = 2 * completeOLACost L := by
    change 2 * olaCost H.induced ((eH.symm.trans π).trans (finCongr hcardH.symm)) + _ = _ at hcs
    rwa [hf_eq] at hcs
  change olaCost H.induced f ≤ completeOLACost L - M * W at hf
  have hG_ge : 2 * (M * W) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        if G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) then
          Nat.dist (π (emb u)).val (π (emb v)).val else 0 := by omega
  let St (t : ℕ) : Finset {v // v ∈ G.vertices} :=
    Finset.univ.filter fun w ↦ (π (emb (G.vertexEquiv.symm w))).val ≤ t
  have havg := sum_dist_eq_two_mul_sum_threshold_cuts G (fun u ↦ π (emb u))
  dsimp only at havg
  rw [havg] at hG_ge
  have hsum_ge : M * W ≤
      ∑ t ∈ Finset.range (L - 1), (G.induced.interedges (St t) (St t)ᶜ).card := by
    change 2 * (M * W) ≤
      2 * ∑ t ∈ Finset.range (L - 1), (G.induced.interedges (St t) (St t)ᶜ).card at hG_ge
    omega
  by_contra hnot
  have hall : ∀ t ∈ Finset.range (L - 1),
      (G.induced.interedges (St t) (St t)ᶜ).card ≤ W - 1 := by
    intro t _
    have hlt : (G.induced.interedges (St t) (St t)ᶜ).card < W := by
      by_contra hge
      exact hnot ⟨St t, not_lt.mp hge⟩
    omega
  have hupper : (∑ t ∈ Finset.range (L - 1), (G.induced.interedges (St t) (St t)ᶜ).card) ≤
      (L - 1) * (W - 1) := by
    calc (∑ t ∈ Finset.range (L - 1), (G.induced.interedges (St t) (St t)ᶜ).card)
        ≤ ∑ _ ∈ Finset.range (L - 1), (W - 1) := Finset.sum_le_sum hall
      _ = (L - 1) * (W - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcontra : M * W ≤ (L - 1) * (W - 1) := hsum_ge.trans hupper
  have hLsub : L - 1 = n + n * n * n := rfl
  rw [hLsub] at hcontra
  have hWsub : (n + n * n * n) * (W - 1) + (n + n * n * n) =
      (n + n * n * n) * W := by
    have : W = (W - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have h1 : (n * n * n + 1) * W + (n + n * n * n) ≤ (n + n * n * n) * W := by
    have : M * W = (n * n * n + 1) * W := rfl
    omega
  have h2 : n * W ≤ n * n * n := by
    have h2' : n * W ≤ n * (n * n) := Nat.mul_le_mul_left n hW_le
    have hassoc : n * (n * n) = n * n * n := by ring
    omega
  have h3 : W + n + n * n * n ≤ n * W := by
    have h4 : (n * n * n + 1) * W + (n + n * n * n) =
        n * n * n * W + (W + n + n * n * n) := by ring
    have h5 : (n + n * n * n) * W = n * n * n * W + n * W := by ring
    omega
  omega

/-- **Correctness of `simpleMaxCutToOLA`**: `x ∈ SimpleMaxCut ↔ simpleMaxCutToOLA x ∈ OLA`. -/
theorem simpleMaxCutToOLA_mem_iff (x : SimpleMaxCutInstance) :
    x ∈ SimpleMaxCut ↔ simpleMaxCutToOLA x ∈ OLA := by
  set G := x.graph
  set n := G.distinctVertices.length
  set M := n * n * n + 1
  set L := n + M
  by_cases hW0 : x.bound = 0
  · have hred : simpleMaxCutToOLA x = olaYesInstance := by
      dsimp only [simpleMaxCutToOLA]; simp only [hW0, beq_self_eq_true, ↓reduceIte]
    rw [hred]
    exact ⟨fun _ ↦ olaYesInstance_mem, fun _ ↦ ⟨∅, by simp [hW0]⟩⟩
  · have hbeq0 : (x.bound == 0) = false := beq_false_of_ne hW0
    by_cases hWbig : n * n < x.bound
    · have hred : simpleMaxCutToOLA x = olaNoInstance := by
        dsimp only [simpleMaxCutToOLA]
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte,
          show x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound from
            hWbig]
      rw [hred]
      refine ⟨fun h ↦ absurd ?_ olaNoInstance_not_mem, fun h ↦ absurd h olaNoInstance_not_mem⟩
      exfalso
      obtain ⟨S, hS⟩ := h
      change x.bound ≤ (G.induced.interedges S Sᶜ).card at hS
      have hcard : (G.induced.interedges S Sᶜ).card ≤ n * n := by
        calc (G.induced.interedges S Sᶜ).card
            ≤ (S ×ˢ Sᶜ).card :=
              Finset.card_le_card (fun p hp ↦ by
                rw [SimpleGraph.mem_interedges_iff] at hp
                exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩)
          _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ
          _ ≤ Fintype.card {v // v ∈ G.vertices} * Fintype.card {v // v ∈ G.vertices} :=
              Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
          _ = n * n := by rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
      omega
    · have hW_le : x.bound ≤ n * n := not_lt.mp hWbig
      have hW_pos : 1 ≤ x.bound := Nat.pos_of_ne_zero hW0
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        rw [this] at hW_le; simp at hW_le; omega
      have hred : simpleMaxCutToOLA x =
          ⟨⟨List.range L, complementPadEdges G⟩, completeOLACost L - M * x.bound⟩ := by
        dsimp only [simpleMaxCutToOLA]
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte,
          show ¬ x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound from
            hWbig]
        rfl
      rw [hred]
      exact ⟨ola_of_simpleMaxCut_main G hn_pos hW_le,
        simpleMaxCut_of_ola_main G hW_pos hW_le hn_pos⟩

/-- `SimpleMaxCut` reduces in polynomial time to `OLA`. -/
theorem polyTimeReducible_SimpleMaxCut_OLA :
    PolyTimeReducible encSimpleMaxCut encOLA SimpleMaxCut OLA :=
  ⟨simpleMaxCutToOLA, computableInPolyTime_simpleMaxCutToOLA, simpleMaxCutToOLA_mem_iff⟩

/-- **Optimal Linear Arrangement (OLA) is `NP`-hard** (`main.tex:558-568`), proved unconditionally
under standard Lean axioms via reduction from `Cslib.Complexity.SimpleMaxCut_npHard`. -/
theorem ola_npHard : NPHard encOLA OLA :=
  SimpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_OLA

/-- Non-vacuity witness: a 3-vertex path `P_3` with cost bound `2` belongs to `OLA`. -/
theorem exists_nondegenerate_ola_yes :
    ∃ x : OLAInstance, x.graph.vertices.length = 3 ∧ x ∈ OLA := by
  classical
  let G : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  refine ⟨⟨G, 2⟩, rfl, ?_⟩
  rw [mem_OLA_iff]
  have hcard : Fintype.card {v // v ∈ G.vertices} = 3 := by
    rw [Graph.card_vertexSubtype]; decide
  let f : {v // v ∈ G.vertices} ≃ Fin (Fintype.card {v // v ∈ G.vertices}) :=
    { toFun := fun v ↦ ⟨v.val, by
        rw [hcard]; have hv := v.2; simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h | h | h <;> omega⟩
      invFun := fun i ↦ ⟨i.val, by
        have hi : i.val < 3 := by rw [← hcard]; exact i.isLt
        simp only [G, List.mem_cons, List.not_mem_nil, or_false]; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨f, ?_⟩
  have h2 := two_mul_olaCost G.induced f
  have heq : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
      if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) = 4 := by
    have hfin : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
        if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          if G.toSimpleGraph.Adj i.val j.val then Nat.dist i.val j.val else 0 := by
      let e3 : Fin 3 ≃ {v // v ∈ G.vertices} := (finCongr hcard.symm).trans f.symm
      rw [Fintype.sum_equiv e3.symm _
        (fun i ↦ ∑ j : Fin 3, if G.toSimpleGraph.Adj i.val j.val then Nat.dist i.val j.val else 0)
        (fun u ↦ ?_)]
      rw [Fintype.sum_equiv e3.symm _
        (fun j ↦ if G.toSimpleGraph.Adj (e3.symm u).val j.val then
          Nat.dist (e3.symm u).val j.val else 0) (fun v ↦ ?_)]
      simp [e3, f, Graph.induced_adj]
    rw [hfin]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      G, Graph.toSimpleGraph_adj, Nat.dist]
    norm_num
  rw [heq] at h2
  change olaCost G.induced f ≤ 2
  omega

end

end Papers.arxiv_2504_21329
