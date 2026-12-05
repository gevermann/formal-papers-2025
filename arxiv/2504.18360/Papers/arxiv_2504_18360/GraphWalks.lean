module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2504_18360.Codes
public import Papers.arxiv_2504_18360.Lattice

/-!
# Graph Construction $\mathbb{G}$, Cocycles, Faces, Walks, and Proposition 3.1

This module formalizes the circulant graph $\mathbb{G}$ on vertex set $\mathbb{Z}/n\mathbb{Z}$
associated to the Generalized Bicycle code $GB(1 + x, 1 + x^\alpha, n)$, the edge-subset
correspondence between binary vectors $\mathbf{v} \in \mathbb{F}_2^{2n}$ and subsets of the $2n$
edges of $\mathbb{G}$, the graph-theoretic reinterpretation of rows and kernels of $\mathbf{H}_X$
and $\mathbf{H}_Z$ in terms of cocycles, even-degree cycles, and faces, the lifting of
$\mathbb{G}$-walks to $\mathbb{Z}^2$-walks (together with the bridge to Mathlib's
`SimpleGraph.Walk` on `gbSimpleGraph n α`), and Proposition 3.1 from François Arnault, Philippe
Gaborit, and Nicolas Saussay, *On the Generalization of Kitaev Codes as Generalized Bicycle Codes*
(`arXiv:2504.18360v1`, Section III.A–III.C).

## Main declarations

* `Papers.«arxiv-2504.18360».GBEdge`, `Papers.«arxiv-2504.18360».gbEdgeEndpoints`,
  `Papers.«arxiv-2504.18360».gbSimpleGraph`: the $2n$ edge indices $h_0, \dots, h_{2n-1}$, their
  unordered endpoint pairs $\{k, k + 1\}$ and $\{k, k + \alpha\}$, and the underlying circulant
  graph $\mathbb{G}$ on $\mathbb{Z}/n\mathbb{Z}$ (Section III.A).
* `Papers.«arxiv-2504.18360».edgeSupport`, `Papers.«arxiv-2504.18360».indicatorVec`: the bijection
  between binary vectors $\mathbf{v} \in \mathbb{F}_2^{2n}$ and edge subsets
  $e_{\mathbf{v}} \subseteq E(\mathbb{G})$, mapping vector addition to symmetric difference and
  Hamming weight to cardinality.
* `Papers.«arxiv-2504.18360».cocycleEdges`, `Papers.«arxiv-2504.18360».cocycleVec`,
  `Papers.«arxiv-2504.18360».mem_stdGBCode_xCode_iff_even_incident`: the 4-edge cocycle at each
  vertex $p \in \mathbb{Z}/n\mathbb{Z}$ corresponding to the $p$-th row of $\mathbf{H}_X$ and the
  even-degree characterization of cycles $\mathbf{v} \in \ker \mathbf{H}_X$ (Section III.B).
* `Papers.«arxiv-2504.18360».faceEdges`, `Papers.«arxiv-2504.18360».faceVec`: the 4-edge elementary
  face at each vertex $p \in \mathbb{Z}/n\mathbb{Z}$ corresponding to the $p$-th row of
  $\mathbf{H}_Z$ (Section III.B).
* `Papers.«arxiv-2504.18360».StepDir`, `Papers.«arxiv-2504.18360».GWalk`,
  `Papers.«arxiv-2504.18360».GWalk.toSimpleGraphWalk`: oriented walks in $\mathbb{G}$ with steps in
  $\{\pm 1, \pm \alpha\}$, their canonical image in `(gbSimpleGraph n α).Walk`, their edge
  indicator vectors in $\ker \mathbf{H}_X$ when closed, and their lifted $\mathbb{Z}^2$-walks
  $\gamma_{\mathcal{C}}$ (Section III.C).
* `Papers.«arxiv-2504.18360».GWalk.z2Endpoint_eq_stepCount_sub`,
  `Papers.«arxiv-2504.18360».GWalk.stepCount_eq_card_diff`,
  `Papers.«arxiv-2504.18360».GWalk.l1Norm_z2Endpoint_le_length`,
  `Papers.«arxiv-2504.18360».GWalk.norm_z2Endpoint_le_length`,
  `Papers.«arxiv-2504.18360».GWalk.z2Endpoint_mem_gbLattice_of_isClosed`: **Proposition 3.1**
  (`\label{prop:link_between__connected_cycle_and_L}`).

## Source correspondence

* Section III.A (`main.tex` lines 361–387) ↔ `GBEdge`, `gbEdgeEndpoints`, `gbSimpleGraph`,
  `gbEdgeEndpoints_injective`, `edgeSupport`, `indicatorVec`, `edgeSupport_add`.
* Section III.B (`main.tex` lines 390–434, `\label{eq:cocycle(x)}`, `\label{eq:face(x)}`) ↔
  `cocycleEdges`, `cocycleVec`, `cocycleVec_eq_indicatorVec_cocycleEdges`,
  `mem_stdGBCode_xCode_iff_even_incident`, `faceEdges`, `faceVec`,
  `faceVec_eq_indicatorVec_faceEdges`, `stdGBCode_zStabilizer_eq_span_faceVec`.
* Section III.C (`main.tex` lines 436–477, `\label{prop:link_between__connected_cycle_and_L}`) ↔
  `StepDir`, `GWalk`, `GWalk.toSimpleGraphWalk`, `GWalk.stepCount`, `GWalk.stepCount_eq_card_diff`,
  `GWalk.z2Path`, `GWalk.z2Endpoint`, `GWalk.z2Endpoint_eq_stepCount_sub`,
  `GWalk.l1Norm_z2Endpoint_le_length`, `GWalk.norm_z2Endpoint_le_length`,
  `GWalk.z2Endpoint_mem_gbLattice_of_isClosed`.
-/

public section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial InformationTheory

/-! ### Section 1: Graph Construction `𝔾` (`main.tex` Section III.A) -/

/-- The index type `ZMod n ⊕ ZMod n` of the `2n` edges `h_0, ..., h_{2n-1}` of the graph `𝔾`,
where `Sum.inl k` represents `h_k = {k, k + 1}` and `Sum.inr k` represents
`h_{n + k} = {k, k + α}` (`main.tex` Section III.A, lines 371–378). -/
abbrev GBEdge (n : ℕ) : Type := ZMod n ⊕ ZMod n

/-- The unordered pair of endpoints in `Sym2 (ZMod n)` of an edge `e : GBEdge n` in `𝔾`
(`main.tex` Section III.A, lines 374–376). -/
def gbEdgeEndpoints (n α : ℕ) : GBEdge n → Sym2 (ZMod n)
  | Sum.inl k => s(k, k + 1)
  | Sum.inr k => s(k, k + (α : ZMod n))

@[simp]
theorem gbEdgeEndpoints_inl (n α : ℕ) (k : ZMod n) :
    gbEdgeEndpoints n α (Sum.inl k) = s(k, k + 1) := by rfl

@[simp]
theorem gbEdgeEndpoints_inr (n α : ℕ) (k : ZMod n) :
    gbEdgeEndpoints n α (Sum.inr k) = s(k, k + (α : ZMod n)) := by rfl

/-- The undirected circulant graph `𝔾` on vertex set `ZMod n` with jumps `{1, α}`
(`main.tex` Section III.A, lines 365–379). -/
def gbSimpleGraph (n α : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph {1, (α : ZMod n)}

private theorem natCast_zmod_ne_zero_of_pos_of_lt {n α : ℕ} (hα1 : 1 ≤ α) (hα2 : α < n) :
    (α : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hα2, ZMod.val_zero] at hval
  omega

private theorem one_zmod_ne_zero {n : ℕ} (hn : 1 < n) : (1 : ZMod n) ≠ 0 := by
  simpa using natCast_zmod_ne_zero_of_pos_of_lt (n := n) (α := 1) le_rfl hn

private theorem natCast_zmod_ne_one_of_gt_of_lt {n α : ℕ} (hα1 : 1 < α) (hα2 : α < n) :
    (α : ZMod n) ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
  rw [h1, ZMod.val_natCast_of_lt hα2, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

private theorem natCast_zmod_ne_neg_one_of_pos_of_add_one_lt {n α : ℕ}
    (hα1 : 1 ≤ α) (hα2 : α + 1 < n) : (α : ZMod n) ≠ -1 := by
  intro h
  have h0 : ((α + 1 : ℕ) : ZMod n) = 0 := by push_cast; exact add_eq_zero_iff_eq_neg.mpr h
  exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) hα2 h0

private theorem one_zmod_ne_neg_one {n : ℕ} (hn : 2 < n) : (1 : ZMod n) ≠ -1 := by
  simpa using natCast_zmod_ne_neg_one_of_pos_of_add_one_lt (n := n) (α := 1) le_rfl hn

private theorem natCast_zmod_ne_neg_self {n α : ℕ}
    (hα1 : 1 ≤ α) (hα2 : α < n) (hα3 : 2 * α ≠ n) : (α : ZMod n) ≠ -(α : ZMod n) := by
  intro h
  have h0 : ((2 * α : ℕ) : ZMod n) = 0 := by
    rw [two_mul, Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (2 * α) n).mp h0
  rcases k with _ | _ | k <;> [omega; omega; nlinarith]

/-- When `1 < n` and `1 ≤ α < n`, every edge `gbEdgeEndpoints n α e` belongs to the edge set of
`gbSimpleGraph n α`. -/
theorem gbEdgeEndpoints_mem_edgeSet {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    (e : GBEdge n) : gbEdgeEndpoints n α e ∈ (gbSimpleGraph n α).edgeSet := by
  cases e with
  | inl k =>
    change (gbSimpleGraph n α).Adj k (k + 1)
    rw [gbSimpleGraph, SimpleGraph.circulantGraph_adj]
    exact ⟨by simp [one_zmod_ne_zero hn], Or.inr (by simp)⟩
  | inr k =>
    change (gbSimpleGraph n α).Adj k (k + (α : ZMod n))
    rw [gbSimpleGraph, SimpleGraph.circulantGraph_adj]
    exact ⟨by simp [natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2], Or.inr (by simp)⟩

/-- When `1 < n` and `1 ≤ α < n`, no edge of `𝔾` is a self-loop. -/
theorem not_isDiag_gbEdgeEndpoints {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    (e : GBEdge n) : ¬(gbEdgeEndpoints n α e).IsDiag :=
  (gbSimpleGraph n α).not_isDiag_of_mem_edgeSet (gbEdgeEndpoints_mem_edgeSet hn hα1 hα2 e)

/-- When `1 < α`, `α + 1 < n`, and `2 * α ≠ n`, all `2n` edges `h_0, ..., h_{2n-1}` have
distinct unordered endpoint pairs `{u, v}` (`main.tex` lines 371–383, 606). -/
theorem gbEdgeEndpoints_injective {n α : ℕ} (hα1 : 1 < α) (hα2 : α + 1 < n) (hα3 : 2 * α ≠ n) :
    Function.Injective (gbEdgeEndpoints n α) := by
  intro e₁ e₂ h
  have h1ne : (1 : ZMod n) ≠ -1 := one_zmod_ne_neg_one (by omega)
  have hαne1 : (α : ZMod n) ≠ 1 := natCast_zmod_ne_one_of_gt_of_lt hα1 (by omega)
  have hαnen1 : (α : ZMod n) ≠ -1 := natCast_zmod_ne_neg_one_of_pos_of_add_one_lt (by omega) hα2
  have hαneself : (α : ZMod n) ≠ -(α : ZMod n) :=
    natCast_zmod_ne_neg_self (by omega) (by omega) hα3
  rcases e₁ with k₁ | k₁ <;> rcases e₂ with k₂ | k₂
  · simp only [gbEdgeEndpoints_inl, Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · rfl
    · exact False.elim (h1ne (eq_neg_iff_add_eq_zero.mpr
        (add_left_cancel (a := k₂) (by rw [← add_assoc, h2, add_zero]))))
  · simp only [gbEdgeEndpoints_inl, gbEdgeEndpoints_inr, Sym2.eq_iff] at h
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact False.elim (hαne1 (add_left_cancel h2).symm)
    · exact False.elim (hαnen1 (eq_neg_iff_add_eq_zero.mpr
        (add_left_cancel (a := k₂) (by rw [← add_assoc, h2, add_zero]))))
  · simp only [gbEdgeEndpoints_inl, gbEdgeEndpoints_inr, Sym2.eq_iff] at h
    rcases h with ⟨rfl, h2⟩ | ⟨h1, rfl⟩
    · exact False.elim (hαne1 (add_left_cancel h2))
    · exact False.elim (hαnen1 (eq_neg_iff_add_eq_zero.mpr
        (add_left_cancel (a := k₁) (by rw [← add_assoc, ← h1, add_zero]))))
  · simp only [gbEdgeEndpoints_inr, Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · rfl
    · exact False.elim (hαneself (eq_neg_iff_add_eq_zero.mpr
        (add_left_cancel (a := k₂) (by rw [← add_assoc, h2, add_zero]))))

/-- Specialization of `gbEdgeEndpoints_injective` when `1 < α` and `2 * α < n`
(`main.tex` line 606). -/
theorem gbEdgeEndpoints_injective_of_two_mul_lt {n α : ℕ} (hα1 : 1 < α) (hα2 : 2 * α < n) :
    Function.Injective (gbEdgeEndpoints n α) :=
  gbEdgeEndpoints_injective hα1 (by omega) (by omega)

/-- The edge subset `e_v = {h_i | v_i = 1}` associated to a binary vector
`v : GBEdge n → ZMod 2` (`main.tex` Section III.A, line 382). -/
def edgeSupport {n : ℕ} [NeZero n] (v : GBEdge n → ZMod 2) : Finset (GBEdge n) :=
  Finset.univ.filter (fun e ↦ v e ≠ 0)

@[simp]
theorem mem_edgeSupport_iff_ne_zero {n : ℕ} [NeZero n]
    {v : GBEdge n → ZMod 2} {e : GBEdge n} : e ∈ edgeSupport v ↔ v e ≠ 0 := by
  simp [edgeSupport]

private theorem zmod_two_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

theorem mem_edgeSupport_iff {n : ℕ} [NeZero n]
    {v : GBEdge n → ZMod 2} {e : GBEdge n} : e ∈ edgeSupport v ↔ v e = 1 := by
  rw [mem_edgeSupport_iff_ne_zero, zmod_two_ne_zero_iff]

/-- The binary indicator vector in `GBEdge n → ZMod 2` of a subset of edges
`S : Finset (GBEdge n)` (`main.tex` Section III.A, lines 381–384). -/
def indicatorVec {n : ℕ} (S : Finset (GBEdge n)) : GBEdge n → ZMod 2 :=
  fun e ↦ if e ∈ S then 1 else 0

@[simp]
theorem indicatorVec_apply {n : ℕ} (S : Finset (GBEdge n)) (e : GBEdge n) :
    indicatorVec S e = if e ∈ S then 1 else 0 := by rfl

@[simp]
theorem edgeSupport_indicatorVec {n : ℕ} [NeZero n] (S : Finset (GBEdge n)) :
    edgeSupport (indicatorVec S) = S := by
  ext e; simp [mem_edgeSupport_iff_ne_zero, indicatorVec]

@[simp]
theorem indicatorVec_edgeSupport {n : ℕ} [NeZero n] (v : GBEdge n → ZMod 2) :
    indicatorVec (edgeSupport v) = v := by
  ext e
  simp only [indicatorVec_apply, mem_edgeSupport_iff]
  generalize v e = x; revert x; decide

@[simp]
theorem card_edgeSupport_eq_hammingNorm {n : ℕ} [NeZero n] (v : GBEdge n → ZMod 2) :
    (edgeSupport v).card = hammingNorm v := by rfl

@[simp]
theorem hammingNorm_indicatorVec {n : ℕ} [NeZero n] (S : Finset (GBEdge n)) :
    hammingNorm (indicatorVec S) = S.card := by
  rw [← card_edgeSupport_eq_hammingNorm, edgeSupport_indicatorVec]

/-- Addition of binary vectors in `GBEdge n → ZMod 2` corresponds to the symmetric difference of
their edge subsets (`main.tex` Section III.A, lines 383–384). -/
theorem edgeSupport_add {n : ℕ} [NeZero n] (v₁ v₂ : GBEdge n → ZMod 2) :
    edgeSupport (v₁ + v₂) = symmDiff (edgeSupport v₁) (edgeSupport v₂) := by
  ext e
  simp only [Finset.mem_symmDiff, mem_edgeSupport_iff_ne_zero, Pi.add_apply]
  generalize v₁ e = a; generalize v₂ e = b; revert a b; decide

/-- The indicator vector of the symmetric difference of two edge sets is the sum of their
indicator vectors (`main.tex` Section III.A, lines 383–384). -/
theorem indicatorVec_symmDiff {n : ℕ} (S₁ S₂ : Finset (GBEdge n)) :
    indicatorVec (symmDiff S₁ S₂) = indicatorVec S₁ + indicatorVec S₂ := by
  ext e
  simp only [indicatorVec_apply, Finset.mem_symmDiff, Pi.add_apply]
  by_cases h1 : e ∈ S₁ <;> by_cases h2 : e ∈ S₂ <;> simp [h1, h2, CharTwo.add_self_eq_zero]

@[simp]
theorem indicatorVec_empty {n : ℕ} : indicatorVec (∅ : Finset (GBEdge n)) = 0 := by
  ext e; simp [indicatorVec]

@[simp]
theorem indicatorVec_singleton {n : ℕ} (e : GBEdge n) :
    indicatorVec ({e} : Finset (GBEdge n)) = Pi.single e 1 := by
  ext e'; simp [indicatorVec, Pi.single_apply]

/-! ### Section 2: Reinterpretation of `rs(H_X)`, `ker(H_X)`, `rs(H_Z)`, and `ker(H_Z)` -/

/-- The 4 edges of `cocycle(p)` incident to vertex `p : ZMod n`
(`main.tex` Section III.B, `\label{eq:cocycle(x)}`, lines 400–404). -/
def cocycleEdges (n α : ℕ) (p : ZMod n) : Finset (GBEdge n) :=
  {Sum.inl p, Sum.inl (p - 1), Sum.inr p, Sum.inr (p - (α : ZMod n))}

/-- The `p`-th row of `H_X` of `stdGBCode n α` (`main.tex` Section III.B, line 400). -/
noncomputable def cocycleVec (n : ℕ) [NeZero n] (α : ℕ) (p : ZMod n) : GBEdge n → ZMod 2 :=
  (stdGBCode n α).hX p

theorem mem_cocycleEdges_iff (n α : ℕ) (p : ZMod n) (e : GBEdge n) :
    e ∈ cocycleEdges n α p ↔
      e = Sum.inl p ∨ e = Sum.inl (p - 1) ∨ e = Sum.inr p ∨ e = Sum.inr (p - (α : ZMod n)) := by
  simp [cocycleEdges]

/-- An edge `e : GBEdge n` belongs to `cocycleEdges n α p` if and only if vertex `p` is one of
the endpoints of `e` (`main.tex` Section III.B, lines 400–404). -/
theorem mem_cocycleEdges_iff_mem_gbEdgeEndpoints (n α : ℕ) (p : ZMod n) (e : GBEdge n) :
    e ∈ cocycleEdges n α p ↔ p ∈ gbEdgeEndpoints n α e := by
  cases e with
  | inl k =>
    simp only [cocycleEdges, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false, gbEdgeEndpoints_inl, Sym2.mem_iff]
    rw [eq_sub_iff_add_eq, eq_comm (a := k), eq_comm (a := k + 1)]
  | inr k =>
    simp only [cocycleEdges, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, false_or, gbEdgeEndpoints_inr, Sym2.mem_iff]
    rw [eq_sub_iff_add_eq, eq_comm (a := k), eq_comm (a := k + (α : ZMod n))]

/-- When `1 < n` and `1 ≤ α < n`, `cocycleEdges n α p` has cardinality `4`. -/
theorem card_cocycleEdges {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (p : ZMod n) :
    (cocycleEdges n α p).card = 4 := by
  have h1 : p ≠ p - 1 := fun h ↦ one_zmod_ne_zero hn (sub_eq_self.mp h.symm)
  have hα : p ≠ p - (α : ZMod n) := fun h ↦
    natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2 (sub_eq_self.mp h.symm)
  simp [cocycleEdges, h1, hα]

/-- When `1 < n` and `1 ≤ α < n`, the `p`-th row of `H_X` is the indicator vector of
`cocycleEdges n α p` (`main.tex` lines 400–404). -/
theorem cocycleVec_eq_indicatorVec_cocycleEdges {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (p : ZMod n) :
    cocycleVec n α p = indicatorVec (cocycleEdges n α p) := by
  have h1 : p ≠ p - 1 := fun h ↦ one_zmod_ne_zero hn (sub_eq_self.mp h.symm)
  have hα : p ≠ p - (α : ZMod n) := fun h ↦
    natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2 (sub_eq_self.mp h.symm)
  ext (k | k)
  · rw [cocycleVec, stdGBCode_def, gbCode_hX, gbHX_inl, circulantMatrix_apply]
    have hX := circulantVec_one_add_X_pow n 1 (p - k)
    rw [pow_one, Nat.cast_one] at hX; rw [hX]
    simp only [indicatorVec_apply, mem_cocycleEdges_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    have hk0 : ((0 : ZMod n) = p - k) ↔ k = p := by rw [eq_comm, sub_eq_zero, eq_comm]
    have hk1 : ((1 : ZMod n) = p - k) ↔ k = p - 1 := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm]
    simp only [hk0, hk1]
    by_cases hkp : k = p
    · subst hkp; simp [h1]
    · by_cases hkp1 : k = p - 1 <;> simp [hkp, hkp1, one_zmod_ne_zero hn]
  · rw [cocycleVec, stdGBCode_def, gbCode_hX, gbHX_inr, circulantMatrix_apply]
    rw [circulantVec_one_add_X_pow n α (p - k)]
    simp only [indicatorVec_apply, mem_cocycleEdges_iff, reduceCtorEq, Sum.inr.injEq, false_or]
    have hk0 : ((0 : ZMod n) = p - k) ↔ k = p := by rw [eq_comm, sub_eq_zero, eq_comm]
    have hkα : ((α : ZMod n) = p - k) ↔ k = p - (α : ZMod n) := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm]
    simp only [hk0, hkα]
    by_cases hkp : k = p
    · subst hkp; simp [hα]
    · by_cases hkpα : k = p - (α : ZMod n) <;>
        simp [hkp, hkpα, natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2]

/-- When `1 < n` and `1 ≤ α < n`, the `p`-th component of `H_X *ᵥ v` is the sum of `v e` over
the 4 incident edges `e ∈ cocycleEdges n α p`. -/
theorem stdGBCode_hX_mulVec_apply {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (v : GBEdge n → ZMod 2) (p : ZMod n) :
    ((stdGBCode n α).hX *ᵥ v) p = ∑ e ∈ cocycleEdges n α p, v e := by
  change dotProduct (cocycleVec n α p) v = _
  rw [cocycleVec_eq_indicatorVec_cocycleEdges hn hα1 hα2 p, dotProduct]
  simp [indicatorVec]

/-- The subset of edges in `edgeSupport v` that are incident to vertex `p : ZMod n`
(`main.tex` Section III.B, line 406). -/
def vertexIncidentEdges {n : ℕ} [NeZero n] (α : ℕ) (v : GBEdge n → ZMod 2) (p : ZMod n) :
    Finset (GBEdge n) :=
  edgeSupport v ∩ cocycleEdges n α p

private theorem sum_cocycleEdges_eq_card_vertexIncidentEdges {n α : ℕ} [NeZero n]
    (v : GBEdge n → ZMod 2) (p : ZMod n) :
    ∑ e ∈ cocycleEdges n α p, v e = ((vertexIncidentEdges α v p).card : ZMod 2) := by
  conv_lhs => rw [← indicatorVec_edgeSupport v]
  simp only [indicatorVec_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
    ← vertexIncidentEdges, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Even-degree characterization of cycles (`ker H_X`)** (`main.tex` Section III.B, line 406):
a binary vector `v` belongs to `ker H_X = (stdGBCode n α).xCode` if and only if every vertex
`p : ZMod n` belongs to an even number of edges of `edgeSupport v`. -/
theorem mem_stdGBCode_xCode_iff_even_incident {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (v : GBEdge n → ZMod 2) :
    v ∈ (stdGBCode n α).xCode ↔ ∀ p : ZMod n, Even (vertexIncidentEdges α v p).card := by
  rw [CSSCode.mem_xCode_iff, funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [Pi.zero_apply, stdGBCode_hX_mulVec_apply hn hα1 hα2 v p,
    sum_cocycleEdges_eq_card_vertexIncidentEdges, ZMod.natCast_eq_zero_iff_even]

/-- The 4 edges of `face(p)` forming the elementary cycle
`p ↔ p + 1 ↔ p + 1 + α ↔ p + α ↔ p` (`main.tex` Section III.B, `\label{eq:face(x)}`,
lines 415–420). -/
def faceEdges (n α : ℕ) (p : ZMod n) : Finset (GBEdge n) :=
  {Sum.inl p, Sum.inl (p + (α : ZMod n)), Sum.inr p, Sum.inr (p + 1)}

/-- The `p`-th row of `H_Z` of `stdGBCode n α` (`main.tex` Section III.B, line 415). -/
noncomputable def faceVec (n : ℕ) [NeZero n] (α : ℕ) (p : ZMod n) : GBEdge n → ZMod 2 :=
  (stdGBCode n α).hZ p

theorem faceVec_def (n : ℕ) [NeZero n] (α : ℕ) (p : ZMod n) :
    faceVec n α p = (stdGBCode n α).hZ p := by rfl

theorem mem_faceEdges_iff (n α : ℕ) (p : ZMod n) (e : GBEdge n) :
    e ∈ faceEdges n α p ↔
      e = Sum.inl p ∨ e = Sum.inl (p + (α : ZMod n)) ∨ e = Sum.inr p ∨ e = Sum.inr (p + 1) := by
  simp [faceEdges]

/-- When `1 < n` and `1 ≤ α < n`, `faceEdges n α p` has cardinality `4`. -/
theorem card_faceEdges {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (p : ZMod n) :
    (faceEdges n α p).card = 4 := by
  have h1 : p ≠ p + 1 := fun h ↦ one_zmod_ne_zero hn (add_eq_left.mp h.symm)
  have hα : p ≠ p + (α : ZMod n) := fun h ↦
    natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2 (add_eq_left.mp h.symm)
  simp [faceEdges, h1, hα]

/-- When `1 < n` and `1 ≤ α < n`, the `p`-th row of `H_Z` is the indicator vector of
`faceEdges n α p` (`main.tex` lines 415–420). -/
theorem faceVec_eq_indicatorVec_faceEdges {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (p : ZMod n) :
    faceVec n α p = indicatorVec (faceEdges n α p) := by
  have h1 : p ≠ p + 1 := fun h ↦ one_zmod_ne_zero hn (add_eq_left.mp h.symm)
  have hα : p ≠ p + (α : ZMod n) := fun h ↦
    natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2 (add_eq_left.mp h.symm)
  ext (k | k)
  · rw [faceVec_def, stdGBCode_def, gbCode_hZ, gbHZ_inl, transpose_apply, circulantMatrix_apply]
    rw [circulantVec_one_add_X_pow n α (k - p)]
    simp only [indicatorVec_apply, mem_faceEdges_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    have hk0 : ((0 : ZMod n) = k - p) ↔ k = p := by rw [eq_comm, sub_eq_zero]
    have hkα : ((α : ZMod n) = k - p) ↔ k = p + (α : ZMod n) := by
      rw [eq_sub_iff_add_eq, eq_comm, add_comm]
    simp only [hk0, hkα]
    by_cases hkp : k = p
    · subst hkp; simp [hα]
    · by_cases hkpα : k = p + (α : ZMod n) <;>
        simp [hkp, hkpα, natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2]
  · rw [faceVec_def, stdGBCode_def, gbCode_hZ, gbHZ_inr, transpose_apply, circulantMatrix_apply]
    have hX := circulantVec_one_add_X_pow n 1 (k - p)
    rw [pow_one, Nat.cast_one] at hX; rw [hX]
    simp only [indicatorVec_apply, mem_faceEdges_iff, reduceCtorEq, Sum.inr.injEq, false_or]
    have hk0 : ((0 : ZMod n) = k - p) ↔ k = p := by rw [eq_comm, sub_eq_zero]
    have hk1 : ((1 : ZMod n) = k - p) ↔ k = p + 1 := by rw [eq_sub_iff_add_eq, eq_comm, add_comm]
    simp only [hk0, hk1]
    by_cases hkp : k = p
    · subst hkp; simp [h1]
    · by_cases hkp1 : k = p + 1 <;> simp [hkp, hkp1, one_zmod_ne_zero hn]

/-- Every face vector `faceVec n α p` belongs to the `Z`-stabilizer row space `zStabilizer`. -/
theorem faceVec_mem_zStabilizer (n : ℕ) [NeZero n] (α : ℕ) (p : ZMod n) :
    faceVec n α p ∈ (stdGBCode n α).zStabilizer := by
  rw [CSSCode.mem_zStabilizer_iff]
  refine ⟨Pi.single p 1, ?_⟩
  ext e
  simp [vecMul, dotProduct, Pi.single_apply, faceVec_def]

/-- When `1 < n` and `1 ≤ α < n`, the indicator vector of every elementary face `faceEdges n α p`
belongs to `zStabilizer`. -/
theorem indicatorVec_faceEdges_mem_zStabilizer {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (p : ZMod n) :
    indicatorVec (faceEdges n α p) ∈ (stdGBCode n α).zStabilizer := by
  rw [← faceVec_eq_indicatorVec_faceEdges hn hα1 hα2 p]; exact faceVec_mem_zStabilizer n α p

/-- The `Z`-stabilizer row space `zStabilizer` of `stdGBCode n α` is spanned by the face vectors
`faceVec n α p` (`main.tex` line 423). -/
theorem stdGBCode_zStabilizer_eq_span_faceVec (n : ℕ) [NeZero n] (α : ℕ) :
    (stdGBCode n α).zStabilizer = Submodule.span (ZMod 2) (Set.range (faceVec n α)) := by
  ext v
  rw [CSSCode.mem_zStabilizer_iff, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext e
    simp [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, faceVec_def]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext e
    simp [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, faceVec_def]

/-! ### Section 3: From `𝔾`-Walks to `ℤ²`-Walks and Proposition 3.1 (`main.tex` Section III.C) -/

/-- The four oriented step directions `±1` and `±α` of a walk in `𝔾`, corresponding to the four
unit lattice steps `(±1, 0)` and `(0, ±1)` in `ℤ²` (`main.tex` Section III.C, lines 444–453). -/
inductive StepDir : Type
  | posOne
  | negOne
  | posAlpha
  | negAlpha
  deriving DecidableEq

instance instFintypeStepDir : Fintype StepDir where
  elems := {.posOne, .negOne, .posAlpha, .negAlpha}
  complete d := by cases d <;> decide

/-- The vertex displacement in `ZMod n` corresponding to an oriented step direction
`d : StepDir`. -/
def stepZMod (n α : ℕ) : StepDir → ZMod n
  | .posOne => 1
  | .negOne => -1
  | .posAlpha => (α : ZMod n)
  | .negAlpha => -(α : ZMod n)

@[simp] theorem stepZMod_posOne (n α : ℕ) : stepZMod n α .posOne = 1 := by rfl
@[simp] theorem stepZMod_negOne (n α : ℕ) : stepZMod n α .negOne = -1 := by rfl
@[simp] theorem stepZMod_posAlpha (n α : ℕ) : stepZMod n α .posAlpha = (α : ZMod n) := by rfl
@[simp] theorem stepZMod_negAlpha (n α : ℕ) : stepZMod n α .negAlpha = -(α : ZMod n) := by rfl

/-- When `1 < α`, `α + 1 < n`, and `2 * α ≠ n`, the four displacements `±1, ±α` are pairwise
distinct in `ZMod n` (`main.tex` Section III.C, lines 444–449). -/
theorem stepZMod_injective {n α : ℕ} (hα1 : 1 < α) (hα2 : α + 1 < n) (hα3 : 2 * α ≠ n) :
    Function.Injective (stepZMod n α) := by
  have h1ne : (1 : ZMod n) ≠ -1 := one_zmod_ne_neg_one (by omega)
  have hαne1 : (α : ZMod n) ≠ 1 := natCast_zmod_ne_one_of_gt_of_lt hα1 (by omega)
  have hαnen1 : (α : ZMod n) ≠ -1 := natCast_zmod_ne_neg_one_of_pos_of_add_one_lt (by omega) hα2
  have hαneself : (α : ZMod n) ≠ -(α : ZMod n) :=
    natCast_zmod_ne_neg_self (by omega) (by omega) hα3
  intro d₁ d₂ h
  cases d₁ <;> cases d₂ <;> simp only [stepZMod_posOne, stepZMod_negOne, stepZMod_posAlpha,
    stepZMod_negAlpha] at h
  · rfl
  · exact absurd h h1ne
  · exact absurd h.symm hαne1
  · exact absurd (neg_eq_iff_eq_neg.mp h.symm) hαnen1
  · exact absurd h.symm h1ne
  · rfl
  · exact absurd h.symm hαnen1
  · exact absurd (neg_inj.mp h).symm hαne1
  · exact absurd h hαne1
  · exact absurd h hαnen1
  · rfl
  · exact absurd h hαneself
  · exact absurd (neg_eq_iff_eq_neg.mp h) hαnen1
  · exact absurd (neg_inj.mp h) hαne1
  · exact absurd h.symm hαneself
  · rfl

/-- The unit step vector in `ℤ × ℤ` corresponding to an oriented step direction `d : StepDir`
(`main.tex` Section III.C, lines 452–453). -/
def stepZ2 : StepDir → ℤ × ℤ
  | .posOne => (1, 0)
  | .negOne => (-1, 0)
  | .posAlpha => (0, 1)
  | .negAlpha => (0, -1)

@[simp] theorem stepZ2_posOne : stepZ2 .posOne = (1, 0) := by rfl
@[simp] theorem stepZ2_negOne : stepZ2 .negOne = (-1, 0) := by rfl
@[simp] theorem stepZ2_posAlpha : stepZ2 .posAlpha = (0, 1) := by rfl
@[simp] theorem stepZ2_negAlpha : stepZ2 .negAlpha = (0, -1) := by rfl

/-- The edge of `𝔾` traversed when taking step `d : StepDir` from vertex `x : ZMod n`. -/
def stepEdge (n α : ℕ) (x : ZMod n) : StepDir → GBEdge n
  | .posOne => Sum.inl x
  | .negOne => Sum.inl (x - 1)
  | .posAlpha => Sum.inr x
  | .negAlpha => Sum.inr (x - (α : ZMod n))

@[simp] theorem stepEdge_posOne (n α : ℕ) (x : ZMod n) :
    stepEdge n α x .posOne = Sum.inl x := by rfl
@[simp] theorem stepEdge_negOne (n α : ℕ) (x : ZMod n) :
    stepEdge n α x .negOne = Sum.inl (x - 1) := by rfl
@[simp] theorem stepEdge_posAlpha (n α : ℕ) (x : ZMod n) :
    stepEdge n α x .posAlpha = Sum.inr x := by rfl
@[simp] theorem stepEdge_negAlpha (n α : ℕ) (x : ZMod n) :
    stepEdge n α x .negAlpha = Sum.inr (x - (α : ZMod n)) := by rfl

/-- The endpoints of `stepEdge n α x d` are `{x, x + stepZMod n α d}`. -/
@[simp]
theorem gbEdgeEndpoints_stepEdge (n α : ℕ) (x : ZMod n) (d : StepDir) :
    gbEdgeEndpoints n α (stepEdge n α x d) = s(x, x + stepZMod n α d) := by
  cases d with
  | posOne => rfl
  | negOne =>
    simp only [stepEdge, gbEdgeEndpoints_inl, sub_add_cancel, stepZMod, ← sub_eq_add_neg]
    exact Sym2.eq_swap
  | posAlpha => rfl
  | negAlpha =>
    simp only [stepEdge, gbEdgeEndpoints_inr, sub_add_cancel, stepZMod, ← sub_eq_add_neg]
    exact Sym2.eq_swap

/-- The edge `stepEdge n α x d` belongs to the cocycle at its starting vertex `x`. -/
theorem stepEdge_mem_cocycleEdges_start (n α : ℕ) (x : ZMod n) (d : StepDir) :
    stepEdge n α x d ∈ cocycleEdges n α x := by
  rw [mem_cocycleEdges_iff_mem_gbEdgeEndpoints, gbEdgeEndpoints_stepEdge]
  exact Sym2.mem_mk_left _ _

/-- The edge `stepEdge n α x d` belongs to the cocycle at its ending vertex
`x + stepZMod n α d`. -/
theorem stepEdge_mem_cocycleEdges_next (n α : ℕ) (x : ZMod n) (d : StepDir) :
    stepEdge n α x d ∈ cocycleEdges n α (x + stepZMod n α d) := by
  rw [mem_cocycleEdges_iff_mem_gbEdgeEndpoints, gbEdgeEndpoints_stepEdge]
  exact Sym2.mem_mk_right _ _

/-- The homomorphism `phiMap n 1 α` maps each `ℤ²` unit step `stepZ2 d` to `stepZMod n α d`. -/
@[simp]
theorem phiMap_stepZ2 (n α : ℕ) (d : StepDir) :
    phiMap n 1 (α : ℤ) (stepZ2 d) = stepZMod n α d := by
  cases d <;> simp [stepZ2, stepZMod, phiMap_apply]

private theorem stepZMod_ne_zero {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    (d : StepDir) : stepZMod n α d ≠ 0 := by
  cases d with
  | posOne => exact one_zmod_ne_zero hn
  | negOne => exact neg_ne_zero.mpr (one_zmod_ne_zero hn)
  | posAlpha => exact natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2
  | negAlpha => exact neg_ne_zero.mpr (natCast_zmod_ne_zero_of_pos_of_lt hα1 hα2)

/-- Every oriented step `d : StepDir` from `x` traverses an edge of `gbSimpleGraph n α`. -/
theorem gbSimpleGraph_adj_step {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    (x : ZMod n) (d : StepDir) :
    (gbSimpleGraph n α).Adj x (x + stepZMod n α d) := by
  have hmem := gbEdgeEndpoints_mem_edgeSet hn hα1 hα2 (stepEdge n α x d)
  rw [gbEdgeEndpoints_stepEdge] at hmem
  exact hmem

private theorem stdGBCode_hX_mulVec_indicatorVec_stepEdge {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (x : ZMod n) (d : StepDir) :
    (stdGBCode n α).hX *ᵥ indicatorVec {stepEdge n α x d} =
      Pi.single x 1 + Pi.single (x + stepZMod n α d) 1 := by
  have hne : x ≠ x + stepZMod n α d := fun h ↦
    stepZMod_ne_zero hn hα1 hα2 d (add_eq_left.mp h.symm)
  ext p
  rw [stdGBCode_hX_mulVec_apply hn hα1 hα2, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  simp only [indicatorVec_apply, Finset.mem_singleton, Finset.sum_ite_eq',
    mem_cocycleEdges_iff_mem_gbEdgeEndpoints, gbEdgeEndpoints_stepEdge, Sym2.mem_iff]
  by_cases hpx : p = x
  · subst hpx; simp [hne]
  · by_cases hpn : p = x + stepZMod n α d <;> simp [hpx, hpn, stepZMod_ne_zero hn hα1 hα2 d]

/-- An oriented walk `𝒞 : C_0 → ... → C_r` in `𝔾` specified by its starting vertex
`start : ZMod n` and list of step directions `steps : List StepDir`
(`main.tex` Section III.C, lines 439–450). -/
structure GWalk (n α : ℕ) where
  /-- The starting vertex `C_0 ∈ ℤ/nℤ`. -/
  start : ZMod n
  /-- The sequence of oriented step directions in `{±1, ±α}`. -/
  steps : List StepDir

namespace GWalk

variable {n α : ℕ}

/-- The length `r` (number of steps) of a `𝔾`-walk `C`. -/
def length (C : GWalk n α) : ℕ := C.steps.length

theorem length_def (C : GWalk n α) : C.length = C.steps.length := by rfl

@[simp]
theorem length_mk (x : ZMod n) (ds : List StepDir) :
    (GWalk.mk x ds : GWalk n α).length = ds.length := by rfl

/-- The ending vertex `C_r : ZMod n` of a `𝔾`-walk `C`. -/
def endVertex (C : GWalk n α) : ZMod n :=
  C.steps.foldl (fun x d ↦ x + stepZMod n α d) C.start

theorem endVertex_def (C : GWalk n α) :
    C.endVertex = C.steps.foldl (fun x d ↦ x + stepZMod n α d) C.start := by rfl

/-- The vertex `C_i` reached after taking the first `i` steps of `C`. -/
def vertexAt (C : GWalk n α) (i : ℕ) : ZMod n :=
  (C.steps.take i).foldl (fun x d ↦ x + stepZMod n α d) C.start

/-- A `𝔾`-walk `C` is closed (a connected cycle) if its ending vertex equals its starting vertex
(`main.tex` Section III.C, lines 454, 475). -/
def IsClosed (C : GWalk n α) : Prop := C.endVertex = C.start

@[simp]
theorem isClosed_iff (C : GWalk n α) : C.IsClosed ↔ C.endVertex = C.start := Iff.rfl

private def toSimpleGraphWalkAux {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) :
    (x : ZMod n) → (ds : List StepDir) →
      (gbSimpleGraph n α).Walk x (ds.foldl (fun y d ↦ y + stepZMod n α d) x)
  | _, [] => SimpleGraph.Walk.nil
  | x, d :: ds =>
    SimpleGraph.Walk.cons (gbSimpleGraph_adj_step hn hα1 hα2 x d)
      (toSimpleGraphWalkAux hn hα1 hα2 (x + stepZMod n α d) ds)

/-- Canonical conversion of a `GWalk n α` to a Mathlib `SimpleGraph.Walk` on `gbSimpleGraph n α`
(`main.tex` Section III.C, line 441). -/
def toSimpleGraphWalk (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (C : GWalk n α) :
    (gbSimpleGraph n α).Walk C.start C.endVertex :=
  toSimpleGraphWalkAux hn hα1 hα2 C.start C.steps

private theorem toSimpleGraphWalkAux_length {n α : ℕ} (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n)
    (x : ZMod n) (ds : List StepDir) :
    (toSimpleGraphWalkAux hn hα1 hα2 x ds).length = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp [toSimpleGraphWalkAux, ih]

/-- `toSimpleGraphWalk` preserves walk length. -/
@[simp]
theorem toSimpleGraphWalk_length (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (C : GWalk n α) :
    (C.toSimpleGraphWalk hn hα1 hα2).length = C.length :=
  toSimpleGraphWalkAux_length hn hα1 hα2 C.start C.steps

/-- Auxiliary recursion constructing the list of traversed edges from a starting vertex `x` and
step sequence `ds`. -/
def edgesAux (n α : ℕ) : ZMod n → List StepDir → List (GBEdge n)
  | _, [] => []
  | x, d :: ds => stepEdge n α x d :: edgesAux n α (x + stepZMod n α d) ds

@[simp]
theorem edgesAux_nil (n α : ℕ) (x : ZMod n) : edgesAux n α x [] = [] := by rfl

@[simp]
theorem edgesAux_cons (n α : ℕ) (x : ZMod n) (d : StepDir) (ds : List StepDir) :
    edgesAux n α x (d :: ds) = stepEdge n α x d :: edgesAux n α (x + stepZMod n α d) ds := by rfl

/-- The sequence of `r` edges traversed by a `𝔾`-walk `C` (`main.tex` line 439). -/
def edges (C : GWalk n α) : List (GBEdge n) := edgesAux n α C.start C.steps

theorem edges_def (C : GWalk n α) : C.edges = edgesAux n α C.start C.steps := by rfl

@[simp]
theorem edges_mk (x : ZMod n) (ds : List StepDir) :
    (GWalk.mk x ds : GWalk n α).edges = edgesAux n α x ds := by rfl

/-- The `𝔽₂`-summed (symmetric-difference) edge subset of a `𝔾`-walk `C`. -/
def edgeXor (C : GWalk n α) : Finset (GBEdge n) :=
  C.edges.foldr (fun e S ↦ symmDiff {e} S) ∅

theorem edgeXor_def (C : GWalk n α) :
    C.edgeXor = C.edges.foldr (fun e S ↦ symmDiff {e} S) ∅ := by rfl

/-- The binary edge vector in `GBEdge n → ZMod 2` associated to a `𝔾`-walk `C`. -/
def edgeVec (C : GWalk n α) : GBEdge n → ZMod 2 := indicatorVec C.edgeXor

theorem edgeVec_def (C : GWalk n α) : C.edgeVec = indicatorVec C.edgeXor := by rfl

private theorem edgesAux_length (x : ZMod n) (ds : List StepDir) :
    (edgesAux n α x ds).length = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp [edgesAux, ih]

@[simp]
theorem edges_length (C : GWalk n α) : C.edges.length = C.length :=
  edgesAux_length C.start C.steps

private theorem foldr_symmDiff_singleton_eq_toFinset {β : Type*} [DecidableEq β] :
    ∀ {l : List β}, l.Nodup → l.foldr (fun e S ↦ symmDiff {e} S) ∅ = l.toFinset
  | [], _ => rfl
  | e :: es, hl => by
    rcases List.nodup_cons.mp hl with ⟨he, hes⟩
    simp only [List.foldr_cons, foldr_symmDiff_singleton_eq_toFinset hes, List.toFinset_cons]
    have hdisj : Disjoint ({e} : Finset β) es.toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact he
    rw [Finset.symmDiff_eq_union hdisj, Finset.singleton_union]

/-- When a walk `C` traverses no edge more than once (`C.edges.Nodup`), its symmetric-difference
edge set `C.edgeXor` is simply `C.edges.toFinset`. -/
theorem edgeXor_eq_toFinset_of_nodup (C : GWalk n α) (h : C.edges.Nodup) :
    C.edgeXor = C.edges.toFinset :=
  foldr_symmDiff_singleton_eq_toFinset h

/-- When `C.edges.Nodup`, the Hamming weight of `C.edgeVec` equals the walk length `C.length`. -/
theorem hammingNorm_edgeVec_eq_length_of_nodup [NeZero n] (C : GWalk n α) (h : C.edges.Nodup) :
    hammingNorm C.edgeVec = C.length := by
  rw [C.edgeVec_def, hammingNorm_indicatorVec, C.edgeXor_eq_toFinset_of_nodup h,
    List.toFinset_card_of_nodup h, C.edges_length]

private theorem stdGBCode_hX_mulVec_edgesAux [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (x : ZMod n) (ds : List StepDir) :
    (stdGBCode n α).hX *ᵥ
        indicatorVec ((edgesAux n α x ds).foldr (fun e S ↦ symmDiff {e} S) ∅) =
      Pi.single x (1 : ZMod 2) +
        Pi.single (ds.foldl (fun y d ↦ y + stepZMod n α d) x) (1 : ZMod 2) := by
  induction ds generalizing x with
  | nil => ext p; simp [edgesAux, CharTwo.add_self_eq_zero]
  | cons d ds ih =>
    simp only [edgesAux, List.foldr_cons, List.foldl_cons]
    rw [indicatorVec_symmDiff, mulVec_add,
      stdGBCode_hX_mulVec_indicatorVec_stepEdge hn hα1 hα2 x d, ih (x + stepZMod n α d)]
    ext p
    simp only [Pi.add_apply]
    generalize (Pi.single (M := fun _ ↦ ZMod 2) x 1) p = a
    generalize (Pi.single (M := fun _ ↦ ZMod 2) (x + stepZMod n α d) 1) p = b
    generalize (Pi.single (M := fun _ ↦ ZMod 2)
      (List.foldl (fun y d ↦ y + stepZMod n α d) (x + stepZMod n α d) ds) 1) p = c
    revert a b c; decide

/-- For any walk `C : GWalk n α`,
`H_X *ᵥ C.edgeVec = Pi.single C.start 1 + Pi.single C.endVertex 1`. -/
theorem stdGBCode_hX_mulVec_edgeVec [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (C : GWalk n α) :
    (stdGBCode n α).hX *ᵥ C.edgeVec =
      Pi.single C.start (1 : ZMod 2) + Pi.single C.endVertex (1 : ZMod 2) :=
  stdGBCode_hX_mulVec_edgesAux hn hα1 hα2 C.start C.steps

/-- The edge vector `C.edgeVec` of any closed walk `C` in `𝔾` belongs to
`ker H_X = (stdGBCode n α).xCode` (`main.tex` Section III.B–III.C, lines 406, 454). -/
theorem edgeVec_mem_xCode_of_isClosed {n α : ℕ} [NeZero n]
    (hn : 1 < n) (hα1 : 1 ≤ α) (hα2 : α < n) (C : GWalk n α) (hC : C.IsClosed) :
    C.edgeVec ∈ (stdGBCode n α).xCode := by
  rw [CSSCode.mem_xCode_iff, C.stdGBCode_hX_mulVec_edgeVec hn hα1 hα2, hC]
  ext p; exact CharTwo.add_self_eq_zero _

/-- The number of times `n_ε(C)` that a walk `C` traverses a step in direction `d : StepDir`
(`main.tex` Proposition 3.1, line 462). -/
def stepCount (C : GWalk n α) (d : StepDir) : ℕ := C.steps.count d

theorem stepCount_def (C : GWalk n α) (d : StepDir) :
    C.stepCount d = C.steps.count d := by rfl

/-- For every `i < C.steps.length`, `C.vertexAt (i + 1) - C.vertexAt i` is the displacement of the
`i`-th step of `C`. -/
theorem vertexAt_succ_sub (C : GWalk n α) (i : Fin C.steps.length) :
    C.vertexAt (i.1 + 1) - C.vertexAt i.1 = stepZMod n α (C.steps.get i) := by
  have hi : i.1 < C.steps.length := i.2
  rw [vertexAt, vertexAt, List.take_succ_eq_append_getElem hi, List.foldl_append,
    List.foldl_cons, List.foldl_nil, add_sub_cancel_left]
  rfl

/-- **Literal step-count characterization** (`main.tex` Proposition 3.1, line 462):
when `1 < α`, `α + 1 < n`, and `2 * α ≠ n`, `C.stepCount d` equals
`|{i ∈ [0, r - 1] | C_{i+1} - C_i ≡ ε (mod n)}|`. -/
theorem stepCount_eq_card_diff {n α : ℕ} (hα1 : 1 < α) (hα2 : α + 1 < n) (hα3 : 2 * α ≠ n)
    (C : GWalk n α) (d : StepDir) :
    C.stepCount d =
      (Finset.univ.filter fun i : Fin C.steps.length ↦
        C.vertexAt (i.1 + 1) - C.vertexAt i.1 = stepZMod n α d).card := by
  have hinj := stepZMod_injective hα1 hα2 hα3
  have hfilt : (Finset.univ.filter fun i : Fin C.steps.length ↦
      C.vertexAt (i.1 + 1) - C.vertexAt i.1 = stepZMod n α d) =
      Finset.univ.filter fun i : Fin C.steps.length ↦ C.steps.get i = d := by
    ext i
    simp [vertexAt_succ_sub, hinj.eq_iff]
  rw [hfilt, stepCount]
  induction C.steps with
  | nil => simp
  | cons a ds ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    change (∑ i : Fin ds.length, if ds.get i = d then 1 else 0) +
        (if (a == d) = true then 1 else 0) =
      ∑ i : Fin (ds.length + 1), if (a :: ds).get i = d then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, beq_iff_eq]
    have hsucc : ∀ i : Fin ds.length, (a :: ds).get i.succ = ds.get i := fun _ ↦ rfl
    simp_rw [hsucc]
    by_cases had : a = d <;> simp [had, add_comm]

private theorem count_steps_sum (ds : List StepDir) :
    ds.count .posOne + ds.count .negOne + ds.count .posAlpha + ds.count .negAlpha = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d <;> simp <;> omega

/-- The sum of the four directional step counts `n_1(C) + n_{-1}(C) + n_α(C) + n_{-α}(C)` equals
the length of the walk `C` (`main.tex` Proof of Proposition 3.1, line 473). -/
theorem sum_stepCount_eq_length (C : GWalk n α) :
    C.stepCount .posOne + C.stepCount .negOne + C.stepCount .posAlpha + C.stepCount .negAlpha =
      C.length :=
  count_steps_sum C.steps

/-- The lifted `ℤ²`-walk trajectory `γ_C : P_0 → P_1 → ... → P_r` starting at `P_0 = (0, 0)`
(`main.tex` Section III.C, line 452). -/
def z2Path (C : GWalk n α) : List (ℤ × ℤ) :=
  C.steps.scanl (fun p d ↦ p + stepZ2 d) (0, 0)

/-- The ending point `P_r ∈ ℤ × ℤ` of the lifted `ℤ²`-walk `γ_C`
(`main.tex` Section III.C, lines 454, 460). -/
def z2Endpoint (C : GWalk n α) : ℤ × ℤ := (C.steps.map stepZ2).sum

theorem z2Endpoint_def (C : GWalk n α) : C.z2Endpoint = (C.steps.map stepZ2).sum := by rfl

private theorem sum_map_stepZ2_eq_count_sub (ds : List StepDir) :
    (ds.map stepZ2).sum =
      ((ds.count .posOne : ℤ) - (ds.count .negOne : ℤ),
        (ds.count .posAlpha : ℤ) - (ds.count .negAlpha : ℤ)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d <;> ext <;> simp [ih, stepZ2] <;> ring

/-- **Proposition 3.1 (endpoint formula)**
(`main.tex` `\label{prop:link_between__connected_cycle_and_L}`, lines 458–465):
The ending point `P_r` of `γ_C` has coordinates
`(n_1(C) - n_{-1}(C), n_α(C) - n_{-α}(C))`. -/
theorem z2Endpoint_eq_stepCount_sub (C : GWalk n α) :
    C.z2Endpoint =
      ((C.stepCount .posOne : ℤ) - (C.stepCount .negOne : ℤ),
        (C.stepCount .posAlpha : ℤ) - (C.stepCount .negAlpha : ℤ)) :=
  sum_map_stepZ2_eq_count_sub C.steps

/-- **Proposition 3.1 (`L¹` norm bound)** (`main.tex` line 473):
the `L¹` norm `|x_r| + |y_r|` of `P_r = C.z2Endpoint` does not exceed the length of `C`. -/
theorem l1Norm_z2Endpoint_le_length (C : GWalk n α) :
    l1Norm C.z2Endpoint ≤ C.length := by
  rw [C.z2Endpoint_eq_stepCount_sub, l1Norm_mk, ← C.sum_stepCount_eq_length]
  have habs : ∀ a b : ℕ, ((a : ℤ) - (b : ℤ)).natAbs ≤ a + b := fun a b ↦ by omega
  exact Nat.add_le_add (habs _ _) (habs _ _) |>.trans_eq (by omega)

/-- **Proposition 3.1 (Euclidean norm bound)**
(`main.tex` lines 454, 473):
The Euclidean norm of the lifted endpoint `P_r = C.z2Endpoint` does not exceed the length of `C`. -/
theorem norm_z2Endpoint_le_length (C : GWalk n α) :
    ‖z2ToEuclidean C.z2Endpoint‖ ≤ (C.length : ℝ) :=
  (norm_z2ToEuclidean_le_l1Norm C.z2Endpoint).trans
    (Nat.cast_le.mpr C.l1Norm_z2Endpoint_le_length)

private theorem foldl_stepZMod_eq_add_phiMap (x : ZMod n) (ds : List StepDir) :
    ds.foldl (fun y d ↦ y + stepZMod n α d) x =
      x + phiMap n 1 (α : ℤ) (ds.map stepZ2).sum := by
  induction ds generalizing x with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, map_add, phiMap_stepZ2]
    rw [ih (x + stepZMod n α d), add_assoc]

/-- The ending vertex `C.endVertex` of a walk `C` in `𝔾` equals
`C.start + Φ(C.z2Endpoint)` where `Φ = phiMap n 1 α` (`main.tex` line 475). -/
theorem endVertex_eq_start_add_phiMap (C : GWalk n α) :
    C.endVertex = C.start + phiMap n 1 (α : ℤ) C.z2Endpoint :=
  foldl_stepZMod_eq_add_phiMap C.start C.steps

/-- The lifted endpoint `C.z2Endpoint` belongs to `gbLattice n α` if and only if the walk `C`
is closed (`main.tex` Proposition 3.1, lines 465, 475–476). -/
theorem z2Endpoint_mem_gbLattice_iff_isClosed (C : GWalk n α) :
    C.z2Endpoint ∈ gbLattice n (α : ℤ) ↔ C.IsClosed := by
  rw [IsClosed, endVertex_eq_start_add_phiMap, add_eq_left, gbLattice_def, gbKerLattice_def,
    AddMonoidHom.mem_ker]

/-- **Proposition 3.1 (lattice membership of closed walks)**
(`main.tex` `\label{prop:link_between__connected_cycle_and_L}`, lines 465, 475–476):
When `C` is a closed walk (connected cycle) in `𝔾`, its lifted endpoint `P_r = C.z2Endpoint`
belongs to the lattice `𝕃 = gbLattice n α`. -/
theorem z2Endpoint_mem_gbLattice_of_isClosed (C : GWalk n α) (hC : C.IsClosed) :
    C.z2Endpoint ∈ gbLattice n (α : ℤ) :=
  C.z2Endpoint_mem_gbLattice_iff_isClosed.mpr hC

end GWalk

end Papers.arxiv_2504_18360
