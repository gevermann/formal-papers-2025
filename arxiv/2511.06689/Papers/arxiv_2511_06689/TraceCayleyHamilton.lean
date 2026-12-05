module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A combinatorial proof of the
   trace Cayley-Hamilton theorem", arXiv:2511.06689, https://arxiv.org/abs/2511.06689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06689.CharpolyAndWalks
public import Papers.arxiv_2511_06689.Involution

/-!
# Combinatorial and Matrix Trace Cayley-Hamilton Theorems

This module completes the formalization of the trace Cayley-Hamilton theorem (`arXiv:2511.06689`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **GOOD-Pair Bijection**: `goodPairEquivVertexInLsd` constructs an explicit bijection between
   GOOD pairs `(c, γ)` in `WalkLsdPair V r` and pointed linear subdigraphs `(γ', x)` of length
   `r` with `x ∈ γ'.vertices`, proving `sum_goodPairs_eq`.
2. **Combinatorial Trace Cayley-Hamilton Theorem**: Combining `sum_goodPairs_eq` with
   `sum_badPairs_eq_zero` and `sum_walkLsdPair_weight` yields the master recurrence
   `sum_walkLsdPair_weight_add_mul_lsd`, followed by `combinatorial_trace_cayley_hamilton_gt`
   (case `r > n`) and `combinatorial_trace_cayley_hamilton_le` (case `1 ≤ r`, holding without
   needing `r ≤ n`).
3. **Trace Cayley-Hamilton Theorem and Upper-Bound Erratum**: Translating closed-walk weights to
   matrix power traces (`trace_pow_eq_closedWalkWeightSum`) and signed linear-subdigraph sums to
   characteristic polynomial coefficients (`coeff_charpoly_sub_eq_lsdSignedWeightSum`) yields
   `trace_cayley_hamilton_gt` (`r > n`) and the sharp repaired `trace_cayley_hamilton_le`
   (`1 ≤ r ≤ n`, with upper summation bound `r - 1`), together with the counterexample
   `literal_trace_cayley_hamilton_le_counterexample_three_two` refuting the literal `n - 1` upper
   bound (`not_literal_trace_cayley_hamilton_le`) and a non-vacuity check on a non-diagonal
   invertible `3 × 3` integer matrix.

## Main declarations

- `goodPairEquivVertexInLsd`, `weight_goodPairEquivVertexInLsd`, `sum_goodPairs_eq`
- `sum_walkLsdPair_weight_add_mul_lsd`, `combinatorial_trace_cayley_hamilton_gt`,
  `combinatorial_trace_cayley_hamilton_le`
- `trace_cayley_hamilton_gt`, `trace_cayley_hamilton_le`
- `literal_trace_cayley_hamilton_le_counterexample_three_two`,
  `not_literal_trace_cayley_hamilton_le`, `trace_cayley_hamilton_nonvacuity`

## Source correspondence

- `Trace-Cayle-7.tex`:
  - `\label{Thm:Combinatorial proof of Trace Cayley Hamilton thm}` ->
    `combinatorial_trace_cayley_hamilton_gt`, `combinatorial_trace_cayley_hamilton_le`
  - `\label{Thm: Trace cayley Hamilton Thm}` -> `trace_cayley_hamilton_gt`,
    `trace_cayley_hamilton_le`

## Formalization Notes

- For `1 ≤ r ≤ n`, `Trace-Cayle-7.tex` (lines 73–77, 120–124, 225) literally writes the upper
  summation bound `n - 1` rather than `r - 1`. At `n = 3, A = 1, r = 2`, the literal sum
  evaluates to `9 ≠ 0` (`literal_trace_cayley_hamilton_le_counterexample_three_two`,
  `not_literal_trace_cayley_hamilton_le`); the sharp bound `r - 1` (`Finset.Ico 1 r`) is proved
  in `trace_cayley_hamilton_le`.
-/

public section

open scoped Finset
open PaperLib

namespace Papers.arxiv_2511_06689

/-! ### Cycle Lookup and Cast Helpers -/

private noncomputable def cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) : Equiv.Perm.ConcreteCycle V := by
  classical
  exact Classical.choose (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))

private lemma cycleAtVertex_mem {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) :
    cycleAtVertex γ v hv ∈ γ.cycles := by
  classical
  exact (Classical.choose_spec
    (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))).1

private lemma mem_support_cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) :
    v ∈ (cycleAtVertex γ v hv).support := by
  classical
  exact (Classical.choose_spec
    (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))).2

private lemma eq_cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices)
    {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) (hvb : v ∈ b.support) :
    b = cycleAtVertex γ v hv := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (γ.pairwiseDisjoint hb (cycleAtVertex_mem γ v hv) hne)
    hvb (mem_support_cycleAtVertex γ v hv)

private lemma vertices_cast_closedWalk {V : Type*} {m n : ℕ} (h : m = n) (w : ClosedWalk V m)
    (t : ℕ) (ht : t < n + 1) :
    (h ▸ w).vertices ⟨t, ht⟩ = w.vertices ⟨t, h ▸ ht⟩ := by
  subst h
  rfl

private lemma cast_closedWalk_ext {V : Type*} {m n : ℕ} (h : m = n) (w : ClosedWalk V m)
    (c : ClosedWalk V n)
    (hvert : ∀ (t : ℕ) (ht : t < n + 1), w.vertices ⟨t, h ▸ ht⟩ = c.vertices ⟨t, ht⟩) :
    h ▸ w = c := by
  subst h
  ext t
  exact hvert t.1 t.2

private lemma sigma_lsd_vertex_ext {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {a₁ a₂ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r }}
    {v₁ : a₁.1.vertices} {v₂ : a₂.1.vertices}
    (ha : a₁.1 = a₂.1) (hv : v₁.1 = v₂.1) :
    (⟨a₁, v₁⟩ :
      Σ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r }, γ.1.vertices) =
      ⟨a₂, v₂⟩ := by
  rcases a₁ with ⟨γ₁, h₁⟩
  rcases a₂ with ⟨γ₂, h₂⟩
  rcases v₁ with ⟨x₁, hx₁⟩
  rcases v₂ with ⟨x₂, hx₂⟩
  dsimp at ha hv
  subst ha
  subst hv
  rfl

/-! ### GOOD-Pair Bijection and Weight Sum -/

private noncomputable def goodPairToVertexInLsd {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (p : { p : WalkLsdPair V r // p.IsGood }) :
    Σ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r }, γ.1.vertices :=
  let hc : p.1.walk.IsSimpleCycle := (p.1.isGood_iff.mp p.2).elim fun h _ ↦ h
  let hdisj : Disjoint (p.1.walk.toConcreteCycle hc).support p.1.lsd.vertices :=
    (p.1.isGood_iff.mp p.2).elim fun _ hd ↦ hd
  let b := p.1.walk.toConcreteCycle hc
  let γ' := p.1.lsd.insert b hdisj
  have hγ' : γ' ∈ linearSubdigraphsOfLength V r := by
    rw [mem_linearSubdigraphsOfLength_iff, LinearSubdigraph.length_insert,
      cycleLength_toConcreteCycle, p.1.length_add]
  have hx : p.1.walk.vertices 0 ∈ γ'.vertices := by
    rw [LinearSubdigraph.vertices_insert, Finset.mem_union]
    exact Or.inl (vertices_zero_mem_support_toConcreteCycle p.1.walk hc)
  ⟨⟨γ', hγ'⟩, ⟨p.1.walk.vertices 0, hx⟩⟩

private noncomputable def vertexInLsdToGoodPair {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ}
    (q : Σ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r }, γ.1.vertices) :
    { p : WalkLsdPair V r // p.IsGood } :=
  let γ' := q.1.1
  let x := q.2.1
  have hx : x ∈ γ'.vertices := q.2.2
  let b := cycleAtVertex γ' x hx
  have hb_mem : b ∈ γ'.cycles := cycleAtVertex_mem γ' x hx
  have hx_b : x ∈ b.support := mem_support_cycleAtVertex γ' x hx
  let c := concreteCycleToClosedWalk b x hx_b
  let γ := γ'.erase b
  have hlen : cycleLength b + γ.length = r := by
    have hγ'_len : γ'.length = r := mem_linearSubdigraphsOfLength_iff.mp q.1.2
    have hins := congrArg LinearSubdigraph.length (LinearSubdigraph.insert_erase hb_mem)
    rw [LinearSubdigraph.length_insert] at hins
    rw [hins, hγ'_len]
  let p := WalkLsdPair.mk' (one_le_cycleLength b) c γ hlen
  have hp : p.IsGood := by
    refine ⟨concreteCycleToClosedWalk_isSimpleCycle b x hx_b, ?_⟩
    change Disjoint
      (c.toConcreteCycle (concreteCycleToClosedWalk_isSimpleCycle b x hx_b)).support
      γ.vertices
    rw [toConcreteCycle_concreteCycleToClosedWalk]
    exact LinearSubdigraph.disjoint_support_vertices_erase hb_mem
  ⟨p, hp⟩

private lemma goodPairToVertexInLsd_cycles {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : { p : WalkLsdPair V r // p.IsGood }) (hc : p.1.walk.IsSimpleCycle) :
    (goodPairToVertexInLsd p).1.1.cycles =
      Insert.insert (p.1.walk.toConcreteCycle hc) p.1.lsd.cycles := by
  let hdisj : Disjoint (p.1.walk.toConcreteCycle hc).support p.1.lsd.vertices :=
    (p.1.isGood_iff.mp p.2).elim fun _ hd ↦ hd
  exact LinearSubdigraph.cycles_insert hdisj

/-- Explicit bijection between GOOD pairs `(c, γ)` in `WalkLsdPair V r` and pointed linear
subdigraphs `(γ', x)` of length `r` (`x ∈ γ'.vertices`). -/
noncomputable def goodPairEquivVertexInLsd (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    { p : WalkLsdPair V r // p.IsGood } ≃
      Σ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r }, γ.1.vertices where
  toFun := goodPairToVertexInLsd
  invFun := vertexInLsdToGoodPair
  left_inv p := by
    refine Subtype.ext ?_
    let hc : p.1.walk.IsSimpleCycle := (p.1.isGood_iff.mp p.2).elim fun h _ ↦ h
    let hdisj : Disjoint (p.1.walk.toConcreteCycle hc).support p.1.lsd.vertices :=
      (p.1.isGood_iff.mp p.2).elim fun _ hd ↦ hd
    let b := p.1.walk.toConcreteCycle hc
    let q := goodPairToVertexInLsd p
    let γ' := q.1.1
    let x := q.2.1
    let hx := q.2.2
    let b' := cycleAtVertex γ' x hx
    have hb_in : b ∈ γ'.cycles := by
      change b ∈ (p.1.lsd.insert b hdisj).cycles
      rw [LinearSubdigraph.cycles_insert]
      exact Finset.mem_insert_self b _
    have hx_b : x ∈ b.support := vertices_zero_mem_support_toConcreteCycle p.1.walk hc
    have hb_eq : b' = b := (eq_cycleAtVertex γ' x hx hb_in hx_b).symm
    have hlsd : (vertexInLsdToGoodPair q).1.lsd = p.1.lsd := by
      change γ'.erase b' = p.1.lsd
      rw [hb_eq]
      refine LinearSubdigraph.ext ?_
      change ((p.1.lsd.insert b hdisj).erase b).cycles = p.1.lsd.cycles
      rw [LinearSubdigraph.cycles_erase, LinearSubdigraph.cycles_insert,
        Finset.erase_insert (LinearSubdigraph.notMem_cycles_of_disjoint hdisj)]
    have hlen : (vertexInLsdToGoodPair q).1.walkLen = p.1.walkLen := by
      change cycleLength b' = p.1.walkLen
      rw [hb_eq, cycleLength_toConcreteCycle]
    refine WalkLsdPair.ext hlen ?_ hlsd
    refine cast_closedWalk_ext hlen (vertexInLsdToGoodPair q).1.walk p.1.walk fun t ht ↦ ?_
    have ht' : t < cycleLength b' + 1 := by
      change t < (vertexInLsdToGoodPair q).1.walkLen + 1
      omega
    have h1 : (vertexInLsdToGoodPair q).1.walk.vertices ⟨t, hlen ▸ ht⟩ = (b'.toPerm ^ t) x :=
      concreteCycleToClosedWalk_vertices b' x (mem_support_cycleAtVertex γ' x hx) ⟨t, ht'⟩
    have h2 : (b'.toPerm ^ t) x = (b.toPerm ^ t) x := by rw [hb_eq]
    have h0 : p.1.walk.vertices 0 ∈ (p.1.walk.toConcreteCycle hc).support :=
      vertices_zero_mem_support_toConcreteCycle p.1.walk hc
    have hpt := congrArg (fun (z : ClosedWalk V p.1.walkLen) ↦ z.vertices ⟨t, ht⟩)
      (concreteCycleToClosedWalk_toConcreteCycle p.1.walk hc h0)
    rw [vertices_cast_closedWalk] at hpt
    have h3 : (b.toPerm ^ t) x = p.1.walk.vertices ⟨t, ht⟩ :=
      (concreteCycleToClosedWalk_vertices (p.1.walk.toConcreteCycle hc) (p.1.walk.vertices 0)
        h0 ⟨t, (cycleLength_toConcreteCycle p.1.walk hc).symm ▸ ht⟩).symm.trans hpt
    exact h1.trans (h2.trans h3)
  right_inv q := by
    rcases q with ⟨⟨γ', hγ'⟩, ⟨x, hx⟩⟩
    let b := cycleAtVertex γ' x hx
    have hb_mem : b ∈ γ'.cycles := cycleAtVertex_mem γ' x hx
    have hx_b : x ∈ b.support := mem_support_cycleAtVertex γ' x hx
    let p := vertexInLsdToGoodPair ⟨⟨γ', hγ'⟩, ⟨x, hx⟩⟩
    have hc : p.1.walk.IsSimpleCycle := concreteCycleToClosedWalk_isSimpleCycle b x hx_b
    have hb_eq : p.1.walk.toConcreteCycle hc = b :=
      toConcreteCycle_concreteCycleToClosedWalk b x hx_b
    refine sigma_lsd_vertex_ext ?_ ?_
    · refine LinearSubdigraph.ext ?_
      refine (goodPairToVertexInLsd_cycles p hc).trans ?_
      rw [hb_eq]
      change Insert.insert b (γ'.erase b).cycles = γ'.cycles
      rw [LinearSubdigraph.cycles_erase, Finset.insert_erase hb_mem]
    · change p.1.walk.vertices 0 = x
      change (concreteCycleToClosedWalk b x hx_b).vertices 0 = x
      rw [concreteCycleToClosedWalk_vertices, Fin.val_zero, pow_zero, Equiv.Perm.one_apply]

/-- The cycle set of the linear subdigraph image under `goodPairEquivVertexInLsd`. -/
theorem goodPairEquivVertexInLsd_apply_lsd_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (p : { p : WalkLsdPair V r // p.IsGood }) (hc : p.1.walk.IsSimpleCycle) :
    (goodPairEquivVertexInLsd V r p).1.1.cycles =
      Insert.insert (p.1.walk.toConcreteCycle hc) p.1.lsd.cycles :=
  goodPairToVertexInLsd_cycles p hc

/-- The marked vertex of the image under `goodPairEquivVertexInLsd` is the walk start vertex. -/
theorem goodPairEquivVertexInLsd_apply_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (p : { p : WalkLsdPair V r // p.IsGood }) :
    (goodPairEquivVertexInLsd V r p).2.1 = p.1.walk.vertices 0 := by
  dsimp only [goodPairEquivVertexInLsd, goodPairToVertexInLsd]
  rfl

/-- Each GOOD pair `p` carries the negative signed weight of its glued linear subdigraph. -/
theorem weight_goodPairEquivVertexInLsd {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) {r : ℕ} (p : { p : WalkLsdPair V r // p.IsGood }) :
    p.1.weight A =
      -((-1 : K) ^ (goodPairEquivVertexInLsd V r p).1.1.cycleCount *
        (goodPairEquivVertexInLsd V r p).1.1.weight A) := by
  let hc : p.1.walk.IsSimpleCycle := (p.1.isGood_iff.mp p.2).elim fun h _ ↦ h
  let hdisj : Disjoint (p.1.walk.toConcreteCycle hc).support p.1.lsd.vertices :=
    (p.1.isGood_iff.mp p.2).elim fun _ hd ↦ hd
  have hfst : (goodPairEquivVertexInLsd V r p).1.1 =
      p.1.lsd.insert (p.1.walk.toConcreteCycle hc) hdisj := rfl
  rw [hfst, LinearSubdigraph.cycleCount_insert hdisj, LinearSubdigraph.weight_insert A hdisj,
    cycleWeight_toConcreteCycle A p.1.walk hc, WalkLsdPair.weight_def, pow_succ]
  ring

/-- The sum of weights of all GOOD pairs in `WalkLsdPair V r` equals `-(r : K) * ℓ_r`. -/
theorem sum_goodPairs_eq {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : WalkLsdPair V r ↦ p.IsGood), p.weight A =
      -(r : K) * lsdSignedWeightSum A r := by
  classical
  let T : Finset (WalkLsdPair V r) := Finset.univ.filter (fun p : WalkLsdPair V r ↦ p.IsGood)
  have hsub :
      ∑ p ∈ T, p.weight A = ∑ p : { p : WalkLsdPair V r // p.IsGood }, p.1.weight A := by
    rw [← Finset.sum_coe_sort T (fun p ↦ p.weight A)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun p ↦ ?_) _ _ fun _ ↦ rfl
    simp [T]
  have heq :
      ∑ p : { p : WalkLsdPair V r // p.IsGood }, p.1.weight A =
        ∑ q : Σ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r },
            γ.1.vertices,
          -((-1 : K) ^ q.1.1.cycleCount * q.1.1.weight A) :=
    Fintype.sum_equiv (goodPairEquivVertexInLsd V r) _ _ fun p ↦
      weight_goodPairEquivVertexInLsd A p
  rw [hsub, heq, Fintype.sum_sigma]
  have hcard :
      ∑ γ : { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V r },
          ∑ _x : γ.1.vertices, -((-1 : K) ^ γ.1.cycleCount * γ.1.weight A) =
        ∑ γ : linearSubdigraphsOfLength V r,
          (r : K) * -((-1 : K) ^ γ.1.cycleCount * γ.1.weight A) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hlen : #γ.1.vertices = r := by
      rw [← LinearSubdigraph.length_def]
      exact mem_linearSubdigraphsOfLength_iff.mp γ.2
    rw [hlen]
  rw [hcard, Finset.sum_coe_sort (linearSubdigraphsOfLength V r)
    (fun γ ↦ (r : K) * -((-1 : K) ^ γ.cycleCount * γ.weight A)), lsdSignedWeightSum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  ring

/-! ### Master Combinatorial Recurrence and Theorem 2.2 -/

/-- Master combinatorial recurrence: the convolution sum over `m ∈ [1, r]` of `c_m * ℓ_{r - m}`
plus `r * ℓ_r` vanishes identically. -/
theorem sum_walkLsdPair_weight_add_mul_lsd {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) (r : ℕ) :
    ∑ m ∈ Finset.Ico 1 (r + 1), closedWalkWeightSum A m * lsdSignedWeightSum A (r - m) +
      (r : K) * lsdSignedWeightSum A r = 0 := by
  have hpart :
      ∑ p : WalkLsdPair V r, p.weight A =
        ∑ p ∈ Finset.univ.filter (fun p : WalkLsdPair V r ↦ p.IsGood), p.weight A +
          ∑ p ∈ Finset.univ.filter (fun p : WalkLsdPair V r ↦ p.IsBad), p.weight A :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : WalkLsdPair V r ↦ p.IsGood)
      (fun p ↦ p.weight A)).symm
  rw [← sum_walkLsdPair_weight A r, hpart, sum_goodPairs_eq A r, sum_badPairs_eq_zero A r]
  ring

private lemma sum_Ico_closedWalk_mul_lsd_eq_range {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) (r : ℕ) :
    ∑ m ∈ Finset.Ico 1 (r + 1), closedWalkWeightSum A m * lsdSignedWeightSum A (r - m) =
      ∑ k ∈ Finset.range r, closedWalkWeightSum A (r - k) * lsdSignedWeightSum A k := by
  refine Finset.sum_bij (fun m _ ↦ r - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun m hm ↦ ?_)
  · obtain ⟨hm1, hmr⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_range.mpr (by omega)
  · obtain ⟨hm11, hm1r⟩ := Finset.mem_Ico.mp hm₁
    obtain ⟨hm21, hm2r⟩ := Finset.mem_Ico.mp hm₂
    omega
  · have hkr : k < r := Finset.mem_range.mp hk
    exact ⟨r - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨hm1, hmr⟩ := Finset.mem_Ico.mp hm
    have hsub : r - (r - m) = m := by omega
    rw [hsub]

/-- **Combinatorial Trace Cayley-Hamilton Theorem (case `r > n`)**: for `Fintype.card V < r`,
`c_r + ∑_{k=1}^{n} c_{r-k} ℓ_k = 0`. -/
theorem combinatorial_trace_cayley_hamilton_gt {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) {r : ℕ} (hr : Fintype.card V < r) :
    closedWalkWeightSum A r +
      ∑ k ∈ Finset.Icc 1 (Fintype.card V),
        closedWalkWeightSum A (r - k) * lsdSignedWeightSum A k = 0 := by
  have hmaster := sum_walkLsdPair_weight_add_mul_lsd A r
  rw [lsdSignedWeightSum_eq_zero_of_card_lt A hr, mul_zero, add_zero,
    sum_Ico_closedWalk_mul_lsd_eq_range] at hmaster
  have htrunc :
      ∑ k ∈ Finset.range (Fintype.card V + 1),
          closedWalkWeightSum A (r - k) * lsdSignedWeightSum A k =
        ∑ k ∈ Finset.range r, closedWalkWeightSum A (r - k) * lsdSignedWeightSum A k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hr)) fun k hk hknot ↦ ?_
    rw [Finset.mem_range] at hk hknot
    rw [lsdSignedWeightSum_eq_zero_of_card_lt A (by omega), mul_zero]
  have hico : Finset.Ico (Nat.succ 0) (Fintype.card V).succ = Finset.Icc 1 (Fintype.card V) := by
    ext k
    simp
  rw [← htrunc, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (Fintype.card V)), Nat.sub_zero,
    lsdSignedWeightSum_zero, mul_one, hico] at hmaster
  exact hmaster

/-- **Combinatorial Trace Cayley-Hamilton Theorem (case `1 ≤ r`, covering `1 ≤ r ≤ n`)**:
`c_r + ∑_{k=1}^{r-1} c_{r-k} ℓ_k + r ℓ_r = 0`. Note that this combinatorial form holds for all
`1 ≤ r` without needing `r ≤ Fintype.card V`, since `ℓ_k = 0` for `k > Fintype.card V`. -/
theorem combinatorial_trace_cayley_hamilton_le {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) {r : ℕ} (hr1 : 1 ≤ r) :
    closedWalkWeightSum A r +
      ∑ k ∈ Finset.Ico 1 r, closedWalkWeightSum A (r - k) * lsdSignedWeightSum A k +
      (r : K) * lsdSignedWeightSum A r = 0 := by
  have hmaster := sum_walkLsdPair_weight_add_mul_lsd A r
  rw [sum_Ico_closedWalk_mul_lsd_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hr1, Nat.sub_zero, lsdSignedWeightSum_zero, mul_one] at hmaster
  exact hmaster

/-! ### Trace Cayley-Hamilton Theorem and Sharp `n - 1` Erratum -/

/-- **Trace Cayley-Hamilton Theorem (case `r > n`)**: for `Fintype.card V < r`,
`Tr(A^r) + ∑_{k=1}^{n} Tr(A^{r-k}) d_k = 0`. -/
theorem trace_cayley_hamilton_gt {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) {r : ℕ} (hr : Fintype.card V < r) :
    (A ^ r).trace +
      ∑ k ∈ Finset.Icc 1 (Fintype.card V),
        (A ^ (r - k)).trace * A.charpoly.coeff (Fintype.card V - k) = 0 := by
  have hcomb := combinatorial_trace_cayley_hamilton_gt A hr
  rw [← trace_pow_eq_closedWalkWeightSum A r] at hcomb
  refine Eq.trans ?_ hcomb
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ Fintype.card V := (Finset.mem_Icc.mp hk).2
  rw [trace_pow_eq_closedWalkWeightSum A (r - k),
    coeff_charpoly_sub_eq_lsdSignedWeightSum A hkn]

/-- **Trace Cayley-Hamilton Theorem (sharp repair for `1 ≤ r ≤ n`)**:
`Tr(A^r) + ∑_{k=1}^{r-1} Tr(A^{r-k}) d_k + r d_r = 0`.
The paper literally writes the upper summation bound `n - 1` in place of `r - 1`, which fails
even for `n = 3, A = 1, r = 2` (see `literal_trace_cayley_hamilton_le_counterexample_three_two`).
-/
theorem trace_cayley_hamilton_le {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    (A ^ r).trace +
      ∑ k ∈ Finset.Ico 1 r,
        (A ^ (r - k)).trace * A.charpoly.coeff (Fintype.card V - k) +
      (r : K) * A.charpoly.coeff (Fintype.card V - r) = 0 := by
  have hcomb := combinatorial_trace_cayley_hamilton_le A hr1
  rw [← trace_pow_eq_closedWalkWeightSum A r,
    ← coeff_charpoly_sub_eq_lsdSignedWeightSum A hrn] at hcomb
  refine Eq.trans ?_ hcomb
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ Fintype.card V := le_trans (le_of_lt (Finset.mem_Ico.mp hk).2) hrn
  rw [trace_pow_eq_closedWalkWeightSum A (r - k),
    coeff_charpoly_sub_eq_lsdSignedWeightSum A hkn]

/-- Counterexample for `n = 3`, `A = 1`, `r = 2` to the literal `n - 1` upper summation bound of
the `1 ≤ r ≤ n` trace Cayley-Hamilton identity: all exponents `2 - k` (`k ∈ {1, 2}`) are
nonnegative and `A` is invertible (`IsUnit A.det`), yet the literal expression evaluates to
`9 ≠ 0`. -/
theorem literal_trace_cayley_hamilton_le_counterexample_three_two :
    let A : Matrix (Fin 3) (Fin 3) ℤ := 1
    IsUnit A.det ∧
      1 ≤ 2 ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (∀ k ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1), k ≤ 2) ∧
      ((A ^ 2).trace +
        ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
          (A ^ (2 - k)).trace * A.charpoly.coeff (Fintype.card (Fin 3) - k) +
        (2 : ℤ) * A.charpoly.coeff (Fintype.card (Fin 3) - 2) = 9) ∧
      ((A ^ 2).trace +
        ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
          (A ^ (2 - k)).trace * A.charpoly.coeff (Fintype.card (Fin 3) - k) +
        (2 : ℤ) * A.charpoly.coeff (Fintype.card (Fin 3) - 2) ≠ 0) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℤ := 1
  have hdet : IsUnit A.det := by
    simp [A]
  have hk_le : ∀ k ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1), k ≤ 2 := by
    intro k hk
    rw [Fintype.card_fin, Finset.mem_Icc] at hk
    omega
  have hchar : A.charpoly = (Polynomial.X - 1) ^ 3 := by
    simpa [A, Fintype.card_fin] using (Matrix.charpoly_one (n := Fin 3) (R := ℤ))
  have hc2 : A.charpoly.coeff 2 = -3 := by
    rw [hchar]
    have hexp : (Polynomial.X - 1 : Polynomial ℤ) ^ 3 =
        Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1 := by ring
    rw [hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hc1 : A.charpoly.coeff 1 = 3 := by
    rw [hchar]
    have hexp : (Polynomial.X - 1 : Polynomial ℤ) ^ 3 =
        Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1 := by ring
    rw [hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have htr : ∀ m : ℕ, (A ^ m).trace = 3 := fun m ↦ by
    simp [A, Matrix.trace]
  have heval :
      (A ^ 2).trace +
        ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
          (A ^ (2 - k)).trace * A.charpoly.coeff (Fintype.card (Fin 3) - k) +
        (2 : ℤ) * A.charpoly.coeff (Fintype.card (Fin 3) - 2) = 9 := by
    have hsum :
        ∑ k ∈ Finset.Icc 1 2, (A ^ (2 - k)).trace * A.charpoly.coeff (3 - k) =
          (A ^ 1).trace * A.charpoly.coeff 2 + (A ^ 0).trace * A.charpoly.coeff 1 := by
      rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
        Finset.sum_pair (by decide)]
    rw [Fintype.card_fin]
    change (A ^ 2).trace +
        ∑ k ∈ Finset.Icc 1 2, (A ^ (2 - k)).trace * A.charpoly.coeff (3 - k) +
        (2 : ℤ) * A.charpoly.coeff 1 = 9
    rw [hsum, htr 2, htr 1, htr 0, hc2, hc1]
    norm_num
  refine ⟨hdet, by decide, by decide, hk_le, heval, ?_⟩
  rw [heval]
  decide

/-- Refutation of the universal literal `n - 1` upper summation bound for the `1 ≤ r ≤ n` trace
Cayley-Hamilton identity, even when restricted to `2 ≤ n`, invertible matrices `A`, `1 ≤ r ≤ n`,
and pairs `(n, r)` for which all summation exponents `r - k` (`1 ≤ k ≤ n - 1`) are nonnegative.
-/
theorem not_literal_trace_cayley_hamilton_le :
    ¬ (∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℤ), IsUnit A.det →
      ∀ (r : ℕ), 1 ≤ r → r ≤ n → (∀ k ∈ Finset.Icc 1 (n - 1), k ≤ r) →
        (A ^ r).trace +
          ∑ k ∈ Finset.Icc 1 (n - 1), (A ^ (r - k)).trace * A.charpoly.coeff (n - k) +
          (r : ℤ) * A.charpoly.coeff (n - r) = 0) := by
  intro h
  obtain ⟨hdet, h12, h23, hk_le, _, hne⟩ :=
    literal_trace_cayley_hamilton_le_counterexample_three_two
  rw [Fintype.card_fin] at h23 hk_le hne
  exact hne (h 3 (by decide) 1 hdet 2 h12 h23 hk_le)

/-- Non-vacuity check on the non-diagonal invertible `3 × 3` integer matrix
`Matrix.of ![![2, 1, 0], ![1, 1, 1], ![0, 1, 1]]`: verifies `A 0 1 ≠ 0`, `IsUnit A.det`
(`A.det = -1`), the sharp `1 ≤ r ≤ n` trace identity at `r = 2`, and the `r > n` trace identity
at `r = 4`. -/
theorem trace_cayley_hamilton_nonvacuity :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 0], ![1, 1, 1], ![0, 1, 1]]
    A 0 1 ≠ 0 ∧
      IsUnit A.det ∧
      ((A ^ 2).trace +
        ∑ k ∈ Finset.Ico 1 2,
          (A ^ (2 - k)).trace * A.charpoly.coeff (Fintype.card (Fin 3) - k) +
        (2 : ℤ) * A.charpoly.coeff (Fintype.card (Fin 3) - 2) = 0) ∧
      ((A ^ 4).trace +
        ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3)),
          (A ^ (4 - k)).trace * A.charpoly.coeff (Fintype.card (Fin 3) - k) = 0) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 0], ![1, 1, 1], ![0, 1, 1]]
  have hdet_eq : A.det = -1 := by
    rw [Matrix.det_fin_three]
    decide
  have hdet : IsUnit A.det := by
    rw [hdet_eq]
    exact isUnit_one.neg
  refine ⟨by decide, hdet, trace_cayley_hamilton_le A (by decide) (by decide),
    trace_cayley_hamilton_gt A (by decide)⟩

end Papers.arxiv_2511_06689
