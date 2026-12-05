module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.NeighborTime
public import PaperLib.Combinatorics.SimpleGraph.HammingSubcube

/-!
# Foundations for 2-Neighbor Bootstrap Percolation on the q-ary Hypercube

This module collects paper-specific definitions and shared API for the formalization of
Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube* (`arXiv:2503.00990`),
built directly on `SimpleGraph.uniformHammingGraph`, `SimpleGraph.HammingSubcube`, and
`SimpleGraph.maxNeighborPercolationTime`:

1. **Internally spanned subcubes** (`IsInternallySpanned`), including invariance under
   hypercube symmetries, closure under merging subcubes at distance at most `2`, and
   time bounds inside `Q_{c.dim, q}`.
2. **Monotonicity of maximum percolation time** in the dimension (`M_q(n) ≤ M_q(n + 1)`).
3. **Canonical coordinate-block subcubes and weighted nonzero counts** (`weight`,
   `weightSuffix`, `weightPrefix`, `weightTwoBlock`, `weightPrefixSuffix`,
   `weightTwoBlockSuffix`) used in the infection-spread bounds.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 210--340;
Section 3, lines 345--385).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section InternallySpanned

/-- A subcube `c` of `Q_{n, q}` is *internally spanned* by `A` if `A ∩ c` spans all of `c`
under `2`-neighbor bootstrap percolation (`main.tex:326`). -/
def IsInternallySpanned {n q : ℕ} (A : Finset (Fin n → Fin q))
    (c : HammingSubcube (Fin n) (Fin q)) : Prop :=
  (uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ c.vertFinset) = c.vertFinset

/-- Definitional expansion of `IsInternallySpanned`. -/
theorem isInternallySpanned_def {n q : ℕ} (A : Finset (Fin n → Fin q))
    (c : HammingSubcube (Fin n) (Fin q)) :
    IsInternallySpanned A c =
      ((uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ c.vertFinset) =
        c.vertFinset) := by rfl

/-- Logical characterization of `IsInternallySpanned`. -/
theorem isInternallySpanned_iff {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {c : HammingSubcube (Fin n) (Fin q)} :
    IsInternallySpanned A c ↔
      (uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ c.vertFinset) = c.vertFinset :=
  Iff.rfl

/-- `IsInternallySpanned` holds iff `c.vertFinset` is contained in the closure of `A ∩ c`. -/
theorem isInternallySpanned_iff_subset {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {c : HammingSubcube (Fin n) (Fin q)} :
    IsInternallySpanned A c ↔
      c.vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapClosure 2 (A ∩ c.vertFinset) := by
  refine ⟨fun h ↦ h.symm.subset, fun hsub ↦ Finset.Subset.antisymm ?_ hsub⟩
  refine neighborBootstrapClosure_subset_of_isNeighborClosed Finset.inter_subset_right ?_
  rw [isNeighborClosed_iff]
  exact HammingSubcube.neighborBootstrapStep_two_vertFinset c

/-- The top subcube `⊤` is internally spanned by `A` iff `A` is `2`-neighbor percolating on
`Q_{n, q}`. -/
@[simp]
theorem isInternallySpanned_top_iff {n q : ℕ} {A : Finset (Fin n → Fin q)} :
    IsInternallySpanned A ⊤ ↔ (uniformHammingGraph n q).IsNeighborPercolating 2 A := by
  rw [isInternallySpanned_iff, HammingSubcube.vertFinset_top, Finset.inter_univ,
    isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ]

/-- Every singleton vertex subcube `vertex x` is internally spanned by `A` iff `x ∈ A`. -/
@[simp]
theorem isInternallySpanned_vertex_iff {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {x : Fin n → Fin q} :
    IsInternallySpanned A (HammingSubcube.vertex x) ↔ x ∈ A := by
  have hvert : (HammingSubcube.vertex x).vertFinset = {x} := by
    ext y; simp [HammingSubcube.verts_vertex]
  rw [isInternallySpanned_iff, hvert]
  by_cases hx : x ∈ A
  · have hinter : A ∩ ({x} : Finset (Fin n → Fin q)) = {x} := by ext y; simp [hx]
    rw [hinter]
    refine iff_of_true ?_ hx
    refine neighborBootstrapClosure_eq_of_isNeighborClosed (isNeighborClosed_iff.mpr ?_)
    rw [uniformHammingGraph_eq_hammingGraph, ← hvert]
    exact HammingSubcube.neighborBootstrapStep_two_vertFinset (HammingSubcube.vertex x)
  · have hinter : A ∩ ({x} : Finset (Fin n → Fin q)) = ∅ := by ext y; simp [hx]
    rw [hinter]
    refine iff_of_false (fun h ↦ ?_) hx
    have hclosed : (uniformHammingGraph n q).IsNeighborClosed 2 ∅ :=
      isNeighborClosed_empty_of_pos (by decide)
    rw [neighborBootstrapClosure_eq_of_isNeighborClosed hclosed] at h
    have : x ∈ (∅ : Finset (Fin n → Fin q)) := h ▸ Finset.mem_singleton_self x
    simp at this

/-- An internally spanned subcube over a nonempty alphabet contains at least one vertex of `A`. -/
theorem IsInternallySpanned.nonempty_inter {n q : ℕ} [NeZero q] {A : Finset (Fin n → Fin q)}
    {c : HammingSubcube (Fin n) (Fin q)} (hc : IsInternallySpanned A c) :
    (A ∩ c.vertFinset).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [isInternallySpanned_iff, hemp, neighborBootstrapClosure_eq_of_isNeighborClosed
    (isNeighborClosed_empty_of_pos (by decide))] at hc
  obtain ⟨x, hx⟩ := c.verts_nonempty
  have : x ∈ (∅ : Finset (Fin n → Fin q)) := by
    rw [hc]; exact HammingSubcube.mem_vertFinset_iff.mpr hx
  simp at this

/-- Graph-congruence invariance of `IsInternallySpanned`. -/
theorem IsInternallySpanned.congr {n q : ℕ} {A : Finset (Fin n → Fin q)}
    {c : HammingSubcube (Fin n) (Fin q)} (hc : IsInternallySpanned A c)
    (eι : Fin n ≃ Fin n) (eα : Fin q ≃ Fin q) :
    IsInternallySpanned (A.map (hammingGraphCongr eι eα).toEquiv.toEmbedding)
      (HammingSubcube.congr eι eα c) := by
  classical
  let φ := hammingGraphCongr eι eα
  have hvert : (HammingSubcube.congr eι eα c).vertFinset =
      c.vertFinset.map φ.toEquiv.toEmbedding := by
    ext y
    simp only [HammingSubcube.mem_vertFinset_iff, Finset.mem_map, RelIso.coe_fn_toEquiv,
      Function.Embedding.coeFn_mk]
    rw [HammingSubcube.verts_congr]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
  have hinter : A.map φ.toEquiv.toEmbedding ∩ (HammingSubcube.congr eι eα c).vertFinset =
      (A ∩ c.vertFinset).map φ.toEquiv.toEmbedding := by
    rw [hvert]
    ext y
    simp only [Finset.mem_inter, Finset.mem_map]
    constructor
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx⟩⟩
      have heq : x₂ = x₁ := φ.toEquiv.injective hx
      exact ⟨x₁, ⟨hx₁, heq ▸ hx₂⟩, rfl⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
  rw [isInternallySpanned_iff, hinter, hvert, uniformHammingGraph_eq_hammingGraph,
    ← Iso.map_neighborBootstrapClosure φ]
  exact congrArg (Finset.map φ.toEquiv.toEmbedding) hc

/-- An induced graph isomorphism from `Q_{c.dim, q}` onto the vertices of a subcube `c`. -/
noncomputable def subcubeIso {n q : ℕ} (c : HammingSubcube (Fin n) (Fin q)) :
    uniformHammingGraph c.dim q ↪g uniformHammingGraph n q := by
  classical
  have hcard : Fintype.card c.freeFinset = c.dim := by
    rw [Fintype.card_coe, c.dim_eq_card_freeFinset]
  let eι : Fin c.dim ≃ c.freeFinset := (Fintype.equivFinOfCardEq hcard).symm
  let φ := hammingGraphCongr eι (Equiv.refl (Fin q))
  exact c.vertEmbedding.comp φ.toRelEmbedding

/-- The range of `subcubeIso c` is the vertex set `c.verts`. -/
@[simp]
theorem range_subcubeIso {n q : ℕ} (c : HammingSubcube (Fin n) (Fin q)) :
    Set.range (subcubeIso c) = c.verts := by
  classical
  have hcard : Fintype.card c.freeFinset = c.dim := by
    rw [Fintype.card_coe, c.dim_eq_card_freeFinset]
  let eι : Fin c.dim ≃ c.freeFinset := (Fintype.equivFinOfCardEq hcard).symm
  let φ := hammingGraphCongr eι (Equiv.refl (Fin q))
  change Set.range (c.vertEmbedding ∘ φ) = c.verts
  rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, HammingSubcube.range_vertEmbedding]

/-- The `Finset` image of `Finset.univ` under `subcubeIso c` equals `c.vertFinset`. -/
@[simp]
theorem map_univ_subcubeIso {n q : ℕ} (c : HammingSubcube (Fin n) (Fin q)) :
    Finset.univ.map (subcubeIso c).toEmbedding = c.vertFinset := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    HammingSubcube.mem_vertFinset_iff]
  change x ∈ Set.range (subcubeIso c) ↔ x ∈ c.verts
  rw [range_subcubeIso]

/-- An internally spanned subcube `c` of dimension `k` becomes fully infected within
`M_q(k)` steps of `2`-neighbor bootstrap percolation on `Q_{n, q}`. -/
theorem IsInternallySpanned.vertFinset_subset_neighborBootstrapSet {n q : ℕ}
    {A : Finset (Fin n → Fin q)} {c : HammingSubcube (Fin n) (Fin q)}
    (hc : IsInternallySpanned A c) :
    c.vertFinset ⊆ (uniformHammingGraph n q).neighborBootstrapSet 2 A
      ((uniformHammingGraph c.dim q).maxNeighborPercolationTime 2) := by
  classical
  let f := subcubeIso c
  have hC : (uniformHammingGraph n q).IsNeighborClosed 2 (Finset.univ.map f.toEmbedding) := by
    rw [map_univ_subcubeIso, isNeighborClosed_iff]
    exact HammingSubcube.neighborBootstrapStep_two_vertFinset c
  have hmap : ∃ S : Finset (Fin c.dim → Fin q),
      S.map f.toEmbedding = A ∩ c.vertFinset := by
    refine ⟨Finset.univ.filter (fun u ↦ f u ∈ A), ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Finset.mem_inter, HammingSubcube.mem_vertFinset_iff]
    constructor
    · rintro ⟨u, huA, rfl⟩
      refine ⟨huA, ?_⟩
      change f u ∈ c.verts
      rw [← range_subcubeIso c]
      exact Set.mem_range_self u
    · rintro ⟨hxA, hxc⟩
      have hrange : x ∈ Set.range f := by rwa [range_subcubeIso]
      obtain ⟨u, rfl⟩ := hrange
      exact ⟨u, hxA, rfl⟩
  obtain ⟨S, hS⟩ := hmap
  have hperc : (uniformHammingGraph c.dim q).IsNeighborPercolating 2 S := by
    rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ]
    have hcl : (uniformHammingGraph n q).neighborBootstrapClosure 2 (S.map f.toEmbedding) =
        c.vertFinset := by
      rw [hS]
      exact hc
    rw [Embedding.map_neighborBootstrapClosure_of_isNeighborClosed f hC,
      ← map_univ_subcubeIso c, Finset.map_inj] at hcl
    exact hcl
  have htime := neighborBootstrapTime_le_maxNeighborPercolationTime hperc
  have hfull := neighborBootstrapSet_eq_univ_of_le htime
    (neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hperc)
  intro x hx
  have hxmap : x ∈ (Finset.univ : Finset (Fin c.dim → Fin q)).map f.toEmbedding := by
    rwa [map_univ_subcubeIso]
  rw [← hfull, ← Embedding.map_neighborBootstrapSet_of_isNeighborClosed f hC, hS] at hxmap
  exact neighborBootstrapSet_mono_set 2 Finset.inter_subset_left _ hxmap

end InternallySpanned

section Monotonicity

private def liftVert {n q : ℕ} (x : Fin n → Fin q) (a : Fin q) : Fin (n + 1) → Fin q :=
  fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else a

private def projVert {n q : ℕ} (y : Fin (n + 1) → Fin q) : Fin n → Fin q :=
  fun i ↦ y i.castSucc

private lemma liftVert_castSucc {n q : ℕ} (x : Fin n → Fin q) (a : Fin q) (i : Fin n) :
    liftVert x a i.castSucc = x i := by
  simp [liftVert, i.isLt]

private lemma liftVert_last {n q : ℕ} (x : Fin n → Fin q) (a : Fin q) :
    liftVert x a (Fin.last n) = a := by
  simp [liftVert]

private lemma proj_liftVert {n q : ℕ} (x : Fin n → Fin q) (a : Fin q) :
    projVert (liftVert x a) = x := by
  funext i; exact liftVert_castSucc x a i

private def liftFinset {n q : ℕ} (S : Finset (Fin n → Fin q)) : Finset (Fin (n + 1) → Fin q) :=
  Finset.univ.filter fun y ↦ projVert y ∈ S

private lemma mem_liftFinset {n q : ℕ} {S : Finset (Fin n → Fin q)} {y : Fin (n + 1) → Fin q} :
    y ∈ liftFinset S ↔ projVert y ∈ S := by
  simp [liftFinset]

private lemma adj_lift_iff {n q : ℕ} (y z : Fin (n + 1) → Fin q) (hy : projVert y ≠ projVert z) :
    (uniformHammingGraph (n + 1) q).Adj y z ↔
      y (Fin.last n) = z (Fin.last n) ∧
        (uniformHammingGraph n q).Adj (projVert y) (projVert z) := by
  rw [uniformHammingGraph_adj, uniformHammingGraph_adj]
  constructor
  · rintro ⟨i, hne, heq⟩
    by_cases hi : i.1 < n
    · refine ⟨heq (Fin.last n) (Fin.ne_of_val_ne (by simp; omega)), ⟨i.1, hi⟩, hne, ?_⟩
      intro j hj
      exact heq j.castSucc fun h ↦ hj (Fin.ext (show j.1 = i.1 from congrArg Fin.val h))
    · have hilast : i = Fin.last n := Fin.ext (by simp; omega)
      subst hilast
      exfalso; apply hy; funext j
      exact heq j.castSucc (Fin.castSucc_lt_last j).ne
  · rintro ⟨hlast, i0, hne, heq⟩
    refine ⟨i0.castSucc, hne, fun j hj ↦ ?_⟩
    by_cases hjn : j.1 < n
    · have hne' : (⟨j.1, hjn⟩ : Fin n) ≠ i0 :=
        fun h ↦ hj (Fin.ext (show j.1 = i0.1 from congrArg Fin.val h))
      exact heq ⟨j.1, hjn⟩ hne'
    · have hjlast : j = Fin.last n := Fin.ext (by simp; omega)
      subst hjlast; exact hlast

private lemma liftFinset_neighborBootstrapStep {n q : ℕ} (r : ℕ)
    (S : Finset (Fin n → Fin q)) :
    (uniformHammingGraph (n + 1) q).neighborBootstrapStep r (liftFinset S) =
      liftFinset ((uniformHammingGraph n q).neighborBootstrapStep r S) := by
  classical
  ext y
  rw [mem_neighborBootstrapStep, mem_liftFinset, mem_liftFinset, mem_neighborBootstrapStep]
  by_cases hy : projVert y ∈ S
  · simp [hy]
  · refine or_congr Iff.rfl ?_
    have hcard : #{z ∈ liftFinset S | (uniformHammingGraph (n + 1) q).Adj y z} =
        #{w ∈ S | (uniformHammingGraph n q).Adj (projVert y) w} := by
      refine Finset.card_bij (fun z _ ↦ projVert z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
        (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, mem_liftFinset] at hz ⊢
        have hne : projVert y ≠ projVert z := fun heq ↦ hy (heq ▸ hz.1)
        exact ⟨hz.1, ((adj_lift_iff y z hne).mp hz.2).2⟩
      · simp only [Finset.mem_filter, mem_liftFinset] at hz₁ hz₂
        have hne₁ : projVert y ≠ projVert z₁ := fun heq ↦ hy (heq ▸ hz₁.1)
        have hne₂ : projVert y ≠ projVert z₂ := fun heq ↦ hy (heq ▸ hz₂.1)
        have hl₁ := ((adj_lift_iff y z₁ hne₁).mp hz₁.2).1
        have hl₂ := ((adj_lift_iff y z₂ hne₂).mp hz₂.2).1
        funext j
        by_cases hjn : j.1 < n
        · exact congrFun h ⟨j.1, hjn⟩
        · have hjlast : j = Fin.last n := Fin.ext (by simp; omega)
          subst hjlast
          exact hl₁.symm.trans hl₂
      · simp only [Finset.mem_filter] at hw ⊢
        refine ⟨liftVert w (y (Fin.last n)), ⟨?_, ?_⟩, proj_liftVert w _⟩
        · simp [mem_liftFinset, proj_liftVert, hw.1]
        · have hne : projVert y ≠ w := fun heq ↦ hy (heq ▸ hw.1)
          rw [adj_lift_iff y (liftVert w (y (Fin.last n))) (by simpa [proj_liftVert] using hne)]
          exact ⟨(liftVert_last w _).symm, by simpa [proj_liftVert] using hw.2⟩
    rw [hcard]

private lemma liftFinset_neighborBootstrapSet {n q : ℕ} (r : ℕ)
    (S : Finset (Fin n → Fin q)) (t : ℕ) :
    (uniformHammingGraph (n + 1) q).neighborBootstrapSet r (liftFinset S) t =
      liftFinset ((uniformHammingGraph n q).neighborBootstrapSet r S t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_succ, ih,
      liftFinset_neighborBootstrapStep]

private lemma liftFinset_injective {n q : ℕ} [NeZero q] :
    Function.Injective (liftFinset (n := n) (q := q)) := by
  intro S T h
  ext x
  have hx := congrArg (fun U ↦ liftVert x 0 ∈ U) h
  simpa [mem_liftFinset, proj_liftVert] using hx

/-- Monotonicity of maximum percolation time in the dimension (`main.tex:345`):
for every `n, q : ℕ`, `M_q(n) ≤ M_q(n + 1)`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_mono (n q : ℕ) :
    (uniformHammingGraph n q).maxNeighborPercolationTime 2 ≤
      (uniformHammingGraph (n + 1) q).maxNeighborPercolationTime 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (Fin 0 → Fin 0) := inferInstance
      have h0 : (uniformHammingGraph 0 0).maxNeighborPercolationTime 2 = 0 := by
        rw [← Nat.le_zero, maxNeighborPercolationTime_le_iff]
        intro S ⟨t, ht⟩
        have huniv : S = Finset.univ := by
          ext x; refine iff_of_true (by
            have : S.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hcl : (uniformHammingGraph 0 0).IsNeighborClosed 2 ∅ :=
                isNeighborClosed_empty_of_pos (by decide)
              rw [hemp, neighborBootstrapSet_eq_of_isNeighborClosed hcl] at ht
              have hmem : (Fin.elim0 : Fin 0 → Fin 0) ∈ (∅ : Finset (Fin 0 → Fin 0)) :=
                ht ▸ Finset.mem_univ _
              simp at hmem
            obtain ⟨y, hy⟩ := this
            rwa [Subsingleton.elim x y]) (Finset.mem_univ x)
        rw [huniv, neighborBootstrapTime_univ]
      rw [h0]
      exact Nat.zero_le _
    · have : IsEmpty (Fin n → Fin 0) := ⟨fun f ↦ (f ⟨0, hn⟩).elim0⟩
      simp
  · have : NeZero q := ⟨hq.ne'⟩
    rw [le_maxNeighborPercolationTime_iff]
    obtain ⟨A, hA_perc, hA_time⟩ :=
      exists_isNeighborPercolating_neighborBootstrapTime_eq (G := uniformHammingGraph n q) 2
    have hA'_univ : liftFinset (Finset.univ : Finset (Fin n → Fin q)) = Finset.univ := by
      ext y; simp [mem_liftFinset]
    have hA'_perc :
        (uniformHammingGraph (n + 1) q).IsNeighborPercolating 2 (liftFinset A) := by
      obtain ⟨t, ht⟩ := hA_perc
      refine ⟨t, ?_⟩
      rw [liftFinset_neighborBootstrapSet, ht, hA'_univ]
    have hA'_time :
        (uniformHammingGraph (n + 1) q).neighborBootstrapTime 2 (liftFinset A) =
          (uniformHammingGraph n q).neighborBootstrapTime 2 A := by
      refine le_antisymm ?_ ?_
      · refine neighborBootstrapTime_le_of_step_eq ?_
        rw [liftFinset_neighborBootstrapSet, liftFinset_neighborBootstrapStep,
          neighborBootstrapStep_neighborBootstrapTime]
      · refine neighborBootstrapTime_le_of_step_eq ?_
        apply liftFinset_injective
        rw [← liftFinset_neighborBootstrapStep, ← liftFinset_neighborBootstrapSet,
          neighborBootstrapStep_neighborBootstrapTime]
    exact ⟨liftFinset A, hA'_perc, by rw [hA'_time, hA_time]⟩

/-- Monotonicity of maximum percolation time for any `m ≤ n`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_mono_of_le {m n : ℕ} (hmn : m ≤ n)
    (q : ℕ) :
    (uniformHammingGraph m q).maxNeighborPercolationTime 2 ≤
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (maxNeighborPercolationTime_uniformHammingGraph_mono _ q)

end Monotonicity

section Weights

/-- Number of nonzero coordinates of `x : Fin n → Fin q` (`\|x\|`, `main.tex:371`). -/
def weight {n q : ℕ} [NeZero q] (x : Fin n → Fin q) : ℕ :=
  #{i : Fin n | x i ≠ 0}

/-- Definitional expansion of `weight`. -/
theorem weight_def {n q : ℕ} [NeZero q] (x : Fin n → Fin q) :
    weight x = #{i : Fin n | x i ≠ 0} := by rfl

/-- `weight x ≤ n`. -/
theorem weight_le {n q : ℕ} [NeZero q] (x : Fin n → Fin q) : weight x ≤ n := by
  simpa [weight_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)

/-- Updating a zero coordinate to a nonzero value increases `weight` by `1`. -/
theorem weight_update_of_eq_zero {n q : ℕ} [NeZero q] {x : Fin n → Fin q} {i : Fin n}
    (hx : x i = 0) {a : Fin q} (ha : a ≠ 0) :
    weight (Function.update x i a) = weight x + 1 := by
  have hfilt : (Finset.univ.filter fun j ↦ Function.update x i a j ≠ 0) =
      insert i (Finset.univ.filter fun j ↦ x j ≠ 0) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [hj]
  have hnot : i ∉ Finset.univ.filter fun j ↦ x j ≠ 0 := by simp [hx]
  rw [weight_def, hfilt, Finset.card_insert_of_notMem hnot, weight_def]

/-- Updating a nonzero coordinate to `0` decreases `weight` by `1`. -/
theorem weight_update_zero {n q : ℕ} [NeZero q] {x : Fin n → Fin q} {i : Fin n}
    (hx : x i ≠ 0) :
    weight (Function.update x i 0) + 1 = weight x := by
  have hfilt : (Finset.univ.filter fun j ↦ Function.update x i 0 j ≠ 0) =
      (Finset.univ.filter fun j ↦ x j ≠ 0).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hi : i ∈ Finset.univ.filter fun j ↦ x j ≠ 0 := by simp [hx]
  rw [weight_def, hfilt, Finset.card_erase_add_one hi, weight_def]

/-- Weight on the first `n - d` coordinates when the last `d` coordinates equal `a`
(`\|x\|^{a_1,\dots,a_d}`, `main.tex:372`). -/
def weightSuffix {n d q : ℕ} [NeZero q] (hd : d ≤ n) (a : Fin d → Fin q)
    (x : Fin n → Fin q) : ℕ :=
  if ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j then
    #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
  else 0

/-- Definitional expansion of `weightSuffix`. -/
theorem weightSuffix_def {n d q : ℕ} [NeZero q] (hd : d ≤ n) (a : Fin d → Fin q)
    (x : Fin n → Fin q) :
    weightSuffix hd a x =
      if ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j then
        #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
      else 0 := by rfl

/-- `weightSuffix` is positive iff the suffix matches `a` and some prefix coordinate is
nonzero. -/
theorem weightSuffix_pos_iff {n d q : ℕ} [NeZero q] {hd : d ≤ n} {a : Fin d → Fin q}
    {x : Fin n → Fin q} :
    0 < weightSuffix hd a x ↔
      (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) ∧
        ∃ i : Fin n, i.1 < n - d ∧ x i ≠ 0 := by
  rw [weightSuffix_def]
  split_ifs with h
  · simp [Finset.card_pos, Finset.Nonempty, h]
  · simp [h]

/-- Weight when at least one of the first `n₁` coordinates is nonzero (`\|x\|_{n₁}`,
`main.tex:376`). -/
def weightPrefix {n q : ℕ} [NeZero q] (n₁ : ℕ) (x : Fin n → Fin q) : ℕ :=
  if ∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0 then weight x else 0

/-- Definitional expansion of `weightPrefix`. -/
theorem weightPrefix_def {n q : ℕ} [NeZero q] (n₁ : ℕ) (x : Fin n → Fin q) :
    weightPrefix n₁ x = if ∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0 then weight x else 0 := by rfl

/-- Weight when both blocks `[0, n₁)` and `[n₁, n₁ + n₂)` contain a nonzero coordinate
(`\|x\|_{n₁, n₂}`, `main.tex:380`). -/
def weightTwoBlock {n q : ℕ} [NeZero q] (n₁ n₂ : ℕ) (x : Fin n → Fin q) : ℕ :=
  if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
      (∃ i : Fin n, n₁ ≤ i.1 ∧ i.1 < n₁ + n₂ ∧ x i ≠ 0) then
    weight x
  else 0

/-- Definitional expansion of `weightTwoBlock`. -/
theorem weightTwoBlock_def {n q : ℕ} [NeZero q] (n₁ n₂ : ℕ) (x : Fin n → Fin q) :
    weightTwoBlock n₁ n₂ x =
      if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
          (∃ i : Fin n, n₁ ≤ i.1 ∧ i.1 < n₁ + n₂ ∧ x i ≠ 0) then
        weight x
      else 0 := by rfl

/-- Weight on the first `n - d` coordinates when `[0, n₁)` has a nonzero coordinate and the last
`d` coordinates equal `a` (`\|x\|_{n₁}^{a_1,\dots,a_d}`, `main.tex:374`). -/
def weightPrefixSuffix {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ : ℕ) (a : Fin d → Fin q)
    (x : Fin n → Fin q) : ℕ :=
  if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
      (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) then
    #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
  else 0

/-- Definitional expansion of `weightPrefixSuffix`. -/
theorem weightPrefixSuffix_def {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ : ℕ)
    (a : Fin d → Fin q) (x : Fin n → Fin q) :
    weightPrefixSuffix hd n₁ a x =
      if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
          (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) then
        #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
      else 0 := by rfl

/-- Full two-block and suffix weight (`\|x\|_{n₁, n₂}^{a_1,\dots,a_d}`, `main.tex:357`). -/
def weightTwoBlockSuffix {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ n₂ : ℕ) (a : Fin d → Fin q)
    (x : Fin n → Fin q) : ℕ :=
  if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
      (∃ i : Fin n, n₁ ≤ i.1 ∧ i.1 < n₁ + n₂ ∧ x i ≠ 0) ∧
      (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) then
    #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
  else 0

/-- Definitional expansion of `weightTwoBlockSuffix`. -/
theorem weightTwoBlockSuffix_def {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ n₂ : ℕ)
    (a : Fin d → Fin q) (x : Fin n → Fin q) :
    weightTwoBlockSuffix hd n₁ n₂ a x =
      if (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
          (∃ i : Fin n, n₁ ≤ i.1 ∧ i.1 < n₁ + n₂ ∧ x i ≠ 0) ∧
          (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) then
        #{i : Fin n | i.1 < n - d ∧ x i ≠ 0}
      else 0 := by rfl

/-- Upper bound `weightSuffix hd a x ≤ n - d`. -/
theorem weightSuffix_le {n d q : ℕ} [NeZero q] (hd : d ≤ n) (a : Fin d → Fin q)
    (x : Fin n → Fin q) :
    weightSuffix hd a x ≤ n - d := by
  rw [weightSuffix_def]
  split_ifs
  · have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < n - d ∧ x i ≠ 0) ⊆
        Finset.univ.filter fun i : Fin n ↦ i.1 < n - d := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
    have hcard : #{i : Fin n | i.1 < n - d} = #(Finset.range (n - d)) := by
      refine Finset.card_bij (fun i _ ↦ (i.1 : ℕ)) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
      · simp only [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
    exact (Finset.card_le_card hsub).trans (hcard.trans (Finset.card_range _)).le
  · exact Nat.zero_le _

/-- Upper bound `weightPrefixSuffix hd n₁ a x ≤ n - d`. -/
theorem weightPrefixSuffix_le {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ : ℕ)
    (a : Fin d → Fin q) (x : Fin n → Fin q) :
    weightPrefixSuffix hd n₁ a x ≤ n - d := by
  rw [weightPrefixSuffix_def]
  split_ifs with h
  · have hs := weightSuffix_le hd a x
    rw [weightSuffix_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h.2 hn)] at hs
    exact hs
  · exact Nat.zero_le _

/-- When `n₁ ≤ n - d`, `weightPrefixSuffix` is positive iff `[0, n₁)` has a nonzero coordinate and
the suffix equals `a`. -/
theorem weightPrefixSuffix_pos_iff {n d q : ℕ} [NeZero q] {hd : d ≤ n} {n₁ : ℕ} (hn₁ : n₁ ≤ n - d)
    {a : Fin d → Fin q} {x : Fin n → Fin q} :
    0 < weightPrefixSuffix hd n₁ a x ↔
      (∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) ∧
        (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) := by
  rw [weightPrefixSuffix_def]
  split_ifs with h
  · refine iff_of_true ?_ h
    obtain ⟨i, hi₁, hxi⟩ := h.1
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hxi⟩⟩
  · simp [h]

end Weights

section CanonicalSubcubes

/-- Subcube `[*]^k [0]^l` on `Fin (k + l) → Fin q`. -/
def prefixStarCube (k l q : ℕ) [NeZero q] : HammingSubcube (Fin (k + l)) (Fin q) :=
  ⟨fun i ↦ if i.1 < k then none else some 0⟩

/-- Coordinatewise evaluation of `prefixStarCube`. -/
@[simp, grind =]
theorem prefixStarCube_apply (k l q : ℕ) [NeZero q] (i : Fin (k + l)) :
    prefixStarCube k l q i = if i.1 < k then none else some 0 := by rfl

/-- Subcube `[0]^k [*]^l` on `Fin (k + l) → Fin q`. -/
def suffixStarCube (k l q : ℕ) [NeZero q] : HammingSubcube (Fin (k + l)) (Fin q) :=
  ⟨fun i ↦ if i.1 < k then some 0 else none⟩

/-- Coordinatewise evaluation of `suffixStarCube`. -/
@[simp, grind =]
theorem suffixStarCube_apply (k l q : ℕ) [NeZero q] (i : Fin (k + l)) :
    suffixStarCube k l q i = if i.1 < k then some 0 else none := by rfl

/-- Subcube `[0]^k [*]^l a` on `Fin (k + l + 1) → Fin q`. -/
def middleStarCubeOne (k l q : ℕ) [NeZero q] (a : Fin q) :
    HammingSubcube (Fin (k + l + 1)) (Fin q) :=
  ⟨fun i ↦ if i.1 < k then some 0 else if i.1 < k + l then none else some a⟩

/-- Coordinatewise evaluation of `middleStarCubeOne`. -/
@[simp, grind =]
theorem middleStarCubeOne_apply (k l q : ℕ) [NeZero q] (a : Fin q) (i : Fin (k + l + 1)) :
    middleStarCubeOne k l q a i =
      if i.1 < k then some 0 else if i.1 < k + l then none else some a := by rfl

/-- Subcube `[0]^k [*]^l a b` on `Fin (k + l + 2) → Fin q`. -/
def middleStarCubeTwo (k l q : ℕ) [NeZero q] (a b : Fin q) :
    HammingSubcube (Fin (k + l + 2)) (Fin q) :=
  ⟨fun i ↦
    if i.1 < k then some 0
    else if i.1 < k + l then none
    else if i.1 = k + l then some a
    else some b⟩

/-- Coordinatewise evaluation of `middleStarCubeTwo`. -/
@[simp, grind =]
theorem middleStarCubeTwo_apply (k l q : ℕ) [NeZero q] (a b : Fin q) (i : Fin (k + l + 2)) :
    middleStarCubeTwo k l q a b i =
      if i.1 < k then some 0
      else if i.1 < k + l then none
      else if i.1 = k + l then some a
      else some b := by rfl

/-- Membership in `prefixStarCube k l q`. -/
theorem mem_verts_prefixStarCube {k l q : ℕ} [NeZero q] {x : Fin (k + l) → Fin q} :
    x ∈ (prefixStarCube k l q).verts ↔ ∀ i : Fin (k + l), k ≤ i.1 → x i = 0 := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro h i hi; exact h i 0 (by simp [prefixStarCube_apply, Nat.not_lt_of_ge hi])
  · intro h i a ha
    rw [prefixStarCube_apply] at ha
    split_ifs at ha with hlt
    cases ha; exact h i (Nat.le_of_not_lt hlt)

/-- Membership in `suffixStarCube k l q`. -/
theorem mem_verts_suffixStarCube {k l q : ℕ} [NeZero q] {x : Fin (k + l) → Fin q} :
    x ∈ (suffixStarCube k l q).verts ↔ ∀ i : Fin (k + l), i.1 < k → x i = 0 := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro h i hi; exact h i 0 (by simp [suffixStarCube_apply, hi])
  · intro h i a ha
    rw [suffixStarCube_apply] at ha
    split_ifs at ha with hlt
    cases ha; exact h i hlt

/-- Membership in `middleStarCubeOne k l q a`. -/
theorem mem_verts_middleStarCubeOne {k l q : ℕ} [NeZero q] {a : Fin q}
    {x : Fin (k + l + 1) → Fin q} :
    x ∈ (middleStarCubeOne k l q a).verts ↔
      (∀ i : Fin (k + l + 1), i.1 < k → x i = 0) ∧ x (Fin.last (k + l)) = a := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ h i 0 (by simp [middleStarCubeOne_apply, hi]), ?_⟩
    exact h (Fin.last (k + l)) a (by
      simp [middleStarCubeOne_apply, Nat.not_lt.mpr (Nat.le_add_right k l)])
  · rintro ⟨hpre, hlast⟩ i b hb
    rw [middleStarCubeOne_apply] at hb
    split_ifs at hb with hik hikl
    · cases hb; exact hpre i hik
    · cases hb
      have hi_eq : i = Fin.last (k + l) := Fin.ext (by simp; omega)
      subst hi_eq; exact hlast

/-- Membership in `middleStarCubeTwo k l q a b`. -/
theorem mem_verts_middleStarCubeTwo {k l q : ℕ} [NeZero q] {a b : Fin q}
    {x : Fin (k + l + 2) → Fin q} :
    x ∈ (middleStarCubeTwo k l q a b).verts ↔
      (∀ i : Fin (k + l + 2), i.1 < k → x i = 0) ∧
        x ⟨k + l, by omega⟩ = a ∧ x ⟨k + l + 1, by omega⟩ = b := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ h i 0 (by simp [middleStarCubeTwo_apply, hi]), ?_, ?_⟩
    · exact h ⟨k + l, by omega⟩ a (by
        rw [middleStarCubeTwo_apply]
        split_ifs <;> first | rfl | (dsimp at *; omega))
    · exact h ⟨k + l + 1, by omega⟩ b (by
        rw [middleStarCubeTwo_apply]
        split_ifs <;> first | rfl | (dsimp at *; omega))
  · rintro ⟨hpre, ha, hb⟩ i c hc
    rw [middleStarCubeTwo_apply] at hc
    split_ifs at hc with hik hikl hieq
    · cases hc; exact hpre i hik
    · cases hc
      have hi_eq : i = ⟨k + l, by omega⟩ := Fin.ext hieq
      rw [hi_eq]; exact ha
    · cases hc
      have hi_eq : i = ⟨k + l + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact hb

end CanonicalSubcubes

end

end Papers.arxiv_2503_00990
