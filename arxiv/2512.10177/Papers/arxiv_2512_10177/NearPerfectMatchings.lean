module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Papers.arxiv_2512_10177.MatchingGraphs

/-!
# Joining Near-Perfect Matchings at Uniquely Unmatched Vertices

This module formalizes the uniquely unmatched vertex predicate (`IsUniquelyUnmatched`), the
one-point union theorem for near-perfect matching graphs (`matchingGraphOnePointUnionIso`,
Proposition `prop:near-perfect-matchings`), and preservation of `IsUniquelyUnmatched` under
one-point unions (`isUniquelyUnmatched_onePointUnionPair_inl` and
`isUniquelyUnmatched_onePointUnionPair_inr`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal `Sym2` and Matching Helpers -/

private theorem sym2_map_mem_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (v : V) (e : Sym2 V) : f v ∈ e.map f ↔ v ∈ e := by
  induction e using Sym2.ind with | _ x y => simp [hf.eq_iff]

private theorem mem_verts_matching_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M : Matching G k) (v : V) : v ∈ M.1.verts ↔ ∃ e ∈ M.1.edgeSet, v ∈ e := by
  rw [M.2.1.verts_eq_biUnion_edgeSet, Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, exists_prop]

private theorem mem_verts_matching_congr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ) (M : Matching G₁ k) (v : V₁) :
    e v ∈ (Matching.congr e k M).1.verts ↔ v ∈ M.1.verts := by
  rw [mem_verts_matching_iff, mem_verts_matching_iff, Matching.edgeSet_congr]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hm⟩ ↦ ⟨f, hf, (sym2_map_mem_iff e.injective v f).mp hm⟩,
    fun ⟨f, hf, hm⟩ ↦ ⟨f.map e, ⟨f, hf, rfl⟩, (sym2_map_mem_iff e.injective v f).mpr hm⟩⟩

private lemma matching_edge_unique_of_mem {W : Type*} {G : SimpleGraph W} {k : ℕ}
    (M : Matching G k) {v : W} {e₁ e₂ : Sym2 W}
    (h₁ : e₁ ∈ M.1.edgeSet) (hv₁ : v ∈ e₁) (h₂ : e₂ ∈ M.1.edgeSet) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
  induction e₂ using Sym2.ind with | _ x₂ y₂ =>
  have ha₁ : M.1.Adj x₁ y₁ := Subgraph.mem_edgeSet.mp h₁
  have ha₂ : M.1.Adj x₂ y₂ := Subgraph.mem_edgeSet.mp h₂
  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
  · rw [M.2.1.eq_of_adj_left ha₁ ha₂]
  · rw [Sym2.eq_swap, M.2.1.eq_of_adj_left ha₁ ha₂.symm]
  · rw [Sym2.eq_swap, M.2.1.eq_of_adj_left ha₁.symm ha₂]
  · rw [M.2.1.eq_of_adj_right ha₁ ha₂]

private def matchingCast {W : Type*} {G : SimpleGraph W} {k k' : ℕ} (hk : k = k')
    (M : Matching G k) : Matching G k' :=
  ⟨M.1, M.2.1, hk ▸ M.2.2⟩

private lemma matchingAdjAt_matchingCast_iff {W : Type*} {G : SimpleGraph W} {k k' : ℕ}
    (hk : k = k') (v : W) (M₁ M₂ : Matching G k) :
    MatchingAdjAt G k' v (matchingCast hk M₁) (matchingCast hk M₂) ↔ MatchingAdjAt G k v M₁ M₂ := by
  subst hk; rfl

/-! ### Uniquely Unmatched Vertices -/

/-- A vertex `v` of a finite graph `H` on an odd number of vertices is *uniquely unmatched* if
there exists a unique near-perfect matching of `H` (of size `(|V(H)| - 1) / 2`) leaving `v`
unmatched. -/
def IsUniquelyUnmatched {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) : Prop :=
  Odd (Fintype.card V) ∧ ∃! M : Matching H ((Fintype.card V - 1) / 2), v ∉ M.1.verts

/-- Unfolded propositional equality for `IsUniquelyUnmatched`. -/
theorem isUniquelyUnmatched_def {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    IsUniquelyUnmatched H v =
      (Odd (Fintype.card V) ∧ ∃! M : Matching H ((Fintype.card V - 1) / 2), v ∉ M.1.verts) := by
  rfl

/-- Characterization of `IsUniquelyUnmatched`. -/
@[simp, grind =]
theorem isUniquelyUnmatched_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V} :
    IsUniquelyUnmatched H v ↔
      Odd (Fintype.card V) ∧ ∃! M : Matching H ((Fintype.card V - 1) / 2), v ∉ M.1.verts :=
  Iff.rfl

/-- A graph with a uniquely unmatched vertex has odd vertex cardinality. -/
theorem IsUniquelyUnmatched.odd {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V}
    (hv : IsUniquelyUnmatched H v) : Odd (Fintype.card V) := hv.1

/-- The unique near-perfect matching of `H` leaving a uniquely unmatched vertex `v` unmatched. -/
noncomputable def uniqueUnmatchedMatching {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V}
    (hv : IsUniquelyUnmatched H v) : Matching H ((Fintype.card V - 1) / 2) :=
  hv.2.choose

/-- A uniquely unmatched vertex `v` does not lie in the vertex set of its unique near-perfect
matching. -/
@[simp]
theorem notMem_verts_uniqueUnmatchedMatching {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V}
    (hv : IsUniquelyUnmatched H v) : v ∉ (uniqueUnmatchedMatching hv).1.verts :=
  hv.2.choose_spec.1

/-- Any near-perfect matching leaving `v` unmatched coincides with `uniqueUnmatchedMatching`. -/
theorem eq_uniqueUnmatchedMatching_of_notMem_verts {V : Type*} [Fintype V] {H : SimpleGraph V}
    {v : V} (hv : IsUniquelyUnmatched H v) {M : Matching H ((Fintype.card V - 1) / 2)}
    (hM : v ∉ M.1.verts) : M = uniqueUnmatchedMatching hv :=
  hv.2.choose_spec.2 M hM

/-- The unique near-perfect matching of `H` leaving `v` unmatched, cast to size `k` given
`Fintype.card V = 2 * k + 1`. -/
noncomputable def uniqueUnmatchedMatchingOfCard {V : Type*} [Fintype V] {H : SimpleGraph V}
    {v : V} {k : ℕ} (hn : Fintype.card V = 2 * k + 1) (hv : IsUniquelyUnmatched H v) :
    Matching H k :=
  ⟨(uniqueUnmatchedMatching hv).1, (uniqueUnmatchedMatching hv).2.1, by
    have hk : k = (Fintype.card V - 1) / 2 := by omega
    rw [hk]; exact (uniqueUnmatchedMatching hv).2.2⟩

/-- A uniquely unmatched vertex `v` is not covered by `uniqueUnmatchedMatchingOfCard`. -/
@[simp]
theorem notMem_verts_uniqueUnmatchedMatchingOfCard {V : Type*} [Fintype V] {H : SimpleGraph V}
    {v : V} {k : ℕ} (hn : Fintype.card V = 2 * k + 1) (hv : IsUniquelyUnmatched H v) :
    v ∉ (uniqueUnmatchedMatchingOfCard hn hv).1.verts :=
  hv.2.choose_spec.1

/-- Uniqueness of the near-perfect matching of size `k` leaving `v` unmatched when
`Fintype.card V = 2 * k + 1`. -/
theorem eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts {V : Type*} [Fintype V]
    {H : SimpleGraph V} {v : V} {k : ℕ} (hn : Fintype.card V = 2 * k + 1)
    (hv : IsUniquelyUnmatched H v) {M : Matching H k} (hM : v ∉ M.1.verts) :
    M = uniqueUnmatchedMatchingOfCard hn hv := by
  have hk : (Fintype.card V - 1) / 2 = k := by omega
  let M' : Matching H ((Fintype.card V - 1) / 2) := ⟨M.1, M.2.1, hk ▸ M.2.2⟩
  exact Matching.ext_edgeSet (congrArg (fun N ↦ N.1.edgeSet)
    (eq_uniqueUnmatchedMatching_of_notMem_verts hv (M := M') hM))

/-- Invariance of `IsUniquelyUnmatched` under graph isomorphism. -/
theorem isUniquelyUnmatched_congr_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) (v : V₁) :
    IsUniquelyUnmatched H₂ (e v) ↔ IsUniquelyUnmatched H₁ v := by
  rw [isUniquelyUnmatched_iff, isUniquelyUnmatched_iff, Fintype.card_congr e.toEquiv.symm]
  refine and_congr_right fun _ ↦ ?_
  let k := (Fintype.card V₁ - 1) / 2
  let eqv := Matching.congr e k
  refine ⟨fun ⟨N, hN, hu⟩ ↦ ⟨eqv.symm N, fun hm ↦ hN ?_, fun M hM ↦ ?_⟩,
      fun ⟨M, hM, hu⟩ ↦ ⟨eqv M, fun hm ↦ hM ((mem_verts_matching_congr_iff e k M v).mp hm),
        fun N hN ↦ ?_⟩⟩
  · have hm' := (mem_verts_matching_congr_iff e k (eqv.symm N) v).mpr hm
    simpa only [eqv, Equiv.apply_symm_apply] using hm'
  · have hM' : e v ∉ (eqv M).1.verts := fun hm ↦
      hM ((mem_verts_matching_congr_iff e k M v).mp hm)
    exact (eqv.symm_apply_eq.mpr (hu (eqv M) hM').symm).symm
  · have hN' : v ∉ (eqv.symm N).1.verts := fun hm ↦ hN (by
      simpa only [eqv, Equiv.apply_symm_apply] using
        (mem_verts_matching_congr_iff e k (eqv.symm N) v).mpr hm)
    exact (eqv.eq_symm_apply.mp (hu (eqv.symm N) hN').symm).symm

/-! ### Joining Near-Perfect Matchings (`prop:near-perfect-matchings`) -/

section NearPerfectUnion

variable {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}

private lemma card_gluingVertex_onePointUnionPair [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hn₂ : Fintype.card V₂ = 2 * k₂ + 1)
    [Fintype (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂))] :
    Fintype.card (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂)) = 2 * (k₁ + k₂) + 1 := by
  classical
  have hs : Fintype.card {x : V₁ // x ∈ ({v₁} : Set V₁)} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨v₁, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  have hadd := card_gluingVertex_add (onePointUnionPairIso H₁ H₂ v₁ v₂)
  rw [hs, hn₁, hn₂] at hadd; omega

private lemma sym2_map_inr_notMem_range_inl {v₁ : V₁} {v₂ : V₂} {f : Sym2 V₂}
    (hf : f ∈ H₂.edgeSet) :
    f.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)) ∉
      Set.range (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂))) := by
  induction f using Sym2.ind with | _ b₁ b₂ =>
  rintro ⟨e, he⟩
  obtain ⟨a₁, _, ha₁⟩ := Sym2.mem_map.mp (by rw [he]; exact Sym2.mem_mk_left _ _)
  obtain ⟨a₂, _, ha₂⟩ := Sym2.mem_map.mp (by rw [he]; exact Sym2.mem_mk_right _ _)
  rw [gluingInl_onePointUnionPair_eq_gluingInr_iff] at ha₁ ha₂
  exact (H₂.mem_edgeSet.mp hf).ne (ha₁.2.trans ha₂.2.symm)

private lemma sym2_map_inl_notMem_range_inr {v₁ : V₁} {v₂ : V₂} {f : Sym2 V₁}
    (hf : f ∈ H₁.edgeSet) :
    f.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) ∉
      Set.range (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂))) := by
  induction f using Sym2.ind with | _ a₁ a₂ =>
  rintro ⟨e, he⟩
  obtain ⟨b₁, _, hb₁⟩ := Sym2.mem_map.mp (by rw [he]; exact Sym2.mem_mk_left _ _)
  obtain ⟨b₂, _, hb₂⟩ := Sym2.mem_map.mp (by rw [he]; exact Sym2.mem_mk_right _ _)
  rw [eq_comm, gluingInl_onePointUnionPair_eq_gluingInr_iff] at hb₁ hb₂
  exact (H₁.mem_edgeSet.mp hf).ne (hb₁.1.trans hb₂.1.symm)

private lemma disjoint_sym2_map_inl_inr {v₁ : V₁} {v₂ : V₂} {E₁ : Set (Sym2 V₁)}
    {E₂ : Set (Sym2 V₂)} (hE₂ : E₂ ⊆ H₂.edgeSet) :
    Disjoint (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' E₁)
      (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' E₂) := by
  rw [Set.disjoint_left]; rintro _ ⟨f₁, _, rfl⟩ ⟨f₂, hf₂, he⟩
  exact sym2_map_inr_notMem_range_inl (hE₂ hf₂) ⟨f₁, he.symm⟩

private lemma union_sym2_map_inl_inter {v₁ : V₁} {v₂ : V₂} (S₁ : Set (Sym2 V₁))
    {S₂ : Set (Sym2 V₂)} (hS₂ : S₂ ⊆ H₂.edgeSet) :
    (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' S₁ ∪
        Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' S₂) ∩
      Set.range (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂))) =
      Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' S₁ := by
  ext e; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_range]
  refine ⟨fun ⟨hL, ⟨f, hf⟩⟩ ↦ hL.elim id fun ⟨g, hg, hge⟩ ↦ False.elim
      (sym2_map_inr_notMem_range_inl (hS₂ hg) ⟨f, hf.trans hge.symm⟩),
    fun ⟨f, hf, hfe⟩ ↦ ⟨Or.inl ⟨f, hf, hfe⟩, f, hfe⟩⟩

private lemma pullback_matching_disjoint {W₁ W₂ : Type*} {G₂ : SimpleGraph W₂}
    {f : W₁ → W₂} (hf : Function.Injective f) {k : ℕ} (M : Matching G₂ k) :
    ∀ ⦃v : W₁⦄ ⦃e₁ e₂ : Sym2 W₁⦄, e₁ ∈ Sym2.map f ⁻¹' M.1.edgeSet → v ∈ e₁ →
      e₂ ∈ Sym2.map f ⁻¹' M.1.edgeSet → v ∈ e₂ → e₁ = e₂ :=
  fun _ _ _ h₁ hv₁ h₂ hv₂ ↦ Sym2.map.injective hf (matching_edge_unique_of_mem M
    h₁ ((sym2_map_mem_iff hf _ _).mpr hv₁) h₂ ((sym2_map_mem_iff hf _ _).mpr hv₂))

private def glueMatching (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} (A : Matching H₁ k₁)
    (B : Matching H₂ k₂) (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts) :
    Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) :=
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  let E := (Sym2.map (gluingInl φ) '' A.1.edgeSet) ∪ (Sym2.map (gluingInr φ) '' B.1.edgeSet)
  Matching.ofEdgeSet E
    (fun e he ↦ by
      rcases he with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · induction f using Sym2.ind with | _ a₁ a₂ =>
        exact (glue_adj_inl_inl φ a₁ a₂).mpr (A.1.adj_sub (Subgraph.mem_edgeSet.mp hf))
      · induction g using Sym2.ind with | _ b₁ b₂ =>
        exact (glue_adj_inr_inr φ b₁ b₂).mpr (B.1.adj_sub (Subgraph.mem_edgeSet.mp hg)))
    (fun u _ _ he₁ hu₁ he₂ hu₂ ↦ by
      rcases he₁ with ⟨f₁, hf₁, rfl⟩ | ⟨g₁, hg₁, rfl⟩ <;>
        rcases he₂ with ⟨f₂, hf₂, rfl⟩ | ⟨g₂, hg₂, rfl⟩
      · obtain ⟨a, ha₁, rfl⟩ := Sym2.mem_map.mp hu₁
        exact congrArg (Sym2.map (gluingInl φ)) (matching_edge_unique_of_mem A hf₁ ha₁ hf₂
          ((sym2_map_mem_iff (gluingInl_injective φ) a f₂).mp hu₂))
      · obtain ⟨a, ha, hau⟩ := Sym2.mem_map.mp hu₁
        obtain ⟨b, hb, hbu⟩ := Sym2.mem_map.mp hu₂
        have hab := (gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp
          (hau.trans hbu.symm)
        exact False.elim (hdisj.elim (fun h1 ↦ h1 (hab.1 ▸ A.1.mem_verts_of_mem_edge hf₁ ha))
          fun h2 ↦ h2 (hab.2 ▸ B.1.mem_verts_of_mem_edge hg₂ hb))
      · obtain ⟨b, hb, hbu⟩ := Sym2.mem_map.mp hu₁
        obtain ⟨a, ha, hau⟩ := Sym2.mem_map.mp hu₂
        have hab := (gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp
          (hau.trans hbu.symm)
        exact False.elim (hdisj.elim (fun h1 ↦ h1 (hab.1 ▸ A.1.mem_verts_of_mem_edge hf₂ ha))
          fun h2 ↦ h2 (hab.2 ▸ B.1.mem_verts_of_mem_edge hg₁ hb))
      · obtain ⟨b, hb₁, rfl⟩ := Sym2.mem_map.mp hu₁
        exact congrArg (Sym2.map (gluingInr φ)) (matching_edge_unique_of_mem B hg₁ hb₁ hg₂
          ((sym2_map_mem_iff (gluingInr_injective φ) b g₂).mp hu₂)))
    (by
      rw [Set.encard_union_eq (disjoint_sym2_map_inl_inr B.1.edgeSet_subset),
        (Sym2.map.injective (gluingInl_injective φ)).encard_image,
        (Sym2.map.injective (gluingInr_injective φ)).encard_image, Nat.cast_add]
      exact add_le_add A.2.2 B.2.2)

private lemma edgeSet_glueMatching (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} (A : Matching H₁ k₁)
    (B : Matching H₂ k₂) (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts) :
    (glueMatching v₁ v₂ A B hdisj).1.edgeSet =
      (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' A.1.edgeSet) ∪
        (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' B.1.edgeSet) :=
  Matching.edgeSet_ofEdgeSet _ _ _ _

private lemma matching_congr_comm_glueMatching (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    (A : Matching H₁ k₁) (B : Matching H₂ k₂) (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts) :
    Matching.congr (onePointUnionPairComm H₁ H₂ v₁ v₂) (k₁ + k₂)
        (glueMatching v₁ v₂ A B hdisj) =
      matchingCast (Nat.add_comm k₂ k₁) (glueMatching v₂ v₁ B A hdisj.symm) := by
  apply Matching.ext_edgeSet
  change (Matching.congr (onePointUnionPairComm H₁ H₂ v₁ v₂) (k₁ + k₂)
      (glueMatching v₁ v₂ A B hdisj)).1.edgeSet = (glueMatching v₂ v₁ B A hdisj.symm).1.edgeSet
  rw [Matching.edgeSet_congr, edgeSet_glueMatching, edgeSet_glueMatching, Set.image_union,
    Set.union_comm, Set.image_image, Set.image_image]
  congr 1 <;> ext e <;> simp only [Set.mem_image, Sym2.map_map] <;>
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rfl

private lemma glueMatching_edgeSet_inter_inl (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    (A : Matching H₁ k₁) (B : Matching H₂ k₂) (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts) :
    (glueMatching v₁ v₂ A B hdisj).1.edgeSet ∩
        Set.range (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂))) =
      Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' A.1.edgeSet := by
  rw [edgeSet_glueMatching]; exact union_sym2_map_inl_inter A.1.edgeSet B.1.edgeSet_subset

private lemma glueMatching_edgeSet_inter_inr (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    (A : Matching H₁ k₁) (B : Matching H₂ k₂) (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts) :
    (glueMatching v₁ v₂ A B hdisj).1.edgeSet ∩
        Set.range (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂))) =
      Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)) '' B.1.edgeSet := by
  rw [edgeSet_glueMatching]
  ext e; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_range]
  refine ⟨fun ⟨h1, ⟨g, hg⟩⟩ ↦ h1.elim (fun ⟨f, hf, hfe⟩ ↦ False.elim
      (sym2_map_inl_notMem_range_inr (A.1.edgeSet_subset hf) ⟨g, hg.trans hfe.symm⟩)) id,
    fun ⟨g, hg, hge⟩ ↦ ⟨Or.inr ⟨g, hg, hge⟩, g, hge⟩⟩

private lemma mem_verts_glueMatching_inl_iff {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    {A : Matching H₁ k₁} {B : Matching H₂ k₂} (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts)
    (hB : v₂ ∉ B.1.verts) (a : V₁) :
    gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) a ∈ (glueMatching v₁ v₂ A B hdisj).1.verts ↔
      a ∈ A.1.verts := by
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  rw [mem_verts_matching_iff, mem_verts_matching_iff, edgeSet_glueMatching]
  refine ⟨?_, fun ⟨f, hf, ha⟩ ↦ ⟨f.map (gluingInl φ), Or.inl ⟨f, hf, rfl⟩,
    (sym2_map_mem_iff (gluingInl_injective φ) a f).mpr ha⟩⟩
  rintro ⟨_, ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩, ha⟩
  · exact ⟨f, hf, (sym2_map_mem_iff (gluingInl_injective φ) a f).mp ha⟩
  · obtain ⟨b, hb, hba⟩ := Sym2.mem_map.mp ha
    obtain ⟨_, rfl⟩ := (gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp hba.symm
    exact False.elim (hB (B.1.mem_verts_of_mem_edge hg hb))

private lemma mem_verts_glueMatching_inr_iff {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    {A : Matching H₁ k₁} {B : Matching H₂ k₂} (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts)
    (hA : v₁ ∉ A.1.verts) (b : V₂) :
    gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂) b ∈ (glueMatching v₁ v₂ A B hdisj).1.verts ↔
      b ∈ B.1.verts := by
  rw [← mem_verts_matching_congr_iff (onePointUnionPairComm H₁ H₂ v₁ v₂) (k₁ + k₂),
    matching_congr_comm_glueMatching, onePointUnionPairComm_inr]
  exact mem_verts_glueMatching_inl_iff hdisj.symm hA b

private lemma mem_verts_glueMatching_inl_of_ne_iff {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    {A : Matching H₁ k₁} {B : Matching H₂ k₂} (hdisj : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts)
    {a : V₁} (ha : a ≠ v₁) :
    gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) a ∈ (glueMatching v₁ v₂ A B hdisj).1.verts ↔
      a ∈ A.1.verts := by
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  rw [mem_verts_matching_iff, mem_verts_matching_iff, edgeSet_glueMatching]
  refine ⟨?_, fun ⟨f, hf, hm⟩ ↦ ⟨f.map (gluingInl φ), Or.inl ⟨f, hf, rfl⟩,
    (sym2_map_mem_iff (gluingInl_injective φ) a f).mpr hm⟩⟩
  rintro ⟨_, ⟨f, hf, rfl⟩ | ⟨_, _, rfl⟩, hm⟩
  · exact ⟨f, hf, (sym2_map_mem_iff (gluingInl_injective φ) a f).mp hm⟩
  · obtain ⟨b, _, hba⟩ := Sym2.mem_map.mp hm
    exact False.elim (ha ((gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp
      hba.symm).1)

private lemma glueMatching_left_inj (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} {B : Matching H₂ k₂}
    (hB : v₂ ∉ B.1.verts) {A₁ A₂ : Matching H₁ k₁}
    (heq : glueMatching v₁ v₂ A₁ B (Or.inr hB) = glueMatching v₁ v₂ A₂ B (Or.inr hB)) :
    A₁ = A₂ := by
  have h1 := congrArg (fun M ↦ M.1.edgeSet ∩
    Set.range (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)))) heq
  rw [glueMatching_edgeSet_inter_inl, glueMatching_edgeSet_inter_inl] at h1
  exact Matching.ext_edgeSet ((Set.image_injective.mpr
    (Sym2.map.injective (gluingInl_injective _))).eq_iff.mp h1)

private lemma glueMatching_right_inj (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} {A : Matching H₁ k₁}
    (hA : v₁ ∉ A.1.verts) {B₁ B₂ : Matching H₂ k₂}
    (heq : glueMatching v₁ v₂ A B₁ (Or.inl hA) = glueMatching v₁ v₂ A B₂ (Or.inl hA)) :
    B₁ = B₂ := by
  have h1 := congrArg (fun M ↦ M.1.edgeSet ∩
    Set.range (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)))) heq
  rw [glueMatching_edgeSet_inter_inr, glueMatching_edgeSet_inter_inr] at h1
  exact Matching.ext_edgeSet ((Set.image_injective.mpr
    (Sym2.map.injective (gluingInr_injective _))).eq_iff.mp h1)

private lemma glueMatching_adjAt_left_inl (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} {B : Matching H₂ k₂}
    (hB : v₂ ∉ B.1.verts) (A₁ A₂ : Matching H₁ k₁) (a : V₁) :
    MatchingAdjAt (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)
        (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) a)
        (glueMatching v₁ v₂ A₁ B (Or.inr hB)) (glueMatching v₁ v₂ A₂ B (Or.inr hB)) ↔
      MatchingAdjAt H₁ k₁ a A₁ A₂ := by
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  rw [matchingAdjAt_iff_edgeSet, matchingAdjAt_iff_edgeSet]
  refine and_congr ⟨fun h heq ↦ h (heq ▸ rfl), fun h heq ↦ h (glueMatching_left_inj v₁ v₂ hB heq)⟩
    ?_
  have hpart : ∀ A : Matching H₁ k₁,
      {e ∈ (glueMatching v₁ v₂ A B (Or.inr hB)).1.edgeSet | gluingInl φ a ∉ e} =
        (Sym2.map (gluingInl φ) '' {f ∈ A.1.edgeSet | a ∉ f}) ∪
          (Sym2.map (gluingInr φ) '' B.1.edgeSet) := fun A ↦ by
    rw [edgeSet_glueMatching]; ext e; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩, ha⟩
      · exact Or.inl ⟨f, ⟨hf, fun h ↦ ha ((sym2_map_mem_iff (gluingInl_injective φ) a f).mpr h)⟩,
          rfl⟩
      · exact Or.inr ⟨g, hg, rfl⟩
    · rintro (⟨f, ⟨hf, ha⟩, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact ⟨Or.inl ⟨f, hf, rfl⟩,
          fun h ↦ ha ((sym2_map_mem_iff (gluingInl_injective φ) a f).mp h)⟩
      · refine ⟨Or.inr ⟨g, hg, rfl⟩, fun h ↦ ?_⟩
        obtain ⟨b, hb, hba⟩ := Sym2.mem_map.mp h
        obtain ⟨_, rfl⟩ := (gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp
          hba.symm
        exact hB (B.1.mem_verts_of_mem_edge hg hb)
  rw [hpart A₁, hpart A₂]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have h1 := congrArg (· ∩ Set.range (Sym2.map (gluingInl φ))) heq
  rw [union_sym2_map_inl_inter _ B.1.edgeSet_subset,
    union_sym2_map_inl_inter _ B.1.edgeSet_subset] at h1
  exact (Set.image_injective.mpr (Sym2.map.injective (gluingInl_injective φ))).eq_iff.mp h1

private lemma not_matchingAdjAt_glueMatching_left_inr (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    {B : Matching H₂ k₂} (hB : v₂ ∉ B.1.verts) {A₁ A₂ : Matching H₁ k₁} {b : V₂} (hb : b ≠ v₂) :
    ¬ MatchingAdjAt (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)
        (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂) b)
        (glueMatching v₁ v₂ A₁ B (Or.inr hB)) (glueMatching v₁ v₂ A₂ B (Or.inr hB)) := by
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  rw [matchingAdjAt_iff_edgeSet]; rintro ⟨hne, heq⟩
  have hinc : ∀ X Y : Matching H₁ k₁,
      {e ∈ (glueMatching v₁ v₂ X B (Or.inr hB)).1.edgeSet | gluingInr φ b ∉ e} ⊆
        {e ∈ (glueMatching v₁ v₂ Y B (Or.inr hB)).1.edgeSet | gluingInr φ b ∉ e} →
      Sym2.map (gluingInl φ) '' X.1.edgeSet ⊆ Sym2.map (gluingInl φ) '' Y.1.edgeSet := by
    intro X Y hXY e he; obtain ⟨f, hf, rfl⟩ := he
    have hm : f.map (gluingInl φ) ∈
        {e ∈ (glueMatching v₁ v₂ Y B (Or.inr hB)).1.edgeSet | gluingInr φ b ∉ e} := hXY (by
      refine ⟨(edgeSet_glueMatching v₁ v₂ X B (Or.inr hB)) ▸ Or.inl ⟨f, hf, rfl⟩, fun h ↦ ?_⟩
      obtain ⟨a, _, hab⟩ := Sym2.mem_map.mp h
      exact hb ((gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ a b).mp hab).2)
    rcases (edgeSet_glueMatching v₁ v₂ Y B (Or.inr hB)) ▸ hm.1 with hL | ⟨g, hg, hge⟩
    · exact hL
    · exact False.elim (sym2_map_inr_notMem_range_inl (B.1.edgeSet_subset hg) ⟨f, hge.symm⟩)
  have hA : A₁ = A₂ := Matching.ext_edgeSet ((Set.image_injective.mpr
    (Sym2.map.injective (gluingInl_injective φ))).eq_iff.mp
    (Set.Subset.antisymm (hinc A₁ A₂ heq.subset) (hinc A₂ A₁ heq.symm.subset)))
  exact hne (by subst hA; rfl)

private lemma glueMatching_adjAt_right_inr (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ} {A : Matching H₁ k₁}
    (hA : v₁ ∉ A.1.verts) (B₁ B₂ : Matching H₂ k₂) (b : V₂) :
    MatchingAdjAt (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)
        (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂) b)
        (glueMatching v₁ v₂ A B₁ (Or.inl hA)) (glueMatching v₁ v₂ A B₂ (Or.inl hA)) ↔
      MatchingAdjAt H₂ k₂ b B₁ B₂ := by
  rw [← matchingAdjAt_congr_iff (onePointUnionPairComm H₁ H₂ v₁ v₂) (k₁ + k₂),
    onePointUnionPairComm_inr, matching_congr_comm_glueMatching, matching_congr_comm_glueMatching,
    matchingAdjAt_matchingCast_iff]
  exact glueMatching_adjAt_left_inl v₂ v₁ hA B₁ B₂ b

private lemma not_matchingAdjAt_glueMatching_right_inl (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    {A : Matching H₁ k₁} (hA : v₁ ∉ A.1.verts) {B₁ B₂ : Matching H₂ k₂} {a : V₁} (ha : a ≠ v₁) :
    ¬ MatchingAdjAt (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)
        (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) a)
        (glueMatching v₁ v₂ A B₁ (Or.inl hA)) (glueMatching v₁ v₂ A B₂ (Or.inl hA)) := by
  rw [← matchingAdjAt_congr_iff (onePointUnionPairComm H₁ H₂ v₁ v₂) (k₁ + k₂),
    onePointUnionPairComm_inl, matching_congr_comm_glueMatching, matching_congr_comm_glueMatching,
    matchingAdjAt_matchingCast_iff]
  exact not_matchingAdjAt_glueMatching_left_inr v₂ v₁ hA ha

private lemma not_adj_glueMatching_mixed [Fintype V₁] [Fintype V₂] {v₁ : V₁} {v₂ : V₂}
    {k₁ k₂ : ℕ} (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    {A : Matching H₁ k₁} {B : Matching H₂ k₂}
    (hA : A ≠ uniqueUnmatchedMatchingOfCard hn₁ hv₁)
    (hB : B ≠ uniqueUnmatchedMatchingOfCard hn₂ hv₂) :
    ¬ (matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)).Adj
        (glueMatching v₁ v₂ A (uniqueUnmatchedMatchingOfCard hn₂ hv₂)
          (Or.inr (notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂)))
        (glueMatching v₁ v₂ (uniqueUnmatchedMatchingOfCard hn₁ hv₁) B
          (Or.inl (notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁))) := by
  classical
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  let M₁ := uniqueUnmatchedMatchingOfCard hn₁ hv₁
  let M₂ := uniqueUnmatchedMatchingOfCard hn₂ hv₂
  have hM₁ : v₁ ∉ M₁.1.verts := notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁
  have hM₂ : v₂ ∉ M₂.1.verts := notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂
  have hv₁A : v₁ ∈ A.1.verts := by_contra fun hnot ↦
    hA (eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₁ hv₁ hnot)
  have hv₂B : v₂ ∈ B.1.verts := by_contra fun hnot ↦
    hB (eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₂ hv₂ hnot)
  obtain ⟨u₁, hu₁, -⟩ := nearPerfectMatching_existsUnique_unmatched hn₁ A
  obtain ⟨u₂, hu₂, -⟩ := nearPerfectMatching_existsUnique_unmatched hn₂ B
  have hu₁_ne : u₁ ≠ v₁ := fun heq ↦ hu₁ (heq ▸ hv₁A)
  have hu₂_ne : u₂ ≠ v₂ := fun heq ↦ hu₂ (heq ▸ hv₂B)
  have hL : gluingInl φ u₁ ∉ (glueMatching v₁ v₂ A M₂ (Or.inr hM₂)).1.verts :=
    (mem_verts_glueMatching_inl_iff _ hM₂ u₁).not.mpr hu₁
  have hR : gluingInr φ u₂ ∉ (glueMatching v₁ v₂ M₁ B (Or.inl hM₁)).1.verts :=
    (mem_verts_glueMatching_inr_iff _ hM₁ u₂).not.mpr hu₂
  let _ : Fintype (GluingVertex φ) := Fintype.ofEquiv _ (gluingVertexEquivSum φ).symm
  have hnG := card_gluingVertex_onePointUnionPair H₁ H₂ v₁ v₂ hn₁ hn₂
  rw [nearPerfectMatching_adj_iff_insert hnG hL hR]
  rintro ⟨w, hadj_u₂, _, hw_mem, -⟩
  rw [edgeSet_glueMatching] at hw_mem
  rcases hw_mem with ⟨f, hf, hfe⟩ | ⟨g, _, hge⟩
  · have hw_in : w ∈ f.map (gluingInl φ) := by rw [hfe]; exact Sym2.mem_mk_right _ _
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hw_in
    have hx_ne : x ≠ v₁ := fun h ↦ hM₁ (h ▸ M₁.1.mem_verts_of_mem_edge hf hx)
    rw [SimpleGraph.adj_comm] at hadj_u₂
    exact not_onePointUnionPair_adj_inl_inr H₁ H₂ hx_ne hu₂_ne hadj_u₂
  · have hu₁_in : gluingInl φ u₁ ∈ g.map (gluingInr φ) := by rw [hge]; exact Sym2.mem_mk_left _ _
    obtain ⟨b, _, hba⟩ := Sym2.mem_map.mp hu₁_in
    exact hu₁_ne ((gluingInl_onePointUnionPair_eq_gluingInr_iff H₁ H₂ v₁ v₂ u₁ b).mp hba.symm).1

private lemma glueMatching_surjective [Fintype V₁] [Fintype V₂] {v₁ : V₁} {v₂ : V₂}
    {k₁ k₂ : ℕ} (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (M : Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)) :
    (∃ A : Matching H₁ k₁,
        glueMatching v₁ v₂ A (uniqueUnmatchedMatchingOfCard hn₂ hv₂)
          (Or.inr (notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂)) = M) ∨
      (∃ B : Matching H₂ k₂,
        glueMatching v₁ v₂ (uniqueUnmatchedMatchingOfCard hn₁ hv₁) B
          (Or.inl (notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁)) = M) := by
  classical
  let φ := onePointUnionPairIso H₁ H₂ v₁ v₂
  let M₁ := uniqueUnmatchedMatchingOfCard hn₁ hv₁
  let M₂ := uniqueUnmatchedMatchingOfCard hn₂ hv₂
  let _ : Fintype (GluingVertex φ) := Fintype.ofEquiv _ (gluingVertexEquivSum φ).symm
  have hnG := card_gluingVertex_onePointUnionPair H₁ H₂ v₁ v₂ hn₁ hn₂
  let E₁ : Set (Sym2 V₁) := Sym2.map (gluingInl φ) ⁻¹' M.1.edgeSet
  let E₂ : Set (Sym2 V₂) := Sym2.map (gluingInr φ) ⁻¹' M.1.edgeSet
  have hE₁ : E₁ ⊆ H₁.edgeSet := fun f hf ↦ by
    induction f using Sym2.ind with | _ a b =>
    exact (glue_adj_inl_inl φ a b).mp (M.1.adj_sub (Subgraph.mem_edgeSet.mp hf))
  have hE₂ : E₂ ⊆ H₂.edgeSet := fun g hg ↦ by
    induction g using Sym2.ind with | _ a b =>
    exact (glue_adj_inr_inr φ a b).mp (M.1.adj_sub (Subgraph.mem_edgeSet.mp hg))
  have hd₁ := pullback_matching_disjoint (gluingInl_injective φ) M
  have hd₂ := pullback_matching_disjoint (gluingInr_injective φ) M
  have hcov : M.1.edgeSet =
      (Sym2.map (gluingInl φ) '' E₁) ∪ (Sym2.map (gluingInr φ) '' E₂) := by
    ext e
    refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun ⟨_, hf, heq⟩ ↦ heq ▸ hf)
      (fun ⟨_, hg, heq⟩ ↦ heq ▸ hg)⟩
    induction e using Sym2.ind with | _ u v =>
    rcases M.1.adj_sub (Subgraph.mem_edgeSet.mp he) with
      ⟨a₁, a₂, rfl, rfl, _⟩ | ⟨b₁, b₂, rfl, rfl, _⟩
    · exact Or.inl ⟨s(a₁, a₂), he, rfl⟩
    · exact Or.inr ⟨s(b₁, b₂), he, rfl⟩
  let A₀ : Matching H₁ 0 := Matching.ofEdgeSet E₁ hE₁ hd₁ (by simp)
  let B₀ : Matching H₂ 0 := Matching.ofEdgeSet E₂ hE₂ hd₂ (by simp)
  have hle₁ : E₁.ncard ≤ k₁ := by
    have h2 := A₀.two_mul_ncard_edgeSet_le; rw [Matching.edgeSet_ofEdgeSet] at h2; omega
  have hle₂ : E₂.ncard ≤ k₂ := by
    have h2 := B₀.two_mul_ncard_edgeSet_le; rw [Matching.edgeSet_ofEdgeSet] at h2; omega
  have hsum : M.1.edgeSet.ncard = E₁.ncard + E₂.ncard := by
    rw [hcov, Set.ncard_union_eq (disjoint_sym2_map_inl_inr hE₂),
      Set.ncard_image_of_injective _ (Sym2.map.injective (gluingInl_injective φ)),
      Set.ncard_image_of_injective _ (Sym2.map.injective (gluingInr_injective φ))]
  have hmcard := nearPerfectMatching_ncard_edgeSet hnG M
  have hcE₁ : E₁.ncard = k₁ := by omega
  have hcE₂ : E₂.ncard = k₂ := by omega
  let A : Matching H₁ k₁ := Matching.ofEdgeSet E₁ hE₁ hd₁ (by
    rw [← (Set.toFinite E₁).cast_ncard_eq, hcE₁])
  let B : Matching H₂ k₂ := Matching.ofEdgeSet E₂ hE₂ hd₂ (by
    rw [← (Set.toFinite E₂).cast_ncard_eq, hcE₂])
  have hnot : v₁ ∉ A.1.verts ∨ v₂ ∉ B.1.verts := by
    by_contra hboth; push Not at hboth
    obtain ⟨f₁, hf₁, hv₁f⟩ := (mem_verts_matching_iff A v₁).mp hboth.1
    obtain ⟨f₂, hf₂, hv₂f⟩ := (mem_verts_matching_iff B v₂).mp hboth.2
    rw [Matching.edgeSet_ofEdgeSet] at hf₁ hf₂
    have heq : f₁.map (gluingInl φ) = f₂.map (gluingInr φ) :=
      matching_edge_unique_of_mem M hf₁ ((sym2_map_mem_iff (gluingInl_injective φ) v₁ f₁).mpr
        hv₁f) hf₂ (by rw [gluingInl_onePointUnionPair_basepoint]; exact
        (sym2_map_mem_iff (gluingInr_injective φ) v₂ f₂).mpr hv₂f)
    exact sym2_map_inl_notMem_range_inr (hE₁ hf₁) ⟨f₂, heq.symm⟩
  rcases hnot with hA | hB
  · have hA_eq : uniqueUnmatchedMatchingOfCard hn₁ hv₁ = A :=
      (eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₁ hv₁ hA).symm
    refine Or.inr ⟨B, Matching.ext_edgeSet ?_⟩
    rw [edgeSet_glueMatching, hA_eq, Matching.edgeSet_ofEdgeSet, Matching.edgeSet_ofEdgeSet, hcov]
  · have hB_eq : uniqueUnmatchedMatchingOfCard hn₂ hv₂ = B :=
      (eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₂ hv₂ hB).symm
    refine Or.inl ⟨A, Matching.ext_edgeSet ?_⟩
    rw [edgeSet_glueMatching, hB_eq, Matching.edgeSet_ofEdgeSet, Matching.edgeSet_ofEdgeSet, hcov]

private noncomputable def opuPhiL [Fintype V₂] {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (A : Matching H₁ k₁) : Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) :=
  glueMatching v₁ v₂ A (uniqueUnmatchedMatchingOfCard hn₂ hv₂)
    (Or.inr (notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂))

private noncomputable def opuPhiR [Fintype V₁] {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (B : Matching H₂ k₂) : Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) :=
  glueMatching v₁ v₂ (uniqueUnmatchedMatchingOfCard hn₁ hv₁) B
    (Or.inl (notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁))

/-- Proposition `prop:near-perfect-matchings`: joining two odd-order graphs `H₁` and `H₂` at
uniquely unmatched vertices `v₁` and `v₂` yields a near-perfect matching graph isomorphic to the
one-point union of `matchingGraph H₁ k₁` and `matchingGraph H₂ k₂` at their respective unique
near-perfect matchings leaving `v₁` and `v₂` unmatched. -/
noncomputable def matchingGraphOnePointUnionIso [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂) :
    matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) ≃g
      onePointUnionPair (matchingGraph H₁ k₁) (matchingGraph H₂ k₂)
        (uniqueUnmatchedMatchingOfCard hn₁ hv₁) (uniqueUnmatchedMatchingOfCard hn₂ hv₂) := by
  let M₁ := uniqueUnmatchedMatchingOfCard hn₁ hv₁
  let M₂ := uniqueUnmatchedMatchingOfCard hn₂ hv₂
  let hM₁ : v₁ ∉ M₁.1.verts := notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁
  let hM₂ : v₂ ∉ M₂.1.verts := notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂
  let ψ := onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂) M₁ M₂
  have hbase : opuPhiL (v₁ := v₁) hn₂ hv₂ M₁ = opuPhiR (v₂ := v₂) hn₁ hv₁ M₂ :=
    Matching.ext_edgeSet rfl
  let Phi : GluingVertex ψ → Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) :=
    onePointUnionPairLift (opuPhiL hn₂ hv₂) (opuPhiR hn₁ hv₁) hbase
  have h_LR : ∀ A₁ B₂, opuPhiL (v₁ := v₁) hn₂ hv₂ A₁ = opuPhiR (v₂ := v₂) hn₁ hv₁ B₂ →
      A₁ = M₁ ∧ B₂ = M₂ := fun A₁ B₂ heq ↦ by
    have hL := congrArg (fun M ↦ M.1.edgeSet ∩
      Set.range (Sym2.map (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂)))) heq
    rw [opuPhiL, opuPhiR, glueMatching_edgeSet_inter_inl, glueMatching_edgeSet_inter_inl] at hL
    have hR := congrArg (fun M ↦ M.1.edgeSet ∩
      Set.range (Sym2.map (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂)))) heq
    rw [opuPhiL, opuPhiR, glueMatching_edgeSet_inter_inr, glueMatching_edgeSet_inter_inr] at hR
    exact ⟨Matching.ext_edgeSet ((Set.image_injective.mpr
        (Sym2.map.injective (gluingInl_injective _))).eq_iff.mp hL),
      Matching.ext_edgeSet ((Set.image_injective.mpr
        (Sym2.map.injective (gluingInr_injective _))).eq_iff.mp hR).symm⟩
  have hPhi_inj : Function.Injective Phi := by
    intro x y heq
    obtain ⟨A₁, rfl⟩ | ⟨B₁, rfl⟩ := gluingVertex_eq_inl_or_inr ψ x <;>
      obtain ⟨A₂, rfl⟩ | ⟨B₂, rfl⟩ := gluingVertex_eq_inl_or_inr ψ y
    · rw [gluingInl_inj]; exact glueMatching_left_inj v₁ v₂ hM₂ heq
    · obtain ⟨rfl, rfl⟩ := h_LR A₁ B₂ heq; exact gluingInl_onePointUnionPair_basepoint _ _ _ _
    · obtain ⟨rfl, rfl⟩ := h_LR A₂ B₁ heq.symm
      exact (gluingInl_onePointUnionPair_basepoint _ _ _ _).symm
    · rw [gluingInr_inj]; exact glueMatching_right_inj v₁ v₂ hM₁ heq
  have hPhi_surj : Function.Surjective Phi := fun M ↦ by
    rcases glueMatching_surjective hn₁ hv₁ hn₂ hv₂ M with ⟨A, rfl⟩ | ⟨B, rfl⟩
    · exact ⟨gluingInl ψ A, rfl⟩
    · exact ⟨gluingInr ψ B, rfl⟩
  let ePhi := Equiv.ofBijective Phi ⟨hPhi_inj, hPhi_surj⟩
  have hadj_LL : ∀ A₁ A₂ : Matching H₁ k₁,
      (matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)).Adj
          (opuPhiL hn₂ hv₂ A₁) (opuPhiL hn₂ hv₂ A₂) ↔
        (matchingGraph H₁ k₁).Adj A₁ A₂ := fun A₁ A₂ ↦ by
    simp only [matchingGraph_adj]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨a, ha⟩ ↦
      ⟨gluingInl _ a, (glueMatching_adjAt_left_inl v₁ v₂ hM₂ A₁ A₂ a).mpr ha⟩⟩
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ z
    · exact ⟨a, (glueMatching_adjAt_left_inl v₁ v₂ hM₂ A₁ A₂ a).mp hz⟩
    · by_cases hbv : b = v₂
      · rw [hbv, ← gluingInl_onePointUnionPair_basepoint] at hz
        exact ⟨v₁, (glueMatching_adjAt_left_inl v₁ v₂ hM₂ A₁ A₂ v₁).mp hz⟩
      · exact False.elim (not_matchingAdjAt_glueMatching_left_inr v₁ v₂ hM₂ hbv hz)
  have hadj_RR : ∀ B₁ B₂ : Matching H₂ k₂,
      (matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)).Adj
          (opuPhiR hn₁ hv₁ B₁) (opuPhiR hn₁ hv₁ B₂) ↔
        (matchingGraph H₂ k₂).Adj B₁ B₂ := fun B₁ B₂ ↦ by
    simp only [matchingGraph_adj]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨b, hb⟩ ↦
      ⟨gluingInr _ b, (glueMatching_adjAt_right_inr v₁ v₂ hM₁ B₁ B₂ b).mpr hb⟩⟩
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ z
    · by_cases hav : a = v₁
      · rw [hav, gluingInl_onePointUnionPair_basepoint] at hz
        exact ⟨v₂, (glueMatching_adjAt_right_inr v₁ v₂ hM₁ B₁ B₂ v₂).mp hz⟩
      · exact False.elim (not_matchingAdjAt_glueMatching_right_inl v₁ v₂ hM₁ hav hz)
    · exact ⟨b, (glueMatching_adjAt_right_inr v₁ v₂ hM₁ B₁ B₂ b).mp hz⟩
  have hadj_LR : ∀ (A₁ : Matching H₁ k₁) (B₂ : Matching H₂ k₂),
      (onePointUnionPair (matchingGraph H₁ k₁) (matchingGraph H₂ k₂) M₁ M₂).Adj
          (gluingInl ψ A₁) (gluingInr ψ B₂) ↔
        (matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)).Adj
          (opuPhiL hn₂ hv₂ A₁) (opuPhiR hn₁ hv₁ B₂) := fun A₁ B₂ ↦ by
    rw [onePointUnionPair_adj_inl_inr_iff]
    by_cases hA : A₁ = M₁
    · subst hA; rw [hbase, hadj_RR]
      exact ⟨fun h ↦ h.elim And.right fun ⟨_, h1⟩ ↦
        False.elim ((matchingGraph H₁ k₁).loopless.irrefl M₁ h1), fun h ↦ Or.inl ⟨rfl, h⟩⟩
    · by_cases hB : B₂ = M₂
      · subst hB; rw [← hbase, hadj_LL]; simp [hA]
      · simp only [hA, hB, false_and, or_self]
        exact (iff_false_intro (not_adj_glueMatching_mixed hn₁ hv₁ hn₂ hv₂ hA hB)).symm
  refine
    { toEquiv := ePhi.symm
      map_rel_iff' := fun {M N} ↦ by
        obtain ⟨x, rfl⟩ := ePhi.surjective M; obtain ⟨y, rfl⟩ := ePhi.surjective N
        rw [ePhi.symm_apply_apply, ePhi.symm_apply_apply]
        change (onePointUnionPair (matchingGraph H₁ k₁) (matchingGraph H₂ k₂) M₁ M₂).Adj x y ↔
          (matchingGraph (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂)).Adj (Phi x) (Phi y)
        obtain ⟨A₁, rfl⟩ | ⟨B₁, rfl⟩ := gluingVertex_eq_inl_or_inr ψ x <;>
          obtain ⟨A₂, rfl⟩ | ⟨B₂, rfl⟩ := gluingVertex_eq_inl_or_inr ψ y
        · change (onePointUnionPair _ _ M₁ M₂).Adj (gluingInl ψ A₁) (gluingInl ψ A₂) ↔
            (matchingGraph _ (k₁ + k₂)).Adj (opuPhiL hn₂ hv₂ A₁) (opuPhiL hn₂ hv₂ A₂)
          rw [glue_adj_inl_inl, hadj_LL]
        · exact hadj_LR A₁ B₂
        · change (onePointUnionPair _ _ M₁ M₂).Adj (gluingInr ψ B₁) (gluingInl ψ A₂) ↔
            (matchingGraph _ (k₁ + k₂)).Adj (opuPhiR hn₁ hv₁ B₁) (opuPhiL hn₂ hv₂ A₂)
          rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := matchingGraph _ _)]
          exact hadj_LR A₂ B₁
        · change (onePointUnionPair _ _ M₁ M₂).Adj (gluingInr ψ B₁) (gluingInr ψ B₂) ↔
            (matchingGraph _ (k₁ + k₂)).Adj (opuPhiR hn₁ hv₁ B₁) (opuPhiR hn₁ hv₁ B₂)
          rw [glue_adj_inr_inr, hadj_RR] }

private lemma matchingGraphOnePointUnionIso_symm_inl [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (A : Matching H₁ k₁) :
    (matchingGraphOnePointUnionIso H₁ H₂ v₁ v₂ hn₁ hv₁ hn₂ hv₂).symm
        (gluingInl (onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂)
          (uniqueUnmatchedMatchingOfCard hn₁ hv₁)
          (uniqueUnmatchedMatchingOfCard hn₂ hv₂)) A) =
      opuPhiL hn₂ hv₂ A := rfl

private lemma matchingGraphOnePointUnionIso_symm_inr [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (B : Matching H₂ k₂) :
    (matchingGraphOnePointUnionIso H₁ H₂ v₁ v₂ hn₁ hv₁ hn₂ hv₂).symm
        (gluingInr (onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂)
          (uniqueUnmatchedMatchingOfCard hn₁ hv₁)
          (uniqueUnmatchedMatchingOfCard hn₂ hv₂)) B) =
      opuPhiR hn₁ hv₁ B := rfl

/-- Vertex membership in the left summand under `(matchingGraphOnePointUnionIso ...).symm`. -/
theorem matchingGraphOnePointUnionIso_symm_inl_mem_verts_iff [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (A : Matching H₁ k₁) (u : V₁) :
    gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) u ∈
        ((matchingGraphOnePointUnionIso H₁ H₂ v₁ v₂ hn₁ hv₁ hn₂ hv₂).symm
          (gluingInl (onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂)
            (uniqueUnmatchedMatchingOfCard hn₁ hv₁)
            (uniqueUnmatchedMatchingOfCard hn₂ hv₂)) A)).1.verts ↔
      u ∈ A.1.verts := by
  rw [matchingGraphOnePointUnionIso_symm_inl, opuPhiL]
  exact mem_verts_glueMatching_inl_iff _ (notMem_verts_uniqueUnmatchedMatchingOfCard hn₂ hv₂) u

/-- Vertex membership in the right summand under `(matchingGraphOnePointUnionIso ...).symm`. -/
theorem matchingGraphOnePointUnionIso_symm_inr_mem_verts_iff [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    (B : Matching H₂ k₂) (w : V₂) :
    gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂) w ∈
        ((matchingGraphOnePointUnionIso H₁ H₂ v₁ v₂ hn₁ hv₁ hn₂ hv₂).symm
          (gluingInr (onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂)
            (uniqueUnmatchedMatchingOfCard hn₁ hv₁)
            (uniqueUnmatchedMatchingOfCard hn₂ hv₂)) B)).1.verts ↔
      w ∈ B.1.verts := by
  rw [matchingGraphOnePointUnionIso_symm_inr, opuPhiR]
  exact mem_verts_glueMatching_inr_iff _ (notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁) w

/-- Joining two odd-order graphs at uniquely unmatched vertices preserves the `IsUniquelyUnmatched`
property on all uniquely unmatched vertices of the left summand. -/
theorem isUniquelyUnmatched_onePointUnionPair_inl [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    [Fintype (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂))]
    {u : V₁} (hu : IsUniquelyUnmatched H₁ u) :
    IsUniquelyUnmatched (onePointUnionPair H₁ H₂ v₁ v₂)
      (gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) u) := by
  have hnG := card_gluingVertex_onePointUnionPair H₁ H₂ v₁ v₂ hn₁ hn₂
  have hkG : (Fintype.card (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂)) - 1) / 2 = k₁ + k₂ :=
    by omega
  refine ⟨⟨k₁ + k₂, hnG⟩, ?_⟩
  let iso := matchingGraphOnePointUnionIso H₁ H₂ v₁ v₂ hn₁ hv₁ hn₂ hv₂
  let M₁ := uniqueUnmatchedMatchingOfCard hn₁ hv₁
  let M₂ := uniqueUnmatchedMatchingOfCard hn₂ hv₂
  let Mu := uniqueUnmatchedMatchingOfCard hn₁ hu
  let M₀ : Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) :=
    iso.symm (gluingInl _ Mu)
  refine ⟨⟨M₀.1, M₀.2.1, hkG.symm ▸ M₀.2.2⟩, ?_, fun N hN ↦ ?_⟩
  · change gluingInl (onePointUnionPairIso H₁ H₂ v₁ v₂) u ∉ M₀.1.verts
    rw [matchingGraphOnePointUnionIso_symm_inl_mem_verts_iff]
    exact notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hu
  · let N' : Matching (onePointUnionPair H₁ H₂ v₁ v₂) (k₁ + k₂) := ⟨N.1, N.2.1, hkG ▸ N.2.2⟩
    have heq_M : N' = M₀ := by
      obtain ⟨A, hA⟩ | ⟨B, hB⟩ := gluingVertex_eq_inl_or_inr
        (onePointUnionPairIso (matchingGraph H₁ k₁) (matchingGraph H₂ k₂) M₁ M₂) (iso N')
      · have hNA : N' = iso.symm (gluingInl _ A) := iso.eq_symm_apply.mpr hA.symm
        have huA : u ∉ A.1.verts := fun hm ↦ hN (by
          change gluingInl _ u ∈ N'.1.verts
          rw [hNA, matchingGraphOnePointUnionIso_symm_inl_mem_verts_iff]; exact hm)
        rw [hNA, eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₁ hu huA]
      · have hNB : N' = iso.symm (gluingInr _ B) := iso.eq_symm_apply.mpr hB.symm
        by_cases huv : u = v₁
        · have hv₂B : v₂ ∉ B.1.verts := fun hm ↦ hN (by
            change gluingInl _ u ∈ N'.1.verts
            rw [huv, gluingInl_onePointUnionPair_basepoint, hNB,
              matchingGraphOnePointUnionIso_symm_inr_mem_verts_iff]
            exact hm)
          have hBM₂ := eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₂ hv₂ hv₂B
          have hM₁u : M₁ = Mu := eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn₁ hu
            (huv ▸ notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁)
          have hbase' : iso.symm (gluingInr _ M₂) = iso.symm (gluingInl _ M₁) := by
            rw [matchingGraphOnePointUnionIso_symm_inr, matchingGraphOnePointUnionIso_symm_inl]
            exact Matching.ext_edgeSet rfl
          rw [hNB, hBM₂]
          exact hbase'.trans (congrArg (fun X ↦ iso.symm (gluingInl _ X)) hM₁u)
        · exfalso; apply hN
          change gluingInl _ u ∈ N'.1.verts
          rw [hNB, matchingGraphOnePointUnionIso_symm_inr, opuPhiR,
            mem_verts_glueMatching_inl_of_ne_iff _ huv, nearPerfectMatching_verts_eq_compl hn₁
              (notMem_verts_uniqueUnmatchedMatchingOfCard hn₁ hv₁)]
          exact huv
    exact Matching.ext_edgeSet (congrArg (fun M ↦ M.1.edgeSet) heq_M)

/-- Joining two odd-order graphs at uniquely unmatched vertices preserves the `IsUniquelyUnmatched`
property on all uniquely unmatched vertices of the right summand. -/
theorem isUniquelyUnmatched_onePointUnionPair_inr [Fintype V₁] [Fintype V₂]
    {v₁ : V₁} {v₂ : V₂} {k₁ k₂ : ℕ}
    (hn₁ : Fintype.card V₁ = 2 * k₁ + 1) (hv₁ : IsUniquelyUnmatched H₁ v₁)
    (hn₂ : Fintype.card V₂ = 2 * k₂ + 1) (hv₂ : IsUniquelyUnmatched H₂ v₂)
    [Fintype (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂))]
    {w : V₂} (hw : IsUniquelyUnmatched H₂ w) :
    IsUniquelyUnmatched (onePointUnionPair H₁ H₂ v₁ v₂)
      (gluingInr (onePointUnionPairIso H₁ H₂ v₁ v₂) w) := by
  let instF : Fintype (GluingVertex (onePointUnionPairIso H₂ H₁ v₂ v₁)) :=
    Fintype.ofEquiv (GluingVertex (onePointUnionPairIso H₁ H₂ v₁ v₂))
      (onePointUnionPairComm H₂ H₁ v₂ v₁).toEquiv.symm
  have hcomm' := (isUniquelyUnmatched_congr_iff (onePointUnionPairComm H₂ H₁ v₂ v₁)
    (gluingInl (onePointUnionPairIso H₂ H₁ v₂ v₁) w)).mpr
      (isUniquelyUnmatched_onePointUnionPair_inl hn₂ hv₂ hn₁ hv₁ hw)
  rwa [onePointUnionPairComm_inl] at hcomm'

end NearPerfectUnion

end Papers.arxiv_2512_10177
