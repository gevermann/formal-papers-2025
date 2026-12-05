module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.CycleExtractionBase
public import Papers.arxiv_2511_15855.HammingObstacles
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Master Cycle Extraction and Hamming Cube Embedding (`arXiv:2511.15855`)

Master cycle-extraction theorem for loopless graphs with `HasControlledCycles G` (without any
vertex-degree bound), supporting Theorems 10, 11, and 12 of V. Manuilov, *Paths in graphs:
bounded geometry and property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Vertex-disjoint cycle extraction & bounded piercing number**:
   * `exists_pairwise_vertexDisjoint_cycles`: extracts pairwise vertex-disjoint cycles from
     cycles with distinct `(cycleFirstVert, cycleLastVert)` pairs using the degree-free BFS bound.
   * `card_piercing_le_of_controlledCycles`: at most `4 * n + 1` pairwise vertex-disjoint cycles
     of length `≤ n` pierce any vertex `p` of `γ` (via Erdős–Szekeres and $\Theta$-subgraphs).
   * `exists_disjoint_interval_cycles`: greedy extraction of pairwise vertex-disjoint cycles with
     strictly ordered disjoint `[s_i, t_i]` intervals along `γ`.
2. **Master Hamming Cube Embedding Theorem**:
   * `exists_hammingCube_embedding_of_disjoint_interval_cycles`: multi-cycle splicing of `k`
     disjoint-interval cycles into `γ` produces a `(2, n)`-bilipschitz embedding of
     `HammingCube k` into `EndpointSimplePath G v₀ v`.
   * `extractionThreshold` and `exists_hammingCube_embedding_of_distinct_endpoint_cycles`:
     combines all stages into the master extraction theorem.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff

variable {V E : Type*}

/-! ## Section 3: Vertex-Disjoint Cycle Extraction & Bounded Piercing Number -/

section VertexDisjointAndPiercing

private lemma graphDistLe_of_mem_cycleVertexFinset [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {C : Finset E} {n : ℕ} (hC : IsCycleEdgeFinset G C) (hCle : C.card ≤ n)
    {w x : V} (hw : w ∈ cycleVertexFinset G C) (hx : x ∈ cycleVertexFinset G C) :
    GraphDistLe G n w x := by
  by_cases hwx : w = x
  · subst hwx
    exact graphDistLe_iff.mpr
      ⟨Graph.Walk.nil, (Graph.Walk.isPath_def _).mpr (by simp),
        by rw [Graph.Walk.length_nil]; exact Nat.zero_le n⟩
  · obtain ⟨u, _, c, hc, hwe⟩ := isCycleEdgeFinset_iff.mp hC
    have hw_c : w ∈ c.support := (mem_cycleVertexFinset_iff_mem_support hc hwe w).mp hw
    have hx_c : x ∈ c.support := (mem_cycleVertexFinset_iff_mem_support hc hwe x).mp hx
    obtain ⟨p₁, _, hp₁, _, _, _, hunion, _⟩ := cycle_split_two_paths c hc hw_c hx_c hwx
    have hlen : p₁.length ≤ n := by
      rw [← card_walkEdgeFinset_of_isPath hp₁]
      have hsub : walkEdgeFinset p₁ ⊆ C := by
        rw [← hwe, ← hunion]
        exact Finset.subset_union_left
      exact le_trans (Finset.card_le_card hsub) hCle
    exact graphDistLe_iff.mpr ⟨p₁, hp₁, hlen⟩

/-- From a finset `ℱ` of cycles of length `≤ n` intersecting `γ` with pairwise distinct
`(cycleFirstVert, cycleLastVert)` pairs, extract a pairwise vertex-disjoint subset `ℐ ⊆ ℱ` with
`ℱ.card ≤ ((n * bfsBound n) ^ 2 + 1) * ℐ.card`. -/
theorem exists_pairwise_vertexDisjoint_cycles [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n : ℕ) (ℱ : Finset (Finset E))
    (hcyc : ∀ C ∈ ℱ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C)
    (hinj : Set.InjOn (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) (ℱ : Set (Finset E))) :
    ∃ ℐ : Finset (Finset E), ℐ ⊆ ℱ ∧
      ((ℐ : Set (Finset E)).Pairwise fun C₁ C₂ ↦
        Disjoint (cycleVertexFinset G C₁) (cycleVertexFinset G C₂)) ∧
      ℱ.card ≤ ((n * bfsBound n) ^ 2 + 1) * ℐ.card := by
  classical
  let rel : Finset E → Finset E → Prop := fun C₁ C₂ ↦
    ¬ Disjoint (cycleVertexFinset G C₁) (cycleVertexFinset G C₂)
  have hsym : ∀ C₁ C₂, rel C₁ C₂ → rel C₂ C₁ := fun _ _ h hd ↦ h hd.symm
  have hdeg : ∀ C₁ ∈ ℱ, (ℱ.filter fun C₂ ↦ C₂ ≠ C₁ ∧ rel C₁ C₂).card ≤ (n * bfsBound n) ^ 2 := by
    intro C₁ hC₁
    obtain ⟨hC₁_cyc, hC₁_le, _⟩ := hcyc C₁ hC₁
    let T : Finset V :=
      (cycleVertexFinset G C₁).biUnion fun w ↦ γ.1.support.toFinset.filter (GraphDistLe G n w)
    have hT_card : T.card ≤ n * bfsBound n := by
      calc
        T.card ≤ ∑ w ∈ cycleVertexFinset G C₁,
            (γ.1.support.toFinset.filter (GraphDistLe G n w)).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ cycleVertexFinset G C₁, bfsBound n :=
            Finset.sum_le_sum fun w _ ↦ card_gamma_verts_dist_le hG γ n w
        _ = (cycleVertexFinset G C₁).card * bfsBound n := by simp
        _ ≤ n * bfsBound n := by
            rw [card_cycleVertexFinset hC₁_cyc]
            exact Nat.mul_le_mul_right _ hC₁_le
    let F₁ := ℱ.filter fun C₂ ↦ C₂ ≠ C₁ ∧ rel C₁ C₂
    have himg : F₁.image (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) ⊆ T ×ˢ T := by
      intro p hp
      obtain ⟨C₂, hC₂_mem, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hC₂_F, _, hrel⟩ := Finset.mem_filter.mp hC₂_mem
      obtain ⟨hC₂_cyc, hC₂_le, hC₂_int⟩ := hcyc C₂ hC₂_F
      obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hrel
      have hs₂ := cycleFirstVert_spec γ hC₂_cyc hC₂_int
      have ht₂ := cycleLastVert_spec γ hC₂_cyc hC₂_int
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨w, hw₁, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hs₂.2.1,
            graphDistLe_of_mem_cycleVertexFinset hC₂_cyc hC₂_le hw₂ hs₂.1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨w, hw₁, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ht₂.2.1,
            graphDistLe_of_mem_cycleVertexFinset hC₂_cyc hC₂_le hw₂ ht₂.1⟩⟩
    have hinjF₁ : Set.InjOn (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C))
        (F₁ : Set (Finset E)) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc
      F₁.card = (F₁.image fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)).card :=
        (Finset.card_image_of_injOn hinjF₁).symm
      _ ≤ (T ×ˢ T).card := Finset.card_le_card himg
      _ = T.card * T.card := Finset.card_product T T
      _ ≤ (n * bfsBound n) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hT_card hT_card
  obtain ⟨ℐ, hℐ_sub, hℐ_pair, hℐ_card⟩ :=
    exists_pairwise_not_rel_card_ge ℱ rel hsym ((n * bfsBound n) ^ 2) hdeg
  refine ⟨ℐ, hℐ_sub, fun C₁ h₁ C₂ h₂ hne ↦ ?_, hℐ_card⟩
  exact not_not.mp (hℐ_pair h₁ h₂ hne)

private lemma exists_crossing_chord [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v p : V} (γ : EndpointSimplePath G v₀ v) {n : ℕ}
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hCle : C.card ≤ n)
    (hint : PathIntersectsCycle γ.edgeFinset C)
    (hpγ : p ∈ γ.1.support) (hpC : p ∉ cycleVertexFinset G C)
    (hsp : pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 p)
    (hpt : pathPos γ.1 p ≤ pathPos γ.1 (cycleLastVert γ C)) :
    ∃ (a b : V) (Q : G.Walk a b),
      a ∈ cycleVertexFinset G C ∧ b ∈ cycleVertexFinset G C ∧
      a ∈ γ.1.support ∧ b ∈ γ.1.support ∧
      pathPos γ.1 a < pathPos γ.1 p ∧ pathPos γ.1 p < pathPos γ.1 b ∧
      Q.IsPath ∧ 1 ≤ Q.length ∧ Q.length ≤ n ∧
      (∀ z ∈ Q.support, z ∈ cycleVertexFinset G C) ∧
      (∀ z ∈ Q.support, z ∈ γ.1.support → z = a ∨ z = b) := by
  classical
  set s := cycleFirstVert γ C
  set t := cycleLastVert γ C
  have hs := cycleFirstVert_spec γ hC hint
  have ht := cycleLastVert_spec γ hC hint
  have hsp_lt : pathPos γ.1 s < pathPos γ.1 p :=
    lt_of_le_of_ne hsp fun heq ↦ hpC (eq_of_pathPos_eq hs.2.1 hpγ heq ▸ hs.1)
  have hpt_lt : pathPos γ.1 p < pathPos γ.1 t :=
    lt_of_le_of_ne hpt fun heq ↦ hpC (eq_of_pathPos_eq hpγ ht.2.1 heq ▸ ht.1)
  obtain ⟨P, P₂, _, _, hP_path, _, _, _, hU, hsupC, _, _, _⟩ :=
    exists_splice_pair_of_cycle γ hC hint
  have hP_len : P.length ≤ n := by
    rw [← card_walkEdgeFinset_of_isPath hP_path]
    have hP_sub : walkEdgeFinset P ⊆ C := fun e he ↦ by
      have : e ∈ walkEdgeFinset P ∪ walkEdgeFinset P₂ := Finset.mem_union_left _ he
      rwa [hU] at this
    exact le_trans (Finset.card_le_card hP_sub) hCle
  have hP_C : ∀ z ∈ P.support, z ∈ cycleVertexFinset G C := fun z hz ↦ (hsupC z).mp (Or.inl hz)
  set A := P.support.toFinset.filter fun z ↦ z ∈ γ.1.support ∧ pathPos γ.1 z < pathPos γ.1 p
  have hAne : A.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr P.start_mem_support, hs.2.1, hsp_lt⟩⟩
  obtain ⟨a, haA, hamax⟩ := Finset.exists_max_image A (pathPos P) hAne
  obtain ⟨haP_fs, haγ, hap⟩ := Finset.mem_filter.mp haA
  have haP : a ∈ P.support := List.mem_toFinset.mp haP_fs
  let P' : G.Walk a t := P.dropUntil a haP
  have hP'_path : P'.IsPath := hP_path.dropUntil haP
  set B := P'.support.toFinset.filter fun z ↦ z ∈ γ.1.support ∧ z ≠ a
  have ht_ne_a : t ≠ a := fun h ↦ by rw [h] at hpt_lt; omega
  have hBne : B.Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr P'.end_mem_support, ht.2.1, ht_ne_a⟩⟩
  obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B (pathPos P') hBne
  obtain ⟨hbP'_fs, hbγ, hba⟩ := Finset.mem_filter.mp hbB
  have hbP' : b ∈ P'.support := List.mem_toFinset.mp hbP'_fs
  let Q : G.Walk a b := P'.takeUntil b hbP'
  have hQ_path : Q.IsPath := hP'_path.takeUntil hbP'
  have hQ_sub_P : ∀ z ∈ Q.support, z ∈ P.support := fun z hz ↦
    P.support_dropUntil_subset_support haP (P'.support_takeUntil_subset_support hbP' hz)
  have hQ_len : Q.length ≤ n :=
    le_trans (P'.length_takeUntil_le_length hbP')
      (le_trans (P.length_dropUntil_le_length haP) hP_len)
  have hQ_pos : 1 ≤ Q.length := by
    by_contra h0
    have h0' : Q.length = 0 := by omega
    exact hba (Graph.Walk.eq_of_length_eq_zero h0').symm
  have hbp : pathPos γ.1 p < pathPos γ.1 b := by
    obtain ⟨hbP, hge⟩ := (mem_support_dropUntil_iff hP_path haP).mp hbP'
    have hlt_ab : pathPos P a < pathPos P b :=
      lt_of_le_of_ne hge (fun heq ↦ hba (eq_of_pathPos_eq hbP haP heq.symm))
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hbA : b ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbP, hbγ, hlt⟩
      have := hamax b hbA
      omega
    · exact hpC (eq_of_pathPos_eq hbγ hpγ heq ▸ hP_C b hbP)
  refine ⟨a, b, Q, hP_C a haP, hP_C b (hQ_sub_P b Q.end_mem_support), haγ, hbγ, hap, hbp,
    hQ_path, hQ_pos, hQ_len, fun z hz ↦ hP_C z (hQ_sub_P z hz), fun z hzQ hzγ ↦ ?_⟩
  by_cases hza : z = a
  · exact Or.inl hza
  · obtain ⟨hzP', hle⟩ := (mem_support_takeUntil_iff hP'_path hbP').mp hzQ
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzP', hzγ, hza⟩
    have hge := hbmin z hzB
    exact Or.inr (eq_of_pathPos_eq hzP' hbP' (le_antisymm hle hge))

private lemma not_theta_three_chords [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v p : V}
    (γ : EndpointSimplePath G v₀ v) {n : ℕ}
    {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    {Q₁ : G.Walk a₁ b₁} {Q₂ : G.Walk a₂ b₂} {Q₃ : G.Walk a₃ b₃}
    (ha₁ : a₁ ∈ γ.1.support) (ha₂ : a₂ ∈ γ.1.support) (ha₃ : a₃ ∈ γ.1.support)
    (hb₁ : b₁ ∈ γ.1.support) (hb₂ : b₂ ∈ γ.1.support) (hb₃ : b₃ ∈ γ.1.support)
    (h12 : pathPos γ.1 a₁ + n ≤ pathPos γ.1 a₂)
    (h23 : pathPos γ.1 a₂ + n ≤ pathPos γ.1 a₃)
    (ha₃p : pathPos γ.1 a₃ < pathPos γ.1 p)
    (hpb₁ : pathPos γ.1 p < pathPos γ.1 b₁)
    (hpb₂ : pathPos γ.1 p < pathPos γ.1 b₂)
    (hpb₃ : pathPos γ.1 p < pathPos γ.1 b₃)
    (hQ₁ : Q₁.IsPath) (hQ₂ : Q₂.IsPath) (hQ₃ : Q₃.IsPath)
    (hQ₁_pos : 1 ≤ Q₁.length) (hQ₂_le : Q₂.length ≤ n) (hQ₃_pos : 1 ≤ Q₃.length)
    (hQ₁_av : ∀ z ∈ Q₁.support, z ∈ γ.1.support → z = a₁ ∨ z = b₁)
    (hQ₂_av : ∀ z ∈ Q₂.support, z ∈ γ.1.support → z = a₂ ∨ z = b₂)
    (hQ₃_av : ∀ z ∈ Q₃.support, z ∈ γ.1.support → z = a₃ ∨ z = b₃)
    (hD₁₂ : ∀ z, z ∈ Q₁.support → z ∉ Q₂.support)
    (hD₂₃ : ∀ z, z ∈ Q₂.support → z ∉ Q₃.support)
    (hD₁₃ : ∀ z, z ∈ Q₁.support → z ∉ Q₃.support)
    {B₁₂ : G.Walk b₁ b₂} {B₃₂ : G.Walk b₃ b₂}
    (hB₁₂ : B₁₂.IsPath) (hB₃₂ : B₃₂.IsPath)
    (hB₁₂_pos : 1 ≤ B₁₂.length) (hB₃₂_pos : 1 ≤ B₃₂.length)
    (hB₁₂_sub : ∀ z ∈ B₁₂.support, z ∈ γ.1.support ∧ pathPos γ.1 p < pathPos γ.1 z)
    (hB₃₂_sub : ∀ z ∈ B₃₂.support, z ∈ γ.1.support ∧ pathPos γ.1 p < pathPos γ.1 z)
    (hB_inter : ∀ z, z ∈ B₁₂.support → z ∈ B₃₂.support → z = b₂)
    (hb₃_not : b₃ ∉ B₁₂.support) (hb₁_not : b₁ ∉ B₃₂.support) : False := by
  let A₁₂ : G.Walk a₁ a₂ := pathSubpath γ.1 γ.2 ha₁ ha₂ (by omega)
  let A₂₃ : G.Walk a₂ a₃ := pathSubpath γ.1 γ.2 ha₂ ha₃ (by omega)
  have hA₁₂_path : A₁₂.IsPath := pathSubpath_isPath γ.2 ha₁ ha₂ (by omega)
  have hA₂₃_path : A₂₃.IsPath := pathSubpath_isPath γ.2 ha₂ ha₃ (by omega)
  have hA₁₂_len : n ≤ A₁₂.length := by rw [pathSubpath_length]; omega
  have hA₂₃_len : n ≤ A₂₃.length := by rw [pathSubpath_length]; omega
  have hQ₁_B₁₂ : ∀ z, z ∈ Q₁.support → z ∈ B₁₂.support → z = b₁ := by
    intro z hzQ hzB
    obtain ⟨hzγ, hzp⟩ := hB₁₂_sub z hzB
    rcases hQ₁_av z hzQ hzγ with rfl | rfl
    · omega
    · rfl
  have hQ₃_B₃₂ : ∀ z, z ∈ Q₃.support → z ∈ B₃₂.support → z = b₃ := by
    intro z hzQ hzB
    obtain ⟨hzγ, hzp⟩ := hB₃₂_sub z hzB
    rcases hQ₃_av z hzQ hzγ with rfl | rfl
    · omega
    · rfl
  have hA₁₂_Q₁ : ∀ z, z ∈ A₁₂.support → z ∈ Q₁.support → z = a₁ := by
    intro z hzA hzQ
    obtain ⟨hzγ, _, hle⟩ := (mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hzA
    rcases hQ₁_av z hzQ hzγ with rfl | rfl
    · rfl
    · omega
  have hA₂₃_Q₃ : ∀ z, z ∈ A₂₃.support → z ∈ Q₃.support → z = a₃ := by
    intro z hzA hzQ
    obtain ⟨hzγ, _, hle⟩ := (mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hzA
    rcases hQ₃_av z hzQ hzγ with rfl | rfl
    · rfl
    · omega
  have hA₁₂_B : ∀ (B : G.Walk b₁ b₂), (∀ z ∈ B.support, pathPos γ.1 p < pathPos γ.1 z) →
      ∀ z, z ∈ A₁₂.support → z ∉ B.support := by
    intro B hB z hzA hzB
    have h1 := ((mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hzA).2.2
    have h2 := hB z hzB
    omega
  have hA₂₃_B : ∀ (B : G.Walk b₃ b₂), (∀ z ∈ B.support, pathPos γ.1 p < pathPos γ.1 z) →
      ∀ z, z ∈ A₂₃.support → z ∉ B.support := by
    intro B hB z hzA hzB
    have h1 := ((mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hzA).2.2
    have h2 := hB z hzB
    omega
  let q₁ : G.Walk a₂ b₂ := Q₂
  let q₂ : G.Walk a₂ b₂ := A₁₂.reverse.append (Q₁.append B₁₂)
  let q₃ : G.Walk a₂ b₂ := A₂₃.append (Q₃.append B₃₂)
  have hq₂_tail : (Q₁.append B₁₂).IsPath := walk_append_isPath_of_inter_eq hQ₁ hB₁₂ hQ₁_B₁₂
  have hq₂_path : q₂.IsPath := by
    refine walk_append_isPath_of_inter_eq ((Graph.Walk.isPath_reverse _).mpr hA₁₂_path)
      hq₂_tail fun z hzA hzQB ↦ ?_
    have hzA' : z ∈ A₁₂.support := by simpa using hzA
    rcases (mem_support_append Q₁ B₁₂ z).mp hzQB with hzQ | hzB
    · exact hA₁₂_Q₁ z hzA' hzQ
    · exact absurd hzB (hA₁₂_B B₁₂ (fun w hw ↦ (hB₁₂_sub w hw).2) z hzA')
  have hq₃_tail : (Q₃.append B₃₂).IsPath := walk_append_isPath_of_inter_eq hQ₃ hB₃₂ hQ₃_B₃₂
  have hq₃_path : q₃.IsPath := by
    refine walk_append_isPath_of_inter_eq hA₂₃_path hq₃_tail fun z hzA hzQB ↦ ?_
    rcases (mem_support_append Q₃ B₃₂ z).mp hzQB with hzQ | hzB
    · exact hA₂₃_Q₃ z hzA hzQ
    · exact absurd hzB (hA₂₃_B B₃₂ (fun w hw ↦ (hB₃₂_sub w hw).2) z hzA)
  -- Piece-wise intersection helpers (all subsingletons: InternallyDisjoint & edges.Disjoint)
  have hQ₂_A₁₂ : ∀ z, z ∈ Q₂.support → z ∈ A₁₂.support → z = a₂ := by
    intro z hzQ hzA
    obtain ⟨hzγ, _, hle⟩ := (mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hzA
    rcases hQ₂_av z hzQ hzγ with rfl | rfl
    · rfl
    · omega
  have hQ₂_A₂₃ : ∀ z, z ∈ Q₂.support → z ∈ A₂₃.support → z = a₂ := by
    intro z hzQ hzA
    obtain ⟨hzγ, _, hle⟩ := (mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hzA
    rcases hQ₂_av z hzQ hzγ with rfl | rfl
    · rfl
    · omega
  have hQ₂_B₁₂ : ∀ z, z ∈ Q₂.support → z ∈ B₁₂.support → z = b₂ := by
    intro z hzQ hzB
    obtain ⟨hzγ, hzp⟩ := hB₁₂_sub z hzB
    rcases hQ₂_av z hzQ hzγ with rfl | rfl
    · omega
    · rfl
  have hQ₂_B₃₂ : ∀ z, z ∈ Q₂.support → z ∈ B₃₂.support → z = b₂ := by
    intro z hzQ hzB
    obtain ⟨hzγ, hzp⟩ := hB₃₂_sub z hzB
    rcases hQ₂_av z hzQ hzγ with rfl | rfl
    · omega
    · rfl
  have hA₁₂_A₂₃ : ∀ z, z ∈ A₁₂.support → z ∈ A₂₃.support → z = a₂ := by
    intro z hz1 hz2
    have h1 := (mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hz1
    have h2 := (mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hz2
    exact eq_of_pathPos_eq h1.1 ha₂ (by omega)
  have hne_poles : a₂ ≠ b₂ := fun h ↦ by
    have := congrArg (pathPos γ.1) h
    omega
  have hq₁_pos : 0 < Q₂.length := by
    by_contra h0
    have h0' : Q₂.length = 0 := by omega
    exact hne_poles (Graph.Walk.eq_of_length_eq_zero h0')
  have hpos_n : 0 < n := by omega
  have hA₁₂_Q₃ : ∀ z, z ∈ A₁₂.support → z ∉ Q₃.support := by
    intro z hzA hzQ
    have h1 := (mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hzA
    rcases hQ₃_av z hzQ h1.1 with rfl | rfl
    · omega
    · omega
  have hQ₁_A₂₃ : ∀ z, z ∈ Q₁.support → z ∉ A₂₃.support := by
    intro z hzQ hzA
    have h1 := (mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hzA
    rcases hQ₁_av z hzQ h1.1 with rfl | rfl
    · omega
    · omega
  have hQ₁_B₃₂ : ∀ z, z ∈ Q₁.support → z ∉ B₃₂.support := by
    intro z hzQ hzB
    obtain ⟨hzγ, hzp⟩ := hB₃₂_sub z hzB
    rcases hQ₁_av z hzQ hzγ with rfl | rfl
    · omega
    · exact hb₁_not hzB
  have hB₁₂_Q₃ : ∀ z, z ∈ B₁₂.support → z ∉ Q₃.support := by
    intro z hzB hzQ
    obtain ⟨hzγ, hzp⟩ := hB₁₂_sub z hzB
    rcases hQ₃_av z hzQ hzγ with rfl | rfl
    · omega
    · exact hb₃_not hzB
  have h12_int : q₁.InternallyDisjoint q₂ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro z hz₁ hz₂
    rcases (mem_support_append A₁₂.reverse (Q₁.append B₁₂) z).mp hz₂ with hzA | hzQB
    · exact Or.inl (hQ₂_A₁₂ z hz₁ (by simpa using hzA))
    · rcases (mem_support_append Q₁ B₁₂ z).mp hzQB with hzQ | hzB
      · exact absurd hz₁ (hD₁₂ z hzQ)
      · exact Or.inr (hQ₂_B₁₂ z hz₁ hzB)
  have h13_int : q₁.InternallyDisjoint q₃ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro z hz₁ hz₃
    rcases (mem_support_append A₂₃ (Q₃.append B₃₂) z).mp hz₃ with hzA | hzQB
    · exact Or.inl (hQ₂_A₂₃ z hz₁ hzA)
    · rcases (mem_support_append Q₃ B₃₂ z).mp hzQB with hzQ | hzB
      · exact absurd hzQ (hD₂₃ z hz₁)
      · exact Or.inr (hQ₂_B₃₂ z hz₁ hzB)
  have h23_int : q₂.InternallyDisjoint q₃ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro z hz₂ hz₃
    rcases (mem_support_append A₁₂.reverse (Q₁.append B₁₂) z).mp hz₂ with hzA₁ | hzQB₁
    · have hzA₁' : z ∈ A₁₂.support := by simpa using hzA₁
      rcases (mem_support_append A₂₃ (Q₃.append B₃₂) z).mp hz₃ with hzA₂ | hzQB₂
      · exact Or.inl (hA₁₂_A₂₃ z hzA₁' hzA₂)
      · rcases (mem_support_append Q₃ B₃₂ z).mp hzQB₂ with hzQ₃ | hzB₃
        · exact absurd hzQ₃ (hA₁₂_Q₃ z hzA₁')
        · have h1 := ((mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp hzA₁').2.2
          have h2 := (hB₃₂_sub z hzB₃).2
          omega
    · rcases (mem_support_append Q₁ B₁₂ z).mp hzQB₁ with hzQ₁ | hzB₁
      · rcases (mem_support_append A₂₃ (Q₃.append B₃₂) z).mp hz₃ with hzA₂ | hzQB₂
        · exact absurd hzA₂ (hQ₁_A₂₃ z hzQ₁)
        · rcases (mem_support_append Q₃ B₃₂ z).mp hzQB₂ with hzQ₃ | hzB₃
          · exact absurd hzQ₃ (hD₁₃ z hzQ₁)
          · exact absurd hzB₃ (hQ₁_B₃₂ z hzQ₁)
      · rcases (mem_support_append A₂₃ (Q₃.append B₃₂) z).mp hz₃ with hzA₂ | hzQB₂
        · have h1 := ((mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hzA₂).2.2
          have h2 := (hB₁₂_sub z hzB₁).2
          omega
        · rcases (mem_support_append Q₃ B₃₂ z).mp hzQB₂ with hzQ₃ | hzB₃
          · exact absurd hzQ₃ (hB₁₂_Q₃ z hzB₁)
          · exact Or.inr (hB_inter z hzB₁ hzB₃)
  have h12_e : q₁.edges.Disjoint q₂.edges := by
    intro e he₁ he₂
    simp only [q₂, Graph.Walk.edges_append, List.mem_append] at he₂
    rcases he₂ with heA | heQ | heB
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx y hy ↦ (hQ₂_A₁₂ x hx.1 (by simpa using hx.2)).trans
          (hQ₂_A₁₂ y hy.1 (by simpa using hy.2)).symm) he₁ heA
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx _ _ ↦ absurd hx.1 (hD₁₂ x hx.2)) he₁ heQ
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx y hy ↦ (hQ₂_B₁₂ x hx.1 hx.2).trans (hQ₂_B₁₂ y hy.1 hy.2).symm) he₁ heB
  have h13_e : q₁.edges.Disjoint q₃.edges := by
    intro e he₁ he₃
    simp only [q₃, Graph.Walk.edges_append, List.mem_append] at he₃
    rcases he₃ with heA | heQ | heB
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx y hy ↦ (hQ₂_A₂₃ x hx.1 hx.2).trans (hQ₂_A₂₃ y hy.1 hy.2).symm) he₁ heA
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx _ _ ↦ absurd hx.2 (hD₂₃ x hx.1)) he₁ heQ
    · exact edges_disjoint_of_support_inter_subsingleton
        (fun x hx y hy ↦ (hQ₂_B₃₂ x hx.1 hx.2).trans (hQ₂_B₃₂ y hy.1 hy.2).symm) he₁ heB
  have h23_e : q₂.edges.Disjoint q₃.edges := by
    intro e he₂ he₃
    simp only [q₂, q₃, Graph.Walk.edges_append, List.mem_append] at he₂ he₃
    rcases he₂ with heA₁ | heQ₁ | heB₁
    · rcases he₃ with heA₂ | heQ₃ | heB₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx y hy ↦ (hA₁₂_A₂₃ x (by simpa using hx.1) hx.2).trans
            (hA₁₂_A₂₃ y (by simpa using hy.1) hy.2).symm) heA₁ heA₂
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ absurd hx.2 (hA₁₂_Q₃ x (by simpa using hx.1))) heA₁ heQ₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ by
            have h1 := ((mem_support_pathSubpath_iff γ.2 ha₁ ha₂ (by omega)).mp
              (by simpa using hx.1)).2.2
            have h2 := (hB₃₂_sub x hx.2).2
            omega) heA₁ heB₃
    · rcases he₃ with heA₂ | heQ₃ | heB₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ absurd hx.2 (hQ₁_A₂₃ x hx.1)) heQ₁ heA₂
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ absurd hx.2 (hD₁₃ x hx.1)) heQ₁ heQ₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ absurd hx.2 (hQ₁_B₃₂ x hx.1)) heQ₁ heB₃
    · rcases he₃ with heA₂ | heQ₃ | heB₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ by
            have h1 := ((mem_support_pathSubpath_iff γ.2 ha₂ ha₃ (by omega)).mp hx.2).2.2
            have h2 := (hB₁₂_sub x hx.1).2
            omega) heB₁ heA₂
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx _ _ ↦ absurd hx.2 (hB₁₂_Q₃ x hx.1)) heB₁ heQ₃
      · exact edges_disjoint_of_support_inter_subsingleton
          (fun x hx y hy ↦ (hB_inter x hx.1 hx.2).trans (hB_inter y hy.1 hy.2).symm) heB₁ heB₃
  let T : ThetaSubgraph G :=
    { v₁ := a₂
      v₂ := b₂
      v₁_mem := q₁.support_subset_vertexSet_of_pos hq₁_pos a₂ q₁.start_mem_support
      v₂_mem := q₁.support_subset_vertexSet_of_pos hq₁_pos b₂ q₁.end_mem_support
      ne_poles := hne_poles
      γ₁ := q₁
      γ₂ := q₂
      γ₃ := q₃
      isPath₁ := hQ₂
      isPath₂ := hq₂_path
      isPath₃ := hq₃_path
      internallyDisjoint₁₂ := h12_int
      internallyDisjoint₂₃ := h23_int
      internallyDisjoint₁₃ := h13_int
      disjoint_edges₁₂ := h12_e
      disjoint_edges₂₃ := h23_e
      disjoint_edges₁₃ := h13_e }
  have htheta := hG.theta_two_shortest_eq T
  have hl₂ : n + 2 ≤ q₂.length := by
    simp only [q₂, Graph.Walk.length_append, Graph.Walk.length_reverse]
    omega
  have hl₃ : n + 2 ≤ q₃.length := by
    simp only [q₃, Graph.Walk.length_append]
    omega
  dsimp only [T, q₁] at htheta
  omega

private lemma strictMono_nat_add_le {R : ℕ} {f : Fin R → ℕ} (hf : StrictMono f)
    {i j : Fin R} (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  have h : ∀ (d : ℕ) (i j : Fin R), j.val = i.val + d → f i + d ≤ f j := by
    intro d
    induction d with
    | zero =>
      intro i j hj
      have hij' : i = j := Fin.ext (by omega)
      subst hij'
      omega
    | succ d ih =>
      intro i j hj
      let k : Fin R := ⟨i.val + d, by omega⟩
      have hik : f i + d ≤ f k := ih i k rfl
      have hkj : f k < f j := hf (show k < j by exact Fin.mk_lt_mk.mpr (by omega))
      omega
  exact h (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)

/-- Bounded piercing number: in a loopless graph with controlled cycles, at most `4 * n + 1`
pairwise vertex-disjoint cycles of length `≤ n` intersecting `γ` can have their `[s, t]` interval
contain any given vertex `p ∈ γ.1.support`. -/
theorem card_piercing_le_of_controlledCycles [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n : ℕ) (ℐ : Finset (Finset E))
    (hcyc : ∀ C ∈ ℐ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C)
    (hdisj : (ℐ : Set (Finset E)).Pairwise fun C₁ C₂ ↦
      Disjoint (cycleVertexFinset G C₁) (cycleVertexFinset G C₂))
    {p : V} (hp : p ∈ γ.1.support) :
    (ℐ.filter fun C ↦
      pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 p ∧
        pathPos γ.1 p ≤ pathPos γ.1 (cycleLastVert γ C)).card ≤ 4 * n + 1 := by
  classical
  set ℐ_p := ℐ.filter fun C ↦
    pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 p ∧
      pathPos γ.1 p ≤ pathPos γ.1 (cycleLastVert γ C)
  by_contra hgt
  have hge : 4 * n + 2 ≤ ℐ_p.card := by omega
  have hℐ_p_ne : ℐ_p.Nonempty := Finset.card_pos.mp (by omega)
  have hn_ge : 2 ≤ n := by
    obtain ⟨C₀, hC₀⟩ := hℐ_p_ne
    obtain ⟨hC₀_cyc, hC₀_le, _⟩ := hcyc C₀ (Finset.mem_filter.mp hC₀).1
    exact le_trans (two_le_card_of_isCycleEdgeFinset hC₀_cyc) hC₀_le
  set ℐ_hit := ℐ_p.filter fun C ↦ p ∈ cycleVertexFinset G C
  set ℐ' := ℐ_p.filter fun C ↦ p ∉ cycleVertexFinset G C
  have hhit_le : ℐ_hit.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ ↦ ?_
    by_contra hne
    have h1I : C₁ ∈ ℐ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
    have h2I : C₂ ∈ ℐ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    exact Finset.disjoint_left.mp (hdisj h1I h2I hne)
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hℐ'_ge : 4 * n + 1 ≤ ℐ'.card := by
    have hcov : ℐ_p ⊆ ℐ_hit ∪ ℐ' := by
      intro C hC
      by_cases hpC : p ∈ cycleVertexFinset G C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hpC⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hpC⟩)
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le ℐ_hit ℐ'
    omega
  -- Extract a crossing chord `(a C, b C, Q C)` for each `C ∈ ℐ'`.
  have hchord : ∀ C : ℐ', ∃ (a b : V) (Q : G.Walk a b),
      a ∈ cycleVertexFinset G C.1 ∧ b ∈ cycleVertexFinset G C.1 ∧
      a ∈ γ.1.support ∧ b ∈ γ.1.support ∧
      pathPos γ.1 a < pathPos γ.1 p ∧ pathPos γ.1 p < pathPos γ.1 b ∧
      Q.IsPath ∧ 1 ≤ Q.length ∧ Q.length ≤ n ∧
      (∀ z ∈ Q.support, z ∈ cycleVertexFinset G C.1) ∧
      (∀ z ∈ Q.support, z ∈ γ.1.support → z = a ∨ z = b) := fun C ↦ by
    obtain ⟨hC_p, hpC⟩ := Finset.mem_filter.mp C.2
    obtain ⟨hC_I, hsp, hpt⟩ := Finset.mem_filter.mp hC_p
    obtain ⟨hC_cyc, hC_le, hC_int⟩ := hcyc C.1 hC_I
    exact exists_crossing_chord γ hC_cyc hC_le hC_int hp hpC hsp hpt
  let aOf : ℐ' → V := fun C ↦ Classical.choose (hchord C)
  let bOf : ℐ' → V := fun C ↦ Classical.choose (Classical.choose_spec (hchord C))
  let QOf : ∀ C : ℐ', G.Walk (aOf C) (bOf C) := fun C ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hchord C)))
  have hspec : ∀ C : ℐ',
      aOf C ∈ cycleVertexFinset G C.1 ∧ bOf C ∈ cycleVertexFinset G C.1 ∧
      aOf C ∈ γ.1.support ∧ bOf C ∈ γ.1.support ∧
      pathPos γ.1 (aOf C) < pathPos γ.1 p ∧ pathPos γ.1 p < pathPos γ.1 (bOf C) ∧
      (QOf C).IsPath ∧ 1 ≤ (QOf C).length ∧ (QOf C).length ≤ n ∧
      (∀ z ∈ (QOf C).support, z ∈ cycleVertexFinset G C.1) ∧
      (∀ z ∈ (QOf C).support, z ∈ γ.1.support → z = aOf C ∨ z = bOf C) := fun C ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hchord C)))
  have hmemI : ∀ C : ℐ', C.1 ∈ ℐ := fun C ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp C.2).1).1
  have ha_inj : Function.Injective fun C : ℐ' ↦ pathPos γ.1 (aOf C) := by
    intro C₁ C₂ heq
    have haeq : aOf C₁ = aOf C₂ := eq_of_pathPos_eq (hspec C₁).2.2.1 (hspec C₂).2.2.1 heq
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (hmemI C₁) (hmemI C₂) (fun h ↦ hne (Subtype.ext h)))
      (hspec C₁).1 (haeq ▸ (hspec C₂).1)
  have hb_inj : Function.Injective fun C : ℐ' ↦ pathPos γ.1 (bOf C) := by
    intro C₁ C₂ heq
    have hbeq : bOf C₁ = bOf C₂ := eq_of_pathPos_eq (hspec C₁).2.2.2.1 (hspec C₂).2.2.2.1 heq
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (hmemI C₁) (hmemI C₂) (fun h ↦ hne (Subtype.ext h)))
      (hspec C₁).2.1 (hbeq ▸ (hspec C₂).2.1)
  -- Order `ℐ'` by `pathPos γ.1 (aOf C)`.
  let R := ℐ'.card
  let imgA : Finset ℕ := ℐ'.attach.image fun C ↦ pathPos γ.1 (aOf C)
  have hcard_imgA : imgA.card = R := by
    rw [Finset.card_image_of_injOn (fun C₁ _ C₂ _ h ↦ ha_inj h), Finset.card_attach]
  let eA : Fin R ↪o ℕ := imgA.orderEmbOfFin hcard_imgA
  have hex_C : ∀ i : Fin R, ∃ C : ℐ', pathPos γ.1 (aOf C) = eA i := fun i ↦ by
    obtain ⟨C, -, hC⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem imgA hcard_imgA i)
    exact ⟨C, hC⟩
  let COrd : Fin R → ℐ' := fun i ↦ Classical.choose (hex_C i)
  have hCOrd_a : ∀ i : Fin R, pathPos γ.1 (aOf (COrd i)) = eA i := fun i ↦
    Classical.choose_spec (hex_C i)
  have hCOrd_strict : StrictMono (fun i : Fin R ↦ pathPos γ.1 (aOf (COrd i))) := by
    intro i j hij
    dsimp only
    rw [hCOrd_a i, hCOrd_a j]
    exact eA.strictMono hij
  have hCOrd_inj : Function.Injective COrd := fun i j hij ↦
    eA.injective (by rw [← hCOrd_a i, ← hCOrd_a j, hij])
  -- Sample the 5 spaced indices `0, n, 2*n, 3*n, 4*n`.
  let idx : Fin 5 → Fin R := fun u ↦ ⟨u.val * n, by
    have hu : u.val ≤ 4 := Nat.le_of_lt_succ u.isLt
    have hmul : u.val * n ≤ 4 * n := Nat.mul_le_mul_right n hu
    omega⟩
  have hidx_strict : StrictMono idx := fun u v huv ↦ by
    change u.val * n < v.val * n
    have : u.val < v.val := huv
    nlinarith
  let fB : Fin 5 → ℕ := fun u ↦ pathPos γ.1 (bOf (COrd (idx u)))
  have hfB_inj : Function.Injective fB := fun u v h ↦
    hidx_strict.injective (hCOrd_inj (hb_inj h))
  have hgap : ∀ u v : Fin 5, u < v →
      pathPos γ.1 (aOf (COrd (idx u))) + n ≤ pathPos γ.1 (aOf (COrd (idx v))) := by
    intro u v huv
    have hle := strictMono_nat_add_le hCOrd_strict (le_of_lt (hidx_strict huv))
    have hsub : n ≤ (idx v).val - (idx u).val := by
      dsimp only [idx]
      have h1 : (u.val + 1) * n ≤ v.val * n := Nat.mul_le_mul_right n huv
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    omega
  have hQ_disj : ∀ u v : Fin 5, u ≠ v →
      ∀ z, z ∈ (QOf (COrd (idx u))).support → z ∉ (QOf (COrd (idx v))).support := by
    intro u v huv z hzu hzv
    have hneC : (COrd (idx u)).1 ≠ (COrd (idx v)).1 := fun h ↦
      huv (hidx_strict.injective (hCOrd_inj (Subtype.ext h)))
    exact Finset.disjoint_left.mp (hdisj (hmemI _) (hmemI _) hneC)
      ((hspec _).2.2.2.2.2.2.2.2.2.1 z hzu) ((hspec _).2.2.2.2.2.2.2.2.2.1 z hzv)
  have h01 : (⟨0, by omega⟩ : Fin 3) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have h12 : (⟨1, by omega⟩ : Fin 3) < ⟨2, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  rcases erdos_szekeres (R := 5) (a := 3) (b := 3) (by omega) (by omega) (by omega) hfB_inj with
    ⟨g, hg⟩ | ⟨g, hg⟩
  · -- Case 1: strictly increasing `b₁ < b₂ < b₃`.
    let u₁ := g ⟨0, by omega⟩
    let u₂ := g ⟨1, by omega⟩
    let u₃ := g ⟨2, by omega⟩
    have hu₁₂ : u₁ < u₂ := g.strictMono h01
    have hu₂₃ : u₂ < u₃ := g.strictMono h12
    have hu₁₃ : u₁ < u₃ := lt_trans hu₁₂ hu₂₃
    set C₁ := COrd (idx u₁)
    set C₂ := COrd (idx u₂)
    set C₃ := COrd (idx u₃)
    have hb₁₂ : pathPos γ.1 (bOf C₁) < pathPos γ.1 (bOf C₂) := hg h01
    have hb₂₃ : pathPos γ.1 (bOf C₂) < pathPos γ.1 (bOf C₃) := hg h12
    let B₁₂ : G.Walk (bOf C₁) (bOf C₂) :=
      pathSubpath γ.1 γ.2 (hspec C₁).2.2.2.1 (hspec C₂).2.2.2.1 (le_of_lt hb₁₂)
    let B₃₂ : G.Walk (bOf C₃) (bOf C₂) :=
      (pathSubpath γ.1 γ.2 (hspec C₂).2.2.2.1 (hspec C₃).2.2.2.1 (le_of_lt hb₂₃)).reverse
    have hB₁₂_pos : 1 ≤ B₁₂.length := by
      dsimp only [B₁₂]
      rw [pathSubpath_length]
      omega
    have hB₃₂_pos : 1 ≤ B₃₂.length := by
      dsimp only [B₃₂]
      rw [Graph.Walk.length_reverse, pathSubpath_length]
      omega
    exact not_theta_three_chords hG γ
      (B₁₂ := B₁₂) (B₃₂ := B₃₂)
      (hspec C₁).2.2.1 (hspec C₂).2.2.1 (hspec C₃).2.2.1
      (hspec C₁).2.2.2.1 (hspec C₂).2.2.2.1 (hspec C₃).2.2.2.1
      (hgap u₁ u₂ hu₁₂) (hgap u₂ u₃ hu₂₃) (hspec C₃).2.2.2.2.1
      (hspec C₁).2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.2.2.2.2 (hspec C₂).2.2.2.2.2.2.2.2.2.2 (hspec C₃).2.2.2.2.2.2.2.2.2.2
      (hQ_disj u₁ u₂ (ne_of_lt hu₁₂)) (hQ_disj u₂ u₃ (ne_of_lt hu₂₃))
      (hQ_disj u₁ u₃ (ne_of_lt hu₁₃))
      (pathSubpath_isPath γ.2 _ _ _)
      ((Graph.Walk.isPath_reverse _).mpr (pathSubpath_isPath γ.2 _ _ _))
      hB₁₂_pos hB₃₂_pos
      (fun z hz ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp hz
        exact ⟨h1.1, lt_of_lt_of_le (hspec C₁).2.2.2.2.2.1 h1.2.1⟩)
      (fun z hz ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₃₂] using hz)
        exact ⟨h1.1, lt_of_lt_of_le (hspec C₂).2.2.2.2.2.1 h1.2.1⟩)
      (fun z hz1 hz2 ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp hz1
        have h2 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₃₂] using hz2)
        exact eq_of_pathPos_eq h1.1 (hspec C₂).2.2.2.1 (by omega))
      (fun hmem ↦ by
        have h1 := ((mem_support_pathSubpath_iff γ.2 _ _ _).mp hmem).2.2
        omega)
      (fun hmem ↦ by
        have h1 := ((mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₃₂] using hmem)).2.1
        omega)
  · -- Case 2: strictly decreasing `b₃ < b₂ < b₁`.
    let u₁ := g ⟨0, by omega⟩
    let u₂ := g ⟨1, by omega⟩
    let u₃ := g ⟨2, by omega⟩
    have hu₁₂ : u₁ < u₂ := g.strictMono h01
    have hu₂₃ : u₂ < u₃ := g.strictMono h12
    have hu₁₃ : u₁ < u₃ := lt_trans hu₁₂ hu₂₃
    set C₁ := COrd (idx u₁)
    set C₂ := COrd (idx u₂)
    set C₃ := COrd (idx u₃)
    have hb₂₁ : pathPos γ.1 (bOf C₂) < pathPos γ.1 (bOf C₁) := hg h01
    have hb₃₂ : pathPos γ.1 (bOf C₃) < pathPos γ.1 (bOf C₂) := hg h12
    let B₁₂ : G.Walk (bOf C₁) (bOf C₂) :=
      (pathSubpath γ.1 γ.2 (hspec C₂).2.2.2.1 (hspec C₁).2.2.2.1 (le_of_lt hb₂₁)).reverse
    let B₃₂ : G.Walk (bOf C₃) (bOf C₂) :=
      pathSubpath γ.1 γ.2 (hspec C₃).2.2.2.1 (hspec C₂).2.2.2.1 (le_of_lt hb₃₂)
    have hB₁₂_pos : 1 ≤ B₁₂.length := by
      dsimp only [B₁₂]
      rw [Graph.Walk.length_reverse, pathSubpath_length]
      omega
    have hB₃₂_pos : 1 ≤ B₃₂.length := by
      dsimp only [B₃₂]
      rw [pathSubpath_length]
      omega
    exact not_theta_three_chords hG γ
      (B₁₂ := B₁₂) (B₃₂ := B₃₂)
      (hspec C₁).2.2.1 (hspec C₂).2.2.1 (hspec C₃).2.2.1
      (hspec C₁).2.2.2.1 (hspec C₂).2.2.2.1 (hspec C₃).2.2.2.1
      (hgap u₁ u₂ hu₁₂) (hgap u₂ u₃ hu₂₃) (hspec C₃).2.2.2.2.1
      (hspec C₁).2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.2.1 (hspec C₂).2.2.2.2.2.2.2.2.1 (hspec C₃).2.2.2.2.2.2.2.1
      (hspec C₁).2.2.2.2.2.2.2.2.2.2 (hspec C₂).2.2.2.2.2.2.2.2.2.2 (hspec C₃).2.2.2.2.2.2.2.2.2.2
      (hQ_disj u₁ u₂ (ne_of_lt hu₁₂)) (hQ_disj u₂ u₃ (ne_of_lt hu₂₃))
      (hQ_disj u₁ u₃ (ne_of_lt hu₁₃))
      ((Graph.Walk.isPath_reverse _).mpr (pathSubpath_isPath γ.2 _ _ _))
      (pathSubpath_isPath γ.2 _ _ _)
      hB₁₂_pos hB₃₂_pos
      (fun z hz ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₁₂] using hz)
        exact ⟨h1.1, lt_of_lt_of_le (hspec C₂).2.2.2.2.2.1 h1.2.1⟩)
      (fun z hz ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp hz
        exact ⟨h1.1, lt_of_lt_of_le (hspec C₃).2.2.2.2.2.1 h1.2.1⟩)
      (fun z hz1 hz2 ↦ by
        have h1 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₁₂] using hz1)
        have h2 := (mem_support_pathSubpath_iff γ.2 _ _ _).mp hz2
        exact eq_of_pathPos_eq h1.1 (hspec C₂).2.2.2.1 (by omega))
      (fun hmem ↦ by
        have h1 := ((mem_support_pathSubpath_iff γ.2 _ _ _).mp (by simpa [B₁₂] using hmem)).2.1
        omega)
      (fun hmem ↦ by
        have h1 := ((mem_support_pathSubpath_iff γ.2 _ _ _).mp hmem).2.2
        omega)

/-- Greedy disjoint-interval extraction: from a finset `ℐ` of pairwise vertex-disjoint cycles of
length `≤ n` intersecting `γ`, extract a sequence `C : Fin k → Finset E` of pairwise vertex-disjoint
cycles in `ℐ` with strictly ordered disjoint `[s_i, t_i]` intervals along `γ` and
`ℐ.card ≤ (4 * n + 1) * k`. -/
theorem exists_disjoint_interval_cycles [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n : ℕ) (ℐ : Finset (Finset E))
    (hcyc : ∀ C ∈ ℐ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C)
    (hdisj : (ℐ : Set (Finset E)).Pairwise fun C₁ C₂ ↦
      Disjoint (cycleVertexFinset G C₁) (cycleVertexFinset G C₂)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      ℐ.card ≤ (4 * n + 1) * k ∧
      (∀ i, C i ∈ ℐ) ∧
      (Pairwise fun i j ↦ Disjoint (cycleVertexFinset G (C i)) (cycleVertexFinset G (C j))) ∧
      (∀ i j : Fin k, i < j →
        pathPos γ.1 (cycleLastVert γ (C i)) < pathPos γ.1 (cycleFirstVert γ (C j))) := by
  classical
  suffices h : ∀ m : ℕ, ∀ ℐ : Finset (Finset E), ℐ.card = m →
      (∀ C ∈ ℐ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C) →
      ((ℐ : Set (Finset E)).Pairwise fun C₁ C₂ ↦
        Disjoint (cycleVertexFinset G C₁) (cycleVertexFinset G C₂)) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        ℐ.card ≤ (4 * n + 1) * k ∧
        (∀ i, C i ∈ ℐ) ∧
        (Pairwise fun i j ↦ Disjoint (cycleVertexFinset G (C i)) (cycleVertexFinset G (C j))) ∧
        (∀ i j : Fin k, i < j →
          pathPos γ.1 (cycleLastVert γ (C i)) < pathPos γ.1 (cycleFirstVert γ (C j))) from
    h ℐ.card ℐ rfl hcyc hdisj
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ℐ hcard hcycI hdisjI
    by_cases hne : ℐ.Nonempty
    · obtain ⟨C₀, hC₀_mem, hC₀_min⟩ :=
        Finset.exists_min_image ℐ (fun C ↦ pathPos γ.1 (cycleLastVert γ C)) hne
      obtain ⟨hC₀_cyc, _, hC₀_int⟩ := hcycI C₀ hC₀_mem
      let t₀ := cycleLastVert γ C₀
      have ht₀_γ : t₀ ∈ γ.1.support := (cycleLastVert_spec γ hC₀_cyc hC₀_int).2.1
      have hs₀_lt : pathPos γ.1 (cycleFirstVert γ C₀) < pathPos γ.1 t₀ :=
        pathPos_cycleFirstVert_lt_cycleLastVert γ hC₀_cyc hC₀_int
      let ℐ_hit := ℐ.filter fun C ↦
        pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 t₀ ∧
          pathPos γ.1 t₀ ≤ pathPos γ.1 (cycleLastVert γ C)
      let ℐ' := ℐ.filter fun C ↦ pathPos γ.1 t₀ < pathPos γ.1 (cycleFirstVert γ C)
      have hhit_le : ℐ_hit.card ≤ 4 * n + 1 :=
        card_piercing_le_of_controlledCycles hG γ n ℐ hcycI hdisjI ht₀_γ
      have hcov : ℐ ⊆ ℐ_hit ∪ ℐ' := by
        intro C hC
        have ht_ge : pathPos γ.1 t₀ ≤ pathPos γ.1 (cycleLastVert γ C) := hC₀_min C hC
        by_cases hle : pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 t₀
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hle, ht_ge⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, not_le.mp hle⟩)
      have hC₀_not : C₀ ∉ ℐ' := fun h ↦ by
        have := (Finset.mem_filter.mp h).2
        omega
      have hℐ'_lt : ℐ'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ hC₀_not (heq ▸ hC₀_mem)⟩)
      obtain ⟨k', C', hcard', hmem', hdisj', hord'⟩ := ih ℐ'.card hℐ'_lt ℐ' rfl
        (fun C hC ↦ hcycI C (Finset.filter_subset _ _ hC))
        (hdisjI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      refine ⟨k' + 1, Fin.cons C₀ C', ?_, ?_, ?_, ?_⟩
      · have h1 := Finset.card_le_card hcov
        have h2 := Finset.card_union_le ℐ_hit ℐ'
        have h3 : (4 * n + 1) * (k' + 1) = (4 * n + 1) + (4 * n + 1) * k' := by ring
        omega
      · intro i
        refine Fin.cases hC₀_mem (fun j ↦ Finset.filter_subset _ _ (hmem' j)) i
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          have hj_mem := hmem' j'
          have hne_C : C₀ ≠ C' j' := fun heq ↦ hC₀_not (heq ▸ hj_mem)
          exact hdisjI hC₀_mem (Finset.filter_subset _ _ hj_mem) hne_C
        · refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
          · have hi_mem := hmem' i'
            have hne_C : C' i' ≠ C₀ := fun heq ↦ hC₀_not (heq ▸ hi_mem)
            exact hdisjI (Finset.filter_subset _ _ hi_mem) hC₀_mem hne_C
          · exact hdisj' (fun heq ↦ h (congrArg Fin.succ heq))
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j' _ ↦ ?_) j
          simpa using (Finset.mem_filter.mp (hmem' j')).2
        · refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun j' h ↦ ?_) j
          exact hord' i' j' (Fin.succ_lt_succ_iff.mp h)
    · have hempty : ℐ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      exact ⟨0, Fin.elim0, by simp, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

end VertexDisjointAndPiercing

/-! ## Section 4: Master Hamming Cube Embedding Theorem -/

section MasterHammingEmbedding

private noncomputable def backboneEdges [DecidableEq V] [DecidableEq E] {G : Graph V E} :
    (k : ℕ) → ∀ {u v : V} (γ : G.Walk u v), γ.IsPath →
      (s t : Fin k → V) → (∀ i, s i ∈ γ.support) → (∀ i, t i ∈ γ.support) →
      (∀ i, pathPos γ (s i) < pathPos γ (t i)) →
      (∀ i j : Fin k, i < j → pathPos γ (t i) < pathPos γ (s j)) → Finset E
  | 0, _, _, γ, _, _, _, _, _, _, _ => walkEdgeFinset γ
  | k + 1, _, _, γ, hγ, s, t, hs, ht, hst, hord =>
      let γ_tail := γ.dropUntil (t 0) (ht 0)
      have hγ_tail : γ_tail.IsPath := hγ.dropUntil (ht 0)
      have hs' : ∀ i : Fin k, s i.succ ∈ γ_tail.support := fun i ↦
        (mem_support_dropUntil_iff hγ (ht 0)).mpr
          ⟨hs i.succ, le_of_lt (hord 0 i.succ (Fin.succ_pos i))⟩
      have ht' : ∀ i : Fin k, t i.succ ∈ γ_tail.support := fun i ↦
        (mem_support_dropUntil_iff hγ (ht 0)).mpr
          ⟨ht i.succ, le_of_lt (lt_trans (hord 0 i.succ (Fin.succ_pos i)) (hst i.succ))⟩
      have hst' : ∀ i : Fin k, pathPos γ_tail (s i.succ) < pathPos γ_tail (t i.succ) := fun i ↦ by
        have h1 := pathPos_dropUntil hγ (ht 0) (hs' i)
        have h2 := pathPos_dropUntil hγ (ht 0) (ht' i)
        have h3 := hst i.succ
        dsimp only [γ_tail]
        omega
      have hord' : ∀ i j : Fin k, i < j →
          pathPos γ_tail (t i.succ) < pathPos γ_tail (s j.succ) := fun i j hij ↦ by
        have h1 := pathPos_dropUntil hγ (ht 0) (ht' i)
        have h2 := pathPos_dropUntil hγ (ht 0) (hs' j)
        have h3 := hord i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
        dsimp only [γ_tail]
        omega
      walkEdgeFinset (γ.takeUntil (s 0) (hs 0)) ∪
        backboneEdges k γ_tail hγ_tail (s ∘ Fin.succ) (t ∘ Fin.succ) hs' ht' hst' hord'

private noncomputable def spliceArcs [DecidableEq V] {G : Graph V E} :
    (k : ℕ) → ∀ {u v : V} (γ : G.Walk u v), γ.IsPath →
      (s t : Fin k → V) → (∀ i, s i ∈ γ.support) → (∀ i, t i ∈ γ.support) →
      (∀ i, pathPos γ (s i) < pathPos γ (t i)) →
      (∀ i j : Fin k, i < j → pathPos γ (t i) < pathPos γ (s j)) →
      (∀ i : Fin k, G.Walk (s i) (t i)) → G.Walk u v
  | 0, _, _, γ, _, _, _, _, _, _, _, _ => γ
  | k + 1, _, _, γ, hγ, s, t, hs, ht, hst, hord, A =>
      let γ_tail := γ.dropUntil (t 0) (ht 0)
      have hγ_tail : γ_tail.IsPath := hγ.dropUntil (ht 0)
      have hs' : ∀ i : Fin k, s i.succ ∈ γ_tail.support := fun i ↦
        (mem_support_dropUntil_iff hγ (ht 0)).mpr
          ⟨hs i.succ, le_of_lt (hord 0 i.succ (Fin.succ_pos i))⟩
      have ht' : ∀ i : Fin k, t i.succ ∈ γ_tail.support := fun i ↦
        (mem_support_dropUntil_iff hγ (ht 0)).mpr
          ⟨ht i.succ, le_of_lt (lt_trans (hord 0 i.succ (Fin.succ_pos i)) (hst i.succ))⟩
      have hst' : ∀ i : Fin k, pathPos γ_tail (s i.succ) < pathPos γ_tail (t i.succ) := fun i ↦ by
        have h1 := pathPos_dropUntil hγ (ht 0) (hs' i)
        have h2 := pathPos_dropUntil hγ (ht 0) (ht' i)
        have h3 := hst i.succ
        dsimp only [γ_tail]
        omega
      have hord' : ∀ i j : Fin k, i < j →
          pathPos γ_tail (t i.succ) < pathPos γ_tail (s j.succ) := fun i j hij ↦ by
        have h1 := pathPos_dropUntil hγ (ht 0) (ht' i)
        have h2 := pathPos_dropUntil hγ (ht 0) (hs' j)
        have h3 := hord i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
        dsimp only [γ_tail]
        omega
      (γ.takeUntil (s 0) (hs 0)).append
        ((A 0).append
          (spliceArcs k γ_tail hγ_tail (s ∘ Fin.succ) (t ∘ Fin.succ) hs' ht' hst' hord'
            (fun i ↦ A i.succ)))

private lemma backboneEdges_subset [DecidableEq V] [DecidableEq E] {G : Graph V E} :
    ∀ (k : ℕ) {u v : V} (γ : G.Walk u v) (hγ : γ.IsPath)
      (s t : Fin k → V) (hs : ∀ i, s i ∈ γ.support) (ht : ∀ i, t i ∈ γ.support)
      (hst : ∀ i, pathPos γ (s i) < pathPos γ (t i))
      (hord : ∀ i j : Fin k, i < j → pathPos γ (t i) < pathPos γ (s j)),
      backboneEdges k γ hγ s t hs ht hst hord ⊆ walkEdgeFinset γ := by
  intro k
  induction k with
  | zero =>
    intro _ _ γ _ _ _ _ _ _ _
    exact Finset.Subset.refl _
  | succ k ih =>
    intro u v γ hγ s t hs ht hst hord
    unfold backboneEdges
    refine Finset.union_subset ?_ ?_
    · intro e he
      exact mem_walkEdgeFinset_iff.mpr
        (γ.edges_takeUntil_subset_edges (hs 0) (mem_walkEdgeFinset_iff.mp he))
    · refine (ih _ _ _ _ _ _ _ _).trans ?_
      intro e he
      exact mem_walkEdgeFinset_iff.mpr
        (γ.edges_dropUntil_subset_edges (ht 0) (mem_walkEdgeFinset_iff.mp he))

private lemma spliceArcs_spec [DecidableEq V] [DecidableEq E] {G : Graph V E} [G.Loopless] :
    ∀ (k : ℕ) {u v : V} (γ : G.Walk u v) (hγ : γ.IsPath)
      (s t : Fin k → V) (hs : ∀ i, s i ∈ γ.support) (ht : ∀ i, t i ∈ γ.support)
      (hst : ∀ i, pathPos γ (s i) < pathPos γ (t i))
      (hord : ∀ i j : Fin k, i < j → pathPos γ (t i) < pathPos γ (s j))
      (A : ∀ i : Fin k, G.Walk (s i) (t i))
      (_hA_path : ∀ i, (A i).IsPath)
      (_hA_disj : Pairwise fun i j ↦ ∀ z, z ∈ (A i).support → z ∉ (A j).support)
      (_hA_gamma : ∀ i, ∀ z ∈ (A i).support, z ∈ γ.support →
        pathPos γ (s i) ≤ pathPos γ z ∧ pathPos γ z ≤ pathPos γ (t i)),
      let W := spliceArcs k γ hγ s t hs ht hst hord A
      W.IsPath ∧
      (∀ z ∈ W.support, z ∈ γ.support ∨ ∃ i : Fin k, z ∈ (A i).support) ∧
      walkEdgeFinset W =
        backboneEdges k γ hγ s t hs ht hst hord ∪
          Finset.univ.biUnion (fun i ↦ walkEdgeFinset (A i)) ∧
      Disjoint (backboneEdges k γ hγ s t hs ht hst hord)
        (Finset.univ.biUnion fun i ↦ walkEdgeFinset (A i)) := by
  intro k
  induction k with
  | zero =>
    intro u v γ hγ s t hs ht hst hord A _ _ _
    refine ⟨hγ, fun z hz ↦ Or.inl hz, by simp [spliceArcs, backboneEdges], by simp [backboneEdges]⟩
  | succ k ih =>
    intro u v γ hγ s t hs ht hst hord A hA_path hA_disj hA_gamma
    set γ_tail := γ.dropUntil (t 0) (ht 0)
    have hγ_tail : γ_tail.IsPath := hγ.dropUntil (ht 0)
    have hs' : ∀ i : Fin k, s i.succ ∈ γ_tail.support := fun i ↦
      (mem_support_dropUntil_iff hγ (ht 0)).mpr
        ⟨hs i.succ, le_of_lt (hord 0 i.succ (Fin.succ_pos i))⟩
    have ht' : ∀ i : Fin k, t i.succ ∈ γ_tail.support := fun i ↦
      (mem_support_dropUntil_iff hγ (ht 0)).mpr
        ⟨ht i.succ, le_of_lt (lt_trans (hord 0 i.succ (Fin.succ_pos i)) (hst i.succ))⟩
    have hst' : ∀ i : Fin k, pathPos γ_tail (s i.succ) < pathPos γ_tail (t i.succ) := fun i ↦ by
      have h1 := pathPos_dropUntil hγ (ht 0) (hs' i)
      have h2 := pathPos_dropUntil hγ (ht 0) (ht' i)
      have h3 := hst i.succ
      dsimp only [γ_tail]
      omega
    have hord' : ∀ i j : Fin k, i < j →
        pathPos γ_tail (t i.succ) < pathPos γ_tail (s j.succ) := fun i j hij ↦ by
      have h1 := pathPos_dropUntil hγ (ht 0) (ht' i)
      have h2 := pathPos_dropUntil hγ (ht 0) (hs' j)
      have h3 := hord i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only [γ_tail]
      omega
    have hA_gamma' : ∀ i : Fin k, ∀ z ∈ (A i.succ).support, z ∈ γ_tail.support →
        pathPos γ_tail (s i.succ) ≤ pathPos γ_tail z ∧
          pathPos γ_tail z ≤ pathPos γ_tail (t i.succ) := by
      intro i z hzA hzt
      have hzγ : z ∈ γ.support := γ.support_dropUntil_subset_support (ht 0) hzt
      have hbounds := hA_gamma i.succ z hzA hzγ
      have h1 := pathPos_dropUntil hγ (ht 0) (hs' i)
      have h2 := pathPos_dropUntil hγ (ht 0) hzt
      have h3 := pathPos_dropUntil hγ (ht 0) (ht' i)
      dsimp only [γ_tail]
      omega
    have hrest := ih γ_tail hγ_tail (s ∘ Fin.succ) (t ∘ Fin.succ) hs' ht' hst' hord'
      (fun i ↦ A i.succ) (fun i ↦ hA_path i.succ)
      (fun i j hij ↦ hA_disj (fun h ↦ hij (Fin.succ_injective _ h))) hA_gamma'
    set rest := spliceArcs k γ_tail hγ_tail (s ∘ Fin.succ) (t ∘ Fin.succ) hs' ht' hst' hord'
      (fun i ↦ A i.succ)
    set pre := γ.takeUntil (s 0) (hs 0)
    have hW_eq : spliceArcs (k + 1) γ hγ s t hs ht hst hord A =
        pre.append ((A 0).append rest) := rfl
    have hB_eq : backboneEdges (k + 1) γ hγ s t hs ht hst hord =
        walkEdgeFinset pre ∪
          backboneEdges k γ_tail hγ_tail (s ∘ Fin.succ) (t ∘ Fin.succ) hs' ht' hst' hord' := rfl
    -- 1. `IsPath`
    have hA0_rest : ((A 0).append rest).IsPath := by
      refine walk_append_isPath_of_inter_eq (hA_path 0) hrest.1 fun z hzA0 hzrest ↦ ?_
      rcases hrest.2.1 z hzrest with hzt | ⟨i, hzi⟩
      · obtain ⟨hzγ, hge⟩ := (mem_support_dropUntil_iff hγ (ht 0)).mp hzt
        have hle := (hA_gamma 0 z hzA0 hzγ).2
        exact eq_of_pathPos_eq hzγ (ht 0) (le_antisymm hle hge)
      · exact absurd hzi (hA_disj (Fin.succ_ne_zero i).symm z hzA0)
    have hW_path : (pre.append ((A 0).append rest)).IsPath := by
      refine walk_append_isPath_of_inter_eq (hγ.takeUntil (hs 0)) hA0_rest fun z hzpre hzAR ↦ ?_
      obtain ⟨hzγ, hle⟩ := (mem_support_takeUntil_iff hγ (hs 0)).mp hzpre
      rcases (mem_support_append (A 0) rest z).mp hzAR with hzA0 | hzrest
      · have hge := (hA_gamma 0 z hzA0 hzγ).1
        exact eq_of_pathPos_eq hzγ (hs 0) (le_antisymm hle hge)
      · rcases hrest.2.1 z hzrest with hzt | ⟨i, hzi⟩
        · obtain ⟨_, hge⟩ := (mem_support_dropUntil_iff hγ (ht 0)).mp hzt
          have := hst 0
          omega
        · have hge := (hA_gamma i.succ z hzi hzγ).1
          have h1 := hst 0
          have h2 := hord 0 i.succ (Fin.succ_pos i)
          omega
    -- 2. Support containment
    have hW_sup : ∀ z ∈ (pre.append ((A 0).append rest)).support,
        z ∈ γ.support ∨ ∃ i : Fin (k + 1), z ∈ (A i).support := by
      intro z hz
      rcases (mem_support_append pre ((A 0).append rest) z).mp hz with hzpre | hzAR
      · exact Or.inl (γ.support_takeUntil_subset_support (hs 0) hzpre)
      · rcases (mem_support_append (A 0) rest z).mp hzAR with hzA0 | hzrest
        · exact Or.inr ⟨0, hzA0⟩
        · rcases hrest.2.1 z hzrest with hzt | ⟨i, hzi⟩
          · exact Or.inl (γ.support_dropUntil_subset_support (ht 0) hzt)
          · exact Or.inr ⟨i.succ, hzi⟩
    -- 3. Edge finset equality
    have hW_edges : walkEdgeFinset (pre.append ((A 0).append rest)) =
        backboneEdges (k + 1) γ hγ s t hs ht hst hord ∪
          Finset.univ.biUnion (fun i : Fin (k + 1) ↦ walkEdgeFinset (A i)) := by
      rw [walkEdgeFinset_append, walkEdgeFinset_append, hrest.2.2.1, hB_eq]
      ext e
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Fin.exists_fin_succ]
      tauto
    -- 4. Disjointness of `backboneEdges` and `biUnion A`
    have hW_disj : Disjoint (backboneEdges (k + 1) γ hγ s t hs ht hst hord)
        (Finset.univ.biUnion fun i : Fin (k + 1) ↦ walkEdgeFinset (A i)) := by
      rw [hB_eq, Finset.disjoint_left]
      intro e heB heA
      obtain ⟨j, -, heAj⟩ := Finset.mem_biUnion.mp heA
      have heAj' : e ∈ (A j).edges := mem_walkEdgeFinset_iff.mp heAj
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet ((A j).edges_subset_edgeSet heAj')
      have haAj : a ∈ (A j).support := (A j).mem_support_of_isLink_of_mem_edges hab heAj'
      have hbAj : b ∈ (A j).support := (A j).mem_support_of_isLink_of_mem_edges hab.symm heAj'
      rcases Finset.mem_union.mp heB with hePre | heTail
      · have hePre' : e ∈ pre.edges := mem_walkEdgeFinset_iff.mp hePre
        have haPre := (mem_support_takeUntil_iff hγ (hs 0)).mp
          (pre.mem_support_of_isLink_of_mem_edges hab hePre')
        have hbPre := (mem_support_takeUntil_iff hγ (hs 0)).mp
          (pre.mem_support_of_isLink_of_mem_edges hab.symm hePre')
        have haGe := (hA_gamma j a haAj haPre.1).1
        have hbGe := (hA_gamma j b hbAj hbPre.1).1
        have hsj_ge : pathPos γ (s 0) ≤ pathPos γ (s j) := by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact le_rfl
          · exact le_of_lt (lt_trans (hst 0) (hord 0 j'.succ (Fin.succ_pos j')))
        exact hab.ne (eq_of_pathPos_eq haPre.1 hbPre.1 (by omega))
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · have heTail' : e ∈ γ_tail.edges :=
            mem_walkEdgeFinset_iff.mp (backboneEdges_subset k γ_tail hγ_tail _ _ _ _ _ _ heTail)
          have haT := (mem_support_dropUntil_iff hγ (ht 0)).mp
            (γ_tail.mem_support_of_isLink_of_mem_edges hab heTail')
          have hbT := (mem_support_dropUntil_iff hγ (ht 0)).mp
            (γ_tail.mem_support_of_isLink_of_mem_edges hab.symm heTail')
          have haLe := (hA_gamma 0 a haAj haT.1).2
          have hbLe := (hA_gamma 0 b hbAj hbT.1).2
          exact hab.ne (eq_of_pathPos_eq haT.1 hbT.1 (by omega))
        · exact Finset.disjoint_left.mp hrest.2.2.2 heTail
            (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', heAj⟩)
    rw [hW_eq]
    exact ⟨hW_path, hW_sup, hW_edges, hW_disj⟩

/-- Multi-cycle splicing Hamming cube embedding: given `k` pairwise vertex-disjoint cycles of
length `≤ n` intersecting `γ` with strictly ordered disjoint `[s_i, t_i]` intervals along `γ`,
splicing their two arcs yields a `(2, n)`-bilipschitz map into `EndpointSimplePath G v₀ v`. -/
theorem exists_hammingCube_embedding_of_disjoint_interval_cycles [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (k n : ℕ) (C : Fin k → Finset E)
    (hcyc : ∀ i, IsCycleEdgeFinset G (C i) ∧ (C i).card ≤ n ∧
      PathIntersectsCycle γ.edgeFinset (C i))
    (hdisj : Pairwise fun i j ↦ Disjoint (cycleVertexFinset G (C i)) (cycleVertexFinset G (C j)))
    (hord : ∀ i j : Fin k, i < j →
      pathPos γ.1 (cycleLastVert γ (C i)) < pathPos γ.1 (cycleFirstVert γ (C j))) :
    ∃ f : HammingCube k → EndpointSimplePath G v₀ v,
      ∀ x y : HammingCube k,
        2 * dist x y ≤ (((f x).edgeFinset ∆ (f y).edgeFinset).card : ℝ) ∧
          (((f x).edgeFinset ∆ (f y).edgeFinset).card : ℝ) ≤ (n : ℝ) * dist x y := by
  classical
  let s : Fin k → V := fun i ↦ cycleFirstVert γ (C i)
  let t : Fin k → V := fun i ↦ cycleLastVert γ (C i)
  have hs : ∀ i, s i ∈ γ.1.support := fun i ↦ (cycleFirstVert_spec γ (hcyc i).1 (hcyc i).2.2).2.1
  have ht : ∀ i, t i ∈ γ.1.support := fun i ↦ (cycleLastVert_spec γ (hcyc i).1 (hcyc i).2.2).2.1
  have hst : ∀ i, pathPos γ.1 (s i) < pathPos γ.1 (t i) := fun i ↦
    pathPos_cycleFirstVert_lt_cycleLastVert γ (hcyc i).1 (hcyc i).2.2
  have hpair : ∀ i : Fin k,
      ∃ (A₀ A₁ : G.Walk (s i) (t i)),
        A₀.IsPath ∧ A₁.IsPath ∧
        Disjoint (walkEdgeFinset A₀) (walkEdgeFinset A₁) ∧
        walkEdgeFinset A₀ ∪ walkEdgeFinset A₁ = C i ∧
        (∀ z ∈ A₀.support, z ∈ cycleVertexFinset G (C i)) ∧
        (∀ z ∈ A₁.support, z ∈ cycleVertexFinset G (C i)) := fun i ↦ by
    obtain ⟨A₀, A₁, _, _, h₀, h₁, _, hde, hu, hsup, _, _, _⟩ :=
      exists_splice_pair_of_cycle γ (hcyc i).1 (hcyc i).2.2
    exact ⟨A₀, A₁, h₀, h₁, hde, hu, fun z hz ↦ (hsup z).mp (Or.inl hz),
      fun z hz ↦ (hsup z).mp (Or.inr hz)⟩
  let A₀ : ∀ i : Fin k, G.Walk (s i) (t i) := fun i ↦ Classical.choose (hpair i)
  let A₁ : ∀ i : Fin k, G.Walk (s i) (t i) := fun i ↦
    Classical.choose (Classical.choose_spec (hpair i))
  have hA_spec : ∀ i : Fin k,
      (A₀ i).IsPath ∧ (A₁ i).IsPath ∧
      Disjoint (walkEdgeFinset (A₀ i)) (walkEdgeFinset (A₁ i)) ∧
      walkEdgeFinset (A₀ i) ∪ walkEdgeFinset (A₁ i) = C i ∧
      (∀ z ∈ (A₀ i).support, z ∈ cycleVertexFinset G (C i)) ∧
      (∀ z ∈ (A₁ i).support, z ∈ cycleVertexFinset G (C i)) := fun i ↦
    Classical.choose_spec (Classical.choose_spec (hpair i))
  let Ax : HammingCube k → ∀ i : Fin k, G.Walk (s i) (t i) := fun x i ↦
    if Hamming.ofHamming x i = 0 then A₀ i else A₁ i
  have hAx_path : ∀ x i, (Ax x i).IsPath := fun x i ↦ by
    dsimp only [Ax]; split_ifs
    · exact (hA_spec i).1
    · exact (hA_spec i).2.1
  have hAx_C : ∀ x i, ∀ z ∈ (Ax x i).support, z ∈ cycleVertexFinset G (C i) := fun x i z hz ↦ by
    dsimp only [Ax] at hz; split_ifs at hz
    · exact (hA_spec i).2.2.2.2.1 z hz
    · exact (hA_spec i).2.2.2.2.2 z hz
  have hAx_disj : ∀ x, Pairwise fun i j ↦ ∀ z, z ∈ (Ax x i).support → z ∉ (Ax x j).support :=
    fun x i j hij z hzi hzj ↦
      Finset.disjoint_left.mp (hdisj hij) (hAx_C x i z hzi) (hAx_C x j z hzj)
  have hAx_gamma : ∀ x i, ∀ z ∈ (Ax x i).support, z ∈ γ.1.support →
      pathPos γ.1 (s i) ≤ pathPos γ.1 z ∧ pathPos γ.1 z ≤ pathPos γ.1 (t i) := fun x i z hz hzγ ↦
    ⟨(cycleFirstVert_spec γ (hcyc i).1 (hcyc i).2.2).2.2 z (hAx_C x i z hz) hzγ,
      (cycleLastVert_spec γ (hcyc i).1 (hcyc i).2.2).2.2 z (hAx_C x i z hz) hzγ⟩
  have hsplice : ∀ x : HammingCube k,
      let W := spliceArcs k γ.1 γ.2 s t hs ht hst hord (Ax x)
      W.IsPath ∧
      walkEdgeFinset W =
        backboneEdges k γ.1 γ.2 s t hs ht hst hord ∪
          Finset.univ.biUnion (fun i ↦ walkEdgeFinset (Ax x i)) ∧
      Disjoint (backboneEdges k γ.1 γ.2 s t hs ht hst hord)
        (Finset.univ.biUnion fun i ↦ walkEdgeFinset (Ax x i)) := fun x ↦ by
    have h := spliceArcs_spec k γ.1 γ.2 s t hs ht hst hord (Ax x)
      (hAx_path x) (hAx_disj x) (hAx_gamma x)
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  let f : HammingCube k → EndpointSimplePath G v₀ v := fun x ↦
    ⟨spliceArcs k γ.1 γ.2 s t hs ht hst hord (Ax x), (hsplice x).1⟩
  let B := backboneEdges k γ.1 γ.2 s t hs ht hst hord
  let E₀ := B ∪ Finset.univ.biUnion (fun i ↦ walkEdgeFinset (A₀ i))
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    obtain ⟨u, _, c, hc, hwe⟩ := isCycleEdgeFinset_iff.mp (hcyc i).1
    have hei' : e ∈ c.edges := mem_walkEdgeFinset_iff.mp (hwe.symm ▸ hei)
    obtain ⟨a, _, hab⟩ := G.exists_isLink_of_mem_edgeSet (c.edges_subset_edgeSet hei')
    have hai : a ∈ cycleVertexFinset G (C i) :=
      (mem_cycleVertexFinset_iff_exists_inc (hcyc i).1 a).mpr ⟨e, hei, hab.inc_left⟩
    have haj : a ∈ cycleVertexFinset G (C j) :=
      (mem_cycleVertexFinset_iff_exists_inc (hcyc j).1 a).mpr ⟨e, hej, hab.inc_left⟩
    exact Finset.disjoint_left.mp (hdisj hij) hai haj
  have hB_disj_C : ∀ i : Fin k, Disjoint B (C i) := by
    intro i
    rw [← (hA_spec i).2.2.2.1, Finset.disjoint_union_right]
    have h0 : Disjoint B (Finset.univ.biUnion fun j ↦ walkEdgeFinset (Ax 0 j)) :=
      (hsplice 0).2.2
    let x1 : HammingCube k := Hamming.toHamming (fun _ ↦ (1 : ZMod 2))
    have h1 : Disjoint B (Finset.univ.biUnion fun j ↦ walkEdgeFinset (Ax x1 j)) :=
      (hsplice x1).2.2
    constructor
    · refine h0.mono_right fun e he ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simpa [Ax] using he
    · refine h1.mono_right fun e he ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have hne1 : (1 : ZMod 2) ≠ 0 := one_ne_zero
      simpa [Ax, x1, hne1] using he
  have hfx_eq : ∀ x : HammingCube k,
      (f x).edgeFinset =
        E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ 0).biUnion C := by
    intro x
    have hfe : (f x).edgeFinset = B ∪ Finset.univ.biUnion (fun i ↦ walkEdgeFinset (Ax x i)) := by
      have h1 : (f x).edgeFinset = walkEdgeFinset (f x).1 := by ext a; simp
      rw [h1]
      exact (hsplice x).2.1
    rw [hfe]
    ext e
    simp only [E₀, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (heB | ⟨i, heAxi⟩)
      · refine Or.inl ⟨Or.inl heB, ?_⟩
        rintro ⟨i, -, heCi⟩
        exact Finset.disjoint_left.mp (hB_disj_C i) heB heCi
      · dsimp only [Ax] at heAxi
        by_cases hx0 : Hamming.ofHamming x i = 0
        · rw [ite_eq_left hx0] at heAxi
          refine Or.inl ⟨Or.inr ⟨i, heAxi⟩, ?_⟩
          rintro ⟨j, hxj, heCj⟩
          have hij : i = j := by
            by_contra hne
            have heCi : e ∈ C i := by
              rw [← (hA_spec i).2.2.2.1]
              exact Finset.mem_union_left _ heAxi
            exact Finset.disjoint_left.mp (hC_disj hne) heCi heCj
          subst hij
          exact hxj hx0
        · rw [ite_eq_right hx0] at heAxi
          have heCi : e ∈ C i := by
            rw [← (hA_spec i).2.2.2.1]
            exact Finset.mem_union_right _ heAxi
          refine Or.inr ⟨⟨i, hx0, heCi⟩, ?_⟩
          rintro (heB | ⟨j, heA0j⟩)
          · exact Finset.disjoint_left.mp (hB_disj_C i) heB heCi
          · have hij : i = j := by
              by_contra hne
              have heCj : e ∈ C j := by
                rw [← (hA_spec j).2.2.2.1]
                exact Finset.mem_union_left _ heA0j
              exact Finset.disjoint_left.mp (hC_disj hne) heCi heCj
            subst hij
            exact Finset.disjoint_left.mp (hA_spec i).2.2.1 heA0j heAxi
    · rintro (⟨heB | ⟨i, heA0i⟩, hnotC⟩ | ⟨⟨i, hxi, heCi⟩, hnotE0⟩)
      · exact Or.inl heB
      · refine Or.inr ⟨i, ?_⟩
        have hx0 : Hamming.ofHamming x i = 0 := by
          by_contra hne
          have heCi : e ∈ C i := by
            rw [← (hA_spec i).2.2.2.1]
            exact Finset.mem_union_left _ heA0i
          exact hnotC ⟨i, hne, heCi⟩
        simpa [Ax, hx0] using heA0i
      · refine Or.inr ⟨i, ?_⟩
        have heA1i : e ∈ walkEdgeFinset (A₁ i) := by
          rw [← (hA_spec i).2.2.2.1, Finset.mem_union] at heCi
          exact heCi.resolve_left fun hA0 ↦ hnotE0 (Or.inr ⟨i, hA0⟩)
        simpa [Ax, hxi] using heA1i
  refine ⟨f, fun x y ↦ ?_⟩
  rw [hfx_eq x, hfx_eq y]
  exact card_symmDiff_biUnion_bounds E₀ C hC_disj
    (fun i ↦ ⟨two_le_card_of_isCycleEdgeFinset (hcyc i).1, (hcyc i).2.1⟩) x y

/-- Explicit computable threshold for extracting a `k`-dimensional Hamming cube embedding from
cycles of length `≤ n` with distinct `(cycleFirstVert, cycleLastVert)` pairs on `γ`. -/
def extractionThreshold (n k : ℕ) : ℕ :=
  ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) * k

/-- **Master Cycle Extraction Theorem**: in any loopless graph with controlled cycles (without
any vertex-degree bound), if a path `γ : EndpointSimplePath G v₀ v` is intersected by at least
`extractionThreshold n k` cycles of length `≤ n` having pairwise distinct
`(cycleFirstVert, cycleLastVert)` pairs, then `EndpointSimplePath G v₀ v` admits a
`(2, n)`-bilipschitz symmetric-difference embedding of `HammingCube k`. -/
theorem exists_hammingCube_embedding_of_distinct_endpoint_cycles [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n k : ℕ) (ℱ : Finset (Finset E))
    (hcyc : ∀ C ∈ ℱ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C)
    (hinj : Set.InjOn (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) (ℱ : Set (Finset E)))
    (hcard : extractionThreshold n k ≤ ℱ.card) :
    ∃ f : HammingCube k → EndpointSimplePath G v₀ v,
      ∀ x y : HammingCube k,
        2 * dist x y ≤ (((f x).edgeFinset ∆ (f y).edgeFinset).card : ℝ) ∧
          (((f x).edgeFinset ∆ (f y).edgeFinset).card : ℝ) ≤ (n : ℝ) * dist x y := by
  obtain ⟨ℐ, hℐ_sub, hℐ_disj, hℐ_card⟩ :=
    exists_pairwise_vertexDisjoint_cycles hG γ n ℱ hcyc hinj
  obtain ⟨k', C', hk'_card, hC'_mem, hC'_disj, hC'_ord⟩ :=
    exists_disjoint_interval_cycles hG γ n ℐ
      (fun C hC ↦ hcyc C (hℐ_sub hC)) hℐ_disj
  have hk_le : k ≤ k' := by
    have hmul : ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) * k ≤
        ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) * k' := by
      unfold extractionThreshold at hcard
      calc
        ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) * k ≤ ℱ.card := hcard
        _ ≤ ((n * bfsBound n) ^ 2 + 1) * ℐ.card := hℐ_card
        _ ≤ ((n * bfsBound n) ^ 2 + 1) * ((4 * n + 1) * k') :=
            Nat.mul_le_mul_left _ hk'_card
        _ = ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) * k' := by ring
    have hpos : 0 < ((n * bfsBound n) ^ 2 + 1) * (4 * n + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact Nat.le_of_mul_le_mul_left hmul hpos
  let C : Fin k → Finset E := fun i ↦ C' (Fin.castLE hk_le i)
  refine exists_hammingCube_embedding_of_disjoint_interval_cycles γ k n C
    (fun i ↦ hcyc _ (hℐ_sub (hC'_mem (Fin.castLE hk_le i))))
    (fun i j hij ↦ hC'_disj (fun h ↦ hij (Fin.castLE_injective hk_le h)))
    (fun i j hij ↦ hC'_ord _ _ (Fin.mk_lt_mk.mpr hij))

end MasterHammingEmbedding

end Papers.arxiv_2511_15855
