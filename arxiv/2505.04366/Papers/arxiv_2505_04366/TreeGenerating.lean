module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.RootedForest

/-!
# Rooted Tree Generating Function Estimates

Formalization of the bounded-degree generating function estimates in Section 3
of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

Re-exports all definitions and foundational theorems from `Papers.arxiv_2505_04366.RootedForest`.

## Main declarations

- **Canonical argument**: `treeGenArg`, `treeGenArg_eq_div_pow`.
- **Rooted and stable tree estimates**:
  `rootedTreeGenFun_le`, `rootedTreeGenFun_div_pow_le`, `stableRootedTreeGenFun_le`.
- **Large rooted tree estimates**:
  `largeRootedTreeGenFun_le`, `largeRootedTreeGenFun_div_pow_le`.
- **Witnesses on $C_4$**: `isClawFree_cycleGraph_four`, `cycleGraph_four_treeGenFun_witness`.

## Source correspondence

- `\label{lem:tree}`: `rootedTreeGenFun_le`, `rootedTreeGenFun_div_pow_le`,
  `stableRootedTreeGenFun_le`.
- `\label{lem:large_rooted_tree}`: `largeRootedTreeGenFun_le`, `largeRootedTreeGenFun_div_pow_le`.

## Formalization notes

None (`stableRootedTreeGenFun_le` holds more generally for `1 ≤ Δ`).
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 5. Bounded-Degree Generating Function Bounds -/

section GeneratingBounds

variable {V : Type*}

/-- Canonical tree-generating-function argument
$x(\Delta, b) = b (1 + b / (\Delta - 1))^{-(\Delta - 1)} / (\Delta - 1)$. -/
noncomputable def treeGenArg (Δ : ℕ) (b : ℝ) : ℝ :=
  b * (1 + b / (Δ - 1 : ℝ)) ^ (-((Δ - 1 : ℕ) : ℝ)) / (Δ - 1 : ℝ)
lemma treeGenArg_def (Δ : ℕ) (b : ℝ) :
    treeGenArg Δ b = b * (1 + b / (Δ - 1 : ℝ)) ^ (-((Δ - 1 : ℕ) : ℝ)) / (Δ - 1 : ℝ) := by rfl

private lemma treeGenArg_pos_props {Δ : ℕ} (hΔ : 2 ≤ Δ) {b : ℝ} (hb : 0 ≤ b) :
    (0 : ℝ) < (Δ - 1 : ℝ) ∧ 1 ≤ 1 + b / (Δ - 1 : ℝ) ∧
      0 ≤ b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) := by
  have hΔpos : (0 : ℝ) < (Δ - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hf1 : 1 ≤ 1 + b / (Δ - 1 : ℝ) := le_add_of_nonneg_right (div_nonneg hb hΔpos.le)
  exact ⟨hΔpos, hf1, div_nonneg hb (mul_nonneg hΔpos.le (pow_nonneg (zero_le_one.trans hf1) _))⟩

/-- For `2 ≤ Δ` and `0 ≤ b`, `treeGenArg Δ b` equals
$b / ((\Delta - 1) (1 + b / (\Delta - 1))^{\Delta - 1})$. -/
theorem treeGenArg_eq_div_pow {Δ : ℕ} (hΔ : 2 ≤ Δ) {b : ℝ} (hb : 0 ≤ b) :
    treeGenArg Δ b = b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) := by
  obtain ⟨_, hf1, _⟩ := treeGenArg_pos_props hΔ hb
  rw [treeGenArg_def, Real.rpow_neg (zero_le_one.trans hf1), Real.rpow_natCast]; field_simp

private def rootDeleteEdges (v : V) (F : Set (Sym2 V)) : Set (Sym2 ({v}ᶜ : Set V)) :=
  {e | Sym2.map Subtype.val e ∈ F}

private abbrev complHom (v : V) (F : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (rootDeleteEdges v F) →g SimpleGraph.fromEdgeSet F :=
  ⟨Subtype.val, fun hab ↦ ⟨hab.1, Subtype.coe_ne_coe.mpr hab.2⟩⟩

private lemma walk_map_compl_isPath {F : Set (Sym2 V)} {v : V} {a b : ({v}ᶜ : Set V)}
    (p' : (SimpleGraph.fromEdgeSet (rootDeleteEdges v F)).Walk a b) (hp' : p'.IsPath) :
    (p'.map (complHom v F)).IsPath ∧ v ∉ (p'.map (complHom v F)).support := by
  refine ⟨hp'.map Subtype.val_injective, fun h ↦ ?_⟩
  obtain ⟨z, -, hzv⟩ := List.mem_map.mp (Walk.support_map (complHom v F) p' ▸ h); exact z.2 hzv

private lemma rootSplit_isRootedForestOn {G : SimpleGraph V} (v : V) {F : Set (Sym2 V)}
    (hF : IsRootedTreeAt G v F) :
    IsRootedForestOn (G.induce ({v}ᶜ : Set V))
      {u : ({v}ᶜ : Set V) | G.Adj v u.1 ∧ s(v, u.1) ∈ F} (rootDeleteEdges v F) := by
  let G' := G.induce ({v}ᶜ : Set V); let F' := rootDeleteEdges v F
  obtain ⟨hFsub, hFacyc, -⟩ := isRootedTreeAt_iff.mp hF
  have hadjF : ∀ u : ({v}ᶜ : Set V), G.Adj v u.1 ∧ s(v, u.1) ∈ F →
      (SimpleGraph.fromEdgeSet F).Adj v u.1 := fun _ hu ↦ ⟨hu.2, hu.1.ne⟩
  rw [isRootedForestOn_iff]
  refine ⟨fun e he ↦ ?_, hFacyc.comap (complHom v F) Subtype.val_injective,
    fun e he ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ⟨p'⟩ ↦ ?_⟩
  · induction e using Sym2.ind with | _ a b =>
    exact G'.mem_edgeSet.mpr (G.mem_edgeSet.mp (hFsub he))
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨p, hp⟩ := (hF.reachable_of_mem_edge he (Sym2.mem_mk_left a.1 b.1)).exists_isPath
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm a.2)
    let w := p.snd; have hadj : (SimpleGraph.fromEdgeSet F).Adj v w := p.adj_snd hnil
    let q := p.tail; have hcons : Walk.cons hadj q = p := p.cons_tail_eq hnil
    have hvnot : v ∉ q.support := by
      have hnd := (hcons ▸ hp).support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hsupp : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hvnot (hzv ▸ hz)
    refine ⟨a, Sym2.mem_mk_left a b, ⟨w, hadj.ne.symm⟩,
      ⟨G.mem_edgeSet.mp (hFsub hadj.1), hadj.1⟩,
      ⟨(q.induce _ hsupp).transfer _ fun e' he' ↦ ?_⟩⟩
    have hed := (q.induce _ hsupp).edges_subset_edgeSet he'
    induction e' using Sym2.ind with | _ x y =>
    have hxy := ((SimpleGraph.fromEdgeSet F).induce _).mem_edgeSet.mp hed
    exact (SimpleGraph.fromEdgeSet F').mem_edgeSet.mpr
      ⟨hxy.1, fun h ↦ hxy.2 (congrArg Subtype.val h)⟩
  · classical
    obtain ⟨hp, hvnot⟩ := walk_map_compl_isPath p'.toPath.1 p'.toPath.2
    have hq₁ : (Walk.cons (hadjF u₁ hu₁) (p'.toPath.1.map (complHom v F))).IsPath := hp.cons hvnot
    have hq₂ : (Walk.cons (hadjF u₂ hu₂) .nil).IsPath := Walk.IsPath.nil.cons (fun h ↦ u₂.2 (by
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h ▸ Set.mem_singleton v))
    have heq := congrArg (fun q : (SimpleGraph.fromEdgeSet F).Path v u₂.1 ↦ q.1.length)
      (hFacyc.subsingleton_path v u₂.1 |>.elim ⟨_, hq₁⟩ ⟨_, hq₂⟩)
    simp only [Walk.length_cons, Walk.length_nil, Walk.length_map] at heq
    have hpos : 0 < p'.toPath.1.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
    omega

private lemma rootSplit_isStableRootedForestOn {G : SimpleGraph V} (v : V) {F : Set (Sym2 V)}
    (hF : IsStableRootedTreeAt G v F) :
    IsStableRootedForestOn (G.induce ({v}ᶜ : Set V))
      {u : ({v}ᶜ : Set V) | G.Adj v u.1 ∧ s(v, u.1) ∈ F} (rootDeleteEdges v F) := by
  rw [isStableRootedForestOn_iff]
  refine ⟨rootSplit_isRootedForestOn v hF.isRootedTreeAt, fun u hu k x hx y hy hxy hadj ↦ ?_⟩
  let F' := rootDeleteEdges v F
  have hadjvu : (SimpleGraph.fromEdgeSet F).Adj v u.1 := ⟨hu.2, hu.1.ne⟩
  have hdist : ∀ z : ({v}ᶜ : Set V), (SimpleGraph.fromEdgeSet F').Reachable u z →
      (SimpleGraph.fromEdgeSet F').dist u z = k →
      (SimpleGraph.fromEdgeSet F).Reachable v z.1 ∧
        (SimpleGraph.fromEdgeSet F).dist v z.1 = k + 1 := by
    intro z hrz hdz; obtain ⟨p', hp', hlen⟩ := hrz.exists_path_of_dist
    obtain ⟨hp, hvnot⟩ := walk_map_compl_isPath p' hp'
    let q : (SimpleGraph.fromEdgeSet F).Walk v z.1 := Walk.cons hadjvu (p'.map (complHom v F))
    have hrF : (SimpleGraph.fromEdgeSet F).Reachable v z.1 := ⟨q⟩
    obtain ⟨r, hr, hrlen⟩ := hrF.exists_path_of_dist
    have hreq : r = q := congrArg Subtype.val
      ((isRootedTreeAt_iff.mp hF.isRootedTreeAt).2.1.subsingleton_path v z.1 |>.elim
        ⟨r, hr⟩ ⟨q, hp.cons hvnot⟩)
    refine ⟨hrF, ?_⟩; rw [← hrlen, hreq]; dsimp [q]; rw [Walk.length_map, hlen, hdz]
  exact (isStableRootedTreeAt_iff.mp hF).2 (k + 1) (hdist x hx.1 hx.2) (hdist y hy.1 hy.2)
    (Subtype.coe_ne_coe.mpr hxy) hadj

private lemma rootSplit_ncard [Finite V] {G : SimpleGraph V} (v : V) {F : Set (Sym2 V)}
    (hF : IsRootedTreeAt G v F) :
    F.ncard = {u : V | G.Adj v u ∧ s(v, u) ∈ F}.ncard + (rootDeleteEdges v F).ncard := by
  let S : Set V := {u : V | G.Adj v u ∧ s(v, u) ∈ F}
  let F₁ : Set (Sym2 V) := {e ∈ F | v ∈ e}; let F₂ : Set (Sym2 V) := {e ∈ F | v ∉ e}
  have hunion : F₁ ∪ F₂ = F := by
    ext e; simp only [F₁, F₂, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint F₁ F₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hF1 : F₁.ncard = S.ncard := by
    have him : (fun u : V ↦ s(v, u)) '' S = F₁ := by
      ext e; simp only [Set.mem_image, F₁, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨hu.2, Sym2.mem_mk_left v u⟩, fun ⟨he, hv⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨b, ⟨G.mem_edgeSet.mp ((isRootedTreeAt_iff.mp hF).1 he), he⟩, rfl⟩
      · exact ⟨a, ⟨(G.mem_edgeSet.mp ((isRootedTreeAt_iff.mp hF).1 he)).symm,
          by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
    rw [← him, Set.InjOn.ncard_image]
    intro u₁ hu₁ u₂ _ heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact False.elim (hu₁.1.ne h.symm)
  have hF2 : F₂.ncard = (rootDeleteEdges v F).ncard := by
    have him : Sym2.map Subtype.val '' (rootDeleteEdges v F) = F₂ := by
      ext e; simp only [Set.mem_image, rootDeleteEdges, F₂, Set.mem_ofPred_eq]
      refine ⟨fun ⟨e', he', heq⟩ ↦ heq ▸ ⟨he', ?_⟩, fun ⟨he, hv⟩ ↦ ?_⟩
      · induction e' using Sym2.ind with | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff]
        rintro (hva | hvb) <;> [exact a.2 hva.symm; exact b.2 hvb.symm]
      · induction e using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)⟩,
          ⟨b, fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)⟩), he, rfl⟩
    rw [← him, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  conv_lhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hF1, hF2]

private lemma rootSplit_inj {G : SimpleGraph V} (v : V) {F₁ F₂ : Set (Sym2 V)}
    (hF₁ : IsRootedTreeAt G v F₁) (hF₂ : IsRootedTreeAt G v F₂)
    (hS : {u : V | G.Adj v u ∧ s(v, u) ∈ F₁} = {u : V | G.Adj v u ∧ s(v, u) ∈ F₂})
    (hD : rootDeleteEdges v F₁ = rootDeleteEdges v F₂) : F₁ = F₂ := by
  ext e; by_cases hv : v ∈ e
  · induction e using Sym2.ind with | _ a b =>
    have hmem : ∀ F, IsRootedTreeAt G v F →
        (s(a, b) ∈ F ↔ ∃ u ∈ {u : V | G.Adj v u ∧ s(v, u) ∈ F}, s(v, u) = s(a, b)) := by
      intro F hF; refine ⟨fun he ↦ ?_, fun ⟨u, hu, heq⟩ ↦ heq ▸ hu.2⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨b, ⟨G.mem_edgeSet.mp ((isRootedTreeAt_iff.mp hF).1 he), he⟩, rfl⟩
      · exact ⟨a, ⟨(G.mem_edgeSet.mp ((isRootedTreeAt_iff.mp hF).1 he)).symm,
          by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
    rw [hmem F₁ hF₁, hmem F₂ hF₂, hS]
  · induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ ({v}ᶜ : Set V) := fun hva ↦ hv (hva ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ ({v}ᶜ : Set V) := fun hvb ↦ hv (hvb ▸ Sym2.mem_mk_right a b)
    change s(a, b) ∈ F₁ ↔ s(a, b) ∈ F₂
    have h1 : s(a, b) ∈ F₁ ↔ s(⟨a, ha⟩, ⟨b, hb⟩) ∈ rootDeleteEdges v F₁ := Iff.rfl
    have h2 : s(a, b) ∈ F₂ ↔ s(⟨a, ha⟩, ⟨b, hb⟩) ∈ rootDeleteEdges v F₂ := Iff.rfl
    rw [h1, h2, hD]

private lemma finsum_rootSplit_le [Finite V] (G : SimpleGraph V) (v : V)
    {P : Set (Sym2 V) → Prop} {Q : Set ({v}ᶜ : Set V) → Set (Sym2 ({v}ᶜ : Set V)) → Prop}
    (𝒰 : Finset (Finset V)) (hPT : ∀ F, P F → IsRootedTreeAt G v F)
    (hPU : ∀ F, P F → ∃ S ∈ 𝒰, (S : Set V) = {u : V | G.Adj v u ∧ s(v, u) ∈ F})
    (hPQ : ∀ F, P F → Q {u : ({v}ᶜ : Set V) | G.Adj v u.1 ∧ s(v, u.1) ∈ F} (rootDeleteEdges v F))
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard) ≤
      ∑ S ∈ 𝒰, x ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) // Q {u | u.1 ∈ S} F'},
        x ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofFinite _
  let childFin (F : Set (Sym2 V)) : Finset V := (G.neighborFinset v).filter fun u ↦ s(v, u) ∈ F
  have hchildSet (F : Set (Sym2 V)) :
      (childFin F : Set V) = {u : V | G.Adj v u ∧ s(v, u) ∈ F} := by
    ext u; simp [childFin, G.mem_neighborFinset]
  have hmaps : ∀ F : {F : Set (Sym2 V) // P F}, F ∈ Finset.univ → childFin F.1 ∈ 𝒰 := by
    intro F _; obtain ⟨S, hS, hSeq⟩ := hPU F.1 F.2
    exact (Finset.coe_injective ((hchildSet F.1).trans hSeq.symm)) ▸ hS
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := 𝒰)
      (g := fun F ↦ childFin F.1) hmaps]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  let fib := Finset.univ.filter fun F : {F : Set (Sym2 V) // P F} ↦ childFin F.1 = S
  let _ : Fintype {F' : Set (Sym2 ({v}ᶜ : Set V)) // Q {u | u.1 ∈ S} F'} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  have hfib_eq : ∀ F ∈ fib, x ^ F.1.ncard = x ^ S.card * x ^ (rootDeleteEdges v F.1).ncard := by
    intro F hFmem
    have hSset : {u : V | G.Adj v u ∧ s(v, u) ∈ F.1} = (S : Set V) := by
      rw [← hchildSet F.1, (Finset.mem_filter.mp hFmem).2]
    rw [rootSplit_ncard v (hPT F.1 F.2), hSset, Set.ncard_coe_finset, pow_add]
  change ∑ F ∈ fib, x ^ F.1.ncard ≤ _; rw [Finset.sum_congr rfl hfib_eq]
  have hto : ∀ F : fib, Q {u : ({v}ᶜ : Set V) | u.1 ∈ S} (rootDeleteEdges v F.1.1) := by
    rintro ⟨F, hFmem⟩
    have hSset : {u : ({v}ᶜ : Set V) | u.1 ∈ S} =
        {u : ({v}ᶜ : Set V) | G.Adj v u.1 ∧ s(v, u.1) ∈ F.1} := by
      ext u; rw [← (Finset.mem_filter.mp hFmem).2]; simp [childFin, G.mem_neighborFinset]
    rw [hSset]; exact hPQ F.1 F.2
  let emb : fib ↪ {F' : Set (Sym2 ({v}ᶜ : Set V)) // Q {u | u.1 ∈ S} F'} :=
    ⟨fun F ↦ ⟨rootDeleteEdges v F.1.1, hto F⟩, fun F₁ F₂ h ↦ by
      ext1; ext1
      have h1 : {u : V | G.Adj v u ∧ s(v, u) ∈ F₁.1.1} = (S : Set V) := by
        rw [← hchildSet F₁.1.1, (Finset.mem_filter.mp F₁.2).2]
      have h2 : {u : V | G.Adj v u ∧ s(v, u) ∈ F₂.1.1} = (S : Set V) := by
        rw [← hchildSet F₂.1.1, (Finset.mem_filter.mp F₂.2).2]
      exact rootSplit_inj v (hPT F₁.1.1 F₁.1.2) (hPT F₂.1.1 F₂.1.2) (h1.trans h2.symm)
        (congrArg Subtype.val h)⟩
  let term : {F' : Set (Sym2 ({v}ᶜ : Set V)) // Q {u | u.1 ∈ S} F'} → ℝ :=
    fun F' ↦ x ^ S.card * x ^ F'.1.ncard
  calc ∑ F ∈ fib, x ^ S.card * x ^ (rootDeleteEdges v F.1).ncard
      = ∑ F : fib, term (emb F) := (Finset.sum_coe_sort fib _).symm
    _ = ∑ F' ∈ Finset.univ.map emb, term F' := (Finset.sum_map Finset.univ emb term).symm
    _ ≤ ∑ F', term F' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)

private lemma card_compl_singleton_le [Fintype V] (v : V) [Fintype ({v}ᶜ : Set V)] {n : ℕ}
    (hn : Fintype.card V ≤ n + 1) : Fintype.card ({v}ᶜ : Set V) ≤ n := by
  classical
  have hsub := Fintype.card_compl_set ({v} : Set V)
  rw [← Set.toFinset_card ({v} : Set V), Set.toFinset_singleton, Finset.card_singleton] at hsub
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega

private lemma card_filter_compl_singleton [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {S : Finset V} (hS : S ⊆ G.neighborFinset v)
    (S' : Finset ({v}ᶜ : Set V)) (hS' : ∀ u, u ∈ S' ↔ u.1 ∈ S) :
    (S' : Set ({v}ᶜ : Set V)) = {u | u.1 ∈ S} ∧ S'.card = S.card := by
  classical
  refine ⟨by ext u; exact hS' u, ?_⟩
  rw [← Finset.card_image_of_injective S' Subtype.val_injective]
  congr 1; ext w; simp only [Finset.mem_image]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (hS' u).mp hu, fun hw ↦ ⟨⟨w, fun h ↦
    ((G.mem_neighborFinset v w).mp (hS hw)).ne (by simpa using h.symm)⟩, (hS' _).mpr hw, rfl⟩⟩

private lemma degree_induce_compl_singleton_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (u : ({v}ᶜ : Set V)) [Fintype ((G.induce ({v}ᶜ : Set V)).neighborSet u)] :
    (G.induce ({v}ᶜ : Set V)).degree u ≤ G.degree u.1 := by
  let emb : (G.induce ({v}ᶜ : Set V)).neighborSet u ↪ G.neighborSet u.1 :=
    ⟨fun w ↦ ⟨w.1.1, w.2⟩, fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet u.1 ↦ (x : V)) h))⟩
  have hcard := Fintype.card_le_of_injective emb emb.injective
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hcard
  exact hcard

private lemma degree_induce_compl_singleton_le_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {u : ({v}ᶜ : Set V)}
    [Fintype ((G.induce ({v}ᶜ : Set V)).neighborSet u)] (hvu : G.Adj v u.1) :
    (G.induce ({v}ᶜ : Set V)).degree u ≤ G.degree u.1 - 1 := by
  classical
  let emb : (G.induce ({v}ᶜ : Set V)).neighborSet u ↪
      {w : V // w ∈ (G.neighborFinset u.1).erase v} :=
    ⟨fun w ↦ ⟨w.1.1, Finset.mem_erase.mpr ⟨w.1.2, (G.mem_neighborFinset u.1 w.1.1).mpr w.2⟩⟩,
      fun a b h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun x : {w : V // w ∈ (G.neighborFinset u.1).erase v} ↦ (x : V)) h))⟩
  have hcard := Fintype.card_le_of_injective emb emb.injective
  have hvmem : v ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 v).mpr hvu.symm
  rw [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_coe, Finset.card_erase_of_mem hvmem,
    G.card_neighborFinset_eq_degree] at hcard; exact hcard

private lemma rootedTreeGenFun_div_pow_le_aux : ∀ (n : ℕ) {V : Type*} [Fintype V],
    Fintype.card V ≤ n → ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (_hΔ : 2 ≤ Δ)
      (_hmax : G.maxDegree ≤ Δ) {v : V} (_hv : G.degree v ≤ Δ - 1) {b : ℝ} (_hb : 0 ≤ b),
      rootedTreeGenFun G v (b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ≤
        (1 + b / (Δ - 1 : ℝ)) ^ G.degree v := by
  intro n; induction n with
  | zero =>
    intro V _ hcard _ _ _ _ _ v _ _ _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
  | succ n ih =>
    intro V _ hcard G _ Δ hΔ hmax v hv b hb
    classical
    let _ : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
    let G' := G.induce ({v}ᶜ : Set V); let _ : DecidableRel G'.Adj := Classical.decRel _
    let f : ℝ := 1 + b / (Δ - 1 : ℝ); let x : ℝ := b / ((Δ - 1 : ℝ) * f ^ (Δ - 1))
    obtain ⟨hΔpos, hf1, hx⟩ := treeGenArg_pos_props hΔ hb
    have hfpos : 0 < f := lt_of_lt_of_le zero_lt_one hf1
    have hcard' : Fintype.card ({v}ᶜ : Set V) ≤ n := card_compl_singleton_le v hcard
    have hmax' : G'.maxDegree ≤ Δ := (maxDegree_le_of_forall_degree_le _ _ fun u ↦
      (degree_induce_compl_singleton_le v u).trans (G.degree_le_maxDegree u.1)).trans hmax
    have hsplit : rootedTreeGenFun G v x ≤ ∑ S ∈ (G.neighborFinset v).powerset,
        x ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) //
          IsRootedForestOn G' {u | u.1 ∈ S} F'}, x ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard :=
      finsum_rootSplit_le G v (G.neighborFinset v).powerset (fun _ h ↦ h)
        (fun F _ ↦ ⟨(G.neighborFinset v).filter fun u ↦ s(v, u) ∈ F,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          by ext u; simp [G.mem_neighborFinset]⟩)
        (fun _ hF ↦ rootSplit_isRootedForestOn v hF) hx
    have hterm : ∀ S ∈ (G.neighborFinset v).powerset,
        x ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) //
          IsRootedForestOn G' {u | u.1 ∈ S} F'}, x ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard ≤
          (b / (Δ - 1 : ℝ)) ^ S.card := by
      intro S hS; let S' : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ S
      obtain ⟨hS'set, hS'card⟩ := card_filter_compl_singleton (Finset.mem_powerset.mp hS) S'
        (fun u ↦ by simp [S'])
      have hforest := finsum_isRootedForestOn_le_prod_rootedTreeGenFun G' S' hx
      rw [hS'set] at hforest
      have hprod : (∏ u ∈ S', rootedTreeGenFun G' u x) ≤ (f ^ (Δ - 1)) ^ S.card := by
        calc ∏ u ∈ S', rootedTreeGenFun G' u x
            ≤ ∏ _u ∈ S', f ^ (Δ - 1) := Finset.prod_le_prod₀
                (fun u _ ↦ rootedTreeGenFun_nonneg G' u hx) fun u hu ↦ by
              have huS : u.1 ∈ G.neighborFinset v :=
                Finset.mem_powerset.mp hS (Finset.mem_filter.mp hu).2
              have hdeg : G'.degree u ≤ Δ - 1 := by
                have h1 := degree_induce_compl_singleton_le_sub_one
                  ((G.mem_neighborFinset v u.1).mp huS)
                change G'.degree u ≤ G.degree u.1 - 1 at h1
                have h2 := (G.degree_le_maxDegree u.1).trans hmax; omega
              exact (ih (V := ({v}ᶜ : Set V)) hcard' G' hΔ hmax' hdeg hb).trans
                (pow_le_pow_right₀ hf1 hdeg)
          _ = (f ^ (Δ - 1)) ^ S'.card := Finset.prod_const _
          _ = (f ^ (Δ - 1)) ^ S.card := by rw [hS'card]
      calc x ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) //
            IsRootedForestOn G' {u | u.1 ∈ S} F'}, x ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard
          ≤ x ^ S.card * (∏ u ∈ S', rootedTreeGenFun G' u x) :=
              mul_le_mul_of_nonneg_left hforest (pow_nonneg hx _)
        _ ≤ x ^ S.card * (f ^ (Δ - 1)) ^ S.card := mul_le_mul_of_nonneg_left hprod (pow_nonneg hx _)
        _ = (x * f ^ (Δ - 1)) ^ S.card := (mul_pow _ _ _).symm
        _ = (b / (Δ - 1 : ℝ)) ^ S.card := by congr 1; simp only [x]; field_simp
    calc rootedTreeGenFun G v x
        ≤ ∑ S ∈ (G.neighborFinset v).powerset, (b / (Δ - 1 : ℝ)) ^ S.card :=
            hsplit.trans (Finset.sum_le_sum hterm)
      _ = ∑ S ∈ (G.neighborFinset v).powerset, ∏ _u ∈ S, (b / (Δ - 1 : ℝ)) := by
            simp_rw [Finset.prod_const]
      _ = ∏ _u ∈ G.neighborFinset v, (1 + b / (Δ - 1 : ℝ)) :=
            (Finset.prod_one_add (G.neighborFinset v)).symm
      _ = f ^ G.degree v := by simp [f, G.card_neighborFinset_eq_degree v]

/-- For a finite graph `G` with `G.maxDegree ≤ Δ`, `2 ≤ Δ`, `G.degree v ≤ Δ - 1`, and `0 ≤ b`,
$T_{G, v}(b / ((\Delta - 1)(1 + b / (\Delta - 1))^{\Delta - 1})) \le
(1 + b / (\Delta - 1))^{\deg v}$. -/
theorem rootedTreeGenFun_div_pow_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1)
    {b : ℝ} (hb : 0 ≤ b) :
    rootedTreeGenFun G v (b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ≤
      (1 + b / (Δ - 1 : ℝ)) ^ G.degree v :=
  rootedTreeGenFun_div_pow_le_aux (Fintype.card V) le_rfl G hΔ hmax hv hb

/-- For a finite graph `G` with `G.maxDegree ≤ Δ`, `2 ≤ Δ`, `G.degree v ≤ Δ - 1`, and `0 ≤ b`,
$T_{G, v}(b (1 + b / (\Delta - 1))^{-(\Delta - 1)} / (\Delta - 1)) \le
(1 + b / (\Delta - 1))^{\deg v}$. -/
theorem rootedTreeGenFun_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1)
    {b : ℝ} (hb : 0 ≤ b) :
    rootedTreeGenFun G v (b * (1 + b / (Δ - 1 : ℝ)) ^ (-((Δ - 1 : ℕ) : ℝ)) / (Δ - 1 : ℝ)) ≤
      (1 + b / (Δ - 1 : ℝ)) ^ G.degree v := by
  rw [← treeGenArg_def, treeGenArg_eq_div_pow hΔ hb]
  exact rootedTreeGenFun_div_pow_le G hΔ hmax hv hb

private lemma stableRootedTreeGenFun_le_aux : ∀ (n : ℕ) {V : Type*} [Fintype V],
    Fintype.card V ≤ n → ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (_hΔ : 1 ≤ Δ)
      (_hmax : G.maxDegree ≤ Δ) (_hcf : G.IsClawFree) (v : V) {b : ℝ} (_hb : 0 ≤ b),
      stableRootedTreeGenFun G v (b / ((1 + b + b ^ 2 / 4) * Δ)) ≤ 1 + b + b ^ 2 / 4 := by
  intro n; induction n with
  | zero =>
    intro V _ hcard _ _ _ _ _ _ v _ _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
  | succ n ih =>
    intro V _ hcard G _ Δ hΔ hmax hcf v b hb
    classical
    let _ : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
    let G' := G.induce ({v}ᶜ : Set V); let _ : DecidableRel G'.Adj := Classical.decRel _
    let f : ℝ := 1 + b + b ^ 2 / 4; let c : ℝ := b / (f * Δ)
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hf1 : 1 ≤ f := by simp only [f]; nlinarith [sq_nonneg b]
    have hfpos : 0 < f := lt_of_lt_of_le zero_lt_one hf1
    have hc : 0 ≤ c := div_nonneg hb (mul_nonneg hfpos.le hΔpos.le)
    have hcard' : Fintype.card ({v}ᶜ : Set V) ≤ n := card_compl_singleton_le v hcard
    have hmax' : G'.maxDegree ≤ Δ := (maxDegree_le_of_forall_degree_le _ _ fun u ↦
      (degree_induce_compl_singleton_le v u).trans (G.degree_le_maxDegree u.1)).trans hmax
    have hcf' : G'.IsClawFree := isClawFree_induce hcf _
    let 𝒰 : Finset (Finset V) :=
      (G.neighborFinset v).powerset.filter fun U ↦ G.IsIndepSet (U : Set V)
    have hPU : ∀ F, IsStableRootedTreeAt G v F →
        ∃ S ∈ 𝒰, (S : Set V) = {u : V | G.Adj v u ∧ s(v, u) ∈ F} := by
      intro F hF
      refine ⟨(G.neighborFinset v).filter fun u ↦ s(v, u) ∈ F,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩, by ext u; simp [G.mem_neighborFinset]⟩
      have hd : ∀ {u}, u ∈ (G.neighborFinset v).filter (fun u ↦ s(v, u) ∈ F) →
          (SimpleGraph.fromEdgeSet F).Reachable v u ∧ (SimpleGraph.fromEdgeSet F).dist v u = 1 := by
        intro u hu; have hmem := Finset.mem_filter.mp hu
        have hadj : (SimpleGraph.fromEdgeSet F).Adj v u :=
          ⟨hmem.2, ((G.mem_neighborFinset v u).mp hmem.1).ne⟩
        exact ⟨hadj.reachable, dist_eq_one_iff_adj.mpr hadj⟩
      exact (isStableRootedTreeAt_iff.mp hF).2 1 (hd hu₁) (hd hu₂) hne
    have hsplit := finsum_rootSplit_le G v 𝒰 (fun _ h ↦ h.isRootedTreeAt) hPU
      (fun _ hF ↦ rootSplit_isStableRootedForestOn v hF) hc
    have hterm : ∀ S ∈ 𝒰,
        c ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) //
          IsStableRootedForestOn G' {u | u.1 ∈ S} F'}, c ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard ≤
          (c * f) ^ S.card := by
      intro S hS; let S' : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ S
      obtain ⟨hS'set, hS'card⟩ := card_filter_compl_singleton
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) S' (fun u ↦ by simp [S'])
      have hforest := finsum_isStableRootedForestOn_le_prod_stableRootedTreeGenFun G' S' hc
      rw [hS'set] at hforest
      have hprod : (∏ u ∈ S', stableRootedTreeGenFun G' u c) ≤ f ^ S.card := by
        calc ∏ u ∈ S', stableRootedTreeGenFun G' u c
            ≤ ∏ _u ∈ S', f := Finset.prod_le_prod₀
                (fun u _ ↦ stableRootedTreeGenFun_nonneg G' u hc)
                fun u _ ↦ ih (V := ({v}ᶜ : Set V)) hcard' G' hΔ hmax' hcf' u hb
          _ = f ^ S'.card := Finset.prod_const _
          _ = f ^ S.card := by rw [hS'card]
      calc c ^ S.card * ∑ᶠ F' : {F' : Set (Sym2 ({v}ᶜ : Set V)) //
            IsStableRootedForestOn G' {u | u.1 ∈ S} F'}, c ^ (F' : Set (Sym2 ({v}ᶜ : Set V))).ncard
          ≤ c ^ S.card * (∏ u ∈ S', stableRootedTreeGenFun G' u c) :=
              mul_le_mul_of_nonneg_left hforest (pow_nonneg hc _)
        _ ≤ c ^ S.card * f ^ S.card := mul_le_mul_of_nonneg_left hprod (pow_nonneg hc _)
        _ = (c * f) ^ S.card := (mul_pow _ _ _).symm
    have hmaps_card : ∀ S ∈ 𝒰, S.card ∈ ({0, 1, 2} : Finset ℕ) := by
      intro S hS; obtain ⟨hSsub, hSind⟩ := Finset.mem_filter.mp hS
      have hle2 := card_le_two_of_subset_neighborSet_of_isIndepSet hcf
        (by simpa [G.neighborFinset_def] using Finset.mem_powerset.mp hSsub) hSind
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    let 𝒰₀ := 𝒰.filter fun S ↦ S.card = 0; let 𝒰₁ := 𝒰.filter fun S ↦ S.card = 1
    let 𝒰₂ := 𝒰.filter fun S ↦ S.card = 2
    have hsum_split : ∑ S ∈ 𝒰, (c * f) ^ S.card =
        (∑ S ∈ 𝒰₀, (c * f) ^ S.card) + (∑ S ∈ 𝒰₁, (c * f) ^ S.card) +
          (∑ S ∈ 𝒰₂, (c * f) ^ S.card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒰) (t := {0, 1, 2})
        (g := Finset.card) hmaps_card]
      simp [𝒰₀, 𝒰₁, 𝒰₂, add_assoc]
    have h0 : ∑ S ∈ 𝒰₀, (c * f) ^ S.card ≤ 1 := by
      have hcard0 : 𝒰₀.card ≤ 1 := Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ ↦ by
        rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp h₁).2,
          Finset.card_eq_zero.mp (Finset.mem_filter.mp h₂).2]
      calc ∑ S ∈ 𝒰₀, (c * f) ^ S.card
          = ∑ _S ∈ 𝒰₀, (1 : ℝ) := Finset.sum_congr rfl fun S hS ↦ by
              rw [(Finset.mem_filter.mp hS).2, pow_zero]
        _ = (𝒰₀.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard0
    have h1 : ∑ S ∈ 𝒰₁, (c * f) ^ S.card ≤ b := by
      have hsub1 : 𝒰₁ ⊆ (G.neighborFinset v).image fun u ↦ ({u} : Finset V) := by
        intro S hS; obtain ⟨hSmem, hScard⟩ := Finset.mem_filter.mp hS
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
        exact Finset.mem_image.mpr ⟨u, Finset.mem_powerset.mp (Finset.mem_filter.mp hSmem).1
          (Finset.mem_singleton_self u), rfl⟩
      have hcard1 : (𝒰₁.card : ℝ) ≤ Δ := by
        have hle := (Finset.card_le_card hsub1).trans Finset.card_image_le
        rw [G.card_neighborFinset_eq_degree] at hle
        exact_mod_cast hle.trans ((G.degree_le_maxDegree v).trans hmax)
      calc ∑ S ∈ 𝒰₁, (c * f) ^ S.card
          = ∑ _S ∈ 𝒰₁, c * f := Finset.sum_congr rfl fun S hS ↦ by
              rw [(Finset.mem_filter.mp hS).2, pow_one]
        _ = (𝒰₁.card : ℝ) * (c * f) := by simp
        _ ≤ Δ * (c * f) := mul_le_mul_of_nonneg_right hcard1 (mul_nonneg hc hfpos.le)
        _ = b := by simp only [c]; field_simp
    have h2 : ∑ S ∈ 𝒰₂, (c * f) ^ S.card ≤ b ^ 2 / 4 := by
      have h𝒜 := card_le_quarter_sq_of_forall_indepSet_two_neighborSet hcf (v := v) (𝒜 := 𝒰₂)
        fun U hU ↦ by
          obtain ⟨hUmem, hUcard⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUpow, hUind⟩ := Finset.mem_filter.mp hUmem
          exact ⟨by simpa [G.neighborFinset_def] using Finset.mem_powerset.mp hUpow, hUind, hUcard⟩
      have hdeg : (G.degree v : ℝ) ^ 2 / 4 ≤ (Δ : ℝ) ^ 2 / 4 := by
        have hle : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast (G.degree_le_maxDegree v).trans hmax
        nlinarith
      calc ∑ S ∈ 𝒰₂, (c * f) ^ S.card
          = ∑ _S ∈ 𝒰₂, (c * f) ^ 2 := Finset.sum_congr rfl fun S hS ↦ by
              rw [(Finset.mem_filter.mp hS).2]
        _ = (𝒰₂.card : ℝ) * (c * f) ^ 2 := by simp
        _ ≤ ((Δ : ℝ) ^ 2 / 4) * (c * f) ^ 2 :=
            mul_le_mul_of_nonneg_right (h𝒜.trans hdeg) (sq_nonneg _)
        _ = b ^ 2 / 4 := by simp only [c]; field_simp
    have hcomb := hsplit.trans ((Finset.sum_le_sum hterm).trans_eq hsum_split)
    rw [← stableRootedTreeGenFun_def] at hcomb; linarith

/-- For a finite claw-free graph `G` with `G.maxDegree ≤ Δ`, `1 ≤ Δ`, any vertex `v`, and
`0 ≤ b`, $S_{G, v}(b / ((1 + b + b^2 / 4) \Delta)) \le 1 + b + b^2 / 4$. -/
theorem stableRootedTreeGenFun_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) (hcf : G.IsClawFree) (v : V) {b : ℝ}
    (hb : 0 ≤ b) :
    stableRootedTreeGenFun G v (b / ((1 + b + b ^ 2 / 4) * Δ)) ≤ 1 + b + b ^ 2 / 4 :=
  stableRootedTreeGenFun_le_aux (Fintype.card V) le_rfl G hΔ hmax hcf v hb

private abbrev SimplePathTuple (G : SimpleGraph V) (v : V) (k : ℕ) : Type _ :=
  {f : Fin (k + 1) → V //
    f 0 = v ∧ Function.Injective f ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)}

private lemma card_simplePathTuple_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1) :
    ∀ k : ℕ, Nat.card (SimplePathTuple G v k) ≤ (Δ - 1) ^ k := by
  classical
  intro k; induction k with
  | zero =>
    let _ : Fintype (SimplePathTuple G v 0) := Fintype.ofFinite _
    have hsub : Subsingleton (SimplePathTuple G v 0) :=
      ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact a.2.1.trans b.2.1.symm)⟩
    rw [Nat.card_eq_fintype_card, pow_zero]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ k ih =>
    let _ : Fintype (SimplePathTuple G v k) := Fintype.ofFinite _
    let _ : Fintype (SimplePathTuple G v (k + 1)) := Fintype.ofFinite _
    have ih' : Fintype.card (SimplePathTuple G v k) ≤ (Δ - 1) ^ k := by
      rwa [← Nat.card_eq_fintype_card]
    let restrict (f : SimplePathTuple G v (k + 1)) : SimplePathTuple G v k :=
      ⟨fun i ↦ f.1 i.castSucc, f.2.1, fun i j hij ↦ Fin.castSucc_injective _ (f.2.2.1 hij),
        fun i ↦ f.2.2.2 i.castSucc⟩
    let prevIdx : Fin (k + 1) := ⟨k - 1, Nat.lt_succ_of_le (Nat.sub_le k 1)⟩
    let choices (g : SimplePathTuple G v k) : Finset V :=
      (G.neighborFinset (g.1 (Fin.last k))).erase (g.1 prevIdx)
    have hchoices : ∀ g : SimplePathTuple G v k, (choices g).card ≤ Δ - 1 := by
      intro g; by_cases hk : k = 0
      · subst hk; have h1 : g.1 (Fin.last 0) = v := by simp [g.2.1]
        have h2 : g.1 prevIdx = v := by simp [prevIdx, g.2.1]
        dsimp only [choices]
        rw [h1, h2, Finset.erase_eq_self.mpr (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree]; exact hv
      · have hprev : g.1 prevIdx ∈ G.neighborFinset (g.1 (Fin.last k)) := by
          rw [G.mem_neighborFinset]; let j : Fin k := ⟨k - 1, by omega⟩
          have hj1 : j.castSucc = prevIdx := by ext; simp [j, prevIdx]
          have hj2 : j.succ = Fin.last k := by ext; simp [j, Fin.last]; omega
          rw [← hj1, ← hj2]; exact (g.2.2.2 j).symm
        dsimp only [choices]; rw [Finset.card_erase_of_mem hprev, G.card_neighborFinset_eq_degree]
        have := (G.degree_le_maxDegree (g.1 (Fin.last k))).trans hmax; omega
    let toSigma (f : SimplePathTuple G v (k + 1)) : Σ g : SimplePathTuple G v k, choices g :=
      ⟨restrict f, ⟨f.1 (Fin.last (k + 1)), by
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, (G.mem_neighborFinset _ _).mpr ?_⟩
        · have hlt := congrArg Fin.val (f.2.2.1 heq)
          simp only [Fin.val_last, Fin.val_castSucc, prevIdx] at hlt; omega
        · let j : Fin (k + 1) := Fin.last k
          have hj2 : j.succ = Fin.last (k + 1) := by ext; simp [j, Fin.last]
          rw [← hj2]; exact f.2.2.2 j⟩⟩
    have hinj : Function.Injective toSigma := by
      intro f₁ f₂ h; ext1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact congrArg (fun s : Σ g : SimplePathTuple G v k, choices g ↦ (s.2 : V)) h
      · exact congrArg (fun g : SimplePathTuple G v k ↦ g.1 j) (Sigma.ext_iff.mp h).1
    have hcard := Fintype.card_le_of_injective toSigma hinj
    rw [Fintype.card_sigma] at hcard; simp only [Fintype.card_coe] at hcard
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (SimplePathTuple G v (k + 1))
        ≤ ∑ g : SimplePathTuple G v k, (choices g).card := hcard
      _ ≤ ∑ _g : SimplePathTuple G v k, (Δ - 1) := Finset.sum_le_sum fun g _ ↦ hchoices g
      _ = Fintype.card (SimplePathTuple G v k) * (Δ - 1) := by simp
      _ ≤ (Δ - 1) ^ k * (Δ - 1) := Nat.mul_le_mul_right _ ih'
      _ = (Δ - 1) ^ (k + 1) := (pow_succ _ _).symm

private def pathEdges {V : Type*} {k : ℕ} (f : Fin (k + 1) → V) : Set (Sym2 V) :=
  Set.range fun i : Fin k ↦ s(f i.castSucc, f i.succ)

private lemma pathEdges_ncard {k : ℕ} {f : Fin (k + 1) → V} (hinj : Function.Injective f) :
    (pathEdges f).ncard = k := by
  have hinjE : Function.Injective fun i : Fin k ↦ s(f i.castSucc, f i.succ) := by
    intro i j heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective _ (hinj h1)
    · have hlt1 : i.1 + 1 = j.1 := congrArg Fin.val (hinj h2)
      have hlt2 : i.1 = j.1 + 1 := congrArg Fin.val (hinj h1); omega
  rw [pathEdges, Set.ncard_range_of_injective hinjE, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma exists_simplePathTuple_of_isLargeRootedTreeAt {G : SimpleGraph V} {v : V} {k : ℕ}
    {F : Set (Sym2 V)} (hF : IsLargeRootedTreeAt G v k F) :
    ∃ f : SimplePathTuple G v k, pathEdges f.1 ⊆ F := by
  obtain ⟨hT, u, hr, hd⟩ := isLargeRootedTreeAt_iff.mp hF
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  let q := p.take k; have hq : q.IsPath := hp.take k
  have hqlen : q.length = k := by rw [Walk.take_length, min_eq_left (hd.trans_eq hlen.symm)]
  let f : Fin (k + 1) → V := fun i ↦ q.getVert i.1
  have hfinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hq.getVert_injOn ((Nat.lt_succ_iff.mp i.isLt).trans_eq hqlen.symm)
      ((Nat.lt_succ_iff.mp j.isLt).trans_eq hqlen.symm) hij)
  have hfadjF : ∀ i : Fin k, (SimpleGraph.fromEdgeSet F).Adj (f i.castSucc) (f i.succ) := fun i ↦
    q.adj_getVert_succ (i.isLt.trans_eq hqlen.symm)
  refine ⟨⟨f, q.getVert_zero, hfinj,
    fun i ↦ G.mem_edgeSet.mp ((isRootedTreeAt_iff.mp hT).1 (hfadjF i).1)⟩, ?_⟩
  rintro _ ⟨i, rfl⟩; exact (hfadjF i).1

private lemma pathSplit_isRootedForestOn {G : SimpleGraph V} {v : V} {k : ℕ}
    (f : SimplePathTuple G v k) {F : Set (Sym2 V)} (hF : IsRootedTreeAt G v F)
    (hsub : pathEdges f.1 ⊆ F) :
    IsRootedForestOn (G.deleteEdges (pathEdges f.1)) (Set.range f.1) (F \ pathEdges f.1) := by
  let F' := F \ pathEdges f.1
  obtain ⟨hFsub, hFacyc, -⟩ := isRootedTreeAt_iff.mp hF
  rw [isRootedForestOn_iff]
  refine ⟨?_, hFacyc.anti (fromEdgeSet_mono Set.sdiff_subset), fun e he ↦ ?_, ?_⟩
  · rw [edgeSet_deleteEdges]; exact Set.sdiff_subset_sdiff_left hFsub
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨p⟩ := hF.reachable_of_mem_edge he.1 (Sym2.mem_mk_left a b)
    have hreach : ∀ {x y : V} (w : (SimpleGraph.fromEdgeSet F).Walk x y),
        (∃ u ∈ Set.range f.1, (SimpleGraph.fromEdgeSet F').Reachable u y) ∨
          (SimpleGraph.fromEdgeSet F').Reachable x y := by
      intro x y w; induction w with
      | nil => exact Or.inr (Reachable.refl _)
      | @cons x z y hadj w ih =>
        rcases ih with ⟨u, hu, hru⟩ | hrz
        · exact Or.inl ⟨u, hu, hru⟩
        · by_cases hz : z ∈ Set.range f.1
          · exact Or.inl ⟨z, hz, hrz⟩
          · refine Or.inr (Reachable.trans ⟨Walk.cons ?_ .nil⟩ hrz)
            refine ⟨⟨hadj.1, ?_⟩, hadj.ne⟩; rintro ⟨i, hi⟩; dsimp only at hi
            exact hz (by
              have hmem : z ∈ s(f.1 i.castSucc, f.1 i.succ) := by
                rw [hi]; exact Sym2.mem_mk_right x z
              rcases Sym2.mem_iff.mp hmem with hzu | hzu
              · exact ⟨i.castSucc, hzu.symm⟩
              · exact ⟨i.succ, hzu.symm⟩)
    rcases hreach p with ⟨u, hu, hru⟩ | hrv
    · exact ⟨a, Sym2.mem_mk_left a b, u, hu, hru⟩
    · exact ⟨a, Sym2.mem_mk_left a b, v, ⟨0, f.2.1⟩, hrv⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne ⟨r⟩
    classical
    let rF : (SimpleGraph.fromEdgeSet F).Walk (f.1 i) (f.1 j) :=
      r.toPath.1.map (Hom.ofLE (fromEdgeSet_mono Set.sdiff_subset))
    have hrF : rF.IsPath := r.toPath.2.map fun _ _ h ↦ h
    have hrF_edges : ∀ e ∈ rF.edges, e ∉ pathEdges f.1 := by
      intro e he; rw [Walk.edges_map] at he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := r.toPath.1.edges_subset_edgeSet he'
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this; simpa using this.1.2
    have hseg : ∀ a b : Fin (k + 1), a ≤ b →
        ∃ w : (SimpleGraph.fromEdgeSet F).Walk (f.1 a) (f.1 b),
          ∀ e ∈ w.edges, e ∈ pathEdges f.1 := by
      intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
      clear hab; induction d generalizing a b with
      | zero => have heq : a = b := Fin.ext (by omega); subst heq; exact ⟨.nil, by simp⟩
      | succ d ih =>
        have hlt : a.1 < k := by omega
        let idx : Fin k := ⟨a.1, hlt⟩; let a' : Fin (k + 1) := ⟨a.1 + 1, by omega⟩
        obtain ⟨w, hw⟩ := ih a' b (by simp [a']; omega)
        have hadjE : (SimpleGraph.fromEdgeSet F).Adj (f.1 a) (f.1 a') :=
          ⟨hsub ⟨idx, rfl⟩, (f.2.2.2 idx).ne⟩
        refine ⟨Walk.cons hadjE w, fun e he ↦ ?_⟩
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨idx, rfl⟩
        · exact hw e he
    have hij : i ≠ j := fun h ↦ hne (congrArg f.1 h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨w, hw⟩ := hseg i j hlt.le
      have heq : rF = w.toPath.1 := congrArg Subtype.val
        (hFacyc.subsingleton_path (f.1 i) (f.1 j) |>.elim
          (⟨rF, hrF⟩ : (SimpleGraph.fromEdgeSet F).Path (f.1 i) (f.1 j))
          (⟨w.toPath.1, w.toPath.2⟩ : (SimpleGraph.fromEdgeSet F).Path (f.1 i) (f.1 j)))
      have hne_nil : ¬ w.toPath.1.Nil := Walk.not_nil_of_ne hne
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (Walk.edges_eq_nil.not.mpr hne_nil)
      exact hrF_edges e (heq ▸ he) (hw e (Walk.edges_toPath_subset_edges w he))
    · obtain ⟨w, hw⟩ := hseg j i hgt.le
      have heq : rF.reverse = w.toPath.1 := congrArg Subtype.val
        (hFacyc.subsingleton_path (f.1 j) (f.1 i) |>.elim
          (⟨rF.reverse, hrF.reverse⟩ : (SimpleGraph.fromEdgeSet F).Path (f.1 j) (f.1 i))
          (⟨w.toPath.1, w.toPath.2⟩ : (SimpleGraph.fromEdgeSet F).Path (f.1 j) (f.1 i)))
      have hne_nil : ¬ w.toPath.1.Nil := Walk.not_nil_of_ne hne.symm
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (Walk.edges_eq_nil.not.mpr hne_nil)
      have hr : e ∈ rF.reverse.edges := heq ▸ he
      rw [Walk.edges_reverse, List.mem_reverse] at hr
      exact hrF_edges e hr (hw e (Walk.edges_toPath_subset_edges w he))

private lemma degree_deleteEdges_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Set (Sym2 V)) [DecidableRel (G.deleteEdges E).Adj] (w : V) :
    (G.deleteEdges E).degree w ≤ G.degree w :=
  Finset.card_le_card fun z hz ↦ (G.mem_neighborFinset w z).mpr
    ((deleteEdges_adj.mp ((G.deleteEdges E).mem_neighborFinset w z |>.mp hz)).1)

private lemma degree_deleteEdges_le_sub_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Set (Sym2 V)) [DecidableRel (G.deleteEdges E).Adj] {w z : V} (hwz : G.Adj w z)
    (he : s(w, z) ∈ E) : (G.deleteEdges E).degree w ≤ G.degree w - 1 := by
  classical
  have hsub : (G.deleteEdges E).neighborFinset w ⊆ (G.neighborFinset w).erase z := fun u hu ↦ by
    have hadj := deleteEdges_adj.mp ((G.deleteEdges E).mem_neighborFinset w u |>.mp hu)
    refine Finset.mem_erase.mpr ⟨fun huz ↦ hadj.2 (huz ▸ he), (G.mem_neighborFinset w u).mpr hadj.1⟩
  have hzmem : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hwz
  simpa [Finset.card_erase_of_mem hzmem] using Finset.card_le_card hsub

private lemma degree_deleteEdges_le_sub_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Set (Sym2 V)) [DecidableRel (G.deleteEdges E).Adj] {w z₁ z₂ : V} (hne : z₁ ≠ z₂)
    (hwz₁ : G.Adj w z₁) (hwz₂ : G.Adj w z₂) (he₁ : s(w, z₁) ∈ E) (he₂ : s(w, z₂) ∈ E) :
    (G.deleteEdges E).degree w ≤ G.degree w - 2 := by
  classical
  have hsub : (G.deleteEdges E).neighborFinset w ⊆ ((G.neighborFinset w).erase z₁).erase z₂ :=
    fun u hu ↦ by
      have hadj := deleteEdges_adj.mp ((G.deleteEdges E).mem_neighborFinset w u |>.mp hu)
      refine Finset.mem_erase.mpr ⟨fun hu2 ↦ hadj.2 (hu2 ▸ he₂), Finset.mem_erase.mpr
        ⟨fun hu1 ↦ hadj.2 (hu1 ▸ he₁), (G.mem_neighborFinset w u).mpr hadj.1⟩⟩
  have h1 : z₁ ∈ G.neighborFinset w := (G.mem_neighborFinset w z₁).mpr hwz₁
  have h2 : z₂ ∈ (G.neighborFinset w).erase z₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset w z₂).mpr hwz₂⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, G.card_neighborFinset_eq_degree]
    at hcard; exact hcard

private lemma largeRootedTreeGenFun_fiber_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1)
    {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) (p : SimplePathTuple G v k)
    (fib : Finset {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F})
    (hfib : ∀ F ∈ fib, pathEdges p.1 ⊆ F.1) :
    let f : ℝ := 1 + b / (Δ - 1 : ℝ)
    let x : ℝ := b / ((Δ - 1 : ℝ) * f ^ (Δ - 1))
    (∑ F ∈ fib, x ^ F.1.ncard) ≤ x ^ k * f ^ (k * (Δ - 2) + (Δ - 1)) := by
  classical
  intro f x
  obtain ⟨_, hf1, hx⟩ := treeGenArg_pos_props hΔ hb
  let E := pathEdges p.1; let G_p := G.deleteEdges E
  let _ : DecidableRel G_p.Adj := Classical.decRel _
  let _ : Fintype {F' : Set (Sym2 V) // IsRootedForestOn G_p (Set.range p.1) F'} :=
    Fintype.ofFinite _
  have hcardE : E.ncard = k := pathEdges_ncard p.2.2.1
  have hfib_eq : ∀ F ∈ fib, x ^ F.1.ncard = x ^ k * x ^ (F.1 \ E).ncard := by
    intro F hFmem
    have hnc : F.1.ncard = E.ncard + (F.1 \ E).ncard := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
        Set.union_sdiff_cancel (hfib F hFmem)]
    rw [hnc, hcardE, pow_add]
  rw [Finset.sum_congr rfl hfib_eq, ← Finset.mul_sum]
  let emb : fib ↪ {F' : Set (Sym2 V) // IsRootedForestOn G_p (Set.range p.1) F'} :=
    ⟨fun F ↦ ⟨F.1.1 \ E, pathSplit_isRootedForestOn p F.1.2.isRootedTreeAt (hfib F.1 F.2)⟩,
      fun F₁ F₂ h ↦ by
        have hval : F₁.1.1 \ E = F₂.1.1 \ E := congrArg Subtype.val h
        apply Subtype.ext; apply Subtype.ext
        rw [← Set.union_sdiff_cancel (hfib F₁.1 F₁.2),
          ← Set.union_sdiff_cancel (hfib F₂.1 F₂.2), hval]⟩
  have hforest_sum : (∑ F ∈ fib, x ^ (F.1 \ E).ncard) ≤
      ∏ i : Fin (k + 1), rootedTreeGenFun G_p (p.1 i) x := by
    have h1 : (∑ F ∈ fib, x ^ (F.1 \ E).ncard) ≤
        ∑ᶠ F' : {F' : Set (Sym2 V) // IsRootedForestOn G_p (Set.range p.1) F'},
          x ^ (F' : Set (Sym2 V)).ncard := by
      let term : {F' : Set (Sym2 V) // IsRootedForestOn G_p (Set.range p.1) F'} → ℝ :=
        fun F' ↦ x ^ F'.1.ncard
      rw [finsum_eq_sum_of_fintype]
      calc ∑ F ∈ fib, x ^ (F.1 \ E).ncard
          = ∑ F : fib, term (emb F) :=
              (Finset.sum_coe_sort fib (fun F ↦ x ^ (F.1 \ E).ncard)).symm
        _ = ∑ F' ∈ Finset.univ.map emb, term F' := (Finset.sum_map Finset.univ emb term).symm
        _ ≤ ∑ F', term F' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ pow_nonneg hx _
    have h2 := finsum_isRootedForestOn_le_prod_rootedTreeGenFun G_p (Finset.univ.image p.1) hx
    have hrange : (Finset.univ.image p.1 : Set V) = Set.range p.1 := by simp
    rw [hrange] at h2
    exact h1.trans (h2.trans_eq (Finset.prod_image fun a _ b _ hab ↦ p.2.2.1 hab))
  have hmax_p : G_p.maxDegree ≤ Δ := (maxDegree_le_of_forall_degree_le _ _ fun w ↦
    (degree_deleteEdges_le G E w).trans (G.degree_le_maxDegree w)).trans hmax
  have hdeg_cast : ∀ j : Fin k, G_p.degree (p.1 j.castSucc) ≤ Δ - 2 := by
    intro j; rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
    · have hj : j.castSucc = 0 := Fin.ext hj0.symm; let i0 : Fin k := ⟨0, hk⟩
      have h0l : i0.castSucc = 0 := rfl
      have h0r : i0.succ = 1 := by ext; simp [i0, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
      have hadj0 : G.Adj (p.1 i0.castSucc) (p.1 i0.succ) := p.2.2.2 i0
      have he0 : s(p.1 i0.castSucc, p.1 i0.succ) ∈ E := ⟨i0, rfl⟩
      rw [h0l, h0r] at hadj0 he0
      have h1 := degree_deleteEdges_le_sub_one G E hadj0 he0
      have hp0 : G.degree (p.1 0) ≤ Δ - 1 := p.2.1.symm ▸ hv
      change G_p.degree (p.1 0) ≤ G.degree (p.1 0) - 1 at h1
      rw [hj]; change G_p.degree (p.1 0) ≤ Δ - 2; omega
    · have hlt1 : j.1 - 1 < k := by omega
      let prev : Fin k := ⟨j.1 - 1, hlt1⟩
      have hprev_succ : prev.succ = j.castSucc := by ext; simp [prev]; omega
      have h1 : G.Adj (p.1 j.castSucc) (p.1 prev.castSucc) := by
        rw [← hprev_succ]; exact (p.2.2.2 prev).symm
      have he1 : s(p.1 j.castSucc, p.1 prev.castSucc) ∈ E := by
        rw [← hprev_succ, Sym2.eq_swap]; exact ⟨prev, rfl⟩
      have hne : p.1 prev.castSucc ≠ p.1 j.succ := fun h ↦ by
        have := congrArg Fin.val (p.2.2.1 h)
        simp only [prev, Fin.val_castSucc, Fin.val_succ] at this; omega
      have h2 := degree_deleteEdges_le_sub_two G E hne h1 (p.2.2.2 j) he1 ⟨j, rfl⟩
      change G_p.degree (p.1 j.castSucc) ≤ G.degree (p.1 j.castSucc) - 2 at h2
      have hmaxj := (G.degree_le_maxDegree (p.1 j.castSucc)).trans hmax; omega
  have hdeg_last : G_p.degree (p.1 (Fin.last k)) ≤ Δ - 1 := by
    let prev : Fin k := ⟨k - 1, by omega⟩
    have hprev_succ : prev.succ = Fin.last k := by ext; simp [prev, Fin.last]; omega
    have hadj : G.Adj (p.1 (Fin.last k)) (p.1 prev.castSucc) := by
      rw [← hprev_succ]; exact (p.2.2.2 prev).symm
    have he : s(p.1 (Fin.last k), p.1 prev.castSucc) ∈ E := by
      rw [← hprev_succ, Sym2.eq_swap]; exact ⟨prev, rfl⟩
    have h1 := degree_deleteEdges_le_sub_one G E hadj he
    change G_p.degree (p.1 (Fin.last k)) ≤ G.degree (p.1 (Fin.last k)) - 1 at h1
    have hmaxl := (G.degree_le_maxDegree (p.1 (Fin.last k))).trans hmax; omega
  have hprod_le : (∏ i : Fin (k + 1), rootedTreeGenFun G_p (p.1 i) x) ≤
      f ^ (k * (Δ - 2) + (Δ - 1)) := by
    have hle_deg : ∀ i : Fin (k + 1),
        rootedTreeGenFun G_p (p.1 i) x ≤ f ^ G_p.degree (p.1 i) :=
      fun i ↦ Fin.lastCases (rootedTreeGenFun_div_pow_le G_p hΔ hmax_p hdeg_last hb)
        (fun j ↦ rootedTreeGenFun_div_pow_le G_p hΔ hmax_p ((hdeg_cast j).trans (by omega)) hb) i
    calc ∏ i : Fin (k + 1), rootedTreeGenFun G_p (p.1 i) x
        ≤ ∏ i : Fin (k + 1), f ^ G_p.degree (p.1 i) :=
            Finset.prod_le_prod₀ (fun i _ ↦ rootedTreeGenFun_nonneg G_p (p.1 i) hx)
              fun i _ ↦ hle_deg i
      _ = f ^ ∑ i : Fin (k + 1), G_p.degree (p.1 i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ f ^ (k * (Δ - 2) + (Δ - 1)) := by
            refine pow_le_pow_right₀ hf1 ?_; rw [Fin.sum_univ_castSucc]
            have hsum_cast : (∑ j : Fin k, G_p.degree (p.1 j.castSucc)) ≤ k * (Δ - 2) :=
              (Finset.sum_le_sum fun j _ ↦ hdeg_cast j).trans_eq (by simp)
            omega
  exact mul_le_mul_of_nonneg_left (hforest_sum.trans hprod_le) (pow_nonneg hx _)

/-- For a finite graph `G` with `G.maxDegree ≤ Δ`, `2 ≤ Δ`, `G.degree v ≤ Δ - 1`, `k : ℕ`, and
`0 ≤ b`, $T_{G, v; k}(b / ((\Delta - 1)(1 + b / (\Delta - 1))^{\Delta - 1})) \le
\exp(b)(b / (1 + b / (\Delta - 1)))^k$. -/
theorem largeRootedTreeGenFun_div_pow_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1)
    (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    largeRootedTreeGenFun G v k (b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ≤
      Real.exp b * (b / (1 + b / (Δ - 1 : ℝ))) ^ k := by
  classical
  let f : ℝ := 1 + b / (Δ - 1 : ℝ); let x : ℝ := b / ((Δ - 1 : ℝ) * f ^ (Δ - 1))
  obtain ⟨_, hf1, hx⟩ := treeGenArg_pos_props hΔ hb
  have hfpos : 0 < f := lt_of_lt_of_le zero_lt_one hf1
  have hexp : f ^ (Δ - 1) ≤ Real.exp b := by
    have h1 : f ≤ Real.exp (b / (Δ - 1 : ℝ)) := by
      simpa [f, add_comm] using Real.add_one_le_exp (b / (Δ - 1 : ℝ))
    have h2 := pow_le_pow_left₀ hfpos.le h1 (Δ - 1); rw [← Real.exp_nat_mul] at h2
    have hmul : ((Δ - 1 : ℕ) : ℝ) * (b / (Δ - 1 : ℝ)) = b := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    rwa [hmul] at h2
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · rw [largeRootedTreeGenFun_zero_eq_rootedTreeGenFun, pow_zero, mul_one]
    exact (rootedTreeGenFun_div_pow_le G hΔ hmax hv hb).trans
      ((pow_le_pow_right₀ hf1 hv).trans hexp)
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have hx0 : x = 0 := by simp [x]
      have hzero : largeRootedTreeGenFun G v k 0 = 0 := by
        let _ : Fintype {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F} := Fintype.ofFinite _
        rw [largeRootedTreeGenFun_def, finsum_eq_sum_of_fintype]
        refine Finset.sum_eq_zero fun F _ ↦ ?_
        have hne : F.1 ≠ ∅ := fun h0 ↦ not_isLargeRootedTreeAt_empty_of_pos G v hk (h0 ▸ F.2)
        have hpos : 0 < F.1.ncard := (Set.ncard_pos (Set.toFinite F.1)).mpr
          (Set.nonempty_iff_ne_empty.mpr hne)
        exact zero_pow hpos.ne'
      change largeRootedTreeGenFun G v k x ≤ _; rw [hx0, hzero]; positivity
    · let _ : Fintype {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F} := Fintype.ofFinite _
      let _ : Fintype (SimplePathTuple G v k) := Fintype.ofFinite _
      have hchoose : ∀ F : {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F},
          ∃ f : SimplePathTuple G v k, pathEdges f.1 ⊆ F.1 :=
        fun F ↦ exists_simplePathTuple_of_isLargeRootedTreeAt F.2
      choose pathOf hpathOf using hchoose
      rw [largeRootedTreeGenFun_def, finsum_eq_sum_of_fintype,
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := pathOf)
          (fun _ _ ↦ Finset.mem_univ _)]
      have hcard_paths : (Fintype.card (SimplePathTuple G v k) : ℝ) ≤ (Δ - 1 : ℝ) ^ k := by
        have h := card_simplePathTuple_le G hmax hv k; rw [Nat.card_eq_fintype_card] at h
        have h' : (Fintype.card (SimplePathTuple G v k) : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) ^ k := by
          exact_mod_cast h
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h'
      have hexp_eq : k * (Δ - 2) + (Δ - 1) + k = k * (Δ - 1) + (Δ - 1) := by
        have h2 : Δ - 2 + 1 = Δ - 1 := by omega
        calc k * (Δ - 2) + (Δ - 1) + k = k * (Δ - 2 + 1) + (Δ - 1) := by ring
          _ = k * (Δ - 1) + (Δ - 1) := by rw [h2]
      have hpow_eq : f ^ (k * (Δ - 2) + (Δ - 1)) / f ^ (k * (Δ - 1)) = f ^ (Δ - 1) / f ^ k := by
        rw [div_eq_div_iff (pow_ne_zero _ hfpos.ne') (pow_ne_zero _ hfpos.ne'),
          ← pow_add, hexp_eq, pow_add, mul_comm (f ^ (k * (Δ - 1))) (f ^ (Δ - 1))]
      calc (∑ p : SimplePathTuple G v k,
              ∑ F ∈ Finset.univ.filter (fun F ↦ pathOf F = p), x ^ F.1.ncard)
          ≤ ∑ _p : SimplePathTuple G v k, x ^ k * f ^ (k * (Δ - 2) + (Δ - 1)) :=
              Finset.sum_le_sum fun p _ ↦
                largeRootedTreeGenFun_fiber_le G hΔ hmax hv hk hb p _ fun F hFmem ↦
                  (Finset.mem_filter.mp hFmem).2 ▸ hpathOf F
        _ = (Fintype.card (SimplePathTuple G v k) : ℝ) *
              (x ^ k * f ^ (k * (Δ - 2) + (Δ - 1))) := by simp
        _ ≤ (Δ - 1 : ℝ) ^ k * (x ^ k * f ^ (k * (Δ - 2) + (Δ - 1))) :=
              mul_le_mul_of_nonneg_right hcard_paths
                (mul_nonneg (pow_nonneg hx _) (pow_nonneg hfpos.le _))
        _ = b ^ k * (f ^ (k * (Δ - 2) + (Δ - 1)) / f ^ (k * (Δ - 1))) := by
              simp only [x, div_pow, mul_pow, ← pow_mul]; rw [mul_comm (Δ - 1) k]; field_simp
        _ = f ^ (Δ - 1) * (b / f) ^ k := by rw [hpow_eq, div_pow]; ring
        _ ≤ Real.exp b * (b / f) ^ k :=
              mul_le_mul_of_nonneg_right hexp (pow_nonneg (div_nonneg hb hfpos.le) _)

/-- For a finite graph `G` with `G.maxDegree ≤ Δ`, `2 ≤ Δ`, `G.degree v ≤ Δ - 1`, `k : ℕ`, and
`0 ≤ b`, $T_{G, v; k}(b (1 + b / (\Delta - 1))^{-(\Delta - 1)} / (\Delta - 1)) \le
\exp(b)(b / (1 + b / (\Delta - 1)))^k$. -/
theorem largeRootedTreeGenFun_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {v : V} (hv : G.degree v ≤ Δ - 1)
    (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    largeRootedTreeGenFun G v k
        (b * (1 + b / (Δ - 1 : ℝ)) ^ (-((Δ - 1 : ℕ) : ℝ)) / (Δ - 1 : ℝ)) ≤
      Real.exp b * (b / (1 + b / (Δ - 1 : ℝ))) ^ k := by
  rw [← treeGenArg_def, treeGenArg_eq_div_pow hΔ hb]
  exact largeRootedTreeGenFun_div_pow_le G hΔ hmax hv k hb

/-! ### 6. Non-Vacuity Witnesses on `cycleGraph 4` -/

/-- The 4-cycle $C_4$ is claw-free. -/
theorem isClawFree_cycleGraph_four : (cycleGraph 4).IsClawFree := by
  rw [isClawFree_iff]
  intro v t ht hnt
  have hsub : t ⊆ (cycleGraph 4).neighborFinset v := fun u hu ↦
    ((cycleGraph 4).mem_neighborFinset v u).mpr (ht hu)
  have hle : t.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (cycleGraph_degree_three_le (n := 1))
  rw [hnt.2] at hle; omega

/-- Non-vacuity witness on $C_4$: $C_4$ is claw-free of degree `2` and admits a nontrivial `2`-edge
stable and `2`-large rooted tree `{s(0, 1), s(1, 2)}` at vertex `0` satisfying the rooted, stable,
and large tree generating function bounds. -/
theorem cycleGraph_four_treeGenFun_witness :
    (cycleGraph 4).IsClawFree ∧ (cycleGraph 4).maxDegree ≤ 2 ∧ (cycleGraph 4).degree 0 = 2 ∧
      IsStableRootedTreeAt (cycleGraph 4) 0 {s(0, 1), s(1, 2)} ∧
      IsLargeRootedTreeAt (cycleGraph 4) 0 2 {s(0, 1), s(1, 2)} ∧
      rootedTreeGenFun (cycleGraph 4) 0 (treeGenArg 3 1) ≤ (1 + (1 : ℝ) / (3 - 1 : ℝ)) ^ 2 ∧
      stableRootedTreeGenFun (cycleGraph 4) 0 (1 / ((1 + 1 + 1 ^ 2 / 4 : ℝ) * 2)) ≤
        1 + 1 + 1 ^ 2 / 4 ∧
      largeRootedTreeGenFun (cycleGraph 4) 0 2 (treeGenArg 3 1) ≤
        Real.exp 1 * (1 / (1 + (1 : ℝ) / (3 - 1 : ℝ))) ^ 2 := by
  have hcf : (cycleGraph 4).IsClawFree := isClawFree_cycleGraph_four
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun _ ↦
    cycleGraph_degree_three_le (n := 1)
  have hmax : (cycleGraph 4).maxDegree ≤ 2 := maxDegree_le_of_forall_degree_le _ 2 fun v ↦
    (hdeg v).le
  let F : Set (Sym2 (Fin 4)) := {s(0, 1), s(1, 2)}
  have hsub : F ⊆ (cycleGraph 4).edgeSet := by intro e he; rcases he with rfl | rfl <;> decide
  have hadj01 : (SimpleGraph.fromEdgeSet F).Adj 0 1 := ⟨Or.inl rfl, by decide⟩
  have hadj12 : (SimpleGraph.fromEdgeSet F).Adj 1 2 := ⟨Or.inr rfl, by decide⟩
  have hreach_aux : ∀ {a b : Fin 4}, (SimpleGraph.fromEdgeSet F).Walk a b →
      a = 0 ∨ a = 1 ∨ a = 2 → b = 0 ∨ b = 1 ∨ b = 2 := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons u w z hadj q ih =>
      refine ih ?_; rcases hadj.1 with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hreach : ∀ x : Fin 4, (SimpleGraph.fromEdgeSet F).Reachable 0 x ↔ x = 0 ∨ x = 1 ∨ x = 2 :=
    fun x ↦ ⟨fun ⟨p⟩ ↦ hreach_aux p (Or.inl rfl), fun hx ↦ by
      rcases hx with rfl | rfl | rfl <;>
        [rfl; exact hadj01.reachable; exact hadj01.reachable.trans hadj12.reachable]⟩
  have hacyc : (SimpleGraph.fromEdgeSet F).IsAcyclic := by
    intro v p hp
    have hcard_le : F.ncard ≤ 2 := by
      have : F = ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) := by simp [F]
      rw [this, Set.ncard_coe_finset]; exact Finset.card_le_two
    have hge3 := hp.three_le_length
    have hlen : p.edges.length ≤ F.ncard := by
      have hsub_edges : {e : Sym2 (Fin 4) | e ∈ p.edges} ⊆ F := fun e he ↦ by
        have := p.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at this; exact this.1
      rw [(List.toFinset_card_of_nodup hp.edges_nodup).symm, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun e he ↦ by simpa using hsub_edges (List.mem_toFinset.mp he))
        (Set.toFinite F)
    rw [Walk.length_edges] at hlen; omega
  have hT : IsRootedTreeAt (cycleGraph 4) 0 F := by
    rw [isRootedTreeAt_iff]; refine ⟨hsub, hacyc, fun e he ↦ ?_⟩
    rcases he with rfl | rfl
    · exact ⟨0, Sym2.mem_mk_left 0 1, Reachable.refl 0⟩
    · exact ⟨1, Sym2.mem_mk_left 1 2, hadj01.reachable⟩
  have hd01 : (SimpleGraph.fromEdgeSet F).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr hadj01
  have hd02 : (SimpleGraph.fromEdgeSet F).dist 0 2 = 2 := by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons hadj01 (Walk.cons hadj12 .nil))
    · by_contra! hlt
      obtain ⟨p, _, hp⟩ := (hadj01.reachable.trans hadj12.reachable).exists_path_of_dist
      have hp1 : p.length ≤ 1 := by omega
      cases p with
      | @cons _ w _ hadj_p q =>
        cases q with
        | nil => exact (hadj_p.1).elim (by decide) (by decide)
        | cons _ _ => simp at hp1
  have hS : IsStableRootedTreeAt (cycleGraph 4) 0 F := by
    rw [isStableRootedTreeAt_iff]; refine ⟨hT, fun k x hx y hy hxy hadj ↦ ?_⟩
    have hx' := (hreach x).mp hx.1; have hy' := (hreach y).mp hy.1
    dsimp only [Set.mem_ofPred_eq] at hx hy
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact hxy rfl
    · rw [dist_self] at hx; rw [hd01] at hy; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · rw [dist_self] at hx; rw [hd02] at hy; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · rw [dist_self] at hy; rw [hd01] at hx; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · exact hxy rfl
    · rw [hd01] at hx; rw [hd02] at hy; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · rw [dist_self] at hy; rw [hd02] at hx; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · rw [hd02] at hx; rw [hd01] at hy; exact absurd (hx.2.trans hy.2.symm) (by decide)
    · exact hxy rfl
  refine ⟨hcf, hmax, hdeg 0, hS,
      isLargeRootedTreeAt_iff.mpr ⟨hT, 2, hadj01.reachable.trans hadj12.reachable, hd02.ge⟩,
      ?_, ?_, ?_⟩
  · have hb1 := rootedTreeGenFun_le (cycleGraph 4) (Δ := 3) (by decide) (hmax.trans (by decide))
      (by rw [hdeg 0]) (b := 1) zero_le_one
    simpa [treeGenArg_def, hdeg 0] using hb1
  · exact stableRootedTreeGenFun_le (cycleGraph 4) (Δ := 2) (by decide) hmax hcf 0 zero_le_one
  · exact largeRootedTreeGenFun_le (cycleGraph 4) (Δ := 3) (by decide) (hmax.trans (by decide))
      (by rw [hdeg 0]) 2 zero_le_one

end GeneratingBounds

end Papers.arxiv_2505_04366
