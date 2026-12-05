module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.Defs

/-!
# Vertex Smoothing, Support Trees, and Support Networks

Degree-`(1, 1)` vertex smoothing (`SmoothedPath`, `smoothQuiver`, `smoothSimple`), support trees
(`IsSupportTree`, `IsTreeBased`, `supportTrees`), multigraph and simple support networks
(`IsSupportNetwork`, `IsSimpleSupportNetwork`), the families `𝒜_N`, `ℬ_N`, and `𝒞_N`
(`supportNetworks`, `minimalSupportNetworks`, `minimumSupportNetworks`), and base tier
(`baseTier`, `IsTierBased`) for `arXiv:2505.11947v1`.

## Main declarations

- `subdivisionSet`, `smoothedSet`, `SmoothedPath`, `smoothedIncomingEquiv`,
  `smoothedOutgoingEquiv`, `smoothQuiver`, `smoothSimple`
- `IsSupportTree`, `IsTreeBased`, `supportTrees`, `IsBinaryPhylogeneticMultiNetworkOn`,
  `IsSupportNetwork`, `IsSimpleSupportNetwork`, `supportNetworks`, `minimalSupportNetworks`,
  `minimumSupportNetworks`, `baseTier`, `IsTierBased`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2 (line 168) & Definition 1: `subdivisionSet`,
    `smoothedSet`, `SmoothedPath`, `smoothQuiver`, `smoothSimple`, `IsSupportTree`, `IsTreeBased`,
    `supportTrees`
  - Section 3 (lines 416–457) & Definition 6: `IsSupportNetwork`,
    `IsSimpleSupportNetwork`, `supportNetworks`, `minimalSupportNetworks`,
    `minimumSupportNetworks`, `baseTier`, `IsTierBased`

## Formalization notes

- Smoothing `(1, 1)` vertices in a support network `G` of a simple binary network `N` can yield
  parallel smoothed paths, modeled faithfully by `smoothQuiver G` (`IsSupportNetwork`), while
  `IsSimpleSupportNetwork` captures the strict simple-digraph case (`smoothSimple G`).
-/

public section
namespace Papers.arxiv_2505_11947
open Digraph Finset Function Relation

/-! ### 1. Directed Walk Decomposition Helpers -/

section WalkDecompHelpers
variable {V : Type*} {G : Digraph V}

lemma arrowWalk_eq_cons_of_length_pos {a b : V} (p : TauCeti.ArrowWalk G.AdjHom a b)
    (hp : 1 ≤ p.length) :
    ∃ (c : V) (r : TauCeti.ArrowWalk G.AdjHom a c) (e : G.AdjHom c b), p = r.cons e := by
  cases p with | nil => exact absurd hp (by simp) | cons r e => exact ⟨_, r, e, rfl⟩

private lemma vertices_tail_cons {a b c : V} (r : TauCeti.ArrowWalk G.AdjHom a b)
    (e : G.AdjHom b c) : (r.cons e).vertices.tail = r.vertices.tail ++ [c] := by
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ _ _ r)]

lemma vertices_tail_dropLast_cons {a b c : V} (r : TauCeti.ArrowWalk G.AdjHom a b)
    (e : G.AdjHom b c) : (r.cons e).vertices.tail.dropLast = r.vertices.tail := by
  rw [vertices_tail_cons, List.dropLast_concat]

lemma firstArrow_decomp {a b : V} (p : TauCeti.ArrowWalk G.AdjHom a b) (hp : 1 ≤ p.length) :
    ∃ (y : V) (e : G.AdjHom a y) (q : TauCeti.ArrowWalk G.AdjHom y b),
      p = ((TauCeti.ArrowWalk.nil (Q := G.AdjHom) a).cons e).comp q := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  induction p with
  | nil => exact absurd hp (by simp)
  | @cons x z r f ih =>
    by_cases hr0 : r.length = 0
    · obtain rfl : a = x := Quiver.Path.eq_of_length_zero r hr0
      obtain rfl : r = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero r hr0
      exact ⟨z, f, Quiver.Path.nil, rfl⟩
    · obtain ⟨y, e, q₀, rfl⟩ := ih (Nat.pos_of_ne_zero hr0); exact ⟨y, e, q₀.cons f, rfl⟩

private theorem subsingleton_arrowWalk_of_isRootedForest (hG : G.IsRootedForest) (a b : V) :
    Subsingleton (TauCeti.ArrowWalk G.AdjHom a b) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩; let _ : Quiver V := ⟨G.AdjHom⟩
  induction p₁ with
  | nil => exact (Quiver.Path.eq_nil_of_length_zero p₂
      (isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hG.isAcyclic a p₂)).symm
  | @cons x₁ z r₁ e₁ ih =>
    cases p₂ with
    | nil => exact absurd (isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hG.isAcyclic a
        (r₁.cons e₁)) (Nat.succ_ne_zero _)
    | @cons x₂ _ r₂ e₂ =>
      obtain rfl : x₁ = x₂ := hG.eq_of_adj_right e₁.down e₂.down
      have he : e₁ = e₂ := by cases e₁; cases e₂; rfl
      rw [ih r₂, he]

private noncomputable def reverseArrowWalk {G : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b) : TauCeti.ArrowWalk G.reverse.AdjHom b a :=
  (arrowWalkEquiv G.reverse b a).symm ⟨p.vertices.reverse,
    List.isChain_reverse.mpr (isChain_vertices p), List.head?_reverse ▸ p.vertices_getLast?,
    List.getLast?_reverse ▸ @Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ a b p⟩
private lemma vertices_reverseArrowWalk {G : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b) : (reverseArrowWalk p).vertices = p.vertices.reverse :=
  vertices_arrowWalkEquiv_symm_apply _
private lemma length_reverseArrowWalk {G : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b) : (reverseArrowWalk p).length = p.length := by
  have h1 : (reverseArrowWalk p).vertices.length =
      TauCeti.ArrowWalk.length (reverseArrowWalk p) + 1 :=
    @Quiver.Path.vertices_length V ⟨G.reverse.AdjHom⟩ _ _ (reverseArrowWalk p)
  have h2 : p.vertices.length = TauCeti.ArrowWalk.length p + 1 :=
    @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ _ _ p
  rw [vertices_reverseArrowWalk, List.length_reverse] at h1
  change TauCeti.ArrowWalk.length (reverseArrowWalk p) = TauCeti.ArrowWalk.length p; omega
private lemma reverseArrowWalk_involutive {G : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk G.AdjHom a b) : reverseArrowWalk (reverseArrowWalk p) = p :=
  TauCeti.ArrowWalk.vertices_injective <| by
    rw [vertices_reverseArrowWalk (G := G.reverse), vertices_reverseArrowWalk,
      List.reverse_reverse]; rfl
private lemma mem_reverse_tail_dropLast {l : List V} {v : V} :
    v ∈ l.reverse.tail.dropLast ↔ v ∈ l.tail.dropLast := by
  have hd : ∀ m : List V, m.dropLast.tail = m.tail.dropLast := fun m ↦ by
    cases m with | nil => rfl | cons _ t => cases t <;> rfl
  rw [List.tail_reverse, List.dropLast_reverse, hd, List.mem_reverse]
end WalkDecompHelpers

/-! ### 2. Vertex Smoothing, Support Trees, and Support Networks -/

section SmoothingAndSupport
variable {V : Type*} [Fintype V]

/-- The set of degree-`(1, 1)` subdivision vertices of a finite digraph `G`. -/
def subdivisionSet (G : Digraph V) : Set V := {v | G.inDegree v = 1 ∧ G.outDegree v = 1}
lemma subdivisionSet_def (G : Digraph V) :
    subdivisionSet G = {v | G.inDegree v = 1 ∧ G.outDegree v = 1} := by rfl
@[simp, grind =] theorem mem_subdivisionSet_iff {G : Digraph V} {v : V} :
    v ∈ subdivisionSet G ↔ G.inDegree v = 1 ∧ G.outDegree v = 1 := .rfl
/-- The set of non-subdivision vertices retained when smoothing all `(1, 1)` vertices of `G`. -/
def smoothedSet (G : Digraph V) : Set V := (subdivisionSet G)ᶜ
lemma smoothedSet_def (G : Digraph V) : smoothedSet G = (subdivisionSet G)ᶜ := by rfl
@[simp, grind =] theorem mem_smoothedSet_iff {G : Digraph V} {v : V} :
    v ∈ smoothedSet G ↔ v ∉ subdivisionSet G := .rfl
/-- Finite vertex-type instance on `smoothedSet G`. -/
noncomputable instance instFintypeSmoothedSet (G : Digraph V) : Fintype (smoothedSet G) :=
  Fintype.ofFinite _

/-- A smoothed directed path between two non-subdivision vertices `u` and `w` of `G`. -/
@[ext] structure SmoothedPath (G : Digraph V) (u w : smoothedSet G) where
  /-- The underlying directed walk in `G` from `u.1` to `w.1`. -/
  walk : TauCeti.ArrowWalk G.AdjHom u.1 w.1
  /-- The walk traverses at least one directed arc. -/
  one_le_length : 1 ≤ walk.length
  /-- Every internal vertex of the walk is a degree-`(1, 1)` subdivision vertex of `G`. -/
  mem_subdivisionSet : ∀ v ∈ walk.vertices.tail.dropLast, v ∈ subdivisionSet G

/-- A single directed arc `G.Adj u.1 w.1` between smoothed vertices as a smoothed path. -/
def SmoothedPath.ofAdj {G : Digraph V} {u w : smoothedSet G} (h : G.Adj u.1 w.1) :
    SmoothedPath G u w :=
  ⟨(TauCeti.ArrowWalk.nil (Q := G.AdjHom) u.1).cons ⟨h⟩, Nat.le_refl 1, by simp⟩
@[simp] theorem SmoothedPath.walk_ofAdj {G : Digraph V} {u w : smoothedSet G} (h : G.Adj u.1 w.1) :
    (SmoothedPath.ofAdj h).walk = (TauCeti.ArrowWalk.nil (Q := G.AdjHom) u.1).cons ⟨h⟩ := by rfl

lemma inNeighbor_eq_of_inDegree_one {G : Digraph V} {v x₁ x₂ : V}
    (h1 : G.inDegree v = 1) (hx₁ : G.Adj x₁ v) (hx₂ : G.Adj x₂ v) : x₁ = x₂ := by
  by_contra hne
  have hpair : ({x₁, x₂} : Set V) ⊆ G.inNeighborSet v := fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hpair (Set.toFinite _)
  rw [← inDegree_def, Set.ncard_pair hne] at this; omega

lemma outNeighbor_eq_of_outDegree_one {G : Digraph V} {u y₁ y₂ : V}
    (h1 : G.outDegree u = 1) (hy₁ : G.Adj u y₁) (hy₂ : G.Adj u y₂) : y₁ = y₂ :=
  inNeighbor_eq_of_inDegree_one (G := G.reverse) (by simpa using h1) hy₁ hy₂

private lemma nodup_prefix_of_tail_subdivision {G : Digraph V} {u₀ x : V}
    (hu₀ : u₀ ∉ subdivisionSet G) (r : TauCeti.ArrowWalk G.AdjHom u₀ x)
    (htail : ∀ v ∈ r.vertices.tail, v ∈ subdivisionSet G) : r.vertices.Nodup := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  induction r with
  | nil => simp
  | @cons z y r' e ih =>
    rw [vertices_tail_cons (G := G) r' e] at htail
    have hr'_nodup : r'.vertices.Nodup := ih fun v hv ↦ htail v (List.mem_append_left _ hv)
    have hy_sub := htail y (List.mem_append_right _ (List.mem_singleton_self y))
    change (TauCeti.ArrowWalk.vertices (Q := G.AdjHom) (r'.cons e)).Nodup
    rw [TauCeti.ArrowWalk.vertices_cons, List.nodup_concat]
    refine ⟨fun hy_mem ↦ ?_, hr'_nodup⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hy_mem
    rcases hy_mem with rfl | hy_arr
    · exact hu₀ hy_sub
    · obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hy_arr
      exact ((TauCeti.ArrowWalk.isPath_def r').mpr hr'_nodup).source_ne_target_of_mem_arrows ha_mem
        (inNeighbor_eq_of_inDegree_one hy_sub.1 a.2.2.down e.down)

/-- Every smoothed path in a finite digraph has length at most `Fintype.card V`. -/
theorem SmoothedPath.length_le_card {G : Digraph V} {u w : smoothedSet G}
    (p : SmoothedPath G u w) : p.walk.length ≤ Fintype.card V := by
  rcases p with ⟨q, hlen, hint⟩; obtain ⟨x, r, e, rfl⟩ := arrowWalk_eq_cons_of_length_pos q hlen
  rw [vertices_tail_dropLast_cons] at hint
  have hnodup := nodup_prefix_of_tail_subdivision u.2 r hint
  have hvlen : r.vertices.length = r.length + 1 := @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ _ _ r
  have hle := hnodup.length_le_card; change r.length + 1 ≤ Fintype.card V; omega

/-- Finite hom-set instance on `SmoothedPath G u w` for any finite digraph `G`. -/
noncomputable instance instFintypeSmoothedPath (G : Digraph V) (u w : smoothedSet G) :
    Fintype (SmoothedPath G u w) := by
  refine Fintype.ofInjective
    (fun (p : SmoothedPath G u w) (i : Fin (Fintype.card V + 1)) ↦ p.walk.vertices[i.1]?)
    fun p₁ p₂ h ↦ SmoothedPath.ext <| TauCeti.ArrowWalk.vertices_injective <| by
      have hlen : ∀ p : SmoothedPath G u w, p.walk.vertices.length ≤ Fintype.card V + 1 := fun p ↦
        by have h1 : TauCeti.ArrowWalk.length p.walk ≤ Fintype.card V := p.length_le_card
           have h2 : p.walk.vertices.length = TauCeti.ArrowWalk.length p.walk + 1 :=
             @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ _ _ p.walk
           omega
      exact List.ext_getElem? fun i ↦ if hi : i < Fintype.card V + 1 then congrFun h ⟨i, hi⟩ else
        by have := hlen p₁; have := hlen p₂
           rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The smoothed multigraph quiver on `smoothedSet G`. -/
@[expose, instance_reducible]
def smoothQuiver (G : Digraph V) : Quiver (smoothedSet G) where Hom u w := SmoothedPath G u w
/-- Finite hom-set instance for `smoothQuiver G`. -/
noncomputable instance instFintypeSmoothQuiverHom (G : Digraph V) (u w : smoothedSet G) :
    Fintype ((smoothQuiver G).Hom u w) := instFintypeSmoothedPath G u w

/-- The penultimate vertex `x` of a smoothed path `p : SmoothedPath G u w` with `G.Adj x w.1`. -/
noncomputable def smoothedLastStep {G : Digraph V} {u w : smoothedSet G}
    (p : SmoothedPath G u w) : {x : V // G.Adj x w.1} := by
  classical exact ⟨(arrowWalk_eq_cons_of_length_pos p.walk p.one_le_length).choose,
    (arrowWalk_eq_cons_of_length_pos p.walk p.one_le_length).choose_spec.choose_spec.choose.down⟩

/-- Unique smoothed prefix walk into any vertex `x` of an acyclic finite digraph `G`. -/
theorem existsUnique_prefix_walk {G : Digraph V} (hG : G.IsAcyclic) (x : V) :
    ∃! pair : (Σ u : smoothedSet G, TauCeti.ArrowWalk G.AdjHom u.1 x),
      ∀ v ∈ pair.2.vertices.tail, v ∈ subdivisionSet G := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  have hwf : WellFounded (TransGen G.Adj) := by
    have : IsTrans V (TransGen G.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen G.Adj) := ⟨hG⟩
    exact Finite.wellFounded_of_trans_of_irrefl (TransGen G.Adj)
  induction x using hwf.induction with
  | h x ih =>
    by_cases hx : x ∈ subdivisionSet G
    · obtain ⟨z, hzx⟩ := inDegree_pos_iff.mp (by rw [hx.1]; omega)
      obtain ⟨⟨u, r⟩, hr_sub, hr_uniq⟩ := ih z (.single hzx)
      refine ⟨⟨u, r.cons ⟨hzx⟩⟩, fun v hv ↦ ?_, fun ⟨u', q'⟩ hq' ↦ ?_⟩
      · rw [vertices_tail_cons (G := G) r ⟨hzx⟩, List.mem_append, List.mem_singleton] at hv
        exact hv.elim (hr_sub v) (fun hvx ↦ hvx ▸ hx)
      · cases q' with
        | nil => exact (u'.2 hx).elim
        | @cons z' _ r' e' =>
          obtain rfl : z' = z := inNeighbor_eq_of_inDegree_one hx.1 e'.down hzx
          have hr'_sub : ∀ v ∈ r'.vertices.tail, v ∈ subdivisionSet G := fun v hv ↦ hq' v <| by
            rw [vertices_tail_cons (G := G) r' e', List.mem_append]; exact .inl hv
          obtain ⟨rfl, hr_eq⟩ := Sigma.mk.inj_iff.mp (hr_uniq ⟨u', r'⟩ hr'_sub)
          obtain rfl := eq_of_heq hr_eq; rfl
    · refine ⟨⟨⟨x, hx⟩, Quiver.Path.nil⟩, by simp, fun ⟨u', q'⟩ hq' ↦ ?_⟩
      cases q' with
      | nil => rfl
      | @cons z' _ r' e' =>
        refine (hx (hq' x ?_)).elim
        rw [vertices_tail_cons (G := G) r' e', List.mem_append, List.mem_singleton]; exact .inr rfl

/-- Explicit bijection between smoothed paths entering `w` and incoming arcs into `w.1`. -/
noncomputable def smoothedIncomingEquiv {G : Digraph V} (hG : G.IsAcyclic) (w : smoothedSet G) :
    (Σ u : smoothedSet G, SmoothedPath G u w) ≃ {x : V // G.Adj x w.1} := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  have hstep_eq : ∀ {u : smoothedSet G} (p : SmoothedPath G u w) {x : V}
      {r : TauCeti.ArrowWalk G.AdjHom u.1 x} {e : G.AdjHom x w.1},
      p.walk = r.cons e → smoothedLastStep p = ⟨x, e.down⟩ :=
    fun {_} p {_ _ _} hp_eq ↦ Subtype.ext (Quiver.Path.obj_eq_of_cons_eq_cons
      (hp_eq.symm.trans (arrowWalk_eq_cons_of_length_pos p.walk
        p.one_le_length).choose_spec.choose_spec.choose_spec)).symm
  refine Equiv.ofBijective (fun pair ↦ smoothedLastStep pair.2) ⟨?_, ?_⟩
  · rintro ⟨u₁, p₁, hp₁_len, hp₁_int⟩ ⟨u₂, p₂, hp₂_len, hp₂_int⟩ hstep
    obtain ⟨x₁, r₁, e₁, hp₁_eq⟩ := arrowWalk_eq_cons_of_length_pos p₁ hp₁_len
    obtain ⟨x₂, r₂, e₂, hp₂_eq⟩ := arrowWalk_eq_cons_of_length_pos p₂ hp₂_len
    obtain rfl : x₁ = x₂ := congrArg Subtype.val ((hstep_eq ⟨p₁, hp₁_len, hp₁_int⟩
      hp₁_eq).symm.trans (hstep.trans (hstep_eq ⟨p₂, hp₂_len, hp₂_int⟩ hp₂_eq)))
    rw [hp₁_eq, vertices_tail_dropLast_cons] at hp₁_int
    rw [hp₂_eq, vertices_tail_dropLast_cons] at hp₂_int
    obtain ⟨rfl, hr_eq⟩ := Sigma.mk.inj_iff.mp ((existsUnique_prefix_walk hG x₁).unique
      hp₁_int hp₂_int)
    obtain rfl := eq_of_heq hr_eq; have he_eq : e₁ = e₂ := by cases e₁; cases e₂; rfl
    have hp_eq : p₁ = p₂ := by rw [hp₁_eq, hp₂_eq, he_eq]
    subst hp_eq; rfl
  · rintro ⟨x, hxw⟩; obtain ⟨⟨u, r⟩, hr_sub, -⟩ := existsUnique_prefix_walk hG x
    exact ⟨⟨u, ⟨r.cons ⟨hxw⟩, Nat.succ_pos _, by rwa [vertices_tail_dropLast_cons]⟩⟩,
      hstep_eq _ rfl⟩

@[reducible] private def smoothedReverseEquiv (G : Digraph V) :
    smoothedSet G ≃ smoothedSet G.reverse where
  toFun u := ⟨u.1, by have h := u.2; simp only [mem_smoothedSet_iff, mem_subdivisionSet_iff,
    inDegree_reverse, outDegree_reverse, and_comm] at h ⊢; exact h⟩
  invFun u := ⟨u.1, by have h := u.2; simp only [mem_smoothedSet_iff, mem_subdivisionSet_iff,
    inDegree_reverse, outDegree_reverse, and_comm] at h ⊢; exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def smoothedPathReverseEquiv {G : Digraph V} (u w : smoothedSet G) :
    SmoothedPath G u w ≃
      SmoothedPath G.reverse (smoothedReverseEquiv G w) (smoothedReverseEquiv G u) where
  toFun p := ⟨reverseArrowWalk p.walk, by rw [length_reverseArrowWalk]; exact p.one_le_length,
    fun v hv ↦ by
      rw [vertices_reverseArrowWalk, mem_reverse_tail_dropLast] at hv
      simpa [and_comm] using p.mem_subdivisionSet v hv⟩
  invFun q := ⟨reverseArrowWalk q.walk,
    (length_reverseArrowWalk (G := G.reverse) q.walk).symm ▸ q.one_le_length,
    fun v hv ↦ by
      have heq : (reverseArrowWalk q.walk : TauCeti.ArrowWalk G.AdjHom u.1 w.1).vertices =
          q.walk.vertices.reverse := vertices_reverseArrowWalk (G := G.reverse) q.walk
      simpa [and_comm] using q.mem_subdivisionSet v (mem_reverse_tail_dropLast.mp (heq ▸ hv))⟩
  left_inv p := SmoothedPath.ext (reverseArrowWalk_involutive p.walk)
  right_inv q := SmoothedPath.ext (reverseArrowWalk_involutive (G := G.reverse) q.walk)

/-- Explicit bijection between smoothed paths leaving `u` and outgoing arcs from `u.1`. -/
noncomputable def smoothedOutgoingEquiv {G : Digraph V} (hG : G.IsAcyclic) (u : smoothedSet G) :
    (Σ w : smoothedSet G, SmoothedPath G u w) ≃ {y : V // G.Adj u.1 y} :=
  ((Equiv.sigmaCongr (smoothedReverseEquiv G) fun w ↦ smoothedPathReverseEquiv u w).trans
    (smoothedIncomingEquiv (isAcyclic_reverse_iff.mpr hG) (smoothedReverseEquiv G u))).trans
    (Equiv.subtypeEquivRight fun _ ↦ .rfl)

/-- Multigraph in-degree of a vertex `w` in a finite quiver `Q`. -/
def quiverInDegree {W : Type*} [Fintype W] (Q : Quiver W) [∀ u w : W, Fintype (Q.Hom u w)]
    (w : W) : ℕ := ∑ u : W, Fintype.card (Q.Hom u w)
lemma quiverInDegree_def {W : Type*} [Fintype W] (Q : Quiver W) [∀ u w : W, Fintype (Q.Hom u w)]
    (w : W) : quiverInDegree Q w = ∑ u : W, Fintype.card (Q.Hom u w) := by rfl
/-- Multigraph out-degree of a vertex `u` in a finite quiver `Q`. -/
def quiverOutDegree {W : Type*} [Fintype W] (Q : Quiver W) [∀ u w : W, Fintype (Q.Hom u w)]
    (u : W) : ℕ := ∑ w : W, Fintype.card (Q.Hom u w)
lemma quiverOutDegree_def {W : Type*} [Fintype W] (Q : Quiver W) [∀ u w : W, Fintype (Q.Hom u w)]
    (u : W) : quiverOutDegree Q u = ∑ w : W, Fintype.card (Q.Hom u w) := by rfl
/-- Multigraph reticulation count of a finite quiver `Q`. -/
noncomputable def quiverReticulationCount {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] : ℕ :=
  (@Finset.filter W (fun v ↦ quiverInDegree Q v = 2 ∧ quiverOutDegree Q v = 1)
    (Classical.decPred _) Finset.univ).card
lemma quiverReticulationCount_def {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] : quiverReticulationCount Q =
      (@Finset.filter W (fun v ↦ quiverInDegree Q v = 2 ∧ quiverOutDegree Q v = 1)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Explicit sum form of multigraph in-degree in `smoothQuiver G`. -/
theorem sum_card_smoothedPath_in {G : Digraph V} (hG : G.IsAcyclic) (w : smoothedSet G) :
    (∑ u : smoothedSet G, Fintype.card (SmoothedPath G u w)) = G.inDegree w.1 := by
  classical
  rw [← Fintype.card_sigma, Fintype.card_congr (smoothedIncomingEquiv hG w),
    inDegree_eq_card_filter, Fintype.card_subtype]
/-- Explicit sum form of multigraph out-degree in `smoothQuiver G`. -/
theorem sum_card_smoothedPath_out {G : Digraph V} (hG : G.IsAcyclic) (u : smoothedSet G) :
    (∑ w : smoothedSet G, Fintype.card (SmoothedPath G u w)) = G.outDegree u.1 := by
  classical
  rw [← Fintype.card_sigma, Fintype.card_congr (smoothedOutgoingEquiv hG u),
    outDegree_eq_card_filter, Fintype.card_subtype]
@[simp] theorem quiverInDegree_smoothQuiver {G : Digraph V} (hG : G.IsAcyclic)
    (w : smoothedSet G) : quiverInDegree (smoothQuiver G) w = G.inDegree w.1 :=
  sum_card_smoothedPath_in hG w
@[simp] theorem quiverOutDegree_smoothQuiver {G : Digraph V} (hG : G.IsAcyclic)
    (u : smoothedSet G) : quiverOutDegree (smoothQuiver G) u = G.outDegree u.1 :=
  sum_card_smoothedPath_out hG u

/-- Smoothing preserves reticulation count for acyclic finite digraphs. -/
theorem quiverReticulationCount_smoothQuiver {G : Digraph V} (hG : G.IsAcyclic) :
    quiverReticulationCount (smoothQuiver G) = reticulationCount G := by
  rw [quiverReticulationCount_def, reticulationCount_def, reticulationFinset_def]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ ?_
  · obtain ⟨_, hin, hout⟩ := (@Finset.mem_filter (smoothedSet G) _ (Classical.decPred _) _ _).mp hu
    rw [quiverInDegree_smoothQuiver hG] at hin; rw [quiverOutDegree_smoothQuiver hG] at hout
    exact (@Finset.mem_filter V _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, isReticulation_iff.mpr ⟨hin, hout⟩⟩
  · obtain ⟨_, hret⟩ := (@Finset.mem_filter V _ (Classical.decPred _) _ _).mp hv
    obtain ⟨hin, hout⟩ := isReticulation_iff.mp hret
    refine ⟨⟨v, by rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega⟩,
      (@Finset.mem_filter (smoothedSet G) _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩,
      rfl⟩
    rw [quiverInDegree_smoothQuiver hG, quiverOutDegree_smoothQuiver hG]; exact ⟨hin, hout⟩

private def flattenSmoothQuiverPath {G : Digraph V} : ∀ {a b : smoothedSet G},
    @Quiver.Path (smoothedSet G) (smoothQuiver G) a b → TauCeti.ArrowWalk G.AdjHom a.1 b.1
  | _, _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, _, @Quiver.Path.cons _ .(_) _ b c P e =>
    let e' : SmoothedPath G b c := e; (flattenSmoothQuiverPath P).comp e'.walk
/-- `smoothQuiver G` is acyclic when `G` is acyclic. -/
theorem quiverIsAcyclic_smoothQuiver {G : Digraph V} (hG : G.IsAcyclic) :
    @TauCeti.Quiver.IsAcyclic (smoothedSet G) (smoothQuiver G) := by
  rw [@TauCeti.Quiver.isAcyclic_def (smoothedSet G) (smoothQuiver G)]
  intro a P; cases P with
  | nil => rfl
  | @cons b _ P' e =>
    let e' : SmoothedPath G b a := e
    let q : TauCeti.ArrowWalk G.AdjHom a.1 a.1 := (flattenSmoothQuiverPath P').comp e'.walk
    have h0 := isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hG a.1 q
    have hlen : q.length = (flattenSmoothQuiverPath P').length + e'.walk.length :=
      @Quiver.Path.length_comp V ⟨G.AdjHom⟩ _ _ (flattenSmoothQuiverPath P') _ e'.walk
    have := e'.one_le_length; omega
/-- `smoothQuiver G` has no self-loops when `G` is acyclic. -/
theorem isEmpty_smoothedPath_self {G : Digraph V} (hG : G.IsAcyclic) (w : smoothedSet G) :
    IsEmpty (SmoothedPath G w w) :=
  @TauCeti.Quiver.IsAcyclic.isEmpty_hom_self _ (smoothQuiver G) (quiverIsAcyclic_smoothQuiver hG) w

/-- The simple smoothed digraph on `smoothedSet G`. -/
def smoothSimple (G : Digraph V) : Digraph (smoothedSet G) :=
  ⟨fun u w ↦ Nonempty (SmoothedPath G u w)⟩
lemma smoothSimple_def (G : Digraph V) :
    smoothSimple G = ⟨fun u w ↦ Nonempty (SmoothedPath G u w)⟩ := by rfl
@[simp, grind =] theorem smoothSimple_adj (G : Digraph V) (u w : smoothedSet G) :
    (smoothSimple G).Adj u w ↔ Nonempty (SmoothedPath G u w) := .rfl
/-- `smoothSimple G` is acyclic when `G` is acyclic. -/
theorem isAcyclic_smoothSimple {G : Digraph V} (hG : G.IsAcyclic) : (smoothSimple G).IsAcyclic := by
  have hstep : ∀ {x y : smoothedSet G}, (smoothSimple G).Adj x y → TransGen G.Adj x.1 y.1 := by
    rintro x y ⟨p, hp, -⟩; obtain ⟨z, r, e, rfl⟩ := arrowWalk_eq_cons_of_length_pos p hp
    exact TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩) e.down
  have hlift : ∀ {a b : smoothedSet G},
      TransGen (smoothSimple G).Adj a b → TransGen G.Adj a.1 b.1 := fun ht ↦ by
    induction ht with | single hxy => exact hstep hxy | tail _ hxy ih => exact ih.trans (hstep hxy)
  exact fun u hu ↦ hG u.1 (hlift hu)
/-- In a rooted tree, smoothed paths between any two vertices are unique. -/
theorem subsingleton_smoothedPath_of_isRootedTree {G : Digraph V} (hG : G.IsRootedTree)
    (u w : smoothedSet G) : Subsingleton (SmoothedPath G u w) := by
  have := subsingleton_arrowWalk_of_isRootedForest hG.isRootedForest u.1 w.1
  exact ⟨fun a b ↦ SmoothedPath.ext (Subsingleton.elim a.walk b.walk)⟩

private lemma card_eq_ite_nonempty (α : Type*) [Fintype α] [Subsingleton α]
    [Decidable (Nonempty α)] : Fintype.card α = if Nonempty α then 1 else 0 := by
  by_cases hne : Nonempty α
  · let _ : Unique α := ⟨⟨hne.some⟩, fun y ↦ Subsingleton.elim y _⟩; simp [hne, Fintype.card_unique]
  · simp [hne, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
/-- Simple smoothed in-degree when smoothed paths form subsingletons. -/
theorem inDegree_smoothSimple_of_subsingleton {G : Digraph V} (hG : G.IsAcyclic)
    (hsub : ∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)) (w : smoothedSet G) :
    (smoothSimple G).inDegree w = G.inDegree w.1 := by
  classical
  rw [← sum_card_smoothedPath_in hG w, inDegree_eq_card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun u _ ↦
    by have := hsub u w; exact (card_eq_ite_nonempty (SmoothedPath G u w)).symm
/-- Simple smoothed out-degree when smoothed paths form subsingletons. -/
theorem outDegree_smoothSimple_of_subsingleton {G : Digraph V} (hG : G.IsAcyclic)
    (hsub : ∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)) (u : smoothedSet G) :
    (smoothSimple G).outDegree u = G.outDegree u.1 := by
  classical
  rw [← sum_card_smoothedPath_out hG u, outDegree_eq_card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun w _ ↦
    by have := hsub u w; exact (card_eq_ite_nonempty (SmoothedPath G u w)).symm
@[simp] theorem inDegree_smoothSimple_of_isRootedTree {G : Digraph V} (hG : G.IsRootedTree)
    (u : smoothedSet G) : (smoothSimple G).inDegree u = G.inDegree u.1 :=
  inDegree_smoothSimple_of_subsingleton hG.isAcyclic
    (subsingleton_smoothedPath_of_isRootedTree hG) u
@[simp] theorem outDegree_smoothSimple_of_isRootedTree {G : Digraph V} (hG : G.IsRootedTree)
    (u : smoothedSet G) : (smoothSimple G).outDegree u = G.outDegree u.1 :=
  outDegree_smoothSimple_of_subsingleton hG.isAcyclic
    (subsingleton_smoothedPath_of_isRootedTree hG) u

/-- A spanning digraph `T` of `N` is a support tree of `N` when it is a rooted tree whose
degree-`(1, 1)` smoothing is a rooted binary phylogenetic tree on the leaf set of `N`. -/
def IsSupportTree (N T : Digraph V) : Prop :=
  T ≤ N ∧ T.IsRootedTree ∧ Subtype.val '' leafSet (smoothSimple T) = leafSet N ∧
    IsRootedBinaryPhylogeneticTreeOn (smoothSimple T) {u : smoothedSet T | u.1 ∈ leafSet N}
lemma isSupportTree_def (N T : Digraph V) : IsSupportTree N T = (T ≤ N ∧ T.IsRootedTree ∧
    Subtype.val '' leafSet (smoothSimple T) = leafSet N ∧
    IsRootedBinaryPhylogeneticTreeOn (smoothSimple T) {u : smoothedSet T | u.1 ∈ leafSet N}) := by
  rfl

namespace IsSupportTree
variable {N T : Digraph V}
theorem le (hT : IsSupportTree N T) : T ≤ N := hT.1
theorem isRootedTree (hT : IsSupportTree N T) : T.IsRootedTree := hT.2.1
theorem image_leafSet (hT : IsSupportTree N T) :
    Subtype.val '' leafSet (smoothSimple T) = leafSet N := hT.2.2.1
theorem isRootedBinaryPhylogeneticTreeOn (hT : IsSupportTree N T) :
    IsRootedBinaryPhylogeneticTreeOn (smoothSimple T) {u : smoothedSet T | u.1 ∈ leafSet N} :=
  hT.2.2.2
end IsSupportTree

/-- A network `N` is tree-based if it possesses at least one support tree. -/
def IsTreeBased (N : Digraph V) : Prop := ∃ T : Digraph V, IsSupportTree N T
lemma isTreeBased_def (N : Digraph V) : IsTreeBased N = ∃ T : Digraph V, IsSupportTree N T := by rfl
@[simp, grind =] theorem isTreeBased_iff {N : Digraph V} :
    IsTreeBased N ↔ ∃ T : Digraph V, IsSupportTree N T := .rfl

/-- The `Finset` `𝒯` of all support trees of `N`. -/
noncomputable def supportTrees (N : Digraph V) : Finset (Digraph V) := by
  classical exact Finset.univ.filter (IsSupportTree N)
@[simp, grind =] theorem mem_supportTrees_iff {N T : Digraph V} :
    T ∈ supportTrees N ↔ IsSupportTree N T := by classical simp [supportTrees]
theorem isTreeBased_iff_supportTrees_nonempty {N : Digraph V} :
    IsTreeBased N ↔ (supportTrees N).Nonempty := by simp [Finset.Nonempty]

/-- Rooted binary phylogenetic multigraph network on leaf set `X`. -/
def IsBinaryPhylogeneticMultiNetworkOn {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] (X : Set W) : Prop :=
  X.Nonempty ∧ @TauCeti.Quiver.IsAcyclic W Q ∧ (∀ w : W, IsEmpty (Q.Hom w w)) ∧
    (∃! ρ : W, quiverInDegree Q ρ = 0 ∧ (quiverOutDegree Q ρ = 1 ∨ quiverOutDegree Q ρ = 2)) ∧
    ({w : W | quiverOutDegree Q w = 0} = X ∧ ∀ x ∈ X, quiverInDegree Q x = 1) ∧
    ∀ v : W, v ∉ X →
      ¬ (quiverInDegree Q v = 0 ∧ (quiverOutDegree Q v = 1 ∨ quiverOutDegree Q v = 2)) →
      (quiverInDegree Q v = 1 ∧ quiverOutDegree Q v = 2) ∨
        (quiverInDegree Q v = 2 ∧ quiverOutDegree Q v = 1)
lemma isBinaryPhylogeneticMultiNetworkOn_def {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] (X : Set W) : IsBinaryPhylogeneticMultiNetworkOn Q X =
      (X.Nonempty ∧ @TauCeti.Quiver.IsAcyclic W Q ∧ (∀ w : W, IsEmpty (Q.Hom w w)) ∧
        (∃! ρ : W, quiverInDegree Q ρ = 0 ∧ (quiverOutDegree Q ρ = 1 ∨ quiverOutDegree Q ρ = 2)) ∧
        ({w : W | quiverOutDegree Q w = 0} = X ∧ ∀ x ∈ X, quiverInDegree Q x = 1) ∧
        ∀ v : W, v ∉ X →
          ¬ (quiverInDegree Q v = 0 ∧ (quiverOutDegree Q v = 1 ∨ quiverOutDegree Q v = 2)) →
          (quiverInDegree Q v = 1 ∧ quiverOutDegree Q v = 2) ∨
            (quiverInDegree Q v = 2 ∧ quiverOutDegree Q v = 1)) := by rfl

/-- A spanning subgraph `G` of `N` is a support network of `N`. -/
def IsSupportNetwork (N G : Digraph V) : Prop :=
  G ≤ N ∧ (edgeInduce N G.arcSet).IsSpanning ∧ G.IsAcyclic ∧
    Subtype.val '' {u : smoothedSet G |
      (∑ w : smoothedSet G, Fintype.card (SmoothedPath G u w)) = 0} = leafSet N ∧
    IsBinaryPhylogeneticMultiNetworkOn (smoothQuiver G) {u : smoothedSet G | u.1 ∈ leafSet N}
lemma isSupportNetwork_def (N G : Digraph V) : IsSupportNetwork N G =
    (G ≤ N ∧ (edgeInduce N G.arcSet).IsSpanning ∧ G.IsAcyclic ∧
      Subtype.val '' {u : smoothedSet G |
        (∑ w : smoothedSet G, Fintype.card (SmoothedPath G u w)) = 0} = leafSet N ∧
      IsBinaryPhylogeneticMultiNetworkOn (smoothQuiver G) {u : smoothedSet G | u.1 ∈ leafSet N}) :=
  by rfl

/-- Strict simple-digraph support network without parallel smoothed paths. -/
def IsSimpleSupportNetwork (N G : Digraph V) : Prop :=
  G ≤ N ∧ (edgeInduce N G.arcSet).IsSpanning ∧ G.IsAcyclic ∧
    (∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)) ∧
    Subtype.val '' leafSet (smoothSimple G) = leafSet N ∧
    IsRootedBinaryPhylogeneticNetworkOn (smoothSimple G) {u : smoothedSet G | u.1 ∈ leafSet N}
lemma isSimpleSupportNetwork_def (N G : Digraph V) : IsSimpleSupportNetwork N G =
    (G ≤ N ∧ (edgeInduce N G.arcSet).IsSpanning ∧ G.IsAcyclic ∧
      (∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)) ∧
      Subtype.val '' leafSet (smoothSimple G) = leafSet N ∧
      IsRootedBinaryPhylogeneticNetworkOn (smoothSimple G) {u : smoothedSet G | u.1 ∈ leafSet N}) :=
  by rfl

/-- Relationship between simple and multigraph support networks. -/
theorem isSimpleSupportNetwork_iff_isSupportNetwork_and_subsingleton {N G : Digraph V} :
    IsSimpleSupportNetwork N G ↔
      IsSupportNetwork N G ∧ ∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w) := by
  rw [isSimpleSupportNetwork_def, isSupportNetwork_def]
  by_cases h : G.IsAcyclic ∧ ∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)
  · obtain ⟨hacyc, hsub⟩ := h
    have hdeg_in : ∀ u, (smoothSimple G).inDegree u = quiverInDegree (smoothQuiver G) u :=
      fun u ↦ (inDegree_smoothSimple_of_subsingleton hacyc hsub u).trans
        (quiverInDegree_smoothQuiver hacyc u).symm
    have hdeg_out : ∀ u, (smoothSimple G).outDegree u = quiverOutDegree (smoothQuiver G) u :=
      fun u ↦ (outDegree_smoothSimple_of_subsingleton hacyc hsub u).trans
        (quiverOutDegree_smoothQuiver hacyc u).symm
    have hset_eq : leafSet (smoothSimple G) = {u : smoothedSet G |
        (∑ w : smoothedSet G, Fintype.card (SmoothedPath G u w)) = 0} := by
      ext u; rw [mem_leafSet_iff, hdeg_out, quiverOutDegree_def]; rfl
    rw [isRootedBinaryPhylogeneticNetworkOn_def, isBinaryPhylogeneticMultiNetworkOn_def, hset_eq,
      leafSet_def]; simp_rw [hdeg_in, hdeg_out]
    have := quiverIsAcyclic_smoothQuiver hacyc; have := isEmpty_smoothedPath_self hacyc
    have := isAcyclic_smoothSimple hacyc; tauto
  · tauto

private lemma mem_support_deg_iff {a b : ℕ} :
    (a, b) ∈ ({(1, 1), (1, 2), (2, 1)} : Set (ℕ × ℕ)) ↔
      (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by simp

/-- Exact vertex-degree characterization of support networks `G` of `N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.isSupportNetwork_iff_degrees {N G : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    IsSupportNetwork N G ↔
      G ≤ N ∧ G.inDegree hN.root = 0 ∧ G.outDegree hN.root ∈ ({1, 2} : Set ℕ) ∧
        leafSet G = leafSet N ∧ (∀ x ∈ leafSet N, G.inDegree x = 1) ∧
        ∀ v : V, v ∉ leafSet N → v ≠ hN.root →
          (G.inDegree v, G.outDegree v) ∈ ({(1, 1), (1, 2), (2, 1)} : Set (ℕ × ℕ)) := by
  have hsm_of : ∀ {v : V}, G.inDegree v ≠ 1 ∨ G.outDegree v ≠ 1 → v ∈ smoothedSet G :=
    fun h ↦ by rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
  constructor
  · rintro ⟨hGN, _, hacyc, hleaf_img, hmulti⟩
    have hin0_root : G.inDegree hN.root = 0 := by
      have := inDegree_mono hGN hN.root; rw [hN.inDegree_root] at this; omega
    let ρ₀ : smoothedSet G := ⟨hN.root, hsm_of (by omega)⟩
    have hleaf_eq : leafSet G = leafSet N := by
      ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · have hout0 : G.outDegree v = 0 := mem_leafSet_iff.mp hv
        rw [← hleaf_img]; refine ⟨⟨v, hsm_of (by omega)⟩, ?_, rfl⟩
        change (∑ w : smoothedSet G, Fintype.card (SmoothedPath G ⟨v, _⟩ w)) = 0
        rw [sum_card_smoothedPath_out hacyc]; exact hout0
      · have := outDegree_mono hGN v; rw [mem_leafSet_iff.mp hv] at this
        exact mem_leafSet_iff.mpr (by omega)
    have hleaf_in : ∀ x ∈ leafSet N, G.inDegree x = 1 := fun x hx ↦ by
      have hout0 : G.outDegree x = 0 := mem_leafSet_iff.mp (hleaf_eq.symm ▸ hx)
      simpa [quiverInDegree_smoothQuiver hacyc] using
        hmulti.2.2.2.2.1.2 ⟨x, hsm_of (by omega)⟩ hx
    obtain ⟨ρ₁, hρ₁_spec, hρ₁_uniq⟩ := hmulti.2.2.2.1
    have hρ₀_eq_ρ₁ : ρ₀ = ρ₁ := by
      have hρ₀_in : quiverInDegree (smoothQuiver G) ρ₀ = 0 := by
        rw [quiverInDegree_smoothQuiver hacyc]; exact hin0_root
      refine hρ₁_uniq ρ₀ (by_contra fun hnot ↦ ?_)
      rcases hmulti.2.2.2.2.2 ρ₀ hN.root_notMem_leafSet hnot with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    have hroot_out : G.outDegree hN.root ∈ ({1, 2} : Set ℕ) := by
      have hout := hρ₀_eq_ρ₁ ▸ hρ₁_spec.2; rw [quiverOutDegree_smoothQuiver hacyc] at hout
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hout
    refine ⟨hGN, hin0_root, hroot_out, hleaf_eq, hleaf_in, fun v hvX hvρ ↦ ?_⟩
    by_cases hv_sub : v ∈ subdivisionSet G
    · exact mem_support_deg_iff.mpr (.inl (mem_subdivisionSet_iff.mp hv_sub))
    · have hdeg := hmulti.2.2.2.2.2 ⟨v, hv_sub⟩ hvX fun hc ↦
        hvρ (congrArg Subtype.val ((hρ₁_uniq ⟨v, hv_sub⟩ hc).trans hρ₀_eq_ρ₁.symm))
      rw [quiverInDegree_smoothQuiver hacyc, quiverOutDegree_smoothQuiver hacyc] at hdeg
      exact mem_support_deg_iff.mpr (.inr hdeg)
  · rintro ⟨hGN, hin0_root, hroot_out, hleaf_eq, hleaf_in, hint⟩
    have hacyc : G.IsAcyclic := hN.isAcyclic.anti hGN
    have hroot_out' : G.outDegree hN.root = 1 ∨ G.outDegree hN.root = 2 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hroot_out
    have hspan : (edgeInduce N G.arcSet).IsSpanning := by
      rw [isSpanning_edgeInduce_iff]; intro v
      by_cases hvρ : v = hN.root
      · subst hvρ; have hpos : 0 < G.outDegree hN.root := by omega
        obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hpos; exact ⟨w, .inl ⟨hGN hw, hw⟩⟩
      · have hin_pos : 0 < G.inDegree v := by
          by_cases hvX : v ∈ leafSet N
          · rw [hleaf_in v hvX]; omega
          · rcases mem_support_deg_iff.mp (hint v hvX hvρ) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        obtain ⟨u, hu⟩ := inDegree_pos_iff.mp hin_pos; exact ⟨u, .inr ⟨hGN hu, hu⟩⟩
    have hleaf_sm : ∀ x ∈ leafSet N, x ∈ smoothedSet G := fun x hx ↦
      hsm_of (.inr (by rw [mem_leafSet_iff.mp (hleaf_eq.symm ▸ hx)]; omega))
    have hset_eq : {u : smoothedSet G | quiverOutDegree (smoothQuiver G) u = 0} =
        {u : smoothedSet G | u.1 ∈ leafSet N} := by
      ext u; change quiverOutDegree (smoothQuiver G) u = 0 ↔ u.1 ∈ leafSet N
      rw [quiverOutDegree_smoothQuiver hacyc, ← mem_leafSet_iff, hleaf_eq]
    have hleaf_img : Subtype.val '' {u : smoothedSet G |
        (∑ w : smoothedSet G, Fintype.card (SmoothedPath G u w)) = 0} = leafSet N := by
      change Subtype.val '' {u : smoothedSet G | quiverOutDegree (smoothQuiver G) u = 0} = _
      rw [hset_eq]; ext x
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx ↦ ⟨⟨x, hleaf_sm x hx⟩, hx, rfl⟩⟩
    let ρ₀ : smoothedSet G := ⟨hN.root, hsm_of (by omega)⟩
    obtain ⟨x₀, hx₀⟩ := hN.leafSet_nonempty
    refine ⟨hGN, hspan, hacyc, hleaf_img, ⟨⟨x₀, hleaf_sm x₀ hx₀⟩, hx₀⟩,
      quiverIsAcyclic_smoothQuiver hacyc, isEmpty_smoothedPath_self hacyc, ?_,
      ⟨hset_eq, fun u hu ↦ by rw [quiverInDegree_smoothQuiver hacyc]; exact hleaf_in u.1 hu⟩, ?_⟩
    · refine ⟨ρ₀, ?_, fun u hu ↦ Subtype.ext ?_⟩
      · dsimp only; rw [quiverInDegree_smoothQuiver hacyc, quiverOutDegree_smoothQuiver hacyc]
        exact ⟨hin0_root, hroot_out'⟩
      · have hin0 : G.inDegree u.1 = 0 := by simpa [quiverInDegree_smoothQuiver hacyc] using hu.1
        by_contra hne; by_cases huX : u.1 ∈ leafSet N
        · have := hleaf_in u.1 huX; omega
        · rcases mem_support_deg_iff.mp (hint u.1 huX hne) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · intro u huX hunot
      have hvρ : u.1 ≠ hN.root := fun heq ↦ hunot <| by
        have hu_eq : u = ρ₀ := Subtype.ext heq; subst hu_eq
        rw [quiverInDegree_smoothQuiver hacyc, quiverOutDegree_smoothQuiver hacyc]
        exact ⟨hin0_root, hroot_out'⟩
      rw [quiverInDegree_smoothQuiver hacyc, quiverOutDegree_smoothQuiver hacyc]
      exact (mem_support_deg_iff.mp (hint u.1 huX hvρ)).elim (fun h11 ↦ (u.2 h11).elim) id

/-- Every rooted binary phylogenetic network `N` is a support network of itself. -/
theorem IsRootedBinaryPhylogeneticNetwork.self_isSupportNetwork {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) : IsSupportNetwork N N := by
  rw [hN.isSupportNetwork_iff_degrees]
  refine ⟨le_rfl, hN.inDegree_root, ?_, rfl, fun _ hx ↦ hN.inDegree_of_mem_leafSet hx,
    fun v hvX hvρ ↦ mem_support_deg_iff.mpr (.inr (hN.internal_degrees hvX hvρ))⟩
  rcases hN.outDegree_root with h1 | h2 <;> simp [*]

namespace IsSupportNetwork
variable {N G : Digraph V}

theorem le (hG : IsSupportNetwork N G) : G ≤ N := hG.1
theorem isSpanning_edgeInduce (hG : IsSupportNetwork N G) : (edgeInduce N G.arcSet).IsSpanning :=
  hG.2.1
theorem isAcyclic (hG : IsSupportNetwork N G) : G.IsAcyclic := hG.2.2.1

/-- In any support network `G` of `N`, `hN.root` is the unique vertex of in-degree `0`. -/
theorem inDegree_eq_zero_iff (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) {v : V} : G.inDegree v = 0 ↔ v = hN.root := by
  obtain ⟨_, hin0, _, _, hleaf_in, hint⟩ := hN.isSupportNetwork_iff_degrees.mp hG
  refine ⟨fun hv0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hin0⟩
  by_cases hvX : v ∈ leafSet N
  · have := hleaf_in v hvX; omega
  · rcases mem_support_deg_iff.mp (hint v hvX hne) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Every support network `G` of `N` is weakly connected. -/
theorem connected (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) :
    G.toSimpleGraphInclusive.Connected :=
  { preconnected := (isQuasiStronglyConnected_iff.mpr ⟨hN.root,
      reflTransGen_of_unique_inDegree_zero hG.isAcyclic
        (fun _ ↦ (hG.inDegree_eq_zero_iff hN).mp)⟩).preconnected
    nonempty := ⟨hN.root⟩ }

/-- Handshaking identity `r(G) + |V| = |E(G)| + 1` for any support network `G` of `N`. -/
theorem reticulationCount_add_card_eq_arcCount_add_one
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) :
    reticulationCount G + Fintype.card V = G.arcCount + 1 := by
  obtain ⟨_, hin0, _, _, hleaf_in, hint⟩ := hN.isSupportNetwork_iff_degrees.mp hG
  refine count_inDegree_two_add_card_eq_arcCount_add_one hin0 (fun v hvρ ↦ ?_) (fun v ↦ ?_)
  · by_cases hvX : v ∈ leafSet N
    · exact .inl (hleaf_in v hvX)
    · rcases mem_support_deg_iff.mp (hint v hvX hvρ) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  · refine ⟨fun hr ↦ (isReticulation_iff.mp hr).1, fun h2 ↦ isReticulation_iff.mpr ⟨h2, ?_⟩⟩
    have hvρ : v ≠ hN.root := fun heq ↦ by rw [heq, hin0] at h2; omega
    have hvX : v ∉ leafSet N := fun hx ↦ by rw [hleaf_in v hx] at h2; omega
    rcases mem_support_deg_iff.mp (hint v hvX hvρ) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega

/-- For any support network `G` of `N`, `reticulationCount G = tier G`. -/
theorem reticulationCount_eq_tier (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) : reticulationCount G = tier G := by
  rw [tier_def]; have := hG.reticulationCount_add_card_eq_arcCount_add_one hN; omega

/-- `reticulationCount G` equals the multigraph reticulation count of `smoothQuiver G`. -/
theorem reticulationCount_eq_quiverReticulationCount (hG : IsSupportNetwork N G) :
    reticulationCount G = quiverReticulationCount (smoothQuiver G) :=
  (quiverReticulationCount_smoothQuiver hG.isAcyclic).symm

end IsSupportNetwork

/-- The `Finset` `𝒜_N` of all support networks of `N`. -/
noncomputable def supportNetworks (N : Digraph V) : Finset (Digraph V) := by
  classical exact Finset.univ.filter (IsSupportNetwork N)
@[simp, grind =] theorem mem_supportNetworks_iff {N G : Digraph V} :
    G ∈ supportNetworks N ↔ IsSupportNetwork N G := by classical simp [supportNetworks]
/-- The `Finset` `ℬ_N` of minimal support networks of `N`. -/
noncomputable def minimalSupportNetworks (N : Digraph V) : Finset (Digraph V) := by
  classical exact Finset.univ.filter (Minimal (IsSupportNetwork N))
@[simp, grind =] theorem mem_minimalSupportNetworks_iff {N G : Digraph V} :
    G ∈ minimalSupportNetworks N ↔ Minimal (IsSupportNetwork N) G := by
  classical simp [minimalSupportNetworks]
/-- The `Finset` `𝒞_N` of minimum support networks of `N`. -/
noncomputable def minimumSupportNetworks (N : Digraph V) : Finset (Digraph V) := by
  classical exact Finset.univ.filter fun G : Digraph V ↦
    IsSupportNetwork N G ∧ ∀ G', IsSupportNetwork N G' → G.arcCount ≤ G'.arcCount
@[simp, grind =] theorem mem_minimumSupportNetworks_iff {N G : Digraph V} :
    G ∈ minimumSupportNetworks N ↔
      IsSupportNetwork N G ∧ ∀ G', IsSupportNetwork N G' → G.arcCount ≤ G'.arcCount := by
  classical simp [minimumSupportNetworks]

/-- Every minimum support network is minimal (`𝒞_N ⊆ ℬ_N`). -/
theorem minimumSupportNetworks_subset_minimalSupportNetworks (N : Digraph V) :
    minimumSupportNetworks N ⊆ minimalSupportNetworks N := by
  intro G hG; obtain ⟨hGs, hmin⟩ := mem_minimumSupportNetworks_iff.mp hG
  refine mem_minimalSupportNetworks_iff.mpr ⟨hGs, fun G' hG's hle ↦ ?_⟩
  have hcard : G.arcSet.ncard ≤ G'.arcSet.ncard := by
    rw [← arcCount_def, ← arcCount_def]; exact hmin G' hG's
  have heq := Set.eq_of_subset_of_ncard_le (fun _ he ↦ hle he) hcard (Set.toFinite _)
  exact fun u v huv ↦ (heq ▸ huv : (u, v) ∈ G'.arcSet)
/-- Every minimal support network is a support network (`ℬ_N ⊆ 𝒜_N`). -/
theorem minimalSupportNetworks_subset_supportNetworks (N : Digraph V) :
    minimalSupportNetworks N ⊆ supportNetworks N :=
  fun _ hG ↦ mem_supportNetworks_iff.mpr (mem_minimalSupportNetworks_iff.mp hG).prop
/-- Every minimum support network is a support network (`𝒞_N ⊆ 𝒜_N`). -/
theorem minimumSupportNetworks_subset_supportNetworks (N : Digraph V) :
    minimumSupportNetworks N ⊆ supportNetworks N :=
  (minimumSupportNetworks_subset_minimalSupportNetworks N).trans
    (minimalSupportNetworks_subset_supportNetworks N)

/-- `𝒜_N` is nonempty for any rooted binary phylogenetic network `N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.supportNetworks_nonempty {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) : (supportNetworks N).Nonempty :=
  ⟨N, mem_supportNetworks_iff.mpr hN.self_isSupportNetwork⟩
/-- `𝒞_N` is nonempty for any rooted binary phylogenetic network `N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.minimumSupportNetworks_nonempty {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) : (minimumSupportNetworks N).Nonempty := by
  obtain ⟨G, hG, hmin⟩ :=
    Finset.exists_min_image (supportNetworks N) arcCount hN.supportNetworks_nonempty
  exact ⟨G, mem_minimumSupportNetworks_iff.mpr ⟨mem_supportNetworks_iff.mp hG,
    fun G' hG' ↦ hmin G' (mem_supportNetworks_iff.mpr hG')⟩⟩
/-- `ℬ_N` is nonempty for any rooted binary phylogenetic network `N`. -/
theorem IsRootedBinaryPhylogeneticNetwork.minimalSupportNetworks_nonempty {N : Digraph V}
    (hN : IsRootedBinaryPhylogeneticNetwork N) : (minimalSupportNetworks N).Nonempty :=
  hN.minimumSupportNetworks_nonempty.mono (minimumSupportNetworks_subset_minimalSupportNetworks N)

/-- The base tier `r*(N)` of `N`. -/
noncomputable def baseTier (N : Digraph V) : ℕ :=
  sInf (reticulationCount '' (supportNetworks N : Set (Digraph V)))
lemma baseTier_def (N : Digraph V) :
    baseTier N = sInf (reticulationCount '' (supportNetworks N : Set (Digraph V))) := by rfl
/-- A network `N` is tier-`k`-based if its base tier equals `k`. -/
def IsTierBased (N : Digraph V) (k : ℕ) : Prop := baseTier N = k
lemma isTierBased_def (N : Digraph V) (k : ℕ) : IsTierBased N k = (baseTier N = k) := by rfl
@[simp, grind =] theorem isTierBased_iff {N : Digraph V} {k : ℕ} :
    IsTierBased N k ↔ baseTier N = k := .rfl
end SmoothingAndSupport
end Papers.arxiv_2505_11947
