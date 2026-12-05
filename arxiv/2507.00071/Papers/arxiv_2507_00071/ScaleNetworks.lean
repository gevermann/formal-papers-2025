module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_00071.Compositions
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Scale Networks, Composition Tree, and Hypercube Interpolation

Graph structures on integer compositions modeling musical scales under standard Lean axioms:
the binary composition tree `𝔗`, the inductive interpolation network `𝔉` and its equivalence
with block interpolation and `hypercubeGraph (n - 1)`, directed `k±`-step interpolation
relations `𝔉^{k+}` / `𝔉^{k-}`, and the length (`𝔏`), modes (`𝔐`), and induced scale networks.

## Main declarations

* `Papers.arxiv_2507_00071.ScaleSite`, `Papers.arxiv_2507_00071.compositionTree`,
  `Papers.arxiv_2507_00071.compositionTree_isTree`: composition sites and binary tree `𝔗`.
* `Papers.arxiv_2507_00071.interpolationNetwork`, `Papers.arxiv_2507_00071.Interpolate`,
  `Papers.arxiv_2507_00071.interpolate_iff_interpolationNetwork_adj`: inductive sibling/cousin
  construction of `𝔉` and equivalence with block-split/merge interpolation.
* `Papers.arxiv_2507_00071.pitchClassSet`, `Papers.arxiv_2507_00071.compHypercubeEquiv`,
  `Papers.arxiv_2507_00071.interpolationNetworkIsoHypercube`,
  `Papers.arxiv_2507_00071.interpStepPlus`, `Papers.arxiv_2507_00071.interpStepMinus`,
  `Papers.arxiv_2507_00071.interpolationNetwork_adj_iff_interpStep_one`: pitch-class sets,
  hypercube isomorphism, and `k±`-step directed interpolation networks.
* `Papers.arxiv_2507_00071.lengthNetwork`, `Papers.arxiv_2507_00071.modesNetwork`,
  `Papers.arxiv_2507_00071.inducedScaleNetwork`: length, modes, and induced scale networks.

## Source correspondence

* `arXiv:2507.00071v1` (`RFS.tex`, Section 3.3, lines 785–996, Definition 1 and Theorem 1
  `\label{thm:interpolation}`).

## Formalization notes

* `RFS.tex`, Section 3.3.2, Theorem 1 (line 870) and proof (line 910): `𝔉` on `𝒞_n` (`n ≥ 1`,
  `#𝒞_n = 2^(n - 1)`) is printed as a hypercube of dimension `n` in Theorem 1 and `2^(n - 1)`
  in its proof. The exact dimension is `n - 1` (`interpolationNetworkIsoHypercube`), whereas no
  isomorphism exists to `hypercubeGraph n`
  (`isEmpty_interpolationNetwork_iso_hypercubeGraph_self`) or `hypercubeGraph (2 ^ (n - 1))`
  (`isEmpty_interpolationNetwork_iso_hypercubeGraph_two_pow`).
-/

public section
namespace Papers.arxiv_2507_00071

/-! ### Composition tree `𝔗` -/

/-- Vertex type `𝒞 = ⨆_{n ≥ 1} 𝒞_n` of all compositions of positive integers. -/
abbrev ScaleSite : Type := Σ n : PNat, Composition n.1
/-- Thick edges in the composition tree connect `w ∈ 𝒞_n` and `w ⋆ 1 ∈ 𝒞_{n+1}`. -/
def IsThickTreeEdge (u v : ScaleSite) : Prop :=
  ∃ (n : PNat) (w : Composition n.1),
    (u = ⟨n, w⟩ ∧ v = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compStarOne n.2 w⟩) ∨
      (v = ⟨n, w⟩ ∧ u = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compStarOne n.2 w⟩)
/-- Unfolding characterization of `IsThickTreeEdge`. -/
theorem isThickTreeEdge_iff {u v : ScaleSite} : IsThickTreeEdge u v ↔
    ∃ (n : PNat) (w : Composition n.1),
      (u = ⟨n, w⟩ ∧ v = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compStarOne n.2 w⟩) ∨
        (v = ⟨n, w⟩ ∧ u = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compStarOne n.2 w⟩) := by rfl
/-- Thin edges in the composition tree connect `w ∈ 𝒞_n` and `w ⋄ 1 ∈ 𝒞_{n+1}`. -/
def IsThinTreeEdge (u v : ScaleSite) : Prop :=
  ∃ (n : PNat) (w : Composition n.1),
    (u = ⟨n, w⟩ ∧ v = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compDiamondOne w⟩) ∨
      (v = ⟨n, w⟩ ∧ u = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compDiamondOne w⟩)
/-- Unfolding characterization of `IsThinTreeEdge`. -/
theorem isThinTreeEdge_iff {u v : ScaleSite} : IsThinTreeEdge u v ↔
    ∃ (n : PNat) (w : Composition n.1),
      (u = ⟨n, w⟩ ∧ v = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compDiamondOne w⟩) ∨
        (v = ⟨n, w⟩ ∧ u = ⟨⟨n.1 + 1, Nat.succ_pos _⟩, compDiamondOne w⟩) := by rfl

private lemma isThickTreeEdge_info {u v : ScaleSite} (h : IsThickTreeEdge u v) :
    (u.1.1 + 1 = v.1.1 ∧ IsFilledComp v.2) ∨ (v.1.1 + 1 = u.1.1 ∧ IsFilledComp u.2) := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [.inl ⟨rfl, isFilledComp_compStarOne n.2 w⟩, .inr ⟨rfl, isFilledComp_compStarOne n.2 w⟩]
private lemma isThinTreeEdge_info {u v : ScaleSite} (h : IsThinTreeEdge u v) :
    (u.1.1 + 1 = v.1.1 ∧ ¬ IsFilledComp v.2) ∨ (v.1.1 + 1 = u.1.1 ∧ ¬ IsFilledComp u.2) := by
  rcases h with ⟨_, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [.inl ⟨rfl, not_isFilledComp_compDiamondOne w⟩,
    .inr ⟨rfl, not_isFilledComp_compDiamondOne w⟩]

/-- No pair of sites is joined simultaneously by a thick edge and a thin edge. -/
theorem not_isThickTreeEdge_and_isThinTreeEdge (u v : ScaleSite) :
    ¬ (IsThickTreeEdge u v ∧ IsThinTreeEdge u v) := fun ⟨h1, h2⟩ ↦ by
  rcases isThickTreeEdge_info h1 with ⟨_, hf⟩ | ⟨_, hf⟩ <;>
    rcases isThinTreeEdge_info h2 with ⟨_, hnf⟩ | ⟨_, hnf⟩ <;> first | exact hnf hf | omega
/-- The infinite binary composition tree `𝔗` on `ScaleSite`, formed by thick and thin edges. -/
def compositionTree : SimpleGraph ScaleSite where
  Adj u v := IsThickTreeEdge u v ∨ IsThinTreeEdge u v
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨n, w, e⟩ ↦ ⟨n, w, e.symm⟩) fun ⟨n, w, e⟩ ↦ ⟨n, w, e.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h ↦ by rcases isThickTreeEdge_info h with _ | _ <;> omega)
    fun h ↦ by rcases isThinTreeEdge_info h with _ | _ <;> omega⟩
/-- Adjacency in `compositionTree` is the disjunction of thick and thin tree edges. -/
@[simp] theorem compositionTree_adj {u v : ScaleSite} :
    compositionTree.Adj u v ↔ IsThickTreeEdge u v ∨ IsThinTreeEdge u v := by rfl

private lemma eq_parent_site_of_adj_lt {u v : ScaleSite} (hadj : compositionTree.Adj u v)
    (hlt : v.1.1 < u.1.1) :
    ∃ hn : 2 ≤ u.1.1, v = ⟨⟨u.1.1 - 1, by omega⟩, compParent hn u.2⟩ := by
  rcases compositionTree_adj.mp hadj with ⟨⟨k, hk⟩, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨⟨k, hk⟩, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> try exact absurd hlt (Nat.not_lt.mpr k.le_succ)
  exacts [⟨Nat.succ_le_succ hk, Sigma.ext (Subtype.ext rfl)
      (heq_of_eq (compParent_compStarOne hk w).symm)⟩,
    ⟨Nat.succ_le_succ hk, Sigma.ext (Subtype.ext rfl)
      (heq_of_eq (compParent_compDiamondOne hk w).symm)⟩]

/-- A site `⟨n, s⟩` (`2 ≤ n`) is joined to its parent by a thick edge iff `s` is filled. -/
theorem isThickTreeEdge_compParent_iff {n : PNat} (hn : 2 ≤ n.1) (s : Composition n.1) :
    IsThickTreeEdge ⟨n, s⟩ ⟨⟨n.1 - 1, by omega⟩, compParent hn s⟩ ↔ IsFilledComp s := by
  refine ⟨fun h ↦ (isThickTreeEdge_info h).elim (fun ⟨e, _⟩ ↦ by dsimp at e; omega) And.right,
    fun hs ↦ ?_⟩
  rcases n with ⟨k, hk⟩; dsimp at hn; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact ⟨⟨m + 1, Nat.succ_pos m⟩, compParent hn s, .inr ⟨rfl,
    Sigma.ext rfl (heq_of_eq (eq_compStarOne_compParent (Nat.succ_pos m) hs))⟩⟩
/-- A site `⟨n, s⟩` (`2 ≤ n`) is joined to its parent by a thin edge iff `s` is non-filled. -/
theorem isThinTreeEdge_compParent_iff {n : PNat} (hn : 2 ≤ n.1) (s : Composition n.1) :
    IsThinTreeEdge ⟨n, s⟩ ⟨⟨n.1 - 1, by omega⟩, compParent hn s⟩ ↔ ¬ IsFilledComp s := by
  refine ⟨fun h ↦ (isThinTreeEdge_info h).elim (fun ⟨e, _⟩ ↦ by dsimp at e; omega) And.right,
    fun hs ↦ ?_⟩
  rcases n with ⟨k, hk⟩; dsimp at hn; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact ⟨⟨m + 1, Nat.succ_pos m⟩, compParent hn s, .inr ⟨rfl,
    Sigma.ext rfl (heq_of_eq (eq_compDiamondOne_compParent (Nat.succ_pos m) hs))⟩⟩
/-- Every site `⟨n, s⟩` with `2 ≤ n` is adjacent in `compositionTree` to its parent. -/
theorem compositionTree_adj_compParent {n : PNat} (hn : 2 ≤ n.1) (s : Composition n.1) :
    compositionTree.Adj ⟨n, s⟩ ⟨⟨n.1 - 1, by omega⟩, compParent hn s⟩ := by
  rw [compositionTree_adj, isThickTreeEdge_compParent_iff, isThinTreeEdge_compParent_iff]
  exact em (IsFilledComp s)

private lemma compositionTree_size_step {u v : ScaleSite} (h : compositionTree.Adj u v) :
    u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1 :=
  (compositionTree_adj.mp h).elim (fun h ↦ (isThickTreeEdge_info h).imp And.left And.left)
    fun h ↦ (isThinTreeEdge_info h).imp And.left And.left
private lemma compositionTree_parent_unique {u v₁ v₂ : ScaleSite}
    (h₁ : compositionTree.Adj u v₁) (hlt₁ : v₁.1.1 < u.1.1)
    (h₂ : compositionTree.Adj u v₂) (hlt₂ : v₂.1.1 < u.1.1) : v₁ = v₂ :=
  (eq_parent_site_of_adj_lt h₁ hlt₁).choose_spec.trans
    (eq_parent_site_of_adj_lt h₂ hlt₂).choose_spec.symm
private lemma reachable_root : ∀ k : ℕ, ∀ (hk : 0 < k) (s : Composition k),
    compositionTree.Reachable ⟨⟨1, zero_lt_one⟩, Composition.single 1 zero_lt_one⟩ ⟨⟨k, hk⟩, s⟩
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, s => Fintype.card_le_one_iff.mp (card_compositions 1).le s _ ▸ .refl _
  | m + 2, hk, s =>
      let hn : 2 ≤ (⟨m + 2, hk⟩ : PNat).1 := by dsimp; omega
      (reachable_root (m + 1) (Nat.succ_pos m) (compParent hn s)).trans
        (compositionTree_adj_compParent hn s).symm.reachable

/-- The composition tree `𝔗` is connected. -/
theorem compositionTree_connected : compositionTree.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨⟨1, zero_lt_one⟩, Composition.single 1 zero_lt_one⟩, fun ⟨⟨k, hk⟩, s⟩ ↦
    reachable_root k hk s⟩

private lemma upward_trail_last : ∀ {x y z : ScaleSite} (hxy : compositionTree.Adj x y)
    (r : compositionTree.Walk y z), x.1.1 < y.1.1 → (SimpleGraph.Walk.cons hxy r).edges.Nodup →
      x.1.1 < z.1.1 ∧ ∃ w, compositionTree.Adj w z ∧ w.1.1 < z.1.1 ∧
        Sym2.mk w z ∈ (SimpleGraph.Walk.cons hxy r).edges
  | x, _, _, hxy, .nil, hlt, _ => ⟨hlt, x, hxy, hlt, List.mem_singleton.mpr rfl⟩
  | x, y, _, hxy, @SimpleGraph.Walk.cons _ _ _ u _ hyu r', hlt, hnodup => by
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hxu : x ≠ u := fun h ↦ List.ne_of_not_mem_cons hnodup.1 (h ▸ Sym2.eq_swap)
      have hyu_lt : y.1.1 < u.1.1 := (compositionTree_size_step hyu).elim (fun _ ↦ by omega)
        fun _ ↦ absurd (compositionTree_parent_unique hxy.symm hlt hyu (by omega)) hxu
      obtain ⟨huz, w, hwz, hwlt, hm⟩ := upward_trail_last hyu r' hyu_lt hnodup.2
      exact ⟨Nat.lt_trans hlt huz, w, hwz, hwlt, List.mem_cons_of_mem _ hm⟩
private lemma trail_le_or_last_up : ∀ {x z : ScaleSite} (q : compositionTree.Walk x z),
    q.edges.Nodup → z.1.1 ≤ x.1.1 ∨
      ∃ w, compositionTree.Adj w z ∧ w.1.1 < z.1.1 ∧ Sym2.mk w z ∈ q.edges
  | _, _, .nil, _ => .inl le_rfl
  | _, _, .cons hxy r, hnodup => (compositionTree_size_step hxy).elim
      (fun _ ↦ .inr (upward_trail_last hxy r (by omega) hnodup).2) fun _ ↦ by
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        exact (trail_le_or_last_up r hnodup.2).imp (fun _ ↦ by omega) fun ⟨w, hwz, hwlt, hm⟩ ↦
          ⟨w, hwz, hwlt, List.mem_cons_of_mem _ hm⟩

/-- The composition tree `𝔗` is acyclic. -/
theorem compositionTree_isAcyclic : compositionTree.IsAcyclic := by
  intro v₀ c hc; have hnodup := hc.isTrail.edges_nodup
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ v₁ _ huv q =>
      rcases compositionTree_size_step huv with hup | hdown
      · have := (upward_trail_last huv q (by omega) hnodup).1; omega
      · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        rcases trail_le_or_last_up q hnodup.2 with _ | ⟨w, hwv₀, hwlt, hm⟩; · omega
        obtain rfl := compositionTree_parent_unique huv (by omega) hwv₀.symm hwlt
        exact hnodup.1 (Sym2.eq_swap ▸ hm)
/-- The composition tree `𝔗` is a tree. -/
theorem compositionTree_isTree : compositionTree.IsTree :=
  ⟨compositionTree_connected, compositionTree_isAcyclic⟩

/-! ### Interpolation network `𝔉` and block-split/merge interpolation -/

/-- Thick edges in the interpolation network join siblings `w ⋆ 1` and `w ⋄ 1` in `𝒞_n`. -/
def IsThickInterpEdge : ∀ {n : ℕ}, Composition n → Composition n → Prop
  | 0, _, _ | 1, _, _ => False
  | m + 2, u, v => ∃ w : Composition (m + 1),
      (u = compStarOne (Nat.succ_pos m) w ∧ v = compDiamondOne w) ∨
        (u = compDiamondOne w ∧ v = compStarOne (Nat.succ_pos m) w)
/-- Characterization of `IsThickInterpEdge` on `𝒞_{m+2}`. -/
theorem isThickInterpEdge_succ_succ_iff {m : ℕ} {u v : Composition (m + 2)} :
    IsThickInterpEdge u v ↔ ∃ w : Composition (m + 1),
      (u = compStarOne (Nat.succ_pos m) w ∧ v = compDiamondOne w) ∨
        (u = compDiamondOne w ∧ v = compStarOne (Nat.succ_pos m) w) := by rfl
/-- Inductive adjacency relation of the interpolation network `𝔉` on `𝒞_n`. -/
def interpolationAdj : ∀ n : ℕ, Composition n → Composition n → Prop
  | 0 | 1 => fun _ _ ↦ False
  | m + 2 => fun u v ↦ IsThickInterpEdge u v ∨
      ∃ w₁ w₂ : Composition (m + 1), w₁ ≠ w₂ ∧ interpolationAdj (m + 1) w₁ w₂ ∧
        ((u = compStarOne (Nat.succ_pos m) w₁ ∧ v = compStarOne (Nat.succ_pos m) w₂) ∨
          (u = compDiamondOne w₁ ∧ v = compDiamondOne w₂))
/-- Inductive unfolding of `interpolationAdj` on `𝒞_{m+2}`. -/
theorem interpolationAdj_succ_succ_iff {m : ℕ} {u v : Composition (m + 2)} :
    interpolationAdj (m + 2) u v ↔ IsThickInterpEdge u v ∨
      ∃ w₁ w₂ : Composition (m + 1), w₁ ≠ w₂ ∧ interpolationAdj (m + 1) w₁ w₂ ∧
        ((u = compStarOne (Nat.succ_pos m) w₁ ∧ v = compStarOne (Nat.succ_pos m) w₂) ∨
          (u = compDiamondOne w₁ ∧ v = compDiamondOne w₂)) := by rfl

private def compBuild {m : ℕ} : Bool → Composition (m + 1) → Composition (m + 2)
  | false, w => compStarOne (Nat.succ_pos m) w
  | true, w => compDiamondOne w
private lemma exists_compBuild {m : ℕ} (s : Composition (m + 2)) :
    ∃ (b : Bool) (w : Composition (m + 1)), s = compBuild b w :=
  (isFilledComp_and_eq_compStarOne_or_eq_compDiamondOne (Nat.succ_pos m) s).elim
    (fun ⟨_, h⟩ ↦ ⟨false, _, h⟩) fun ⟨_, h⟩ ↦ ⟨true, _, h⟩
private lemma compStarOne_ne_compDiamondOne {m : ℕ} (a b : Composition (m + 1)) :
    compStarOne (Nat.succ_pos m) a ≠ compDiamondOne b := fun h ↦
  not_isFilledComp_compDiamondOne b (h ▸ isFilledComp_compStarOne (Nat.succ_pos m) a)
private lemma compBuild_inj {m : ℕ} {b₁ b₂ : Bool} {w₁ w₂ : Composition (m + 1)} :
    compBuild b₁ w₁ = compBuild b₂ w₂ ↔ b₁ = b₂ ∧ w₁ = w₂ := by
  cases b₁ <;> cases b₂ <;>
    simp [compBuild, compStarOne_ne_compDiamondOne, (compStarOne_ne_compDiamondOne _ _).symm]
private lemma interpolationAdj_symm :
    ∀ (n : ℕ) {u v : Composition n}, interpolationAdj n u v → interpolationAdj n v u
  | 0, _, _, h | 1, _, _, h => h
  | _ + 2, _, _, .inl ⟨w, h⟩ => .inl ⟨w, h.symm.imp And.symm And.symm⟩
  | m + 2, _, _, .inr ⟨w₁, w₂, hne, hadj, hk⟩ =>
      .inr ⟨w₂, w₁, hne.symm, interpolationAdj_symm (m + 1) hadj, hk.imp And.symm And.symm⟩
private lemma interpolationAdj_irrefl : ∀ (n : ℕ) (u : Composition n), ¬ interpolationAdj n u u
  | 0, _, h | 1, _, h => h
  | _ + 2, _, .inl ⟨_, .inl ⟨rfl, h⟩⟩ => compStarOne_ne_compDiamondOne _ _ h
  | _ + 2, _, .inl ⟨_, .inr ⟨rfl, h⟩⟩ => compStarOne_ne_compDiamondOne _ _ h.symm
  | m + 2, _, .inr ⟨_, _, hne, _, .inl ⟨rfl, h⟩⟩ => hne ((compStarOne_inj (Nat.succ_pos m)).mp h)
  | _ + 2, _, .inr ⟨_, _, hne, _, .inr ⟨rfl, h⟩⟩ => hne (compDiamondOne_inj.mp h)
private lemma interpolationAdj_compBuild {m : ℕ} {b₁ b₂ : Bool} {w₁ w₂ : Composition (m + 1)} :
    interpolationAdj (m + 2) (compBuild b₁ w₁) (compBuild b₂ w₂) ↔
      (b₁ ≠ b₂ ∧ w₁ = w₂) ∨ (b₁ = b₂ ∧ interpolationAdj (m + 1) w₁ w₂) := by
  change (∃ w, (compBuild b₁ w₁ = compBuild false w ∧ compBuild b₂ w₂ = compBuild true w) ∨
      (compBuild b₁ w₁ = compBuild true w ∧ compBuild b₂ w₂ = compBuild false w)) ∨
    (∃ a₁ a₂, a₁ ≠ a₂ ∧ interpolationAdj (m + 1) a₁ a₂ ∧
      ((compBuild b₁ w₁ = compBuild false a₁ ∧ compBuild b₂ w₂ = compBuild false a₂) ∨
        (compBuild b₁ w₁ = compBuild true a₁ ∧ compBuild b₂ w₂ = compBuild true a₂))) ↔ _
  have hirr : interpolationAdj (m + 1) w₁ w₂ → w₁ ≠ w₂ :=
    fun h e ↦ interpolationAdj_irrefl (m + 1) w₁ (e ▸ h)
  simp only [compBuild_inj]; cases b₁ <;> cases b₂ <;> first | simpa using hirr | simp [eq_comm]

/-- The interpolation network `𝔉` restricted to `𝒞_n`. -/
def interpolationNetwork (n : ℕ) : SimpleGraph (Composition n) where
  Adj := interpolationAdj n
  symm := ⟨fun _ _ h ↦ interpolationAdj_symm n h⟩
  loopless := ⟨interpolationAdj_irrefl n⟩
/-- Adjacency in `interpolationNetwork n` equals `interpolationAdj n`. -/
@[simp] theorem interpolationNetwork_adj {n : ℕ} {u v : Composition n} :
    (interpolationNetwork n).Adj u v ↔ interpolationAdj n u v := by rfl

/-- Two compositions `s, t ∈ 𝒞_n` interpolate if one splits a single block of the other. -/
def Interpolate {n : ℕ} (s t : Composition n) : Prop :=
  (∃ l₁ l₂ : List ℕ, ∃ a b c : ℕ, s.blocks = l₁ ++ [a, b] ++ l₂ ∧ t.blocks = l₁ ++ [c] ++ l₂) ∨
    (∃ l₁ l₂ : List ℕ, ∃ a b c : ℕ, t.blocks = l₁ ++ [a, b] ++ l₂ ∧ s.blocks = l₁ ++ [c] ++ l₂)
/-- Unfolding characterization of `Interpolate`. -/
theorem interpolate_iff {n : ℕ} {s t : Composition n} : Interpolate s t ↔
    (∃ l₁ l₂ : List ℕ, ∃ a b c : ℕ, s.blocks = l₁ ++ [a, b] ++ l₂ ∧
      t.blocks = l₁ ++ [c] ++ l₂) ∨
    (∃ l₁ l₂ : List ℕ, ∃ a b c : ℕ, t.blocks = l₁ ++ [a, b] ++ l₂ ∧
      s.blocks = l₁ ++ [c] ++ l₂) := by rfl
/-- Symmetry of `Interpolate`. -/
theorem Interpolate.symm {n : ℕ} {s t : Composition n} (h : Interpolate s t) :
    Interpolate t s := Or.symm h
/-- Conservation of total size forces the merged block `c` to equal `a + b`. -/
theorem interpolate_block_sum_eq {n : ℕ} {s t : Composition n} {l₁ l₂ : List ℕ} {a b c : ℕ}
    (hs : s.blocks = l₁ ++ [a, b] ++ l₂) (ht : t.blocks = l₁ ++ [c] ++ l₂) : c = a + b := by
  have h1 : (l₁ ++ [a, b] ++ l₂).sum = n := hs ▸ s.blocks_sum
  have h2 : (l₁ ++ [c] ++ l₂).sum = n := ht ▸ t.blocks_sum
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h1 h2; omega
/-- Interpolating compositions have lengths differing by `1`. -/
theorem Interpolate.length_eq {n : ℕ} {s t : Composition n} (h : Interpolate s t) :
    s.length = t.length + 1 ∨ t.length = s.length + 1 :=
  h.imp (fun ⟨_, _, _, _, _, hs, ht⟩ ↦ by
      change s.blocks.length = t.blocks.length + 1; rw [hs, ht]; simp; omega)
    fun ⟨_, _, _, _, _, ht, hs⟩ ↦ by
      change t.blocks.length = s.blocks.length + 1; rw [hs, ht]; simp; omega
/-- No composition interpolates with itself. -/
theorem not_interpolate_self {n : ℕ} (s : Composition n) : ¬ Interpolate s s :=
  fun h ↦ by rcases h.length_eq with _ | _ <;> omega

private def SplitsList (u v : List ℕ) : Prop :=
  ∃ l₁ l₂ : List ℕ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ u = l₁ ++ [a, b] ++ l₂ ∧ v = l₁ ++ [a + b] ++ l₂
private lemma interpolate_iff_splitsList {n : ℕ} {s t : Composition n} :
    Interpolate s t ↔ SplitsList s.blocks t.blocks ∨ SplitsList t.blocks s.blocks :=
  ⟨fun h ↦ h.imp (fun ⟨l₁, l₂, a, b, _, hs, ht⟩ ↦ ⟨l₁, l₂, a, b, s.blocks_pos (by rw [hs]; simp),
      s.blocks_pos (by rw [hs]; simp), hs, interpolate_block_sum_eq hs ht ▸ ht⟩)
    fun ⟨l₁, l₂, a, b, _, ht, hs⟩ ↦ ⟨l₁, l₂, a, b, t.blocks_pos (by rw [ht]; simp),
      t.blocks_pos (by rw [ht]; simp), ht, interpolate_block_sum_eq ht hs ▸ hs⟩,
    fun h ↦ h.imp (fun ⟨l₁, l₂, a, b, _, _, hs, ht⟩ ↦ ⟨l₁, l₂, a, b, a + b, hs, ht⟩)
      fun ⟨l₁, l₂, a, b, _, _, ht, hs⟩ ↦ ⟨l₁, l₂, a, b, a + b, ht, hs⟩⟩
private lemma snoc_inj {xs ys : List ℕ} {x y : ℕ} (h : xs ++ [x] = ys ++ [y]) :
    xs = ys ∧ x = y := by simpa using h
private lemma splitsList_snoc {xs ys : List ℕ} {x y : ℕ} :
    SplitsList (xs ++ [x]) (ys ++ [y]) ↔
      (0 < x ∧ ∃ a : ℕ, 0 < a ∧ xs = ys ++ [a] ∧ y = a + x) ∨ (x = y ∧ SplitsList xs ys) := by
  refine ⟨fun ⟨l₁, l₂, a, b, ha, hb, hu, hv⟩ ↦ ?_, ?_⟩
  · rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂', e, rfl⟩
    · rw [List.append_nil] at hu hv
      obtain ⟨hxs, rfl⟩ := snoc_inj (ys := l₁ ++ [a]) (by simpa [List.append_assoc] using hu)
      obtain ⟨rfl, rfl⟩ := snoc_inj hv; exact .inl ⟨hb, a, ha, hxs, rfl⟩
    · simp only [List.concat_eq_append] at hu hv
      obtain ⟨hxs, rfl⟩ := snoc_inj (ys := l₁ ++ [a, b] ++ l₂')
        (by simpa [List.append_assoc] using hu)
      obtain ⟨hys, hy⟩ := snoc_inj (ys := l₁ ++ [a + b] ++ l₂')
        (by simpa [List.append_assoc] using hv)
      exact .inr ⟨hy.symm, l₁, l₂', a, b, ha, hb, hxs, hys⟩
  · rintro (⟨hx, a, ha, rfl, rfl⟩ | ⟨rfl, l₁, l₂, a, b, ha, hb, rfl, rfl⟩)
    exacts [⟨ys, [], a, x, ha, hx, by simp [List.append_assoc], by simp⟩,
      ⟨l₁, l₂ ++ [x], a, b, ha, hb, by simp [List.append_assoc], by simp [List.append_assoc]⟩]
private lemma not_splitsList_star_diam {m : ℕ} (w₁ w₂ : Composition (m + 1)) :
    ¬ SplitsList (compStarOne (Nat.succ_pos m) w₁).blocks (compDiamondOne w₂).blocks := by
  have hd : 0 < w₁.blocks.getLast (by simp) := w₁.blocks_pos (List.getLast_mem _)
  rw [compStarOne_blocks, compDiamondOne_blocks, splitsList_snoc]
  rintro (⟨_, a, ha, _, h⟩ | ⟨h, _⟩) <;> omega
private lemma splitsList_diam_star_iff {m : ℕ} (w₁ w₂ : Composition (m + 1)) :
    SplitsList (compDiamondOne w₁).blocks (compStarOne (Nat.succ_pos m) w₂).blocks ↔ w₁ = w₂ := by
  have hne₂ : w₂.blocks ≠ [] := by simp
  have hd₂ : 0 < w₂.blocks.getLast hne₂ := w₂.blocks_pos (List.getLast_mem hne₂)
  rw [compDiamondOne_blocks, compStarOne_blocks, splitsList_snoc]
  refine ⟨fun h ↦ h.elim (fun ⟨_, a, _, hw₁, hd⟩ ↦ ?_) (fun ⟨h, _⟩ ↦ by omega), fun h ↦ ?_⟩
  · apply Composition.ext; conv_rhs => rw [← List.dropLast_append_getLast hne₂]
    rw [hw₁]; congr 2; omega
  · subst h; exact .inl ⟨Nat.one_pos, _, hd₂, (List.dropLast_append_getLast hne₂).symm, by omega⟩
private lemma splitsList_diam_diam_iff {m : ℕ} (w₁ w₂ : Composition (m + 1)) :
    SplitsList (compDiamondOne w₁).blocks (compDiamondOne w₂).blocks ↔
      SplitsList w₁.blocks w₂.blocks := by
  rw [compDiamondOne_blocks, compDiamondOne_blocks, splitsList_snoc]
  exact ⟨fun h ↦ h.elim (fun ⟨_, a, ha, _, e⟩ ↦ by omega) And.right, fun h ↦ .inr ⟨rfl, h⟩⟩
private lemma splitsList_star_star_iff {m : ℕ} (w₁ w₂ : Composition (m + 1)) :
    SplitsList (compStarOne (Nat.succ_pos m) w₁).blocks
      (compStarOne (Nat.succ_pos m) w₂).blocks ↔ SplitsList w₁.blocks w₂.blocks := by
  have hd₁ : 0 < w₁.blocks.getLast (by simp) := w₁.blocks_pos (List.getLast_mem _)
  rw [compStarOne_blocks, compStarOne_blocks, splitsList_snoc]
  conv_rhs => rw [← List.dropLast_append_getLast (by simp : w₁.blocks ≠ []),
    ← List.dropLast_append_getLast (by simp : w₂.blocks ≠ []), splitsList_snoc]
  exact ⟨fun h ↦ h.imp (fun ⟨_, a, ha, hx, hy⟩ ↦ ⟨hd₁, a, ha, hx, by omega⟩)
      fun ⟨he, hs⟩ ↦ ⟨by omega, hs⟩,
    fun h ↦ h.imp (fun ⟨_, a, ha, hx, hy⟩ ↦ ⟨by omega, a, ha, hx, by omega⟩)
      fun ⟨he, hs⟩ ↦ ⟨by omega, hs⟩⟩

/-- Two compositions in `𝒞_n` (`1 ≤ n`) interpolate if and only if they are adjacent in `𝔉`. -/
theorem interpolate_iff_interpolationNetwork_adj {n : ℕ} (hn : 1 ≤ n) (s t : Composition n) :
    Interpolate s t ↔ (interpolationNetwork n).Adj s t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
      obtain rfl : s = t := Fintype.card_le_one_iff.mp (card_compositions 1).le s t
      simp [not_interpolate_self]
  | succ m ih =>
      obtain ⟨b₁, w₁, rfl⟩ := exists_compBuild s; obtain ⟨b₂, w₂, rfl⟩ := exists_compBuild t
      have ih' := (ih (Nat.succ_pos m) w₁ w₂).trans interpolationNetwork_adj
      rw [interpolationNetwork_adj, interpolationAdj_compBuild, interpolate_iff_splitsList]
      cases b₁ <;> cases b₂ <;> dsimp only [compBuild]
      · simp [-compStarOne_blocks, splitsList_star_star_iff, ← interpolate_iff_splitsList, ih']
      · simp [-compStarOne_blocks, -compDiamondOne_blocks, splitsList_diam_star_iff,
          not_splitsList_star_diam, eq_comm]
      · simp [-compStarOne_blocks, -compDiamondOne_blocks, splitsList_diam_star_iff,
          not_splitsList_star_diam]
      · simp [-compDiamondOne_blocks, splitsList_diam_diam_iff, ← interpolate_iff_splitsList, ih']

/-! ### Pitch-class sets, hypercube isomorphism, and discrepancy counterexamples -/

/-- Set of non-tonal pitch classes in `{1, ..., n - 1}` (shifted to `Fin (n - 1)`) of `s`. -/
def pitchClassSet {n : ℕ} (s : Composition n) : Finset (Fin (n - 1)) :=
  compositionAsSetEquiv n (compositionEquiv n s)
/-- Unapplied definition of `pitchClassSet` via `compositionAsSetEquiv`. -/
theorem pitchClassSet_def {n : ℕ} (s : Composition n) :
    pitchClassSet s = compositionAsSetEquiv n (compositionEquiv n s) := by rfl

private lemma mem_pitchClassSet_iff {n : ℕ} {s : Composition n} {i : Fin (n - 1)} :
    i ∈ pitchClassSet s ↔ ∃ k < s.length, (s.blocks.take k).sum = (i : ℕ) + 1 := by
  have hle : i ∈ pitchClassSet s ↔ ∃ k ≤ s.length, (s.blocks.take k).sum = (i : ℕ) + 1 := by
    dsimp only [pitchClassSet, compositionAsSetEquiv, Equiv.coe_fn_mk]
    simp [CompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq,
      show ((compositionEquiv n) s).boundaries.card = s.length + 1 from
        s.card_boundaries_eq_succ_length,
      show ((compositionEquiv n) s).blocks = s.blocks from s.toCompositionAsSet_blocks,
      Nat.add_comm]
  rw [hle]; refine ⟨fun ⟨k, hk, hsum⟩ ↦ ⟨k, ?_, hsum⟩, fun ⟨k, hk, hsum⟩ ↦ ⟨k, hk.le, hsum⟩⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · have : (s.blocks.take s.length).sum = n := s.sizeUpTo_length; have := i.isLt; omega
  · exact hlt
private lemma compStarOne_take_eq {m k : ℕ} (w : Composition (m + 1)) (hk : k < w.length) :
    (compStarOne (Nat.succ_pos m) w).blocks.take k = w.blocks.take k := by
  have hlen : k ≤ w.blocks.dropLast.length := by
    rw [List.length_dropLast]; change k ≤ w.length - 1; omega
  rw [compStarOne_blocks, List.take_append_of_le_length hlen]
  conv_rhs => rw [← List.dropLast_append_getLast (by simp : w.blocks ≠ [])]
  rw [List.take_append_of_le_length hlen]
private lemma pitchClassSet_compStarOne {m : ℕ} (w : Composition (m + 1)) :
    pitchClassSet (compStarOne (Nat.succ_pos m) w) =
      (pitchClassSet w).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · simp only [mem_pitchClassSet_iff, compStarOne_length, Fin.val_last, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    rintro ⟨k, hk, hsum⟩; rw [compStarOne_take_eq w hk] at hsum
    have : (w.blocks.take k).sum < m + 1 :=
      Nat.lt_of_lt_of_le (w.sizeUpTo_strict_mono hk) (w.sizeUpTo_le (k + 1)); omega
  · intro j; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_inj,
      exists_eq_right, mem_pitchClassSet_iff, compStarOne_length, Fin.val_castSucc]
    rw [mem_pitchClassSet_iff]
    exact ⟨fun ⟨k, hk, hs⟩ ↦ ⟨k, hk, by rwa [← compStarOne_take_eq w hk]⟩,
      fun ⟨k, hk, hs⟩ ↦ ⟨k, hk, by rwa [compStarOne_take_eq w hk]⟩⟩
private lemma pitchClassSet_compDiamondOne {m : ℕ} (w : Composition (m + 1)) :
    pitchClassSet (compDiamondOne w) =
      insert (Fin.last m) ((pitchClassSet w).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · rw [iff_true_right (Finset.mem_insert_self _ _), mem_pitchClassSet_iff, compDiamondOne_length]
    exact ⟨w.length, Nat.lt_succ_self _, by rw [compDiamondOne_blocks,
      List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, w.blocks_sum,
      Fin.val_last]⟩
  · intro j; simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right, mem_pitchClassSet_iff,
      compDiamondOne_length, Fin.val_castSucc]
    rw [mem_pitchClassSet_iff]
    refine ⟨fun ⟨k, hk, hsum⟩ ↦ ?_, fun ⟨k, hk, hsum⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, by
      rw [compDiamondOne_blocks, List.take_append_of_le_length hk.le, hsum]⟩⟩
    rw [compDiamondOne_blocks, List.take_append_of_le_length (Nat.le_of_lt_succ hk)] at hsum
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · have : (w.blocks.take w.length).sum = m + 1 := w.sizeUpTo_length; have := j.isLt; omega
    · exact ⟨k, hlt, hsum⟩

/-- Every composition `s : Composition n` (`1 ≤ n`) has `s.length - 1` pitch classes. -/
@[simp] theorem card_pitchClassSet {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (pitchClassSet s).card = s.length - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
      have := s.length_pos_iff.mpr Nat.one_pos; have := s.length_le
      have : (pitchClassSet s).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ Fin.elim0 x)
      omega
  | succ m ih =>
      obtain ⟨b, w, rfl⟩ := exists_compBuild s; cases b
      · simp [compBuild, pitchClassSet_compStarOne, ih (Nat.succ_pos m)]
      · dsimp only [compBuild]
        rw [pitchClassSet_compDiamondOne, Finset.card_insert_of_notMem (by simp),
          Finset.card_map, ih (Nat.succ_pos m), compDiamondOne_length]
        have := w.length_pos_iff.mpr (Nat.succ_pos m); omega

/-- Equivalence between `Composition n` (`1 ≤ n`) and `Fin (n - 1) → Bool` via pitch classes. -/
def compHypercubeEquiv (n : ℕ) (hn : 1 ≤ n) : Composition n ≃ (Fin (n - 1) → Bool) :=
  match n with
  | 0 => absurd hn (Nat.not_succ_le_zero 0)
  | m + 1 => ((compositionEquiv (m + 1)).trans (compositionAsSetEquiv (m + 1))).trans
      { toFun := fun A i ↦ decide (i ∈ A), invFun := fun f ↦ Finset.univ.filter (f · = true)
        left_inv := fun A ↦ by ext i; simp, right_inv := fun f ↦ by funext i; simp }
/-- Coordinate evaluation of `compHypercubeEquiv`. -/
@[simp] theorem compHypercubeEquiv_apply (n : ℕ) (hn : 1 ≤ n) (s : Composition n)
    (i : Fin (n - 1)) : compHypercubeEquiv n hn s i = decide (i ∈ pitchClassSet s) := by
  cases n with | zero => exact absurd hn (Nat.not_succ_le_zero 0) | succ _ => rfl

private lemma compHypercubeEquiv_compBuild (m : ℕ) (b : Bool) (w : Composition (m + 1)) :
    compHypercubeEquiv (m + 2) (by omega) (compBuild b w) =
      Fin.snoc (compHypercubeEquiv (m + 1) (Nat.succ_pos m) w) b := by
  funext i; cases b <;> refine Fin.lastCases ?_ ?_ i
  · rw [compHypercubeEquiv_apply, Fin.snoc_last]; simp [compBuild, pitchClassSet_compStarOne]
  · intro j; rw [compHypercubeEquiv_apply, Fin.snoc_castSucc, compHypercubeEquiv_apply]
    simp [compBuild, pitchClassSet_compStarOne]
  · rw [compHypercubeEquiv_apply, Fin.snoc_last]; simp [compBuild, pitchClassSet_compDiamondOne]
  · intro j; rw [compHypercubeEquiv_apply, Fin.snoc_castSucc, compHypercubeEquiv_apply]
    simp [compBuild, pitchClassSet_compDiamondOne]
private lemma hypercubeGraph_adj_snoc {m : ℕ} (x y : Fin m → Bool) (b₁ b₂ : Bool) :
    (SimpleGraph.hypercubeGraph (m + 1)).Adj (Fin.snoc x b₁) (Fin.snoc y b₂) ↔
      (b₁ ≠ b₂ ∧ x = y) ∨ (b₁ = b₂ ∧ (SimpleGraph.hypercubeGraph m).Adj x y) := by
  rw [SimpleGraph.hypercubeGraph_adj, SimpleGraph.hypercubeGraph_adj]; constructor
  · rintro ⟨i, hne, hall⟩; revert hne hall; refine Fin.lastCases ?_ ?_ i
    · intro hne hall; exact .inl ⟨by simpa using hne,
        funext fun j ↦ by simpa using hall j.castSucc (Fin.castSucc_ne_last j)⟩
    · intro j hne hall; exact .inr ⟨by
        simpa using hall (Fin.last m) (Fin.castSucc_ne_last j).symm, j, by simpa using hne,
        fun k hk ↦ by simpa using hall k.castSucc (Fin.castSucc_inj.not.mpr hk)⟩
  · rintro (⟨hb, rfl⟩ | ⟨rfl, j, hne, hall⟩)
    · exact ⟨Fin.last m, by simpa using hb, fun i hi ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simp⟩
    · refine ⟨j.castSucc, by simpa using hne, fun i hi ↦ ?_⟩
      revert hi; refine Fin.lastCases (fun _ ↦ by simp) (fun k hi ↦ ?_) i
      exact by simpa using hall k fun h ↦ hi (congrArg Fin.castSucc h)

/-- Graph isomorphism between `interpolationNetwork n` (`1 ≤ n`) and `hypercubeGraph (n - 1)`. -/
def interpolationNetworkIsoHypercube (n : ℕ) (hn : 1 ≤ n) :
    interpolationNetwork n ≃g SimpleGraph.hypercubeGraph (n - 1) where
  toEquiv := compHypercubeEquiv n hn
  map_rel_iff' := by
    intro u v; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    induction k with
    | zero =>
        rw [SimpleGraph.hypercubeGraph_adj, interpolationNetwork_adj]
        exact ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, False.elim⟩
    | succ m ih =>
        change (SimpleGraph.hypercubeGraph (m + 1)).Adj
          (compHypercubeEquiv (m + 2) hn u) (compHypercubeEquiv (m + 2) hn v) ↔
          interpolationAdj (m + 2) u v
        obtain ⟨b₁, w₁, rfl⟩ := exists_compBuild u; obtain ⟨b₂, w₂, rfl⟩ := exists_compBuild v
        have ih' : (SimpleGraph.hypercubeGraph m).Adj
            (compHypercubeEquiv (m + 1) (Nat.succ_pos m) w₁)
            (compHypercubeEquiv (m + 1) (Nat.succ_pos m) w₂) ↔ interpolationAdj (m + 1) w₁ w₂ :=
          (@ih (Nat.succ_pos m) w₁ w₂).trans interpolationNetwork_adj
        rw [compHypercubeEquiv_compBuild, compHypercubeEquiv_compBuild, hypercubeGraph_adj_snoc,
          interpolationAdj_compBuild, Equiv.apply_eq_iff_eq, ih']
/-- Pointwise evaluation of `interpolationNetworkIsoHypercube`. -/
@[simp] theorem interpolationNetworkIsoHypercube_apply (n : ℕ) (hn : 1 ≤ n)
    (s : Composition n) (i : Fin (n - 1)) :
    interpolationNetworkIsoHypercube n hn s i = decide (i ∈ pitchClassSet s) :=
  compHypercubeEquiv_apply n hn s i
/-- Decidability of adjacency in `interpolationNetwork n`. -/
instance instDecidableRelInterpolationNetworkAdj (n : ℕ) :
    DecidableRel (interpolationNetwork n).Adj :=
  match n with
  | 0 => fun _ _ ↦ isFalse (by rw [interpolationNetwork_adj]; exact id)
  | m + 1 => fun _ _ ↦
      decidable_of_iff _ (interpolationNetworkIsoHypercube (m + 1) (Nat.succ_pos m)).map_adj_iff

private lemma hypercube_dim_eq_of_iso {n d : ℕ} (hn : 1 ≤ n)
    (f : interpolationNetwork n ≃g SimpleGraph.hypercubeGraph d) : n - 1 = d := by
  have hc := Fintype.card_congr ((interpolationNetworkIsoHypercube n hn).symm.trans f).toEquiv
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hc
  exact Nat.pow_right_injective (by omega) hc

/-- For every `n ≥ 1`, `interpolationNetwork n` is not isomorphic to `hypercubeGraph n`. -/
theorem isEmpty_interpolationNetwork_iso_hypercubeGraph_self {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (interpolationNetwork n ≃g SimpleGraph.hypercubeGraph n) :=
  ⟨fun f ↦ by have := hypercube_dim_eq_of_iso hn f; omega⟩
/-- For every `n ≥ 1`, `interpolationNetwork n` is not isomorphic to
`hypercubeGraph (2 ^ (n - 1))`. -/
theorem isEmpty_interpolationNetwork_iso_hypercubeGraph_two_pow {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (interpolationNetwork n ≃g SimpleGraph.hypercubeGraph (2 ^ (n - 1))) :=
  ⟨fun f ↦ Nat.lt_two_pow_self.ne (hypercube_dim_eq_of_iso hn f)⟩

/-! ### Long-range `k±`-step directed interpolation networks `𝔉^{k+}` and `𝔉^{k-}` -/

/-- Directed edge relation of `𝔉^{k+}`: `u` adds `k ≥ 1` new pitch classes to `v`. -/
def interpStepPlus {n : ℕ} (k : ℕ) (u v : Composition n) : Prop :=
  1 ≤ k ∧ pitchClassSet v ⊆ pitchClassSet u ∧ u.length = v.length + k
/-- Unfolding characterization of `interpStepPlus`. -/
theorem interpStepPlus_iff {n : ℕ} {k : ℕ} {u v : Composition n} :
    interpStepPlus k u v ↔
      1 ≤ k ∧ pitchClassSet v ⊆ pitchClassSet u ∧ u.length = v.length + k := by rfl
/-- Decidability of `interpStepPlus`. -/
instance instDecidableInterpStepPlus {n : ℕ} (k : ℕ) (u v : Composition n) :
    Decidable (interpStepPlus k u v) := decidable_of_iff _ interpStepPlus_iff.symm
/-- Directed edge relation of `𝔉^{k-}`, dual to `𝔉^{k+}`. -/
def interpStepMinus {n : ℕ} (k : ℕ) (u v : Composition n) : Prop := interpStepPlus k v u
/-- Unfolding characterization of `interpStepMinus`. -/
theorem interpStepMinus_iff {n : ℕ} {k : ℕ} {u v : Composition n} :
    interpStepMinus k u v ↔ interpStepPlus k v u := by rfl
/-- Decidability of `interpStepMinus`. -/
instance instDecidableInterpStepMinus {n : ℕ} (k : ℕ) (u v : Composition n) :
    Decidable (interpStepMinus k u v) := decidable_of_iff _ interpStepMinus_iff.symm

private lemma interpStepPlus_one_iff_exists_insert {n : ℕ} (hn : 1 ≤ n) (a b : Composition n) :
    interpStepPlus 1 a b ↔ ∃ i : Fin (n - 1), i ∈ pitchClassSet a ∧ i ∉ pitchClassSet b ∧
      ∀ j, j ≠ i → (j ∈ pitchClassSet a ↔ j ∈ pitchClassSet b) := by
  have ha := a.length_pos_iff.mpr (by omega); have hb := b.length_pos_iff.mpr (by omega)
  refine ⟨fun h ↦ ?_, fun ⟨i, hia, hib, hall⟩ ↦ ?_⟩
  · obtain ⟨_, hsub, hlen⟩ := interpStepPlus_iff.mp h
    have hdiff : (pitchClassSet a \ pitchClassSet b).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        card_pitchClassSet hn, card_pitchClassSet hn]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
    obtain ⟨hia, hib⟩ := Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)
    refine ⟨i, hia, hib, fun j hji ↦ ⟨fun hja ↦ ?_, fun hjb ↦ hsub hjb⟩⟩
    by_contra hjb; exact hji (Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hja, hjb⟩))
  · have hins : pitchClassSet a = insert i (pitchClassSet b) := by
      ext j; by_cases hji : j = i <;> simp [hji, hia, hall]
    have hcard := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem hib, card_pitchClassSet hn, card_pitchClassSet hn] at hcard
    exact interpStepPlus_iff.mpr ⟨le_rfl, hins ▸ Finset.subset_insert _ _, by omega⟩

/-- For `1 ≤ n`, adjacency in `interpolationNetwork n` is the union of `1⁺`-step and `1⁻`-step
directed interpolation edges. -/
theorem interpolationNetwork_adj_iff_interpStep_one {n : ℕ} (hn : 1 ≤ n)
    (u v : Composition n) :
    (interpolationNetwork n).Adj u v ↔ interpStepPlus 1 u v ∨ interpStepMinus 1 u v := by
  rw [← (interpolationNetworkIsoHypercube n hn).map_adj_iff, SimpleGraph.hypercubeGraph_adj,
    interpStepMinus_iff, interpStepPlus_one_iff_exists_insert hn,
    interpStepPlus_one_iff_exists_insert hn]
  refine ⟨fun ⟨i, hne, hall⟩ ↦ ?_, ?_⟩
  · simp only [interpolationNetworkIsoHypercube_apply, ne_eq, decide_eq_decide] at hne hall
    by_cases hiu : i ∈ pitchClassSet u
    · exact .inl ⟨i, hiu, fun h ↦ hne ⟨fun _ ↦ h, fun _ ↦ hiu⟩, hall⟩
    · exact .inr ⟨i, by by_contra h; exact hne ⟨fun hu ↦ absurd hu hiu, fun hv ↦ absurd hv h⟩,
        hiu, fun j hj ↦ (hall j hj).symm⟩
  · simp only [interpolationNetworkIsoHypercube_apply, ne_eq, decide_eq_decide]
    rintro (⟨i, hiu, hiv, hall⟩ | ⟨i, hiv, hiu, hall⟩)
    exacts [⟨i, fun h ↦ hiv (h.mp hiu), hall⟩,
      ⟨i, fun h ↦ hiu (h.mpr hiv), fun j hj ↦ (hall j hj).symm⟩]

/-- Out-neighborhood of `s` in `𝔉^{k+}` restricted to a site subset `X ⊆ 𝒞_n`. -/
def interpPlusNeighbors {n : ℕ} (X : Finset (Composition n)) (k : ℕ) (s : Composition n) :
    Finset (Composition n) := X.filter (interpStepPlus k s)
/-- Membership in `interpPlusNeighbors X k s`. -/
@[simp] theorem mem_interpPlusNeighbors {n : ℕ} {X : Finset (Composition n)} {k : ℕ}
    {s t : Composition n} : t ∈ interpPlusNeighbors X k s ↔ t ∈ X ∧ interpStepPlus k s t :=
  Finset.mem_filter
/-- Out-neighborhood of `s` in `𝔉^{k-}` restricted to a site subset `X ⊆ 𝒞_n`. -/
def interpMinusNeighbors {n : ℕ} (X : Finset (Composition n)) (k : ℕ) (s : Composition n) :
    Finset (Composition n) := X.filter (interpStepMinus k s)
/-- Membership in `interpMinusNeighbors X k s`. -/
@[simp] theorem mem_interpMinusNeighbors {n : ℕ} {X : Finset (Composition n)} {k : ℕ}
    {s t : Composition n} : t ∈ interpMinusNeighbors X k s ↔ t ∈ X ∧ interpStepMinus k s t :=
  Finset.mem_filter

/-! ### Length network `𝔏`, modes network `𝔐`, and induced scale networks -/

/-- The length network `𝔏` on `𝒞_n`: distinct compositions are adjacent iff lengths match. -/
def lengthNetwork (n : ℕ) : SimpleGraph (Composition n) where
  Adj u v := u ≠ v ∧ u.length = v.length
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency in `lengthNetwork n`. -/
@[simp] theorem lengthNetwork_adj {n : ℕ} {u v : Composition n} :
    (lengthNetwork n).Adj u v ↔ u ≠ v ∧ u.length = v.length := by rfl
/-- Decidability of adjacency in `lengthNetwork n`. -/
instance instDecidableRelLengthNetworkAdj (n : ℕ) : DecidableRel (lengthNetwork n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ u.length = v.length) lengthNetwork_adj.symm
/-- Each length slice `compositionsOfLength n k` forms a clique in `lengthNetwork n`. -/
theorem isClique_compositionsOfLength (n k : ℕ) :
    (lengthNetwork n).IsClique (compositionsOfLength n k : Set (Composition n)) := by
  intro u hu v hv huv; simp only [Finset.mem_coe, mem_compositionsOfLength] at hu hv
  exact lengthNetwork_adj.mpr ⟨huv, hu.trans hv.symm⟩
/-- Decomposition of `lengthNetwork n` (`1 ≤ n`) into `n` disjoint cliques
`compositionsOfLength n k` for `k ∈ [1, n]`. -/
theorem lengthNetwork_adj_iff_exists_length_clique {n : ℕ} (hn : 1 ≤ n)
    (u v : Composition n) : (lengthNetwork n).Adj u v ↔
      ∃ k ∈ Finset.Icc 1 n, u ∈ compositionsOfLength n k ∧
        v ∈ compositionsOfLength n k ∧ u ≠ v := by
  rw [lengthNetwork_adj]
  refine ⟨fun ⟨huv, hlen⟩ ↦ ⟨u.length, Finset.mem_Icc.mpr ⟨u.length_pos_iff.mpr (by omega),
    u.length_le⟩, mem_compositionsOfLength.mpr rfl, mem_compositionsOfLength.mpr hlen.symm, huv⟩,
    fun ⟨_, _, hu, hv, huv⟩ ↦ ?_⟩
  rw [mem_compositionsOfLength] at hu hv; exact ⟨huv, hu.trans hv.symm⟩

/-- The modes network `𝔐` on `𝒞_n`: distinct compositions are adjacent iff they share a mode
orbit. -/
def modesNetwork (n : ℕ) : SimpleGraph (Composition n) where
  Adj u v := u ≠ v ∧ v ∈ modeOrbit u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, mem_modeOrbit_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency in `modesNetwork n`. -/
@[simp] theorem modesNetwork_adj {n : ℕ} {u v : Composition n} :
    (modesNetwork n).Adj u v ↔ u ≠ v ∧ v ∈ modeOrbit u := by rfl
/-- Decidability of adjacency in `modesNetwork n`. -/
instance instDecidableRelModesNetworkAdj (n : ℕ) : DecidableRel (modesNetwork n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ v ∈ modeOrbit u) modesNetwork_adj.symm
/-- Every mode orbit `modeOrbit s` forms a clique in `modesNetwork n`. -/
theorem isClique_modeOrbit {n : ℕ} (s : Composition n) :
    (modesNetwork n).IsClique (modeOrbit s : Set (Composition n)) := by
  intro u hu v hv huv; simp only [Finset.mem_coe] at hu hv
  exact modesNetwork_adj.mpr ⟨huv, (modeOrbit_eq_of_mem hu).symm ▸ hv⟩
/-- Clique decomposition of `modesNetwork n` over any mode transversal `T` of `𝒞_n`. -/
theorem modesNetwork_adj_iff_of_isModeTransversal {n : ℕ} {T : Finset (Composition n)}
    (hT : IsModeTransversal Finset.univ T) (u v : Composition n) :
    (modesNetwork n).Adj u v ↔ ∃ s ∈ T, u ∈ modeOrbit s ∧ v ∈ modeOrbit s ∧ u ≠ v := by
  rw [modesNetwork_adj]; refine ⟨fun ⟨huv, hvu⟩ ↦ ?_, fun ⟨s, _, hus, hvs, huv⟩ ↦
    ⟨huv, (modeOrbit_eq_of_mem hus).symm ▸ hvs⟩⟩
  rcases (isModeTransversal_iff.mp hT).2 u (Finset.mem_univ u) with ⟨s, ⟨hsT, hsu⟩, _⟩
  have horb := modeOrbit_eq_of_mem hsu
  exact ⟨s, hsT, horb ▸ self_mem_modeOrbit u, horb ▸ hvu, huv⟩

/-- Induced scale network on a site subset `X ⊆ 𝒞_n` from an ambient network `G` on `𝒞_n`. -/
def inducedScaleNetwork {n : ℕ} (G : SimpleGraph (Composition n))
    (X : Finset (Composition n)) : SimpleGraph X := G.induce (X : Set (Composition n))
/-- Adjacency in `inducedScaleNetwork G X` agrees with adjacency in `G` on underlying sites. -/
@[simp] theorem inducedScaleNetwork_adj {n : ℕ} (G : SimpleGraph (Composition n))
    (X : Finset (Composition n)) (u v : X) :
    (inducedScaleNetwork G X).Adj u v ↔ G.Adj u.1 v.1 := by rfl
/-- Decidability of adjacency in `inducedScaleNetwork G X` when `G.Adj` is decidable. -/
instance instDecidableRelInducedScaleNetworkAdj {n : ℕ} (G : SimpleGraph (Composition n))
    [DecidableRel G.Adj] (X : Finset (Composition n)) :
    DecidableRel (inducedScaleNetwork G X).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u.1 v.1) (inducedScaleNetwork_adj G X u v).symm

end Papers.arxiv_2507_00071
