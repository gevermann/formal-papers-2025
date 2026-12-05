module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.Defs
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Network `N(p, r)`, Weighted Cuts, and the Algorithmic Invariant

Formalizes Definition 4 (`def.N`) and the cut/flow foundations of Section 4 of Vazirani
(arXiv:2511.21637), reusing `Cslib.WeightedCut` (`cutWeight`, `minRealCutBetween`,
`cutWeight_union_add_cutWeight_inter_le_of_nonneg`) from `CslibFrontier`:

* `NetVertex`, `netCap`, `bigCap`: the directed network `N(p, r)` on `B ∪ G ∪ {s, t}`.
* `neighborG`, `neighborB`, `worthG`, `worthB`: neighborhoods `Γ(S)` and worths `worth(S)`.
* `IsFeasibleBipFlow`, `IsMaxBipFlow`, `surplus`, `potential`, `leftoverMoney`, `arcticNetEdge`.
* `SatisfiesInvariant`, `IsTightSet`, `minCut_closed`, `saturating_flow_on_tight`, and
  `exists_maximal_minCut` (unique maximal `s`–`t` min-cut via cut submodularity).

## Main results

* `Papers.«arxiv-2511.21637».cutWeight_cutOfSets`
* `Papers.«arxiv-2511.21637».minCut_closed`
* `Papers.«arxiv-2511.21637».saturating_flow_on_tight`
* `Papers.«arxiv-2511.21637».exists_maximal_minCut`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.WeightedCut Finset

/-! ### Definition 4 (`def.N`): Network `N(p, r)` and Weighted Cuts -/

section Network

/-- Vertex type `B ∪ G ∪ {s, t}` of the directed network `N(p, r)` (Definition 4). -/
inductive NetVertex (B G : Type*)
  | source
  | good (j : G)
  | buyer (i : B)
  | sink
  deriving DecidableEq

/-- Equivalence between `NetVertex B G` and `Unit ⊕ G ⊕ B ⊕ Unit`. -/
def netVertexEquiv (B G : Type*) : NetVertex B G ≃ Unit ⊕ G ⊕ B ⊕ Unit where
  toFun
    | .source => .inl ()
    | .good j => .inr (.inl j)
    | .buyer i => .inr (.inr (.inl i))
    | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source
    | .inr (.inl j) => .good j
    | .inr (.inr (.inl i)) => .buyer i
    | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨⟩ | (j | i | ⟨⟩) <;> rfl

instance instFintypeNetVertex {B G : Type*} [Fintype B] [Fintype G] :
    Fintype (NetVertex B G) :=
  Fintype.ofEquiv (Unit ⊕ G ⊕ B ⊕ Unit) (netVertexEquiv B G).symm

theorem sum_netVertex {B G M : Type*} [Fintype B] [Fintype G] [AddCommMonoid M]
    (h : NetVertex B G → M) :
    ∑ v : NetVertex B G, h v =
      h .source + (∑ j : G, h (.good j)) + (∑ i : B, h (.buyer i)) + h .sink := by
  rw [Fintype.sum_equiv (netVertexEquiv B G) h (fun u => h ((netVertexEquiv B G).symm u))
    (fun v => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, netVertexEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- Finite surrogate capacity strictly larger than any finite cut in `N(p, r)`. -/
def bigCap {B G : Type*} [Fintype B] [Fintype G] (p : G → ℝ) (capB : B → ℝ) : ℝ :=
  (∑ j : G, p j) + (∑ i : B, capB i) + 1

/-- Directed edge capacities of the network `N(p, r)` (Definition 4), with finite surrogate
capacity `M_inf` on bipartite equality edges `(j, i)`. -/
noncomputable def netCap {B G : Type*} (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop)
    (M_inf : ℝ) : NetVertex B G → NetVertex B G → ℝ :=
  fun u v =>
    match u, v with
    | .source, .good j => p j
    | .good j, .buyer i => @ite _ (E i j) (Classical.propDecidable _) M_inf 0
    | .buyer i, .sink => capB i
    | _, _ => 0

theorem netCap_nonneg {B G : Type*} {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {M_inf : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) (hM : 0 ≤ M_inf) (u v : NetVertex B G) :
    0 ≤ netCap p capB E M_inf u v := by
  classical
  cases u <;> cases v <;> simp only [netCap]
  all_goals first | exact le_rfl | exact hp _ | exact hcap _ | (split_ifs; exacts [hM, le_rfl])

/-- Neighborhood `Γ(S) ⊆ B` of a set of goods `S ⊆ G` under edge relation `E`. -/
noncomputable def neighborG {B G : Type*} [Fintype B] (E : B → G → Prop) (S : Finset G) :
    Finset B :=
  @Finset.filter B (fun i => ∃ j ∈ S, E i j) (Classical.decPred _) Finset.univ

/-- Neighborhood `Γ(T) ⊆ G` of a set of buyers `T ⊆ B` under edge relation `E`. -/
noncomputable def neighborB {B G : Type*} [Fintype G] (E : B → G → Prop) (T : Finset B) :
    Finset G :=
  @Finset.filter G (fun j => ∃ i ∈ T, E i j) (Classical.decPred _) Finset.univ

theorem mem_neighborG {B G : Type*} [Fintype B] {E : B → G → Prop} {S : Finset G} {i : B} :
    i ∈ neighborG E S ↔ ∃ j ∈ S, E i j := by
  classical
  simp [neighborG]

theorem mem_neighborB {B G : Type*} [Fintype G] {E : B → G → Prop} {T : Finset B} {j : G} :
    j ∈ neighborB E T ↔ ∃ i ∈ T, E i j := by
  classical
  simp [neighborB]

theorem neighborG_mono {B G : Type*} [Fintype B] {E : B → G → Prop} {S₁ S₂ : Finset G}
    (h : S₁ ⊆ S₂) : neighborG E S₁ ⊆ neighborG E S₂ := fun _ hi => by
  obtain ⟨j, hj, hij⟩ := mem_neighborG.mp hi
  exact mem_neighborG.mpr ⟨j, h hj, hij⟩

theorem neighborB_mono {B G : Type*} [Fintype G] {E : B → G → Prop} {T₁ T₂ : Finset B}
    (h : T₁ ⊆ T₂) : neighborB E T₁ ⊆ neighborB E T₂ := fun _ hj => by
  obtain ⟨i, hi, hij⟩ := mem_neighborB.mp hj
  exact mem_neighborB.mpr ⟨i, h hi, hij⟩

/-- Worth of a set of goods `S ⊆ G`: `∑ j ∈ S, p j`. -/
def worthG {G : Type*} (p : G → ℝ) (S : Finset G) : ℝ := ∑ j ∈ S, p j

/-- Worth of a set of buyers `T ⊆ B`: `∑ i ∈ T, capB i`. -/
def worthB {B : Type*} (capB : B → ℝ) (T : Finset B) : ℝ := ∑ i ∈ T, capB i

theorem worthG_eq_sum {G : Type*} (p : G → ℝ) (S : Finset G) : worthG p S = ∑ j ∈ S, p j := by rfl

theorem worthB_eq_sum {B : Type*} (capB : B → ℝ) (T : Finset B) :
    worthB capB T = ∑ i ∈ T, capB i := by rfl

/-- Total flow sent out of good `j` in a bipartite flow `f : G → B → ℝ`. -/
def goodFlow {B G : Type*} [Fintype B] (f : G → B → ℝ) (j : G) : ℝ := ∑ i : B, f j i

/-- Total flow received by buyer `i` in a bipartite flow `f : G → B → ℝ`. -/
def buyerFlow {B G : Type*} [Fintype G] (f : G → B → ℝ) (i : B) : ℝ := ∑ j : G, f j i

/-- Total value `|f| = ∑ j, ∑ i, f j i` of a bipartite flow `f`. -/
def flowValue {B G : Type*} [Fintype B] [Fintype G] (f : G → B → ℝ) : ℝ :=
  ∑ j : G, ∑ i : B, f j i

theorem goodFlow_eq_sum {B G : Type*} [Fintype B] (f : G → B → ℝ) (j : G) :
    goodFlow f j = ∑ i : B, f j i := by rfl

theorem buyerFlow_eq_sum {B G : Type*} [Fintype G] (f : G → B → ℝ) (i : B) :
    buyerFlow f i = ∑ j : G, f j i := by rfl

theorem flowValue_eq_sum_goodFlow {B G : Type*} [Fintype B] [Fintype G] (f : G → B → ℝ) :
    flowValue f = ∑ j : G, goodFlow f j := by rfl

theorem flowValue_eq_sum_buyerFlow {B G : Type*} [Fintype B] [Fintype G] (f : G → B → ℝ) :
    flowValue f = ∑ i : B, buyerFlow f i := by
  rw [flowValue, Finset.sum_comm]; rfl

/-- Feasibility of a bipartite flow `f : G → B → ℝ` in network `(p, capB, E)` (Definition 4). -/
@[expose] def IsFeasibleBipFlow {B G : Type*} [Fintype B] [Fintype G]
    (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (f : G → B → ℝ) : Prop :=
  (∀ j i, 0 ≤ f j i) ∧
  (∀ j i, ¬ E i j → f j i = 0) ∧
  (∀ j : G, goodFlow f j ≤ p j) ∧
  (∀ i : B, buyerFlow f i ≤ capB i)

theorem isFeasibleBipFlow_iff {B G : Type*} [Fintype B] [Fintype G]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {f : G → B → ℝ} :
    IsFeasibleBipFlow p capB E f ↔
      (∀ j i, 0 ≤ f j i) ∧ (∀ j i, ¬ E i j → f j i = 0) ∧
      (∀ j : G, goodFlow f j ≤ p j) ∧ (∀ i : B, buyerFlow f i ≤ capB i) := Iff.rfl

/-- A bipartite flow is a maximum flow in `(p, capB, E)`. -/
@[expose] def IsMaxBipFlow {B G : Type*} [Fintype B] [Fintype G]
    (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (f : G → B → ℝ) : Prop :=
  IsFeasibleBipFlow p capB E f ∧ ∀ g, IsFeasibleBipFlow p capB E g → flowValue g ≤ flowValue f

/-- Buyer `i`'s surplus `γ_i(f) = capB_i - f(i, t)` (Definition 5). -/
def surplus {B G : Type*} [Fintype G] (capB : B → ℝ) (f : G → B → ℝ) (i : B) : ℝ :=
  capB i - buyerFlow f i

theorem surplus_eq {B G : Type*} [Fintype G] (capB : B → ℝ) (f : G → B → ℝ) (i : B) :
    surplus capB f i = capB i - ∑ j : G, f j i := by rfl

theorem surplus_eq_sub_buyerFlow {B G : Type*} [Fintype G] (capB : B → ℝ) (f : G → B → ℝ)
    (i : B) : surplus capB f i = capB i - buyerFlow f i := by rfl

theorem surplus_nonneg {B G : Type*} [Fintype B] [Fintype G] {p : G → ℝ} {capB : B → ℝ}
    {E : B → G → Prop} {f : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f) (i : B) :
    0 ≤ surplus capB f i :=
  sub_nonneg.mpr (hf.2.2.2 i)

/-- Squared `ℓ₂` potential `Φ(f) = ∑ i ∈ B, γ_i(f)²` (Section 5). -/
def potential {B G : Type*} [Fintype B] [Fintype G] (capB : B → ℝ) (f : G → B → ℝ) : ℝ :=
  ∑ i : B, (surplus capB f i) ^ 2

theorem potential_eq_sum {B G : Type*} [Fintype B] [Fintype G] (capB : B → ℝ) (f : G → B → ℝ) :
    potential capB f = ∑ i : B, (surplus capB f i) ^ 2 := by rfl

theorem potential_nonneg {B G : Type*} [Fintype B] [Fintype G] (capB : B → ℝ) (f : G → B → ℝ) :
    0 ≤ potential capB f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Left-over money `m_i - r_i` of each buyer in `N(p, r)` (Definition 4). -/
def leftoverMoney {B G : Type*} (M : ArcticAuction B G) (r : B → ℝ) (i : B) : ℝ :=
  M.budget i - r i

theorem leftoverMoney_eq {B G : Type*} (M : ArcticAuction B G) (r : B → ℝ) (i : B) :
    leftoverMoney M r i = M.budget i - r i := by rfl

/-- Active equality-graph edges in `N(p, r)` for active buyer set `A ⊆ B`. -/
@[expose] def arcticNetEdge {B G : Type*} [Fintype G] (M : ArcticAuction B G) (p : G → ℝ)
    (A : Finset B) (i : B) (j : G) : Prop :=
  i ∈ A ∧ M.IsMbpbGood p i j

theorem arcticNetEdge_iff {B G : Type*} [Fintype G] {M : ArcticAuction B G} {p : G → ℝ}
    {A : Finset B} {i : B} {j : G} :
    arcticNetEdge M p A i j ↔ i ∈ A ∧ M.IsMbpbGood p i j := Iff.rfl

/-- Build the `s`–`t` cut `{source} ∪ S ∪ T` in `NetVertex B G` from `S ⊆ G` and `T ⊆ B`. -/
def cutOfSets {B G : Type*} [DecidableEq B] [DecidableEq G] (S : Finset G) (T : Finset B) :
    Finset (NetVertex B G) :=
  insert .source ((S.image .good) ∪ (T.image .buyer))

theorem source_mem_cutOfSets {B G : Type*} [DecidableEq B] [DecidableEq G]
    (S : Finset G) (T : Finset B) : NetVertex.source ∈ cutOfSets S T := by
  simp [cutOfSets]

theorem sink_notMem_cutOfSets {B G : Type*} [DecidableEq B] [DecidableEq G]
    (S : Finset G) (T : Finset B) : NetVertex.sink ∉ cutOfSets S T := by
  simp [cutOfSets]

theorem good_mem_cutOfSets {B G : Type*} [DecidableEq B] [DecidableEq G]
    (S : Finset G) (T : Finset B) (j : G) : NetVertex.good j ∈ cutOfSets S T ↔ j ∈ S := by
  simp [cutOfSets]

theorem buyer_mem_cutOfSets {B G : Type*} [DecidableEq B] [DecidableEq G]
    (S : Finset G) (T : Finset B) (i : B) : NetVertex.buyer i ∈ cutOfSets S T ↔ i ∈ T := by
  simp [cutOfSets]

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Exact cut weight of a cut `X` (`s ∈ X`, `t ∉ X`) in `netCap`. -/
theorem cutWeight_netCap [DecidableEq B] [DecidableEq G]
    (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (M_inf : ℝ)
    {X : Finset (NetVertex B G)} (hs : .source ∈ X) (ht : .sink ∉ X) :
    cutWeight (netCap p capB E M_inf) X =
      worthG p (Finset.univ.filter fun j => .good j ∉ X) +
      worthB capB (Finset.univ.filter fun i => .buyer i ∈ X) +
      ∑ j ∈ Finset.univ.filter (fun j => .good j ∈ X),
        ∑ i ∈ Finset.univ.filter (fun i => .buyer i ∉ X),
          @ite _ (E i j) (Classical.propDecidable _) M_inf 0 := by
  classical
  have hcw : cutWeight (netCap p capB E M_inf) X =
      ∑ u : NetVertex B G, ∑ v : NetVertex B G,
        if u ∈ X ∧ v ∉ X then netCap p capB E M_inf u v else 0 := by
    unfold cutWeight
    calc ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, netCap p capB E M_inf u v
        = ∑ u ∈ X, ∑ v : NetVertex B G, if v ∉ X then netCap p capB E M_inf u v else 0 :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      _ = ∑ u : NetVertex B G, if u ∈ X then
            ∑ v : NetVertex B G, (if v ∉ X then netCap p capB E M_inf u v else 0) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := Finset.sum_congr rfl fun u _ => by
          by_cases hu : u ∈ X <;> simp [hu]
  rw [hcw, sum_netVertex]
  have hsrc : ∑ v : NetVertex B G,
      (if .source ∈ X ∧ v ∉ X then netCap p capB E M_inf .source v else 0) =
      worthG p (Finset.univ.filter fun j => .good j ∉ X) := by
    rw [sum_netVertex, worthG_eq_sum, Finset.sum_filter]
    simp [hs, netCap]
  have hgood : ∑ j : G, ∑ v : NetVertex B G,
      (if .good j ∈ X ∧ v ∉ X then netCap p capB E M_inf (.good j) v else 0) =
      ∑ j ∈ Finset.univ.filter (fun j => .good j ∈ X),
        ∑ i ∈ Finset.univ.filter (fun i => .buyer i ∉ X),
          if E i j then M_inf else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : .good j ∈ X
    · rw [ite_eq_left hj, sum_netVertex, Finset.sum_filter]
      simp only [hj, true_and, netCap, ite_self, Finset.sum_const_zero, zero_add, add_zero]
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun v _ => by simp [hj]
  have hbuy : ∑ i : B, ∑ v : NetVertex B G,
      (if .buyer i ∈ X ∧ v ∉ X then netCap p capB E M_inf (.buyer i) v else 0) =
      worthB capB (Finset.univ.filter fun i => .buyer i ∈ X) := by
    rw [worthB_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_netVertex]
    by_cases hi : .buyer i ∈ X <;> simp [hi, ht, netCap]
  have hsnk : ∑ v : NetVertex B G,
      (if .sink ∈ X ∧ v ∉ X then netCap p capB E M_inf .sink v else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [ht]
  rw [hsrc, hgood, hbuy, hsnk]
  ring

theorem cutWeight_cutOfSets [DecidableEq B] [DecidableEq G]
    (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (M_inf : ℝ)
    {S : Finset G} {T : Finset B} (hclosed : neighborG E S ⊆ T) :
    cutWeight (netCap p capB E M_inf) (cutOfSets S T) =
      worthG p (Finset.univ \ S) + worthB capB T := by
  classical
  rw [cutWeight_netCap p capB E M_inf (source_mem_cutOfSets S T) (sink_notMem_cutOfSets S T)]
  have hScompl : (Finset.univ.filter fun j : G => .good j ∉ cutOfSets S T) = Finset.univ \ S := by
    ext j; simp [good_mem_cutOfSets]
  have hTset : (Finset.univ.filter fun i : B => .buyer i ∈ cutOfSets S T) = T := by
    ext i; simp [buyer_mem_cutOfSets]
  have hcross : ∑ j ∈ Finset.univ.filter (fun j => .good j ∈ cutOfSets S T),
      ∑ i ∈ Finset.univ.filter (fun i => .buyer i ∉ cutOfSets S T),
        (if E i j then M_inf else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    have hjS : j ∈ S := (good_mem_cutOfSets S T j).mp (Finset.mem_filter.mp hj).2
    have hiT : i ∉ T := fun h => (Finset.mem_filter.mp hi).2 ((buyer_mem_cutOfSets S T i).mpr h)
    have hnotE : ¬ E i j := fun hE => hiT (hclosed (mem_neighborG.mpr ⟨j, hjS, hE⟩))
    simp [hnotE]
  rw [hScompl, hTset, hcross, add_zero]

theorem cutWeight_singleton_source [DecidableEq B] [DecidableEq G]
    (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (M_inf : ℝ) :
    cutWeight (netCap p capB E M_inf) {.source} = ∑ j : G, p j := by
  have h := cutWeight_cutOfSets p capB E M_inf (S := ∅) (T := ∅)
    (by intro i hi; simp [mem_neighborG] at hi)
  have hcut : cutOfSets (∅ : Finset G) (∅ : Finset B) = {.source} := by simp [cutOfSets]
  rw [hcut] at h
  simpa [worthG_eq_sum, worthB_eq_sum] using h

/-- Weak duality for bipartite flows against closed cuts `(S, T)` (`neighborG E S ⊆ T`). -/
theorem flowValue_le_closed_cut [DecidableEq G] {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f)
    {S : Finset G} {T : Finset B} (hclosed : neighborG E S ⊆ T) :
    flowValue f ≤ worthG p (Finset.univ \ S) + worthB capB T := by
  have hpartG : flowValue f = (∑ j ∈ Finset.univ \ S, goodFlow f j) + ∑ j ∈ S, goodFlow f j := by
    rw [flowValue_eq_sum_goodFlow, Finset.sum_sdiff (Finset.subset_univ S)]
  have h1 : ∑ j ∈ Finset.univ \ S, goodFlow f j ≤ worthG p (Finset.univ \ S) :=
    Finset.sum_le_sum fun j _ => hf.2.2.1 j
  have h2 : ∑ j ∈ S, goodFlow f j ≤ worthB capB T := by
    calc ∑ j ∈ S, goodFlow f j
        = ∑ j ∈ S, ∑ i ∈ T, f j i := by
          refine Finset.sum_congr rfl fun j hj => by
            rw [goodFlow_eq_sum]
            exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hiT =>
              hf.2.1 j i fun hE => hiT (hclosed (mem_neighborG.mpr ⟨j, hj, hE⟩))).symm
      _ = ∑ i ∈ T, ∑ j ∈ S, f j i := Finset.sum_comm
      _ ≤ ∑ i ∈ T, buyerFlow f i := Finset.sum_le_sum fun i _ => by
          rw [buyerFlow_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hf.1 j i
      _ ≤ worthB capB T := Finset.sum_le_sum fun i _ => hf.2.2.2 i
  linarith

/-- Any minimum `s`–`t` cut of `netCap p capB E (bigCap p capB)` crosses no infinite `(j, i)`
edge, so its `(S, T)` part satisfies `neighborG E S ⊆ T` and
`cutWeight = worthG p (univ \ S) + worthB capB T`. -/
theorem minCut_closed [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i)
    {X : Finset (NetVertex B G)} (hs : .source ∈ X) (ht : .sink ∉ X)
    (hmin : cutWeight (netCap p capB E (bigCap p capB)) X =
      minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink) :
    let S := Finset.univ.filter fun j : G => .good j ∈ X
    let T := Finset.univ.filter fun i : B => .buyer i ∈ X
    neighborG E S ⊆ T ∧
    cutWeight (netCap p capB E (bigCap p capB)) X =
      worthG p (Finset.univ \ S) + worthB capB T := by
  classical
  intro S T
  have hM_nn : 0 ≤ bigCap p capB := by
    unfold bigCap
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hp j,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hcap i]
  have hle_src : cutWeight (netCap p capB E (bigCap p capB)) X ≤ ∑ j : G, p j := by
    rw [hmin, ← cutWeight_singleton_source p capB E (bigCap p capB)]
    exact minRealCutBetween_le_cutWeight _ (by simp) (by simp)
  have hclosed : neighborG E S ⊆ T := by
    intro i hi
    by_contra hiT
    obtain ⟨j, hjS, hEij⟩ := mem_neighborG.mp hi
    have hcw := cutWeight_netCap p capB E (bigCap p capB) hs ht
    set S' := Finset.univ.filter fun j' : G => .good j' ∈ X
    set T' := Finset.univ.filter fun i' : B => .buyer i' ∉ X
    have hi' : i ∈ T' := by
      simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hterm : bigCap p capB ≤
        ∑ j' ∈ S', ∑ i' ∈ T', if E i' j' then bigCap p capB else 0 := by
      have h1 : bigCap p capB ≤ ∑ i' ∈ T', if E i' j then bigCap p capB else 0 := by
        have hite : (if E i j then bigCap p capB else 0) = bigCap p capB := by simp [hEij]
        exact hite.symm.trans_le (Finset.single_le_sum
          (f := fun i' => if E i' j then bigCap p capB else 0)
          (fun i' _ => by split_ifs; exacts [hM_nn, le_rfl]) hi')
      have h2 : (∑ i' ∈ T', if E i' j then bigCap p capB else 0) ≤
          ∑ j' ∈ S', ∑ i' ∈ T', if E i' j' then bigCap p capB else 0 :=
        Finset.single_le_sum
          (f := fun j' => ∑ i' ∈ T', if E i' j' then bigCap p capB else 0)
          (fun j' _ => Finset.sum_nonneg fun i' _ => by split_ifs; exacts [hM_nn, le_rfl]) hjS
      exact h1.trans h2
    have hw1 : 0 ≤ worthG p (Finset.univ.filter fun j => .good j ∉ X) :=
      Finset.sum_nonneg fun j _ => hp j
    have hw2 : 0 ≤ worthB capB (Finset.univ.filter fun i => .buyer i ∈ X) :=
      Finset.sum_nonneg fun i _ => hcap i
    have hcap_sum : 0 ≤ ∑ i : B, capB i := Finset.sum_nonneg fun i _ => hcap i
    have hbig : bigCap p capB = (∑ j : G, p j) + (∑ i : B, capB i) + 1 := rfl
    linarith
  refine ⟨hclosed, ?_⟩
  have hXeq : X = cutOfSets S T := by
    ext v
    cases v with
    | source => simp [hs, source_mem_cutOfSets]
    | sink => simp [ht, sink_notMem_cutOfSets]
    | good j => simp [S, good_mem_cutOfSets]
    | buyer i => simp [T, buyer_mem_cutOfSets]
  rw [hXeq, cutWeight_cutOfSets p capB E (bigCap p capB) hclosed]

/-- **Algorithm 1 Invariant** (Section 4.2): every subset of goods `S ⊆ G` has worth at most the
leftover money of its neighborhood `Γ(S)`. -/
@[expose] def SatisfiesInvariant (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) : Prop :=
  ∀ S : Finset G, worthG p S ≤ worthB capB (neighborG E S)

/-- **Tight set** (Section 4.2): a nonempty set of goods `S ⊆ G` with `worth(S) = worth(Γ(S))`. -/
@[expose] def IsTightSet (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop) (S : Finset G) : Prop :=
  S.Nonempty ∧ worthG p S = worthB capB (neighborG E S)

/-- Equivalence between `SatisfiesInvariant` and `({s}, G ∪ B ∪ {t})` being a min `s`–`t` cut
in `N(p, r)` (Section 4.2). -/
theorem satisfiesInvariant_iff_source_minCut [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) :
    SatisfiesInvariant p capB E ↔
      minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink = ∑ j : G, p j := by
  constructor
  · intro hinv
    apply le_antisymm
    · rw [← cutWeight_singleton_source p capB E (bigCap p capB)]
      exact minRealCutBetween_le_cutWeight _ (by simp) (by simp)
    · obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween
        (netCap p capB E (bigCap p capB)) (by simp : (NetVertex.source : NetVertex B G) ≠ .sink)
      obtain ⟨hclosed, hcw⟩ := minCut_closed hp hcap hs ht hX
      set S := Finset.univ.filter fun j : G => .good j ∈ X
      set T := Finset.univ.filter fun i : B => .buyer i ∈ X
      have h1 : worthG p S ≤ worthB capB (neighborG E S) := hinv S
      have h2 : worthB capB (neighborG E S) ≤ worthB capB T :=
        Finset.sum_le_sum_of_subset_of_nonneg hclosed fun i _ _ => hcap i
      have hsplit : worthG p (Finset.univ \ S) + worthG p S = ∑ j : G, p j := by
        simp only [worthG_eq_sum]
        exact Finset.sum_sdiff (Finset.subset_univ S)
      linarith
  · intro hmin S
    have hle : ∑ j : G, p j ≤
        cutWeight (netCap p capB E (bigCap p capB)) (cutOfSets S (neighborG E S)) := by
      rw [← hmin]
      exact minRealCutBetween_le_cutWeight _ (source_mem_cutOfSets _ _)
        (sink_notMem_cutOfSets _ _)
    rw [cutWeight_cutOfSets p capB E (bigCap p capB) subset_rfl] at hle
    have hsplit : worthG p (Finset.univ \ S) + worthG p S = ∑ j : G, p j := by
      simp only [worthG_eq_sum]
      exact Finset.sum_sdiff (Finset.subset_univ S)
    linarith

/-- On a tight set `S` (under the Invariant), every saturating flow `f` saturates every buyer in
`neighborG E S` (`surplus = 0`) and sends zero flow from `univ \ S` into `neighborG E S`. -/
theorem saturating_flow_on_tight {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f) (hsat : ∀ j, goodFlow f j = p j)
    {S : Finset G} (htight : worthG p S = worthB capB (neighborG E S)) :
    (∀ i ∈ neighborG E S, surplus capB f i = 0) ∧
    (∀ j ∉ S, ∀ i ∈ neighborG E S, f j i = 0) := by
  classical
  have hchain : worthG p S = ∑ i ∈ neighborG E S, ∑ j ∈ S, f j i := by
    calc worthG p S
        = ∑ j ∈ S, goodFlow f j := Finset.sum_congr rfl fun j _ => (hsat j).symm
      _ = ∑ j ∈ S, ∑ i ∈ neighborG E S, f j i := by
          refine Finset.sum_congr rfl fun j hj => by
            rw [goodFlow_eq_sum]
            exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
              hf.2.1 j i fun hE => hi (mem_neighborG.mpr ⟨j, hj, hE⟩)).symm
      _ = ∑ i ∈ neighborG E S, ∑ j ∈ S, f j i := Finset.sum_comm
  have hle1 : ∑ i ∈ neighborG E S, ∑ j ∈ S, f j i ≤ ∑ i ∈ neighborG E S, buyerFlow f i :=
    Finset.sum_le_sum fun i _ => by
      rw [buyerFlow_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hf.1 j i
  have hle2 : ∑ i ∈ neighborG E S, buyerFlow f i ≤ worthB capB (neighborG E S) :=
    Finset.sum_le_sum fun i _ => hf.2.2.2 i
  have heq1 : ∑ i ∈ neighborG E S, ∑ j ∈ S, f j i = ∑ i ∈ neighborG E S, buyerFlow f i := by
    linarith
  have heq2 : ∑ i ∈ neighborG E S, buyerFlow f i = ∑ i ∈ neighborG E S, capB i := by
    rw [worthB_eq_sum] at hle2 htight; linarith
  constructor
  · intro i hi
    by_contra hne
    have hlt : buyerFlow f i < capB i := lt_of_le_of_ne (hf.2.2.2 i) (by
      intro h; exact hne (by rw [surplus_eq_sub_buyerFlow, h, sub_self]))
    have := Finset.sum_lt_sum (s := neighborG E S) (fun b _ => hf.2.2.2 b) ⟨i, hi, hlt⟩
    linarith
  · intro j hjS i hi
    by_contra hne
    have hpos : 0 < f j i := lt_of_le_of_ne (hf.1 j i) (Ne.symm hne)
    have hlt_i : ∑ k ∈ S, f k i < buyerFlow f i := by
      rw [buyerFlow_eq_sum, ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hsdiff : 0 < ∑ k ∈ Finset.univ \ S, f k i :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ => hf.1 k i)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩))
      linarith
    have hlt_sum := Finset.sum_lt_sum (s := neighborG E S)
      (f := fun b => ∑ k ∈ S, f k b) (g := fun b => buyerFlow f b)
      (fun b _ => by
        rw [buyerFlow_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ => hf.1 k b)
      ⟨i, hi, hlt_i⟩
    linarith

/-- **Existence of a unique maximal `s`–`t` min-cut** in `N(p, r)`, using submodularity of
`cutWeight` (`Cslib.WeightedCut.cutWeight_union_add_cutWeight_inter_le_of_nonneg`). -/
theorem exists_maximal_minCut [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} (E : B → G → Prop)
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) :
    ∃ Xmax : Finset (NetVertex B G),
      .source ∈ Xmax ∧ .sink ∉ Xmax ∧
      cutWeight (netCap p capB E (bigCap p capB)) Xmax =
        minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink ∧
      ∀ X : Finset (NetVertex B G), .source ∈ X → .sink ∉ X →
        cutWeight (netCap p capB E (bigCap p capB)) X =
          minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink →
        X ⊆ Xmax := by
  classical
  let W := netCap p capB E (bigCap p capB)
  have hM_nn : 0 ≤ bigCap p capB := by
    unfold bigCap
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hp j,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hcap i]
  have hW : ∀ u v, 0 ≤ W u v := netCap_nonneg hp hcap hM_nn
  set m := minRealCutBetween W .source .sink
  have hunion : ∀ X Y : Finset (NetVertex B G),
      .source ∈ X → .sink ∉ X → cutWeight W X = m →
      .source ∈ Y → .sink ∉ Y → cutWeight W Y = m →
      cutWeight W (X ∪ Y) = m := by
    intro X Y hsX htX hX hsY htY hY
    have hsub := cutWeight_union_add_cutWeight_inter_le_of_nonneg W hW X Y
    have hge1 : m ≤ cutWeight W (X ∪ Y) :=
      minRealCutBetween_le_cutWeight W (Finset.mem_union_left Y hsX)
        (by simp [htX, htY])
    have hge2 : m ≤ cutWeight W (X ∩ Y) :=
      minRealCutBetween_le_cutWeight W (Finset.mem_inter.mpr ⟨hsX, hsY⟩)
        (by simp [htX])
    linarith
  let minCuts : Finset (Finset (NetVertex B G)) :=
    Finset.univ.filter fun X => .source ∈ X ∧ .sink ∉ X ∧ cutWeight W X = m
  have hne : minCuts.Nonempty := by
    obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween W
      (by simp : (NetVertex.source : NetVertex B G) ≠ .sink)
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht, hX⟩⟩
  have hfold : ∀ F : Finset (Finset (NetVertex B G)), F.Nonempty → F ⊆ minCuts →
      ∃ U : Finset (NetVertex B G), U ∈ minCuts ∧ ∀ X ∈ F, X ⊆ U := by
    intro F hFne hFsub
    induction F using Finset.induction_on with
    | empty => simp at hFne
    | @insert A s hAs ih =>
      have hA : A ∈ minCuts := hFsub (Finset.mem_insert_self A s)
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨A, hA, fun X hX => by rw [Finset.mem_singleton.mp hX]⟩
      · obtain ⟨U, hU, hUsub⟩ := ih hsne (fun X hX => hFsub (Finset.mem_insert_of_mem hX))
        have hA' := (Finset.mem_filter.mp hA).2
        have hU' := (Finset.mem_filter.mp hU).2
        refine ⟨A ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_union_left U hA'.1, by simp [hA'.2.1, hU'.2.1],
          hunion A U hA'.1 hA'.2.1 hA'.2.2 hU'.1 hU'.2.1 hU'.2.2⟩, fun X hX => ?_⟩
        rcases Finset.mem_insert.mp hX with rfl | hXs
        · exact Finset.subset_union_left
        · exact (hUsub X hXs).trans Finset.subset_union_right
  obtain ⟨Xmax, hXmax, hsub⟩ := hfold minCuts hne subset_rfl
  have hXmax' := (Finset.mem_filter.mp hXmax).2
  exact ⟨Xmax, hXmax'.1, hXmax'.2.1, hXmax'.2.2, fun X hs ht hX =>
    hsub X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht, hX⟩)⟩

end Network

end Papers.arxiv_2511_21637
