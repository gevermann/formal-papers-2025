module

public import PaperLib.Combinatorics.Graphing.Circulation
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Topology.Instances.Discrete
public import Papers.arxiv_2512_17071.InverseLimit

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Inverse-Limit Graphings and Local-Bijection Tails

Formalizes the sharp repair of Lemma `basic` (Section 2.2) of Kun–Tóth (`arXiv:2512.17071`):

1. **Local bijections and `goodTail`**: `IsLocalBijAt`, `goodTail`, measurability and tail-measure
   bounds, `ae_eventually_mem_goodTail`, and `neighborSet_bijOn_of_goodTail`.
2. **Inverse-limit graphing construction (`invLimGraphing_of_summable_nonLocalIso`)**:
   measure preservation via Borel–Cantelli local-bijection tails and cylinder `π`-system
   extension, `d`-regularity, edge-measure coincidence, clopen bipartition, and atomlessness
   when vertex sizes are unbounded.

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

namespace Papers.arxiv_2512_17071

section LocalBijectionAndGoodTail

/-- `f n` maps the neighbor set of `u` in `G (n + 1)` bijectively onto the neighbor set of
`f n u` in `G n`. -/
def IsLocalBijAt {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    (n : ℕ) (u : V (n + 1)) : Prop :=
  Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u))

lemma isLocalBijAt_def {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) (n : ℕ) (u : V (n + 1)) :
    IsLocalBijAt G f n u =
      Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u)) := by rfl

@[simp, grind =] lemma isLocalBijAt_iff {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {n : ℕ} {u : V (n + 1)} :
    IsLocalBijAt G f n u ↔
      Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u)) := by
  rw [isLocalBijAt_def]

/-- Vertices `x : InvLimVert V f` at which `f n` is a local bijection at `x.1 (n + 1)` for all
levels `n ≥ m`. -/
def goodTail {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    (m : ℕ) : Set (InvLimVert V f) :=
  {x : InvLimVert V f | ∀ n, m ≤ n → IsLocalBijAt G f n (x.1 (n + 1))}

lemma goodTail_def {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    (m : ℕ) :
    goodTail G f m =
      {x : InvLimVert V f | ∀ n, m ≤ n → IsLocalBijAt G f n (x.1 (n + 1))} := by rfl

@[simp, grind =] lemma mem_goodTail_iff {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {m : ℕ} {x : InvLimVert V f} :
    x ∈ goodTail G f m ↔ ∀ n, m ≤ n → IsLocalBijAt G f n (x.1 (n + 1)) := by
  rw [goodTail_def]; exact Iff.rfl

lemma goodTail_mono {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : goodTail G f m₁ ⊆ goodTail G f m₂ :=
  fun _ hx n hn ↦ hx n (h.trans hn)

lemma measurableSet_goodTail {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) (m : ℕ) :
    MeasurableSet (goodTail G f m) := by
  rw [show goodTail G f m = ⋂ (n : ℕ) (_ : m ≤ n),
      Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (n + 1) ⁻¹'
        {u : V (n + 1) | IsLocalBijAt G f n u} by ext x; simp [goodTail_def]]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    (Topology.DirectedInverseLimit.measurable_proj (n + 1)) MeasurableSet.of_discrete

lemma tsum_ennreal_ne_top_of_toReal_summable {a : ℕ → ℝ≥0∞}
    (hfin : ∀ n, a n ≠ ∞) (hsumm : Summable (fun n ↦ (a n).toReal)) :
    (∑' n : ℕ, a n) ≠ ∞ := by
  have hb : ∀ n, a n = ((a n).toNNReal : ℝ≥0∞) := fun n ↦ (ENNReal.coe_toNNReal (hfin n)).symm
  have hsb : Summable (fun n ↦ (a n).toNNReal) :=
    NNReal.summable_coe.mp (hsumm.congr fun n ↦ by
      rw [← ENNReal.coe_toReal (a n).toNNReal, ENNReal.coe_toNNReal (hfin n)])
  rw [show (fun n ↦ a n) = fun n ↦ ((a n).toNNReal : ℝ≥0∞) from funext hb]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsb

private lemma tendsto_tsum_tail_zero {a : ℕ → ℝ≥0∞} (ha : (∑' n : ℕ, a n) ≠ ∞) :
    Tendsto (fun m : ℕ ↦ ∑' k : ℕ, a (m + k)) atTop (𝓝 0) := by
  have hrange : Tendsto Finset.range atTop atTop := tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup id + 1, fun _ hn _ hx ↦ Finset.mem_range.mpr ((Finset.le_sup (f := id) hx).trans_lt hn)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.tendsto_tsum_compl_atTop_zero ha).comp hrange) (fun _ ↦ zero_le) fun m ↦ ?_
  let e : ℕ ≃ {n : ℕ // n ∉ Finset.range m} :=
    ⟨fun k ↦ ⟨m + k, by simp⟩, fun x ↦ x.1 - m, fun k ↦ by simp,
      fun x ↦ Subtype.ext (Nat.add_sub_cancel' (by simpa using x.2))⟩
  dsimp only [Function.comp_def]
  rw [← Equiv.tsum_eq e]; exact le_rfl

section GoodTailMeasure

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

lemma tsum_nonLocalBij_ne_top_of_summable (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (∑' n : ℕ, vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}) ≠ ∞ := by
  refine tsum_ennreal_ne_top_of_toReal_summable (fun n ↦ ?_) hsumm
  rw [vertexLevelMeasure_apply]
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma invLimVertexMeasure_compl_goodTail_le {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ) :
    invLimVertexMeasure G f hprop (goodTail G f m)ᶜ ≤
      ∑' k : ℕ, vertexLevelMeasure V (m + k + 1) {u | ¬ IsLocalBijAt G f (m + k) u} := by
  have heq : (goodTail G f m)ᶜ =
      ⋃ k : ℕ, Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (m + k + 1) ⁻¹'
        {u : V (m + k + 1) | ¬ IsLocalBijAt G f (m + k) u} := by
    ext x
    simp only [Set.mem_compl_iff, mem_goodTail_iff, not_forall, Set.mem_iUnion,
      Set.mem_preimage, Topology.DirectedInverseLimit.proj_apply, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hmn, hn⟩ ↦ let ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn; ⟨k, hk ▸ hn⟩,
      fun ⟨k, hk⟩ ↦ ⟨m + k, Nat.le_add_right m k, hk⟩⟩
  rw [heq]
  exact (measure_iUnion_le _).trans_eq (tsum_congr fun k ↦
    (measurePreserving_proj_vertex hprop (m + k + 1)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet)

lemma invLimVertexMeasure_compl_goodTail_tendsto_zero {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    Tendsto (fun m : ℕ ↦ invLimVertexMeasure G f hprop (goodTail G f m)ᶜ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tsum_tail_zero (tsum_nonLocalBij_ne_top_of_summable G f hsumm))
    (fun _ ↦ zero_le) (invLimVertexMeasure_compl_goodTail_le hprop)

lemma ae_eventually_mem_goodTail {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    ∀ᵐ x ∂(invLimVertexMeasure G f hprop), ∃ m : ℕ, x ∈ goodTail G f m := by
  have hsum : (∑' n : ℕ, invLimVertexMeasure G f hprop
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (n + 1) ⁻¹'
        {u : V (n + 1) | ¬ IsLocalBijAt G f n u})) ≠ ∞ := by
    have hpre : ∀ n : ℕ, invLimVertexMeasure G f hprop
        (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (n + 1) ⁻¹'
          {u : V (n + 1) | ¬ IsLocalBijAt G f n u}) =
        vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u} := fun n ↦
      (measurePreserving_proj_vertex hprop (n + 1)).measure_preimage
        MeasurableSet.of_discrete.nullMeasurableSet
    simp_rw [hpre]
    exact tsum_nonLocalBij_ne_top_of_summable G f hsumm
  refine (MeasureTheory.ae_eventually_notMem hsum).mono fun x hx ↦ ?_
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hx
  exact ⟨m, fun n hmn ↦ by by_contra hbad; exact hm n hmn hbad⟩

end GoodTailMeasure

private noncomputable def liftNeighborStep {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {n : ℕ} {x : InvLimVert V f}
    (hx : IsLocalBijAt G f n (x.1 (n + 1))) {u : V n} (hu : (G n).Adj (x.1 n) u) :
    {w : V (n + 1) // (G (n + 1)).Adj (x.1 (n + 1)) w ∧ f n w = u} :=
  let hmem : u ∈ (G n).neighborSet (f n (x.1 (n + 1))) := by
    rwa [SimpleGraph.mem_neighborSet, ← bondSeq_succ_self f n, x.bond (Nat.le_succ n)]
  ⟨(hx.surjOn hmem).choose, (hx.surjOn hmem).choose_spec⟩

private noncomputable def liftNeighborTail {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {m : ℕ} {x : InvLimVert V f}
    (hx : x ∈ goodTail G f m) (v₀ : V m) (hv₀ : (G m).Adj (x.1 m) v₀) :
    ∀ k : ℕ, {w : V (m + k) // (G (m + k)).Adj (x.1 (m + k)) w}
  | 0 => ⟨v₀, hv₀⟩
  | k + 1 =>
    let s := liftNeighborStep (hx (m + k) (Nat.le_add_right m k)) (liftNeighborTail hx v₀ hv₀ k).2
    ⟨s.1, s.2.1⟩

private lemma liftNeighborTail_step {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {m : ℕ} {x : InvLimVert V f}
    (hx : x ∈ goodTail G f m) (v₀ : V m) (hv₀ : (G m).Adj (x.1 m) v₀) (k : ℕ) :
    f (m + k) (liftNeighborTail hx v₀ hv₀ (k + 1)).1 = (liftNeighborTail hx v₀ hv₀ k).1 :=
  (liftNeighborStep (hx (m + k) (Nat.le_add_right m k)) (liftNeighborTail hx v₀ hv₀ k).2).2.2

/-- If `x ∈ goodTail G f m` and every `f n` is a graph homomorphism, then `proj m` restricts to a
bijection from `(invLimGraph G f).neighborSet x` onto `(G m).neighborSet (x.1 m)`. -/
theorem neighborSet_bijOn_of_goodTail {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n}
    (hhom : ∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v))
    {m : ℕ} {x : InvLimVert V f} (hx : x ∈ goodTail G f m) :
    Set.BijOn (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m)
      ((invLimGraph G f).neighborSet x) ((G m).neighborSet (x.1 m)) := by
  refine ⟨fun y hy ↦ (invLimGraph_adj G f).mp hy m, ?_, ?_⟩
  · intro y hy z hz hyz
    rw [Topology.DirectedInverseLimit.proj_apply, Topology.DirectedInverseLimit.proj_apply] at hyz
    ext n
    by_cases hn : n ≤ m
    · rw [← y.bond hn, ← z.bond hn, hyz]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hn)
      clear hn
      induction k with
      | zero => simpa using hyz
      | succ k ih =>
        have hstep : f (m + k) (y.1 (m + k + 1)) = f (m + k) (z.1 (m + k + 1)) := by
          rw [← bondSeq_succ_self f (m + k), y.bond (Nat.le_succ (m + k)),
            ← bondSeq_succ_self f (m + k), z.bond (Nat.le_succ (m + k)), ih]
        exact (hx (m + k) (Nat.le_add_right m k)).injOn
          ((invLimGraph_adj G f).mp hy (m + k + 1)) ((invLimGraph_adj G f).mp hz (m + k + 1)) hstep
  · intro v₀ hv₀
    rw [SimpleGraph.mem_neighborSet] at hv₀
    let up := liftNeighborTail hx v₀ hv₀
    obtain ⟨y, hle, hge⟩ := exists_invLimVert_of_tail f m v₀ (fun k ↦ (up k).1) rfl
      (fun k ↦ liftNeighborTail_step hx v₀ hv₀ k)
    refine ⟨y, (invLimGraph_adj G f).mpr fun n ↦ ?_, by simpa using hle m le_rfl⟩
    by_cases hn : n ≤ m
    · rw [hle n hn, ← x.bond hn]; exact bondSeq_adj_map hhom hn hv₀
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hn)
      rw [hge k]; exact (up k).2

theorem ncard_neighborSet_eq_of_goodTail {V : ℕ → Type*}
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    (hhom : ∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v))
    {m : ℕ} {x : InvLimVert V f} (hx : x ∈ goodTail G f m) :
    ((invLimGraph G f).neighborSet x).ncard = ((G m).neighborSet (x.1 m)).ncard :=
  Set.BijOn.ncard_eq (neighborSet_bijOn_of_goodTail hhom hx)

theorem encard_neighborSet_eq_of_goodTail {V : ℕ → Type*}
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    (hhom : ∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v))
    {m : ℕ} {x : InvLimVert V f} (hx : x ∈ goodTail G f m) :
    ((invLimGraph G f).neighborSet x).encard = ((G m).neighborSet (x.1 m)).encard :=
  Set.encard_congr (Set.BijOn.equiv _ (neighborSet_bijOn_of_goodTail hhom hx))

end LocalBijectionAndGoodTail

section GraphingConstruction

theorem invLimGraph_isBipartiteWith_proj {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {B₀ W₀ : Set (V 0)} (hbip : (G 0).IsBipartiteWith B₀ W₀) :
    (invLimGraph G f).IsBipartiteWith
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0 ⁻¹' B₀)
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0 ⁻¹' W₀) where
  disjoint := hbip.disjoint.preimage _
  mem_of_adj _ _ h := hbip.mem_of_adj ((invLimGraph_adj G f).mp h 0)

theorem invLimGraph_isBipartite_of_zero {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} (hbip : (G 0).IsBipartite) :
    (invLimGraph G f).IsBipartite := by
  obtain ⟨B₀, W₀, h⟩ := hbip.exists_isBipartiteWith
  exact (invLimGraph_isBipartiteWith_proj h).isBipartite

theorem invLimGraph_isClopen_bipartition {V : ℕ → Type*} [∀ n, TopologicalSpace (V n)]
    [∀ n, DiscreteTopology (V n)] {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {B₀ W₀ : Set (V 0)} (hbip : (G 0).IsBipartiteWith B₀ W₀) (hcov : B₀ ∪ W₀ = Set.univ) :
    let B := Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0 ⁻¹' B₀
    let W := Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0 ⁻¹' W₀
    IsClopen B ∧ IsClopen W ∧ Disjoint B W ∧ B ∪ W = Set.univ ∧
      (invLimGraph G f).IsBipartiteWith B W := by
  refine ⟨(isClopen_discrete B₀).preimage (Topology.DirectedInverseLimit.continuous_proj 0),
    (isClopen_discrete W₀).preimage (Topology.DirectedInverseLimit.continuous_proj 0),
    hbip.disjoint.preimage _, ?_, invLimGraph_isBipartiteWith_proj hbip⟩
  rw [← Set.preimage_union, hcov, Set.preimage_univ]

theorem invLimGraph_exists_clopen_bipartition_of_isBipartite {V : ℕ → Type*}
    [∀ n, TopologicalSpace (V n)] [∀ n, DiscreteTopology (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} (hbip : (G 0).IsBipartite) :
    ∃ B W : Set (InvLimVert V f), IsClopen B ∧ IsClopen W ∧ Disjoint B W ∧
      B ∪ W = Set.univ ∧ (invLimGraph G f).IsBipartiteWith B W := by
  obtain ⟨B₀, _, h⟩ := hbip.exists_isBipartiteWith
  have h' : (G 0).IsBipartiteWith B₀ B₀ᶜ := by
    refine ⟨disjoint_compl_right, fun v w hvw ↦ ?_⟩
    rcases h.mem_of_adj hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨hv, Set.disjoint_right.mp h.disjoint hw⟩
    · exact Or.inr ⟨Set.disjoint_right.mp h.disjoint hv, hw⟩
  exact ⟨_, _, invLimGraph_isClopen_bipartition h' (Set.union_compl_self B₀)⟩

lemma isDProperSeq_hom {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    ∀ n u v, (G (n + 1)).Adj u v → (G n).Adj (f n u) (f n v) :=
  ((isDProperSeq_def G f d).mp hprop).1

lemma isDProperSeq_reg {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) :
    ∀ n (u : V n), ((G n).neighborSet u).ncard = d :=
  ((isDProperSeq_def G f d).mp hprop).2.1

private lemma encard_iUnion_toENNReal' {α : Type*} {t : ℕ → Set α}
    (ht : Pairwise (Disjoint on t)) :
    (⋃ i, t i).encard.toENNReal = ∑' i, (t i).encard.toENNReal := by
  let _ : MeasurableSpace α := ⊤
  simpa only [Measure.count_apply MeasurableSpace.measurableSet_top] using
    measure_iUnion (μ := @Measure.count α ⊤) ht (fun _ ↦ MeasurableSpace.measurableSet_top)

private lemma measurable_encard_verticalSection_invLim {V : ℕ → Type*} [∀ n, Finite (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hdeg : ∀ n (u : V n), ((G n).neighborSet u).ncard = d)
    {S : Set (InvLimVert V f × InvLimVert V f)} (hS : MeasurableSet S) :
    Measurable fun x : InvLimVert V f ↦
      (Descriptive.verticalSection (S ∩ (invLimGraph G f).adjSet) x).encard.toENNReal := by
  have : StandardBorelSpace (InvLimVert V f) := standardBorelSpace_invLimVert f
  have hB : (invLimGraph G f).IsBorelGraph := invLimGraph_isBorelGraph G f
  have hD : (invLimGraph G f).HasBoundedDegree d :=
    invLimGraph_hasBoundedDegree G f fun n u ↦ (hdeg n u).le
  let X := S ∩ (invLimGraph G f).adjSet
  have hXm : MeasurableSet X := hS.inter hB.measurableSet_adjSet
  have hXbound : ∀ x : InvLimVert V f, (Descriptive.verticalSection X x).encard ≤ d := fun x ↦
    (Set.encard_le_encard (show Descriptive.verticalSection X x ⊆ (invLimGraph G f).neighborSet x
      from fun _ hy ↦ (Descriptive.mem_verticalSection.mp hy : _ ∈ S ∩ _).2)).trans
      (hD.encard_neighborSet_le x)
  have heq : (fun x : InvLimVert V f ↦ (Descriptive.verticalSection X x).encard.toENNReal) =
      fun x ↦ ∑ k ∈ Finset.range (d + 1),
        if (Descriptive.verticalSection X x).encard = (k : ℕ∞) then (k : ℝ≥0∞) else 0 := by
    ext x
    have hlt : (Descriptive.verticalSection X x).encard < ⊤ :=
      (hXbound x).trans_lt (ENat.natCast_lt_top d)
    set m := (Descriptive.verticalSection X x).encard.toNat
    have hm_eq : (Descriptive.verticalSection X x).encard = (m : ℕ∞) :=
      (ENat.natCast_toNat hlt.ne).symm
    have hm_mem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.cast_le.mp (hm_eq ▸ hXbound x)))
    rw [Finset.sum_eq_single_of_mem m hm_mem (fun k _ hk ↦
      ite_eq_right_iff.mpr fun hkeq ↦
        False.elim (hk (ENat.natCast_inj.mp (hkeq.symm.trans hm_eq))))]
    simp [hm_eq]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (hXm.setOf_encard_verticalSection_eq hXbound k) measurable_const measurable_const

lemma finite_adj_sum_eq_ncard {V : Type*} [Fintype V] (H : SimpleGraph V)
    (A₀ B₀ : Set V) :
    (∑ u : V, A₀.indicator (fun u ↦ ((H.neighborSet u ∩ B₀).ncard : ℝ≥0∞)) u) =
      ((A₀ ×ˢ B₀ ∩ {q : V × V | H.Adj q.1 q.2}).ncard : ℝ≥0∞) := by
  classical
  have h1 : ∀ u : V, (H.neighborSet u ∩ B₀).ncard =
      (Finset.univ.filter fun v : V ↦ H.Adj u v ∧ v ∈ B₀).card := fun u ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
  have h2 : (A₀ ×ˢ B₀ ∩ {q : V × V | H.Adj q.1 q.2}).ncard =
      (Finset.univ.filter fun q : V × V ↦ q.1 ∈ A₀ ∧ q.2 ∈ B₀ ∧ H.Adj q.1 q.2).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [and_assoc]
  rw [show (∑ u : V, A₀.indicator (fun u ↦ ((H.neighborSet u ∩ B₀).ncard : ℝ≥0∞)) u) =
      ((∑ u : V, if u ∈ A₀ then (H.neighborSet u ∩ B₀).ncard else 0 : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ A₀ <;> simp [hu], h2]
  congr 1; simp_rw [h1, Finset.card_filter]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs with hu <;> simp [hu, and_comm]

section RegularGraphing

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

private noncomputable def invLimUnnormMeasure (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) :
    Measure (InvLimVert V f × InvLimVert V f) :=
  Measure.ofMeasurable
    (fun S _ ↦ ∫⁻ x, (Descriptive.verticalSection (S ∩ (invLimGraph G f).adjSet) x).encard.toENNReal
      ∂invLimVertexMeasure G f hprop)
    (by simp)
    (by
      intro s hs hdisj
      have hpt : ∀ x, (Descriptive.verticalSection
          ((⋃ i, s i) ∩ (invLimGraph G f).adjSet) x).encard.toENNReal =
          ∑' i, (Descriptive.verticalSection
            (s i ∩ (invLimGraph G f).adjSet) x).encard.toENNReal := fun x ↦ by
        rw [show Descriptive.verticalSection ((⋃ i, s i) ∩ (invLimGraph G f).adjSet) x =
            ⋃ i, Descriptive.verticalSection (s i ∩ (invLimGraph G f).adjSet) x by
          ext y; simp [Descriptive.mem_verticalSection]]
        exact encard_iUnion_toENNReal' (t := fun i ↦
          Descriptive.verticalSection (s i ∩ (invLimGraph G f).adjSet) x)
          fun i j hij ↦ Set.disjoint_left.mpr fun _ hyi hyj ↦
            Set.disjoint_left.mp (hdisj hij) hyi.1 hyj.1
      simp_rw [hpt]
      exact lintegral_tsum fun i ↦
        (measurable_encard_verticalSection_invLim (isDProperSeq_reg hprop) (hs i)).aemeasurable)

private lemma invLimUnnormMeasure_prod {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) {A B : Set (InvLimVert V f)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    invLimUnnormMeasure G f hprop (A ×ˢ B) =
      ∫⁻ x in A, ((invLimGraph G f).neighborSet x ∩ B).encard.toENNReal
        ∂invLimVertexMeasure G f hprop := by
  rw [invLimUnnormMeasure, Measure.ofMeasurable_apply _ (hA.prod hB), ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]; congr 2; ext y
    simp [Descriptive.mem_verticalSection, SimpleGraph.mem_adjSet, hx, and_comm]
  · rw [Set.indicator_of_notMem hx,
      show Descriptive.verticalSection ((A ×ˢ B) ∩ (invLimGraph G f).adjSet) x = ∅ by
        ext y; simp [Descriptive.mem_verticalSection, hx],
      Set.encard_empty, ENat.toENNReal_zero]

private lemma d_mul_invLimEdgeMeasure_cyl {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (m : ℕ) (A₀ B₀ : Set (V m)) :
    (d : ℝ≥0∞) * invLimEdgeMeasure G f hprop
        ((Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m ⁻¹' A₀) ×ˢ
          (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m ⁻¹' B₀)) =
      ∫⁻ x in Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m ⁻¹' A₀,
        ((G m).neighborSet (x.1 m) ∩ B₀).encard.toENNReal ∂invLimVertexMeasure G f hprop := by
  let pm := Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m
  have hprod : (pm ⁻¹' A₀) ×ˢ (pm ⁻¹' B₀) =
      {p : InvLimVert V f × InvLimVert V f | (p.1.1 m, p.2.1 m) ∈ A₀ ×ˢ B₀} := by
    ext ⟨x, y⟩; simp [pm]
  rw [hprod, invLimEdgeMeasure_proj hprop m (A₀ ×ˢ B₀),
    dirEdgeCount_eq_mul_of_regular (G m) (isDProperSeq_reg hprop m), Nat.cast_mul,
    ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top d)]
  have hset : ∫⁻ x in pm ⁻¹' A₀, ((G m).neighborSet (x.1 m) ∩ B₀).encard.toENNReal
      ∂invLimVertexMeasure G f hprop =
      ∫⁻ u in A₀, ((G m).neighborSet u ∩ B₀).encard.toENNReal ∂vertexLevelMeasure V m := by
    rw [← lintegral_indicator (Topology.DirectedInverseLimit.measurable_proj m
        MeasurableSet.of_discrete),
      ← lintegral_indicator MeasurableSet.of_discrete,
      ← (measurePreserving_proj_vertex hprop m).lintegral_comp
        (Measurable.of_discrete (f := A₀.indicator fun u ↦
          ((G m).neighborSet u ∩ B₀).encard.toENNReal))]
    rfl
  rw [hset, ← lintegral_indicator MeasurableSet.of_discrete, vertexLevelMeasure_def,
    lintegral_smul_measure, lintegral_count]
  simp_rw [tsum_fintype]
  have hcount : (∑ u : V m, A₀.indicator (fun u ↦ ((G m).neighborSet u ∩ B₀).encard.toENNReal) u) =
      ∑ u : V m, A₀.indicator (fun u ↦ ((G m).neighborSet u ∩ B₀).ncard : V m → ℝ≥0∞) u :=
    Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : u ∈ A₀
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
          ← (Set.toFinite ((G m).neighborSet u ∩ B₀)).cast_ncard_eq, ENat.toENNReal_coe]
      · simp [hu]
  rw [hcount, finite_adj_sum_eq_ncard, div_eq_mul_inv, mul_comm, smul_eq_mul]

private lemma invLimUnnormMeasure_eq_smul_edgeMeasure_cyl {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    {A B : Set (InvLimVert V f)}
    (hA : A ∈ cylinderAlgebra V (bondSeq f)) (hB : B ∈ cylinderAlgebra V (bondSeq f)) :
    invLimUnnormMeasure G f hprop (A ×ˢ B) = (d : ℝ≥0∞) * invLimEdgeMeasure G f hprop (A ×ˢ B) := by
  rcases (mem_cylinderAlgebra_iff V (bondSeq f)).mp hA with ⟨i, A₀, _, rfl⟩
  rcases (mem_cylinderAlgebra_iff V (bondSeq f)).mp hB with ⟨j, B₀, _, rfl⟩
  let P := (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) i ⁻¹' A₀) ×ˢ
    (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) j ⁻¹' B₀)
  have hbound : ∀ m : ℕ, max i j ≤ m →
      invLimUnnormMeasure G f hprop P ≤ (d : ℝ≥0∞) * invLimEdgeMeasure G f hprop P +
          (d : ℝ≥0∞) * invLimVertexMeasure G f hprop (goodTail G f m)ᶜ ∧
      (d : ℝ≥0∞) * invLimEdgeMeasure G f hprop P ≤ invLimUnnormMeasure G f hprop P +
          (d : ℝ≥0∞) * invLimVertexMeasure G f hprop (goodTail G f m)ᶜ := by
    intro m hm
    let pm := Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) m
    let Am₀ := bondSeq f ((le_max_left i j).trans hm) ⁻¹' A₀
    let Bm₀ := bondSeq f ((le_max_right i j).trans hm) ⁻¹' B₀
    have hAm : MeasurableSet (pm ⁻¹' Am₀) :=
      Topology.DirectedInverseLimit.measurable_proj m MeasurableSet.of_discrete
    have hBm : MeasurableSet (pm ⁻¹' Bm₀) :=
      Topology.DirectedInverseLimit.measurable_proj m MeasurableSet.of_discrete
    have hPeq : P = (pm ⁻¹' Am₀) ×ˢ (pm ⁻¹' Bm₀) := by
      dsimp only [P]
      rw [show Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) i ⁻¹' A₀ =
          pm ⁻¹' Am₀ by ext x; simp [pm, Am₀, ← x.bond ((le_max_left i j).trans hm)],
        show Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) j ⁻¹' B₀ =
          pm ⁻¹' Bm₀ by ext x; simp [pm, Bm₀, ← x.bond ((le_max_right i j).trans hm)]]
    rw [hPeq, invLimUnnormMeasure_prod hprop hAm hBm,
      d_mul_invLimEdgeMeasure_cyl hprop hd m Am₀ Bm₀]
    let μV := invLimVertexMeasure G f hprop
    let g₁ : InvLimVert V f → ℝ≥0∞ :=
      fun x ↦ ((invLimGraph G f).neighborSet x ∩ pm ⁻¹' Bm₀).encard.toENNReal
    let g₂ : InvLimVert V f → ℝ≥0∞ := fun x ↦ ((G m).neighborSet (x.1 m) ∩ Bm₀).encard.toENNReal
    have hsplit : ∀ (g : InvLimVert V f → ℝ≥0∞), (∫⁻ x in pm ⁻¹' Am₀, g x ∂μV) =
        (∫⁻ x in (pm ⁻¹' Am₀) ∩ goodTail G f m, g x ∂μV) +
        (∫⁻ x in (pm ⁻¹' Am₀) ∩ (goodTail G f m)ᶜ, g x ∂μV) := fun g ↦ by
      have hgm := measurableSet_goodTail G f m
      rw [← lintegral_add_compl (μ := μV.restrict (pm ⁻¹' Am₀)) g hgm,
        Measure.restrict_restrict hgm, Measure.restrict_restrict hgm.compl,
        Set.inter_comm (goodTail G f m), Set.inter_comm (goodTail G f m)ᶜ]
    have hg1_le : ∀ x, g₁ x ≤ (d : ℝ≥0∞) := fun x ↦ ENat.toENNReal_le.mpr
      ((Set.encard_le_encard Set.inter_subset_left).trans
        ((invLimGraph_hasBoundedDegree G f fun n u ↦
          (isDProperSeq_reg hprop n u).le).encard_neighborSet_le x))
    have hg2_le : ∀ x, g₂ x ≤ (d : ℝ≥0∞) := fun x ↦ ENat.toENNReal_le.mpr
      (show ((G m).neighborSet (x.1 m) ∩ Bm₀).encard ≤ (d : ℕ∞) from by
        rw [← (Set.toFinite _).cast_ncard_eq]
        exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
          (isDProperSeq_reg hprop m (x.1 m)).le)
    have hgood_eq : (∫⁻ x in (pm ⁻¹' Am₀) ∩ goodTail G f m, g₁ x ∂μV) =
        (∫⁻ x in (pm ⁻¹' Am₀) ∩ goodTail G f m, g₂ x ∂μV) := by
      refine setLIntegral_congr_fun (hAm.inter (measurableSet_goodTail G f m)) fun x hx ↦ ?_
      have hbij := neighborSet_bijOn_of_goodTail (isDProperSeq_hom hprop) hx.2
      exact congrArg ENat.toENNReal (Set.encard_congr (Set.BijOn.equiv pm
        ⟨fun _ hy ↦ ⟨hbij.mapsTo hy.1, hy.2⟩, hbij.injOn.mono Set.inter_subset_left,
          fun _ hv ↦ by obtain ⟨y, hy, rfl⟩ := hbij.surjOn hv.1; exact ⟨y, ⟨hy, hv.2⟩, rfl⟩⟩))
    have hbad_le : ∀ (g : InvLimVert V f → ℝ≥0∞), (∀ x, g x ≤ (d : ℝ≥0∞)) →
        (∫⁻ x in (pm ⁻¹' Am₀) ∩ (goodTail G f m)ᶜ, g x ∂μV) ≤
          (d : ℝ≥0∞) * μV (goodTail G f m)ᶜ := fun g hg ↦
      (setLIntegral_mono' (hAm.inter (measurableSet_goodTail G f m).compl) fun x _ ↦ hg x).trans
        (by rw [setLIntegral_const]; gcongr; exact Set.inter_subset_right)
    rw [hsplit g₁, hsplit g₂, hgood_eq]
    exact ⟨add_le_add le_self_add (hbad_le g₁ hg1_le), add_le_add le_self_add (hbad_le g₂ hg2_le)⟩
  have htend : Tendsto (fun m : ℕ ↦ (d : ℝ≥0∞) * invLimVertexMeasure G f hprop (goodTail G f m)ᶜ)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (invLimVertexMeasure_compl_goodTail_tendsto_zero hprop hsumm)
      (Or.inr (ENNReal.natCast_ne_top d))
  exact le_antisymm
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add htend)
      (Filter.eventually_atTop.mpr ⟨max i j, fun m hm ↦ (hbound m hm).1⟩))
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add htend)
      (Filter.eventually_atTop.mpr ⟨max i j, fun m hm ↦ (hbound m hm).2⟩))

private lemma invLimUnnormMeasure_eq_smul_edgeMeasure {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    invLimUnnormMeasure G f hprop = (d : ℝ≥0∞) • invLimEdgeMeasure G f hprop := by
  let ν₁ := invLimUnnormMeasure G f hprop
  let ν₂ := (d : ℝ≥0∞) • invLimEdgeMeasure G f hprop
  have _ := isProbabilityMeasure_invLimVertexMeasure G f hprop
  have _ := isProbabilityMeasure_invLimEdgeMeasure G f hprop hd
  have hfin1 : IsFiniteMeasure ν₁ := ⟨by
    rw [← Set.univ_prod_univ, invLimUnnormMeasure_prod hprop MeasurableSet.univ MeasurableSet.univ]
    have hD := invLimGraph_hasBoundedDegree G f fun n u ↦ (isDProperSeq_reg hprop n u).le
    exact (setLIntegral_mono' MeasurableSet.univ fun x _ ↦ ENat.toENNReal_le.mpr
      ((Set.encard_le_encard Set.inter_subset_left).trans (hD.encard_neighborSet_le x))).trans_lt
      (by simp [ENNReal.natCast_lt_top d])⟩
  have hfin2 : IsFiniteMeasure ν₂ := ⟨by simp [ν₂, ENNReal.natCast_lt_top d]⟩
  have hC_gen := (generateFrom_cylinderAlgebra_eq V (bondSeq f)).symm
  have hC_pi : IsPiSystem (cylinderAlgebra V (bondSeq f)) :=
    isPiSystem_cylinderAlgebra V (bondSeq f) fun _ _ _ ↦ Measurable.of_discrete
  have huniv_mem : Set.univ ∈ cylinderAlgebra V (bondSeq f) := by
    rw [← Set.preimage_univ (f := Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0)]
    exact preimage_proj_mem_cylinderAlgebra V (bondSeq f) MeasurableSet.univ
  have hprod_cyl_all : ∀ {A : Set (InvLimVert V f)}, A ∈ cylinderAlgebra V (bondSeq f) →
      ∀ {B : Set (InvLimVert V f)}, MeasurableSet B → ν₁ (A ×ˢ B) = ν₂ (A ×ˢ B) := by
    intro A hA B hB
    let ρ₁ := (ν₁.restrict (A ×ˢ Set.univ)).map Prod.snd
    let ρ₂ := (ν₂.restrict (A ×ˢ Set.univ)).map Prod.snd
    have _ : IsFiniteMeasure ρ₁ := ⟨by
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_lt_top ν₁ _⟩
    have hρ_eq : ρ₁ = ρ₂ := MeasureTheory.ext_of_generate_finite (cylinderAlgebra V (bondSeq f))
      hC_gen hC_pi (fun S hS ↦ by
        have hSm := measurableSet_of_mem_cylinderAlgebra V (bondSeq f) hS
        simp only [ρ₁, ρ₂, Measure.map_apply measurable_snd hSm,
          Measure.restrict_apply (measurable_snd hSm),
          show Prod.snd ⁻¹' S ∩ (A ×ˢ Set.univ) = A ×ˢ S by ext ⟨_, _⟩; simp [and_comm]]
        exact invLimUnnormMeasure_eq_smul_edgeMeasure_cyl hprop hd hsumm hA hS)
      (by
        simp only [ρ₁, ρ₂, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact invLimUnnormMeasure_eq_smul_edgeMeasure_cyl hprop hd hsumm hA huniv_mem)
    have hB_eval := congrArg (fun μ : Measure (InvLimVert V f) ↦ μ B) hρ_eq
    simp only [ρ₁, ρ₂, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB),
      show Prod.snd ⁻¹' B ∩ (A ×ˢ Set.univ) = A ×ˢ B by ext ⟨_, _⟩; simp [and_comm]] at hB_eval
    exact hB_eval
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  let σ₁ := (ν₁.restrict (Set.univ ×ˢ B)).map Prod.fst
  let σ₂ := (ν₂.restrict (Set.univ ×ˢ B)).map Prod.fst
  have _ : IsFiniteMeasure σ₁ := ⟨by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_lt_top ν₁ _⟩
  have hσ_eq : σ₁ = σ₂ := MeasureTheory.ext_of_generate_finite (cylinderAlgebra V (bondSeq f))
    hC_gen hC_pi (fun S hS ↦ by
      have hSm := measurableSet_of_mem_cylinderAlgebra V (bondSeq f) hS
      simp only [σ₁, σ₂, Measure.map_apply measurable_fst hSm,
        Measure.restrict_apply (measurable_fst hSm),
        show Prod.fst ⁻¹' S ∩ (Set.univ ×ˢ B) = S ×ˢ B by ext ⟨_, _⟩; simp]
      exact hprod_cyl_all hS hB)
    (by
      simp only [σ₁, σ₂, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hprod_cyl_all huniv_mem hB)
  have hA_eval := congrArg (fun μ : Measure (InvLimVert V f) ↦ μ A) hσ_eq
  simp only [σ₁, σ₂, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA),
    show Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ B) = A ×ˢ B by ext ⟨_, _⟩; simp] at hA_eval
  exact hA_eval

/-- Construct the canonical `d`-regular graphing on `InvLimVert V f` from a `d`-proper sequence
with `1 ≤ d` and summable measure of non-local-isomorphism vertices (`Lemma basic`, sharp
repair). -/
noncomputable def invLimGraphing_of_summable_nonLocalIso (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    SimpleGraph.Graphing (InvLimVert V f) where
  graph := invLimGraph G f
  measure := invLimVertexMeasure G f hprop
  isProbabilityMeasure := isProbabilityMeasure_invLimVertexMeasure G f hprop
  isBorelGraph := invLimGraph_isBorelGraph G f
  exists_hasBoundedDegree :=
    ⟨d, invLimGraph_hasBoundedDegree G f fun n u ↦ (isDProperSeq_reg hprop n u).le⟩
  measure_preserving := by
    intro A B hA hB
    have hnu := invLimUnnormMeasure_eq_smul_edgeMeasure hprop hd hsumm
    have hswap := congrArg (fun μ : Measure (InvLimVert V f × InvLimVert V f) ↦ μ (A ×ˢ B))
      (invLimEdgeMeasure_map_swap G f hprop)
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod] at hswap
    rw [← invLimUnnormMeasure_prod hprop hA hB, ← invLimUnnormMeasure_prod hprop hB hA, hnu,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hswap]

@[simp] lemma invLimGraphing_of_summable_nonLocalIso_graph {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).graph = invLimGraph G f := by
  unfold invLimGraphing_of_summable_nonLocalIso; rfl

@[simp] lemma invLimGraphing_of_summable_nonLocalIso_measure {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).measure =
      invLimVertexMeasure G f hprop := by
  unfold invLimGraphing_of_summable_nonLocalIso; rfl

theorem invLimGraphing_isRegular {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).IsRegular d := by
  refine (ae_eventually_mem_goodTail hprop hsumm).mono fun x ⟨m, hm⟩ ↦ ?_
  change ((invLimGraph G f).neighborSet x).ncard = d
  rw [ncard_neighborSet_eq_of_goodTail (isDProperSeq_hom hprop) hm,
    isDProperSeq_reg hprop m (x.1 m)]

theorem invLimGraphing_averageDegree {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).averageDegree = d :=
  (invLimGraphing_isRegular hprop hd hsumm).averageDegree_eq

theorem invLimGraphing_unnormEdgeMeasure_eq {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).unnormEdgeMeasure =
      (d : ℝ≥0∞) • invLimEdgeMeasure G f hprop := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm
  have hunnorm : 𝒢.unnormEdgeMeasure = invLimUnnormMeasure G f hprop := Measure.ext fun S hS ↦ by
    rw [𝒢.unnormEdgeMeasure_apply hS, invLimUnnormMeasure, Measure.ofMeasurable_apply _ hS]; rfl
  exact hunnorm.trans (invLimUnnormMeasure_eq_smul_edgeMeasure hprop hd hsumm)

theorem invLimGraphing_edgeMeasure_eq {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm).edgeMeasure =
      invLimEdgeMeasure G f hprop := by
  rw [(invLimGraphing_isRegular hprop hd hsumm).edgeMeasure_eq (by omega),
    invLimGraphing_unnormEdgeMeasure_eq hprop hd hsumm, smul_smul, ENNReal.ofReal_natCast,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d), one_smul]

theorem isAtomless_invLimVertexMeasure {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hunb : ∀ M : ℕ, ∃ n : ℕ, M ≤ Fintype.card (V n)) :
    IsAtomless (invLimVertexMeasure G f hprop) := by
  have _ := isProbabilityMeasure_invLimVertexMeasure G f hprop
  rw [isAtomless_iff_nullSingletonClass]
  refine ⟨fun x ↦ ?_⟩
  by_contra hne
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne (measure_lt_top _ _).ne)
  obtain ⟨n, hn⟩ := hunb (M + 1)
  have hle : invLimVertexMeasure G f hprop {x} ≤
      (1 : ℝ≥0∞) / (Fintype.card (V n) : ℝ≥0∞) := by
    refine (measure_mono (show ({x} : Set (InvLimVert V f)) ⊆
        Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n ⁻¹' {x.1 n} from
      fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl)).trans_eq ?_
    rw [invLimVertexMeasure_proj hprop n {x.1 n}, Set.ncard_singleton, Nat.cast_one]
  have hle_real : (invLimVertexMeasure G f hprop {x}).toReal ≤ 1 / (Fintype.card (V n) : ℝ) := by
    simpa [ENNReal.toReal_div] using ENNReal.toReal_mono
      (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hle
  have hM_real : (1 : ℝ) / (Fintype.card (V n) : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
  linarith

theorem isAtomless_invLimVertexMeasure_of_tendsto_card {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (htend : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop) :
    IsAtomless (invLimVertexMeasure G f hprop) :=
  isAtomless_invLimVertexMeasure hprop fun M ↦
    (htend.eventually (Filter.eventually_ge_atTop M)).exists

end RegularGraphing

end GraphingConstruction


end Papers.arxiv_2512_17071
