module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.FischerPresentation
public import PaperLib.Dynamics.SymbolicDynamics.FollowerSetGraph
public import PaperLib.Dynamics.SymbolicDynamics.RightClosing

/-!
# Regularity of Vertices, Rays, and Right-Closing Presentations

Formalization of §2.1, §2.2, and Lemma `\label{27e-09-25}` of Klaus Thomsen,
*On the future cover of a sofic shift* (`arXiv:2512.01368` `v4`, `futurecover3.tex`), under
standard Lean axioms.

## Main contents

* **§2.1 (`lemma_05_05_25x`)**: Right-closing factor maps from SFTs factor
  through conjugacies onto essential finite right-resolving graphs.
* **§2.2 Follower sets & regularity**: `rayFollowerSet`, `lemma_27e_09_25`,
  `IsRegularVertex`, `IsRegularGraph`, `vertexFollowerSet_subset_rayFollowerSet`,
  `lemma_31_08_25x`, and `isRegularGraph_of_isMagicWord` (Remark `\label{26-09-25x}`).
* **§2.2 Regular points & rays**: `Subshift.IsRegularPoint`, `Subshift.regularPoints`,
  `regularRays`, `lemma_02_09_25x`, `lemma_12_09_25b`, and `lemma_02_09_25bx`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v w

/-! ### 1. Right-closing factor maps from SFTs (§2.1) -/

section Section21

/-- Every right-closing factor map from a two-sided SFT over a finite discrete inhabited alphabet
factors through a topological conjugacy onto the edge shift of an essential finite right-resolving
labeled graph presenting `Y`. -/
theorem lemma_05_05_25x {B : Type u} {A : Type w}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType) {Y : Subshift A ℤ}
    {π : X → Y} (hπ : X.IsFactorMap Y π) (hrc : X.IsRightClosing Y π) :
    ∃ (V E : Type (max u w)) (_ : Finite V) (_ : Finite E) (_ : TopologicalSpace E)
      (_ : DiscreteTopology E) (G : LabeledGraph V E A) (ψ : SubshiftEquiv X G.edgeShift),
      G.IsEssential ∧ G.IsRightResolving ∧ G.presentedShift = Y ∧
        ∀ x : X, oneBlockCode G.label (ψ x).1 = (π x).1 :=
  exists_rightResolving_presentation_of_isRightClosing hX hπ hrc

end Section21

/-! ### 2. Ray follower sets and stabilization (§2.2 and Lemma 2.19) -/

section RayFollowerSets

variable {A : Type u}

/-- Right-infinite follower set `F(y) ⊆ ℕ → A` of rays compatible with `y_{(-\infty, -1]}`. -/
def rayFollowerSet (Y : Set (ℤ → A)) (y : ℤ → A) : Set (ℕ → A) :=
  {w : ℕ → A | ∃ z ∈ Y, (∀ i ≤ (-1 : ℤ), z i = y i) ∧ ∀ n : ℕ, z (n : ℤ) = w n}
theorem rayFollowerSet_def (Y : Set (ℤ → A)) (y : ℤ → A) : rayFollowerSet Y y =
    {w : ℕ → A | ∃ z ∈ Y, (∀ i ≤ (-1 : ℤ), z i = y i) ∧ ∀ n : ℕ, z (n : ℤ) = w n} := by rfl
@[simp, grind =] theorem mem_rayFollowerSet_iff {Y : Set (ℤ → A)} {y : ℤ → A} {w : ℕ → A} :
    w ∈ rayFollowerSet Y y ↔
      ∃ z ∈ Y, (∀ i ≤ (-1 : ℤ), z i = y i) ∧ ∀ n : ℕ, z (n : ℤ) = w n := by rfl
theorem mem_rayFollowerSet_self {Y : Set (ℤ → A)} {y : ℤ → A} (hy : y ∈ Y) :
    (fun n : ℕ ↦ y (n : ℤ)) ∈ rayFollowerSet Y y := ⟨y, hy, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
theorem rayFollowerSet_nonempty {Y : Set (ℤ → A)} {y : ℤ → A} (hy : y ∈ Y) :
    (rayFollowerSet Y y).Nonempty := ⟨_, mem_rayFollowerSet_self hy⟩
theorem rayFollowerSet_eq_of_eq_on_neg {Y : Set (ℤ → A)} {y₁ y₂ : ℤ → A}
    (h : ∀ i ≤ (-1 : ℤ), y₁ i = y₂ i) : rayFollowerSet Y y₁ = rayFollowerSet Y y₂ := by
  ext w; exact ⟨fun ⟨z, hz, hn, hp⟩ ↦ ⟨z, hz, fun i hi ↦ (hn i hi).trans (h i hi), hp⟩,
    fun ⟨z, hz, hn, hp⟩ ↦ ⟨z, hz, fun i hi ↦ (hn i hi).trans (h i hi).symm, hp⟩⟩

/-- Shifting by `1` takes the single-symbol left quotient of the ray follower set. -/
theorem rayFollowerSet_shift_succ {Y : Set (ℤ → A)} (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y)
    (y : ℤ → A) : rayFollowerSet Y (shift 1 y) = seqLeftQuotient (y 0) (rayFollowerSet Y y) := by
  ext w; simp only [mem_rayFollowerSet_iff, mem_seqLeftQuotient_iff]
  refine ⟨fun ⟨z, hz, hn, hp⟩ ↦ ⟨shift (-1) z, hinv (-1) hz, fun i hi ↦ ?_, fun n ↦ ?_⟩,
    fun ⟨z, hz, hn, hp⟩ ↦ ⟨shift 1 z, hinv 1 hz, fun i hi ↦ ?_, fun n ↦ ?_⟩⟩
  · simpa [shift_apply, show 1 + (-1 + i) = i by omega] using hn (-1 + i) (by omega)
  · rcases n with _ | k
    · simpa [PiNat.prependWord_apply_of_lt (by simp : 0 < [y 0].length), shift_apply] using
        hn (-1) le_rfl
    · have hk := PiNat.prependWord_apply_length_add [y 0] w k
      rw [List.length_singleton, Nat.add_comm] at hk
      simpa [hk, shift_apply, show (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = k by omega] using hp k
  · rcases eq_or_lt_of_le hi with rfl | hlt
    · simpa [shift_apply] using
        (hp 0).trans (PiNat.prependWord_apply_of_lt (w := [y 0]) (n := 0) (by simp))
    · simpa [shift_apply, show (1 : ℤ) + i = i + 1 by omega] using hn (1 + i) (by omega)
  · have hk := PiNat.prependWord_apply_length_add [y 0] w n
    rw [List.length_singleton, Nat.add_comm] at hk
    simpa [shift_apply, show (1 : ℤ) + n = ((n + 1 : ℕ) : ℤ) by omega, hk] using hp (n + 1)

theorem rayFollowerSet_shift_int_succ {Y : Set (ℤ → A)} (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y)
    (y : ℤ → A) (k : ℤ) :
    rayFollowerSet Y (shift (k + 1) y) =
      seqLeftQuotient (y k) (rayFollowerSet Y (shift k y)) := by
  rw [shift_add, rayFollowerSet_shift_succ hinv, shift_apply, add_zero]

theorem rayFollowerSet_shift_add_nat {Y : Set (ℤ → A)} (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y)
    (y : ℤ → A) (m : ℕ) :
    rayFollowerSet Y (shift (m : ℤ) y) =
      wordSeqLeftQuotient (List.ofFn fun i : Fin m ↦ y (i.1 : ℤ)) (rayFollowerSet Y y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hof : (List.ofFn fun i : Fin (m + 1) ↦ y (i.1 : ℤ)) =
        (List.ofFn fun i : Fin m ↦ y (i.1 : ℤ)) ++ [y (m : ℤ)] := by rw [List.ofFn_succ']; simp
    rw [Nat.cast_add, Nat.cast_one, rayFollowerSet_shift_int_succ hinv y (m : ℤ), ih, hof,
      wordSeqLeftQuotient_append, wordSeqLeftQuotient_singleton]

theorem rayFollowerSet_restrictShift_succ [TopologicalSpace A] (Y : Subshift A ℤ) (y : Y) :
    rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift 1 y).1 =
      seqLeftQuotient (y.1 0) (rayFollowerSet (Y : Set (ℤ → A)) y.1) := by
  rw [Subshift.coe_restrictShift]
  exact rayFollowerSet_shift_succ
    (fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k (SetLike.mem_coe.mp hx))) y.1

theorem rayFollowerSet_restrictShift_add [TopologicalSpace A] (Y : Subshift A ℤ) (y : Y)
    (k : ℤ) (m : ℕ) :
    rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift (k + (m : ℤ)) y).1 =
      wordSeqLeftQuotient (List.ofFn fun i : Fin m ↦ y.1 (k + (i.1 : ℤ)))
        (rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift k y).1) := by
  rw [Subshift.coe_restrictShift, Subshift.coe_restrictShift, shift_add]
  simpa [shift_apply] using rayFollowerSet_shift_add_nat
    (fun j _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo j (SetLike.mem_coe.mp hx))) (shift k y.1) m

private abbrev negSliceWord (y : ℤ → A) (n : ℕ) : List A :=
  List.ofFn fun i : Fin n ↦ y (-(n : ℤ) + (i.1 : ℤ))

private theorem negSliceWord_succ (y : ℤ → A) (n : ℕ) :
    negSliceWord y (n + 1) = [y (-(n + 1 : ℕ) : ℤ)] ++ negSliceWord y n :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rcases i with _ | j; · simp
    · simp only [List.length_ofFn] at hi; simpa [List.getElem_ofFn] using congrArg y (by omega)

theorem rayFollowerSet_subset_twoSidedWordFollowerSet {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) (y : ℤ → A) (n : ℕ) :
    rayFollowerSet Y y ⊆
      twoSidedWordFollowerSet Y (List.ofFn fun i : Fin n ↦ y (-(n : ℤ) + (i.1 : ℤ))) := by
  intro w hw; obtain ⟨z, hz, hneg, hpos⟩ := mem_rayFollowerSet_iff.mp hw
  refine (mem_twoSidedWordFollowerSet_iff_neg_shift hinv).mpr ⟨z, hz, fun i ↦ ?_, hpos⟩
  have hi := i.2; simp only [List.length_ofFn] at hi
  simpa [List.getElem_ofFn] using hneg (-(n : ℤ) + (i.1 : ℤ)) (by omega)

/-- Over a finite discrete alphabet, `rayFollowerSet Y y` equals the intersection of the
two-sided word follower sets `twoSidedWordFollowerSet Y y_{[-n, -1]}`. -/
theorem rayFollowerSet_eq_iInter_twoSidedWordFollowerSet [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ) (y : ℤ → A) :
    rayFollowerSet (Y : Set (ℤ → A)) y =
      ⋂ n : ℕ, twoSidedWordFollowerSet (Y : Set (ℤ → A))
        (List.ofFn fun i : Fin n ↦ y (-(n : ℤ) + (i.1 : ℤ))) := by
  have hinv : ∀ k : ℤ, MapsTo (shift k) (Y : Set (ℤ → A)) (Y : Set (ℤ → A)) :=
    fun k _ hx ↦ Y.mapsTo k hx
  refine Subset.antisymm (subset_iInter fun n ↦
      rayFollowerSet_subset_twoSidedWordFollowerSet hinv y n) fun w hw ↦ ?_
  have _ : CompactSpace A := Finite.compactSpace
  let C : ℕ → Set (ℤ → A) := fun n ↦ (Y : Set (ℤ → A)) ∩
    (⋂ i : Fin n, (fun z : ℤ → A ↦ z (-(n : ℤ) + (i.1 : ℤ))) ⁻¹' {y (-(n : ℤ) + (i.1 : ℤ))}) ∩
    (⋂ k : ℕ, (fun z : ℤ → A ↦ z (k : ℤ)) ⁻¹' {w k})
  have hC_cl (n : ℕ) : IsClosed (C n) := (Y.isClosed.inter (isClosed_iInter fun _ ↦
    (isClosed_discrete _).preimage (continuous_apply _))).inter
    (isClosed_iInter fun _ ↦ (isClosed_discrete _).preimage (continuous_apply _))
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n z ⟨⟨hz, hn⟩, hp⟩ ↦ ⟨⟨hz, mem_iInter.mpr fun i ↦ by
      have h1 := mem_iInter.mp hn ⟨i.1 + 1, by omega⟩
      rwa [show -((n + 1 : ℕ) : ℤ) + ((i.1 + 1 : ℕ) : ℤ) = -(n : ℤ) + (i.1 : ℤ) by omega]
        at h1⟩, hp⟩)
    (fun n ↦ by
      obtain ⟨z, hz, hn, hp⟩ := (mem_twoSidedWordFollowerSet_iff_neg_shift hinv).mp
        (mem_iInter.mp hw n)
      exact ⟨z, ⟨hz, mem_iInter.mpr fun i ↦ by
        simpa [List.getElem_ofFn] using hn ⟨i.1, by simp [i.2]⟩⟩, mem_iInter.mpr hp⟩)
    (isCompact_univ.of_isClosed_subset (hC_cl 0) (subset_univ _)) hC_cl
  exact mem_rayFollowerSet_iff.mpr ⟨z, (mem_iInter.mp hz 0).1.1, fun i hi ↦ by
    simpa [Int.toNat_of_nonneg (show 0 ≤ -i by omega)] using
      mem_iInter.mp (mem_iInter.mp hz (-i).toNat).1.2 ⟨0, by omega⟩,
    fun k ↦ mem_iInter.mp (mem_iInter.mp hz 0).2 k⟩

/-- For every element `y` of a two-sided sofic shift `Y` over a finite discrete alphabet, the
word follower sets `F(y_{[-n, -1]})` eventually stabilize to `F(y)`. -/
theorem lemma_27e_09_25 [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) {y : ℤ → A} (hy : y ∈ Y) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      twoSidedWordFollowerSet (Y : Set (ℤ → A))
        (List.ofFn fun i : Fin n ↦ y (-(n : ℤ) + (i.1 : ℤ))) =
      rayFollowerSet (Y : Set (ℤ → A)) y := by
  let S : Set (Set (ℕ → A)) := {F | ∃ w ∈ biLanguage (Y : Set (ℤ → A)),
    w ≠ [] ∧ twoSidedWordFollowerSet (Y : Set (ℤ → A)) w = F}
  have _ : Finite S := (finite_twoSidedWordFollowerSet_range hY).to_subtype
  have hinv : ∀ k : ℤ, MapsTo (shift k) (Y : Set (ℤ → A)) (Y : Set (ℤ → A)) :=
    fun k _ hx ↦ Y.mapsTo k hx
  let f : ℕ → S := fun k ↦ ⟨twoSidedWordFollowerSet (Y : Set (ℤ → A)) (negSliceWord y (k + 1)),
    negSliceWord y (k + 1), mem_biLanguage_iff.mpr ⟨shift (-(k + 1 : ℕ) : ℤ) y, Y.mapsTo _ hy,
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [shift_apply]⟩, by simp, rfl⟩
  have hanti : Antitone fun k : ℕ ↦ (f k).1 := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [f]; rw [negSliceWord_succ]
    exact twoSidedWordFollowerSet_append_subset_right hinv _ _
  have hstab : ∃ K : ℕ, ∀ k ≥ K, f k = f K := by
    by_contra! hnot; choose next hle hne using hnot
    let seq : ℕ → ℕ := Nat.rec 0 fun _ m ↦ next m
    let g : ℕ → Set (ℕ → A) := fun r ↦ (f (seq r)).1
    exact not_injective_infinite_finite (fun r ↦ f (seq r)) fun a b hab ↦
      (strictAnti_nat_of_succ_lt (f := g) fun r ↦
        lt_of_le_of_ne (hanti (hle (seq r))) (mt Subtype.ext (hne (seq r)))).injective
        (congrArg Subtype.val hab)
  obtain ⟨K, hK⟩ := hstab; refine ⟨K + 1, Nat.succ_pos K, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine Subset.antisymm ?_ (rayFollowerSet_subset_twoSidedWordFollowerSet hinv y (m + 1))
  rw [rayFollowerSet_eq_iInter_twoSidedWordFollowerSet]; refine subset_iInter fun j ↦ ?_
  have hmax : (f (max m j)).1 = (f m).1 :=
    congrArg Subtype.val ((hK (max m j) (by omega)).trans (hK m (by omega)).symm)
  dsimp only [f] at hmax; rw [← hmax]
  rcases j with _ | j'
  · simpa [negSliceWord] using twoSidedWordFollowerSet_append_subset_right hinv _ []
  · exact hanti (Nat.le_trans (Nat.le_succ j') (le_max_right m (j' + 1)))

end RayFollowerSets

/-! ### 3. Regular vertices, regular graphs, and magic words (§2.2 and Remark 26-09-25x) -/

section RegularVertices

variable {V : Type u} {E : Type v} {A : Type w}
  [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]

/-- A vertex `v` of a labeled graph `H` is **regular** if there is a left-infinite edge path
terminating at `v` whose ray follower set in `H.presentedShift` equals `H.vertexFollowerSet v`. -/
def IsRegularVertex (H : LabeledGraph V E A) (v : V) : Prop :=
  ∃ z ∈ H.edgeShift, H.tgt (z (-1)) = v ∧
    H.vertexFollowerSet v =
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z)
theorem isRegularVertex_def (H : LabeledGraph V E A) (v : V) :
    IsRegularVertex H v = (∃ z ∈ H.edgeShift, H.tgt (z (-1)) = v ∧ H.vertexFollowerSet v =
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z)) := by rfl
@[simp, grind =] theorem isRegularVertex_iff {H : LabeledGraph V E A} {v : V} :
    IsRegularVertex H v ↔ ∃ z ∈ H.edgeShift, H.tgt (z (-1)) = v ∧ H.vertexFollowerSet v =
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z) := by rfl

/-- For any ray `z ∈ H.edgeShift` with `H.tgt (z (-1)) = v`, `f_H(v) ⊆ F(L_H(z))`. -/
theorem vertexFollowerSet_subset_rayFollowerSet {H : LabeledGraph V E A} {z : ℤ → E}
    (hz : z ∈ H.edgeShift) {v : V} (hv : H.tgt (z (-1)) = v) :
    H.vertexFollowerSet v ⊆
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z) := by
  intro w hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
  let z' := LabeledGraph.glueRightRay z (-1) γ
  exact mem_rayFollowerSet_iff.mpr ⟨oneBlockCode H.label z',
    LabeledGraph.mem_presentedShift_iff.mpr
      ⟨z', H.glueRightRay_mem_edgeShift hz hγ (hv.trans hsrc.symm), rfl⟩,
    fun i hi ↦ by simp only [oneBlockCode_apply, z', LabeledGraph.glueRightRay_of_le z γ hi],
    fun n ↦ by simpa [oneBlockCode_apply, z'] using congrFun hlbl n⟩

theorem isRegularVertex_iff_superset {H : LabeledGraph V E A} {v : V} :
    IsRegularVertex H v ↔ ∃ z ∈ H.edgeShift, H.tgt (z (-1)) = v ∧
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z) ⊆
        H.vertexFollowerSet v :=
  ⟨fun ⟨z, hz, ht, heq⟩ ↦ ⟨z, hz, ht, heq.symm.subset⟩, fun ⟨z, hz, ht, hsub⟩ ↦
    ⟨z, hz, ht, Subset.antisymm (vertexFollowerSet_subset_rayFollowerSet hz ht) hsub⟩⟩

/-- A labeled graph is **regular** if every vertex is regular. -/
def IsRegularGraph (H : LabeledGraph V E A) : Prop := ∀ v : V, IsRegularVertex H v
theorem isRegularGraph_def (H : LabeledGraph V E A) :
    IsRegularGraph H = ∀ v : V, IsRegularVertex H v := by rfl
@[simp, grind =] theorem isRegularGraph_iff {H : LabeledGraph V E A} :
    IsRegularGraph H ↔ ∀ v : V, IsRegularVertex H v := by rfl

/-- In a sink-free right-resolving graph, regularity propagates forward along every anchored walk.
(Without `HasNoSinks`, a walk into a sink could lose regularity.) -/
theorem lemma_31_08_25x {H : LabeledGraph V E A} (hns : H.HasNoSinks) (hrr : H.IsRightResolving)
    {u v : V} {n : ℕ} (p : H.AnchoredWalk u v n) (hu : IsRegularVertex H u) :
    IsRegularVertex H v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact p.eq_of_zero rfl ▸ hu
  · obtain ⟨z, hz, hztgt, hzeq⟩ := hu
    obtain ⟨γ, hγ, hγsrc⟩ := hns.exists_mem_oneSidedShift_src_eq v
    let γ₁ : ℕ → E := fun k ↦ if hk : k < n then p.toWalk.edges ⟨k, hk⟩ else γ (k - n)
    have hγ₁ : γ₁ ∈ H.oneSidedShift := LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ by
      by_cases hk1 : k + 1 < n
      · simpa [γ₁, show k < n by omega, hk1] using p.toWalk.adj k hk1
      · by_cases hk0 : k < n
        · obtain rfl : k = n - 1 := by omega
          simpa [γ₁, hk0, hk1, show n - 1 + 1 - n = 0 by omega, LabeledGraph.Walk.tgt_apply]
            using (p.tgt_eq hn).trans hγsrc.symm
        · simpa [γ₁, hk0, hk1, show k + 1 - n = k - n + 1 by omega] using
            LabeledGraph.mem_oneSidedShift_iff.mp hγ (k - n)
    let z₀ : ℤ → E := LabeledGraph.glueRightRay z (-1) γ₁; let z' : ℤ → E := shift (n : ℤ) z₀
    have hz₀ : z₀ ∈ H.edgeShift := H.glueRightRay_mem_edgeShift hz hγ₁ (by
      simpa [γ₁, hn, LabeledGraph.Walk.src_apply] using hztgt.trans (p.src_eq hn).symm)
    have hz'_tgt : H.tgt (z' (-1)) = v := by
      simpa [z', shift_apply, show (n : ℤ) + (-1 : ℤ) = ((n - 1 : ℕ) : ℤ) by omega, z₀,
        LabeledGraph.glueRightRay_neg_one_nat, γ₁, show n - 1 < n by omega,
        LabeledGraph.Walk.tgt_apply] using p.tgt_eq hn
    refine isRegularVertex_iff_superset.mpr
      ⟨z', H.edgeShift.mapsTo (n : ℤ) hz₀, hz'_tgt, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, hyneg, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    let y' : ℤ → A := shift (-(n : ℤ)) y
    have hprep : PiNat.prependWord p.toWalk.label w = fun k : ℕ ↦ y' (k : ℤ) := by
      ext k; by_cases hk : k < p.toWalk.label.length
      · have hkn : k < n := by simpa using hk
        simpa [PiNat.prependWord_apply_of_lt hk, LabeledGraph.Walk.getElem_label,
          oneBlockCode_apply, z', shift_apply,
          show (n : ℤ) + (-(n : ℤ) + (k : ℤ)) = (k : ℤ) by omega, z₀,
          LabeledGraph.glueRightRay_neg_one_nat, γ₁, hkn, y'] using
          (hyneg (-(n : ℤ) + (k : ℤ)) (by omega)).symm
      · have hnk : n ≤ k := by simpa using not_lt.mp hk
        rw [show k = p.toWalk.label.length + (k - n) by simp; omega,
          PiNat.prependWord_apply_length_add, LabeledGraph.Walk.length_label]
        simpa [y', shift_apply, show -(n : ℤ) + ((n + (k - n) : ℕ) : ℤ) = (k - n : ℕ) by omega]
          using (hypos (k - n)).symm
    rw [← hrr.wordSeqLeftQuotient_vertexFollowerSet p, mem_wordSeqLeftQuotient_iff, hprep, hzeq]
    exact mem_rayFollowerSet_iff.mpr ⟨y', H.presentedShift.mapsTo (-(n : ℤ)) hy, fun i hi ↦ by
      simpa [y', shift_apply, oneBlockCode_apply, z', z₀,
        show (n : ℤ) + (-(n : ℤ) + i) = i by omega, LabeledGraph.glueRightRay_of_le z γ₁ hi]
        using hyneg (-(n : ℤ) + i) (by omega), fun _ ↦ rfl⟩

theorem lemma_31_08_25x_walk {H : LabeledGraph V E A} (hns : H.HasNoSinks)
    (hrr : H.IsRightResolving) {n : ℕ} (hn : 0 < n) (w : H.Walk n)
    (hw : IsRegularVertex H (w.src hn)) : IsRegularVertex H (w.tgt hn) :=
  lemma_31_08_25x hns hrr ⟨w, fun _ ↦ rfl, fun _ ↦ rfl, fun h0 ↦ absurd h0 hn.ne'⟩ hw

theorem isRegularVertex_of_hasPosPath {H : LabeledGraph V E A} (hns : H.HasNoSinks)
    (hrr : H.IsRightResolving) {u v : V} (hp : H.HasPosPath u v) (hu : IsRegularVertex H u) :
    IsRegularVertex H v := by
  obtain ⟨_, _, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp; exact lemma_31_08_25x hns hrr p hu

/-- Every vertex admitting a magic word in an essential graph is regular. -/
theorem isRegularVertex_of_isMagicWord {H : LabeledGraph V E A} (hH : H.IsEssential)
    {m : List A} {v₀ : V} (hm : H.IsMagicWord m v₀) : IsRegularVertex H v₀ := by
  obtain ⟨hm_pos, ⟨_, w, hw⟩, _⟩ := LabeledGraph.isMagicWord_iff.mp hm
  obtain ⟨z₀, hz₀, hz₀w⟩ := hH.exists_mem_edgeShift_extending_walk w.toWalk hm_pos
  let z : ℤ → E := shift (m.length : ℤ) z₀
  refine isRegularVertex_iff_superset.mpr ⟨z, H.edgeShift.mapsTo _ hz₀, by
    simpa [z, shift_apply, show (m.length : ℤ) + (-1 : ℤ) = ((m.length - 1 : ℕ) : ℤ) by omega,
      hz₀w ⟨m.length - 1, Nat.sub_lt hm_pos Nat.one_pos⟩, LabeledGraph.Walk.tgt_apply] using
      w.tgt_eq hm_pos, fun η hη ↦ ?_⟩
  rw [hm.vertexFollowerSet_eq_twoSidedWordFollowerSet hH]
  obtain ⟨y, hy, hyneg, hypos⟩ := mem_rayFollowerSet_iff.mp hη
  refine (mem_twoSidedWordFollowerSet_iff_neg_shift fun k _ hx ↦
    H.presentedShift.mapsTo k hx).mpr ⟨y, hy, fun i ↦ ?_, hypos⟩
  have hget : w.toWalk.label[i.1]? = m[i.1]? := congrArg (·[i.1]?) hw
  rw [List.getElem?_eq_getElem (by simp [i.2]), List.getElem?_eq_getElem i.2, Option.some.injEq,
    LabeledGraph.Walk.getElem_label] at hget
  simpa [oneBlockCode_apply, z, shift_apply,
    show (m.length : ℤ) + (-(m.length : ℤ) + (i.1 : ℤ)) = (i.1 : ℤ) by omega, hz₀w i, hget]
    using hyneg _ (by omega : -(m.length : ℤ) + (i.1 : ℤ) ≤ -1)

/-- Any essential right-resolving graph with a magic word at `v₀` from which every vertex is
reachable is regular. -/
theorem isRegularGraph_of_isMagicWord {H : LabeledGraph V E A} (hH : H.IsEssential)
    (hrr : H.IsRightResolving) {m : List A} {v₀ : V} (hm : H.IsMagicWord m v₀)
    (hreach : ∀ v : V, v = v₀ ∨ H.HasPosPath v₀ v) : IsRegularGraph H := fun v ↦
  have hv₀ := isRegularVertex_of_isMagicWord hH hm
  (hreach v).elim (· ▸ hv₀) (fun hp ↦ isRegularVertex_of_hasPosPath hH.hasNoSinks hrr hp hv₀)

/-- Every minimal right-resolving (Fischer) presentation of a sofic shift is regular. -/
theorem IsMinimalRightResolvingPresentation.isRegularGraph [Finite V] {G : LabeledGraph V E A}
    {Y : Subshift A ℤ} (hG : IsMinimalRightResolvingPresentation G Y) : IsRegularGraph G := by
  have hG' := isMinimalRightResolvingPresentation_iff.mp hG
  obtain ⟨m, v₀, hm⟩ := G.exists_isMagicWord hG'.1 hG'.2.1 hG'.2.2.1
  exact isRegularGraph_of_isMagicWord hG'.1.isEssential hG'.2.1 hm fun v ↦
    Or.inr ((LabeledGraph.isStronglyConnected_iff.mp hG'.1).2 v₀ v)

end RegularVertices

/-! ### 4. Regular points, regular rays, and Lemma `\label{12-09-25b}` (§2.2) -/

section RegularPointsAndRays

/-- A point `x : X` is **regular** for `π : X → Y` if `π '' W^u(x) ⊇ W^u(π x)`. -/
def Subshift.IsRegularPoint {B : Type u} {A : Type w} [TopologicalSpace B] [TopologicalSpace A]
    (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) (x : X) : Prop :=
  Y.unstableSet (π x) ⊆ π '' X.unstableSet x
theorem Subshift.isRegularPoint_def {B : Type u} {A : Type w} [TopologicalSpace B]
    [TopologicalSpace A] (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) (x : X) :
    Subshift.IsRegularPoint X Y π x = (Y.unstableSet (π x) ⊆ π '' X.unstableSet x) := by rfl
@[simp, grind =] theorem Subshift.isRegularPoint_iff {B : Type u} {A : Type w}
    [TopologicalSpace B] [TopologicalSpace A] {X : Subshift B ℤ} {Y : Subshift A ℤ}
    {π : X → Y} {x : X} :
    Subshift.IsRegularPoint X Y π x ↔ Y.unstableSet (π x) ⊆ π '' X.unstableSet x := by rfl
theorem Subshift.IsMorphism.isRegularPoint_iff_image_unstableSet_eq {B : Type u} {A : Type w}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift B ℤ} {Y : Subshift A ℤ} {π : X → Y} (hπ : X.IsMorphism Y π) {x : X} :
    Subshift.IsRegularPoint X Y π x ↔ π '' X.unstableSet x = Y.unstableSet (π x) :=
  ⟨fun h ↦ Subset.antisymm (hπ.mapsTo_unstableSet x).image_subset h, fun h ↦ h.ge⟩

/-- Set `\mathcal{R}(\pi)` of regular points of `π : X → Y`. -/
def Subshift.regularPoints {B : Type u} {A : Type w} [TopologicalSpace B] [TopologicalSpace A]
    (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) : Set X :=
  {x : X | Subshift.IsRegularPoint X Y π x}
theorem Subshift.regularPoints_def {B : Type u} {A : Type w} [TopologicalSpace B]
    [TopologicalSpace A] (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) :
    Subshift.regularPoints X Y π = {x : X | Subshift.IsRegularPoint X Y π x} := by rfl
@[simp, grind =] theorem Subshift.mem_regularPoints_iff {B : Type u} {A : Type w}
    [TopologicalSpace B] [TopologicalSpace A] {X : Subshift B ℤ} {Y : Subshift A ℤ}
    {π : X → Y} {x : X} :
    x ∈ Subshift.regularPoints X Y π ↔ Subshift.IsRegularPoint X Y π x := by rfl

/-- Set `\mathcal{R}(L_H)` of regular edge rays of a finite labeled graph `H`. -/
def regularRays {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] [TopologicalSpace A] [T2Space A] (H : LabeledGraph V E A) : Set H.edgeShift :=
  Subshift.regularPoints H.edgeShift H.presentedShift H.labelMap
theorem regularRays_def {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E]
    [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A] (H : LabeledGraph V E A) :
    regularRays H = Subshift.regularPoints H.edgeShift H.presentedShift H.labelMap := by rfl
@[simp, grind =] theorem mem_regularRays_iff {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} {x : H.edgeShift} :
    x ∈ regularRays H ↔ Subshift.IsRegularPoint H.edgeShift H.presentedShift H.labelMap x := by
  rfl

/-- Characterization of regular rays in a right-resolving graph via equality of vertex and ray
follower sets at every coordinate `k : ℤ`. -/
theorem lemma_02_09_25x {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) (x : H.edgeShift) :
    x ∈ regularRays H ↔
      ∀ k : ℤ, H.vertexFollowerSet (H.tgt (x.1 k)) =
        rayFollowerSet (H.presentedShift : Set (ℤ → A))
          (shift (k + 1) (oneBlockCode H.label x.1)) := by
  rw [mem_regularRays_iff, Subshift.isRegularPoint_iff]
  refine ⟨fun hreg k ↦ Subset.antisymm ?_ ?_, fun hall y hy ↦ ?_⟩
  · simpa [oneBlockCode_shift] using vertexFollowerSet_subset_rayFollowerSet
      (H.edgeShift.mapsTo (k + 1) x.2) (by simp [shift_apply, show k + 1 + (-1 : ℤ) = k by omega])
  · intro w hw; obtain ⟨y, hy, hyneg, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    let y' : H.presentedShift := ⟨shift (-(k + 1)) y, H.presentedShift.mapsTo (-(k + 1)) hy⟩
    have hy'_unst : y' ∈ H.presentedShift.unstableSet (H.labelMap x) := by
      rw [Subshift.mem_unstableSet_iff, Subshift.isBackwardAsymptotic_iff]
      refine ⟨k, fun i hi ↦ ?_⟩
      have h1 := hyneg (-(k + 1) + i) (by omega)
      simp only [y', shift_apply, oneBlockCode_apply, LabeledGraph.coe_labelMap_apply] at h1 ⊢
      rwa [show k + 1 + (-(k + 1) + i) = i by omega] at h1
    obtain ⟨z, hz_unst, hz_eq⟩ := hreg hy'_unst
    obtain ⟨L, hL⟩ :=
      Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hz_unst)
    have hzx : ∀ m : ℕ, L + (m : ℤ) ≤ k → z.1 (L + (m : ℤ)) = x.1 (L + (m : ℤ)) := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ by simpa using hL L le_rfl
      | succ m ih =>
        intro hm; let t : ℤ := L + ((m + 1 : ℕ) : ℤ)
        have h1 := congrFun (congrArg Subtype.val hz_eq) t
        have h2 := hyneg (-(k + 1) + t) (by omega)
        simp only [LabeledGraph.coe_labelMap_apply, y', shift_apply, oneBlockCode_apply,
          show k + 1 + (-(k + 1) + t) = t by omega] at h1 h2
        have hst : L + (m : ℤ) + 1 = t := by dsimp [t]; omega
        have hsrc : H.src (z.1 t) = H.src (x.1 t) := by
          rw [← hst, ← LabeledGraph.mem_edgeShift_iff.mp z.2 (L + (m : ℤ)),
            ← LabeledGraph.mem_edgeShift_iff.mp x.2 (L + (m : ℤ)), ih (by omega)]
        exact (LabeledGraph.isRightResolving_iff.mp hrr) _ _ hsrc (h1.trans h2)
    have hzk : z.1 k = x.1 k := if hkl : k ≤ L then hL k hkl else by
      have h := hzx (k - L).toNat (by omega)
      rwa [show L + ((k - L).toNat : ℤ) = k by omega] at h
    refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ z.1 (k + 1 + (n : ℤ)),
      LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
        simpa [Int.add_assoc] using LabeledGraph.mem_edgeShift_iff.mp z.2 (k + 1 + (n : ℤ)),
      by have h1 := LabeledGraph.mem_edgeShift_iff.mp z.2 k; rw [hzk] at h1; simpa using h1.symm,
      funext fun n ↦ ?_⟩
    have h1 := congrFun (congrArg Subtype.val hz_eq) (k + 1 + (n : ℤ))
    simp only [LabeledGraph.coe_labelMap_apply, y', shift_apply] at h1
    rwa [show -(k + 1) + (k + 1 + (n : ℤ)) = (n : ℤ) by omega, hypos n] at h1
  · obtain ⟨L, hL⟩ := Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hy)
    let w : ℕ → A := fun n ↦ y.1 (L + 1 + (n : ℤ))
    have hw_in : w ∈ rayFollowerSet (H.presentedShift : Set (ℤ → A))
        (shift (L + 1) (oneBlockCode H.label x.1)) :=
      mem_rayFollowerSet_iff.mpr ⟨shift (L + 1) y.1, H.presentedShift.mapsTo (L + 1) y.2,
        fun i hi ↦ by simpa [shift_apply, oneBlockCode_apply] using hL (L + 1 + i) (by omega),
        fun _ ↦ rfl⟩
    rw [← hall L] at hw_in
    obtain ⟨γ, hγ, hγsrc, hγlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw_in
    let z : ℤ → E := LabeledGraph.glueRightRay x.1 L γ
    refine ⟨⟨z, H.glueRightRay_mem_edgeShift x.2 hγ hγsrc.symm⟩,
      Subshift.mem_unstableSet_iff.mpr (Subshift.isBackwardAsymptotic_iff.mpr
        ⟨L, fun i hi ↦ LabeledGraph.glueRightRay_of_le x.1 γ hi⟩),
      Subtype.ext (funext fun i ↦ ?_)⟩
    by_cases hi : i ≤ L
    · simpa [z, LabeledGraph.glueRightRay_of_le x.1 γ hi] using (hL i hi).symm
    · have hid : i = L + 1 + ((i - (L + 1)).toNat : ℤ) := by omega
      have hgl : z i = γ (i - (L + 1)).toNat := by
        conv_lhs => rw [hid]; exact LabeledGraph.glueRightRay_add_one_add_nat x.1 L γ _
      have hval := congrFun hγlbl (i - (L + 1)).toNat
      dsimp only [oneBlockCode_apply, w] at hval
      rw [LabeledGraph.coe_labelMap_apply]; change H.label (z i) = y.1 i; rw [hgl]
      rwa [← hid] at hval

/-- Lemma `\label{12-09-25b}` (`futurecover3.tex:664–665`): in a right-resolving graph `H`,
every vertex `H.src (x.1 k)` visited by a regular ray `x ∈ regularRays H` is regular. -/
theorem lemma_12_09_25b {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) {x : H.edgeShift}
    (hx : x ∈ regularRays H) (k : ℤ) : IsRegularVertex H (H.src (x.1 k)) := by
  have heq := (lemma_02_09_25x hrr x).mp hx (k - 1)
  have hsrc : H.tgt (x.1 (k - 1)) = H.src (x.1 k) := by
    simpa [sub_add_cancel] using LabeledGraph.mem_edgeShift_iff.mp x.2 (k - 1)
  rw [hsrc, sub_add_cancel] at heq
  exact ⟨shift k x.1, H.edgeShift.mapsTo k x.2, by simpa [shift_apply, sub_eq_add_neg] using hsrc,
    by simpa [oneBlockCode_shift] using heq⟩

/-- In a right-resolving follower-separated graph `H`, `H.labelMap` is injective on
`regularRays H`. -/
theorem lemma_02_09_25bx {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) (hsep : H.IsFollowerSeparated) :
    InjOn H.labelMap (regularRays H) := by
  intro x hx y hy hxy; ext k
  have hlbl : oneBlockCode H.label x.1 = oneBlockCode H.label y.1 := by
    simpa [LabeledGraph.coe_labelMap] using congrArg Subtype.val hxy
  have htgt : H.tgt (x.1 (k - 1)) = H.tgt (y.1 (k - 1)) :=
    (LabeledGraph.isFollowerSeparated_iff.mp hsep) (((lemma_02_09_25x hrr x).mp hx (k - 1)).trans
      (hlbl ▸ ((lemma_02_09_25x hrr y).mp hy (k - 1)).symm))
  have hxs := LabeledGraph.mem_edgeShift_iff.mp x.2 (k - 1)
  have hys := LabeledGraph.mem_edgeShift_iff.mp y.2 (k - 1); rw [sub_add_cancel] at hxs hys
  exact (LabeledGraph.isRightResolving_iff.mp hrr) _ _ (hxs.symm.trans (htgt.trans hys))
    (by simpa [oneBlockCode_apply] using congrFun hlbl k)

end RegularPointsAndRays

end Papers.arxiv_2512_01368
