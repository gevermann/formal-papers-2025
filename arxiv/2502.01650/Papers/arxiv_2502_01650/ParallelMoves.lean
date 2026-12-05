module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2502_01650.ClusterMoves
public import Papers.arxiv_2502_01650.UniversalConvergence
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Ordinal.Arithmetic
import all Papers.arxiv_2502_01650.ClusterMoves

/-!
# Infinitary Rubik's Cubes: Parallel Cluster Moves, Standard Configurations, and Center Alignment

Section 5 (part 2) of Tisdell (`arXiv:2502.01650v1`) under standard Lean axioms: transfinite
parallelization of cluster move templates (`parallelClusterSeq`), universal cluster action on
`X × Y` and preservation outside `(X × Y) ∪ (X × X) ∪ (Y × Y)` and on the center cluster,
**Lemma 15** (`lemma_cluster_product_soln`) and its target-relative generalization
(`lemma_cluster_product_target`), an unconstrained counterexample on `EdgelessCube ℕ`, standard
configurations (`Labelling.IsStandard`), face-twist invariance (`Labelling.IsFaceTwistInvariant`),
preservation under convergent sequences, and finite center alignment (`exists_finSeq_align_center`).

## Main declarations
* `Papers.arxiv_2502_01650.parallelClusterSeq`,
  `Papers.arxiv_2502_01650.isTwistFinite_parallelClusterSeq`,
  `Papers.arxiv_2502_01650.len_parallelClusterSeq_le`,
  `Papers.arxiv_2502_01650.parallelClusterSeq_slices`,
  `Papers.arxiv_2502_01650.parallelClusterSeq_act_of_permSol`: parallelized cluster move
  sequences, twist-finiteness, ordinal length bound, slice restriction, and universal action.
* `Papers.arxiv_2502_01650.lemma_cluster_product_soln`,
  `Papers.arxiv_2502_01650.lemma_cluster_product_soln_of_accessible`,
  `Papers.arxiv_2502_01650.lemma_cluster_product_target`,
  `Papers.arxiv_2502_01650.exists_alternating_of_hasFourPerColor_pair`: Lemma 15,
  target-relative parallelization, and alternating-group matching for 4-per-color patterns.
* `Papers.arxiv_2502_01650.lemma_cluster_product_soln_unconstrained_counterexample`: genuine
  counterexample on `EdgelessCube ℕ` when the 4-per-color / accessibility hypothesis is omitted.
* `Papers.arxiv_2502_01650.Labelling.IsFaceTwistInvariant`,
  `Papers.arxiv_2502_01650.Labelling.IsStandard`,
  `Papers.arxiv_2502_01650.isStandard_fSolved`,
  `Papers.arxiv_2502_01650.isFaceTwistInvariant_fSolved`,
  `Papers.arxiv_2502_01650.Labelling.IsStandard.preserved_of_isConvergentOver`,
  `Papers.arxiv_2502_01650.IsAccessible.isStandard`,
  `Papers.arxiv_2502_01650.exists_finSeq_align_center`: standard configurations, preservation
  under convergent sequences, and finite center alignment.

## Source correspondence
* `lemma:cluster_product_soln` (`arXiv:2502.01650v1`, Section 5, lines 549–578): parallelized
  cluster move sequences and Lemma 15.
* `lemma:std_access`, `thm:inclusions` (`arXiv:2502.01650v1`, Section 5, lines 592, 701–714, 760,
  766): `IsStandard`, `IsFaceTwistInvariant`, center alignment, and target-relative parallelization.

## Formalization Notes
* `lemma:cluster_product_soln` (`arXiv:2502.01650v1`, Section 5, lines 549–552): the paper states
  Lemma 15 for any configuration in which all clusters intersecting `X × Y` share a common pattern
  `h`, implicitly relying on `h.HasFourPerColor` (which fails for unconstrained legal configurations
  such as the all-red pattern). We formalize Lemma 15 with `h.HasFourPerColor` (plus a corollary
  deriving it from `IsAccessible`) and include an explicit disproof on `EdgelessCube ℕ`.
-/

public section

namespace Papers.arxiv_2502_01650

open Cardinal

universe u v

/-! ### 1. Local Helpers and Slice-Parallel Commutative Sequences -/

private theorem layer_isNonneg_of_isPos {p : Parity} {L : Type u} {x : Layer p L}
    (hx : x.IsPos) : x.IsNonneg := by
  rw [Layer.isPos_def] at hx; rw [Layer.isNonneg_def]; omega

private noncomputable def setOrdEquiv {α : Type u} (S : Set α) : Set.Iio (#S).ord ≃ S := by
  classical
  have h1 : #(Set.Iio (#S).ord) = Cardinal.lift.{u + 1, u} #S := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  exact (Classical.choice (Cardinal.eq.mp (h1.trans (Cardinal.mk_uLift S).symm))).trans Equiv.ulift

private noncomputable def parallelSliceSeq {p : Parity} {k : CubeKind} {L : Type u}
    (a : SliceMoveType) (X : Set (Layer p L)) : BasicSeq p k L :=
  match a with
  | .id => BasicSeq.empty
  | .turn ax s dir =>
      { len := (#X).ord
        moves := fun i ↦
          ⟨ax, .inner (s.actNeg (setOrdEquiv X i).1), if dir then .one else .three⟩ }

private theorem len_parallelSliceSeq_le {p : Parity} {k : CubeKind} {L : Type u}
    (a : SliceMoveType) (X : Set (Layer p L)) :
    (parallelSliceSeq (p := p) (k := k) a X).len ≤ (#X).ord := by
  cases a <;> simp [parallelSliceSeq]

private theorem parallelSliceSeq_moves_mem {p : Parity} {k : CubeKind} {L : Type u}
    (a : SliceMoveType) (X : Set (Layer p L))
    (i : Set.Iio (parallelSliceSeq (p := p) (k := k) a X).len) :
    ∃ x ∈ X, (parallelSliceSeq (p := p) (k := k) a X).moves i ∈ a.toList x := by
  cases a with
  | id => exact ((not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ i.1)) i.2).elim
  | turn ax s dir =>
    exact ⟨(setOrdEquiv X i).1, (setOrdEquiv X i).2, by
      simp [parallelSliceSeq, SliceMoveType.toList_turn]⟩

private theorem isTwistFinite_parallelSliceSeq {p : Parity} {k : CubeKind} {L : Type u}
    (a : SliceMoveType) (X : Set (Layer p L)) :
    (parallelSliceSeq (p := p) (k := k) a X).IsTwistFinite := by
  cases a with
  | id => exact BasicSeq.isTwistFinite_empty
  | turn ax s dir =>
    rw [BasicSeq.isTwistFinite_def]
    intro t; refine Set.Subsingleton.finite fun i₁ hi₁ i₂ hi₂ ↦ ?_
    have hm := congrArg BasicTwist.slice (hi₁.trans hi₂.symm)
    simp only [parallelSliceSeq] at hm
    have heq : (setOrdEquiv X i₁).1 = (setOrdEquiv X i₂).1 := by
      simpa only [← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos] using
        congrArg s.actNeg (ExtCoord.inner.inj hm)
    exact (setOrdEquiv X).injective (Subtype.ext heq)

private theorem parallelSliceSeq_act_of_empty_list {p : Parity} {k : CubeKind} {L : Type u}
    {V : Type v} (a : SliceMoveType) (X : Set (Layer p L)) (f : Labelling p k L V)
    (d : Cell p k L)
    (hmiss : ∀ x ∈ X, ∀ t ∈ (a.toList x : FinTwistSeq p k L), t.toPerm d = d) :
    (parallelSliceSeq a X).act f d = (BasicSeq.ofList ([] : FinTwistSeq p k L)).act f d := by
  rw [BasicSeq.ofList_nil, BasicSeq.act_empty]
  apply BasicSeq.act_eq_of_fixes_cell _ f d; intro i
  obtain ⟨x, hx, ht⟩ := parallelSliceSeq_moves_mem a X i; exact hmiss x hx _ ht

private theorem parallelSliceSeq_act_of_unique {p : Parity} {k : CubeKind} {L : Type u}
    {V : Type v} (a : SliceMoveType) (X : Set (Layer p L)) (f : Labelling p k L V)
    {x₀ : Layer p L} (hx₀ : x₀ ∈ X) (c : Cell p k L)
    (hother : ∀ x ∈ X, x ≠ x₀ → ∀ d ∈ clusterSet c,
      ∀ t ∈ (a.toList x : FinTwistSeq p k L), t.toPerm d = d) :
    ∀ d ∈ clusterSet c,
      (parallelSliceSeq a X).act f d = (BasicSeq.ofList (a.toList x₀)).act f d := by
  cases a with
  | id => intro d _; simp [parallelSliceSeq]
  | turn ax s dir =>
    let t₀ : BasicTwist p k L := ⟨ax, .inner (s.actNeg x₀), if dir then .one else .three⟩
    let seq := parallelSliceSeq (p := p) (k := k) (.turn ax s dir) X
    let i₀ : Set.Iio (#X).ord := (setOrdEquiv X).symm ⟨x₀, hx₀⟩
    have hi₀ : i₀.1 < seq.len := i₀.2
    have hmove₀ : seq.moves ⟨i₀.1, hi₀⟩ = t₀ := by
      change (⟨ax, .inner (s.actNeg (setOrdEquiv X ⟨i₀.1, hi₀⟩).1),
        if dir then .one else .three⟩ : BasicTwist p k L) = t₀
      have hsub : (⟨i₀.1, hi₀⟩ : Set.Iio (#X).ord) = (setOrdEquiv X).symm ⟨x₀, hx₀⟩ :=
        Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    have hother_move : ∀ i : Set.Iio seq.len, i ≠ i₀ → ∀ d ∈ clusterSet c,
        (seq.moves i).toPerm d = d := fun i hne d hd ↦
      hother (setOrdEquiv X i).1 (setOrdEquiv X i).2
        (fun h ↦ hne ((setOrdEquiv X).eq_symm_apply.mpr (Subtype.ext h))) d hd _
        (by simp [seq, parallelSliceSeq, SliceMoveType.toList_turn])
    have hpre : ∀ d ∈ clusterSet c, seq.trace f i₀.1 d = f d := fun d hd ↦ by
      have hpre' := seq.trace_eq_of_fixes_cell_on f d zero_le fun η hη _ hηi ↦
        hother_move ⟨η, hη⟩ (fun h ↦ ne_of_lt hηi (congrArg Subtype.val h)) d hd
      rwa [seq.trace_zero] at hpre'
    have hsucc : ∀ d ∈ clusterSet c,
        seq.trace f (i₀.1 + 1) d = permAct t₀.toPerm f d := fun d hd ↦ by
      rw [seq.trace_add_one_of_lt f hi₀, hmove₀, permAct_apply, permAct_apply]
      exact hpre (t₀.toPerm⁻¹ d)
        ((clusterSet_eq_iff.mpr hd) ▸ (t₀.toPerm_inv ▸ t₀.inv.toPerm_mem_clusterSet d))
    have hpost : ∀ d ∈ clusterSet c,
        seq.trace f seq.len d = seq.trace f (i₀.1 + 1) d := fun d hd ↦
      seq.trace_eq_of_fixes_cell_on f d (Order.add_one_le_of_lt hi₀) fun η hη hle _ ↦
        hother_move ⟨η, hη⟩ (fun h ↦ not_lt_of_ge hle (congrArg Subtype.val h ▸ Order.lt_succ _))
          d hd
    intro d hd; rw [seq.act_def, hpost d hd, hsucc d hd]
    change _ = (BasicSeq.ofList [t₀]).act f d
    rw [BasicSeq.ofList_cons, BasicSeq.ofList_nil, BasicSeq.concat_empty, BasicSeq.act_singleton]

/-! ### 2. Parallelized Cluster Move Sequences -/

/-- One parallelized step `⟨S_{a,x} : x ∈ X⟩ ++ ⟨S_{b,y} : y ∈ Y⟩ ++ ⟨F_c⟩` realizing
a single `(a, b, fc)` entry of a `ClusterMoveTemplate` simultaneously across `X` and `Y`. -/
noncomputable def parallelClusterStep {p : Parity} {L : Type u} (step : ClusterMoveStep)
    (X Y : Set (Layer p L)) : BasicSeq p .edgeless L :=
  ((parallelSliceSeq step.1 X).concat (parallelSliceSeq step.2.1 Y)).concat
    (BasicSeq.ofList step.2.2.toList)

/-- Transfinite concatenation of `parallelClusterStep` over a `ClusterMoveTemplate`, realizing
Tisdell's parallelized cluster move sequence `s = s_1 ⌢ ... ⌢ s_k` (`arXiv:2502.01650v1`,
lines 560–566). -/
noncomputable def parallelClusterSeq {p : Parity} {L : Type u} (T : ClusterMoveTemplate)
    (X Y : Set (Layer p L)) : BasicSeq p .edgeless L :=
  T.foldl (fun acc step ↦ acc.concat (parallelClusterStep step X Y)) BasicSeq.empty

@[simp] theorem parallelClusterSeq_nil {p : Parity} {L : Type u} (X Y : Set (Layer p L)) :
    parallelClusterSeq (p := p) [] X Y = BasicSeq.empty := by rfl

private theorem parallelClusterSeq_foldl_eq {p : Parity} {L : Type u} (s₀ : BasicSeq p .edgeless L)
    (T : ClusterMoveTemplate) (X Y : Set (Layer p L)) :
    T.foldl (fun acc step ↦ acc.concat (parallelClusterStep step X Y)) s₀ =
      s₀.concat (parallelClusterSeq T X Y) := by
  induction T generalizing s₀ with
  | nil => simp [parallelClusterSeq]
  | cons step Ts ih =>
    change Ts.foldl _ (s₀.concat (parallelClusterStep step X Y)) =
      s₀.concat (Ts.foldl _ (BasicSeq.empty.concat (parallelClusterStep step X Y)))
    rw [ih, BasicSeq.empty_concat, ih (s₀ := parallelClusterStep step X Y), BasicSeq.concat_assoc]

@[simp] theorem parallelClusterSeq_cons {p : Parity} {L : Type u} (step : ClusterMoveStep)
    (Ts : ClusterMoveTemplate) (X Y : Set (Layer p L)) :
    parallelClusterSeq (step :: Ts) X Y =
      (parallelClusterStep step X Y).concat (parallelClusterSeq Ts X Y) := by
  change Ts.foldl _ (BasicSeq.empty.concat (parallelClusterStep step X Y)) = _
  rw [BasicSeq.empty_concat, parallelClusterSeq_foldl_eq]

@[simp] theorem parallelClusterSeq_append {p : Parity} {L : Type u} (T₁ T₂ : ClusterMoveTemplate)
    (X Y : Set (Layer p L)) :
    parallelClusterSeq (T₁ ++ T₂) X Y =
      (parallelClusterSeq T₁ X Y).concat (parallelClusterSeq T₂ X Y) := by
  induction T₁ with | nil => simp | cons _ _ ih => simp [ih, BasicSeq.concat_assoc]

/-- Every parallelized cluster move sequence `parallelClusterSeq T X Y` is twist-finite, hence
universally convergent. -/
theorem isTwistFinite_parallelClusterSeq {p : Parity} {L : Type u} (T : ClusterMoveTemplate)
    (X Y : Set (Layer p L)) : (parallelClusterSeq (p := p) T X Y).IsTwistFinite := by
  induction T with
  | nil => exact BasicSeq.isTwistFinite_empty
  | cons step _ ih =>
    rw [parallelClusterSeq_cons]
    exact (((isTwistFinite_parallelSliceSeq step.1 X).concat
      (isTwistFinite_parallelSliceSeq step.2.1 Y)).concat
      (BasicSeq.isTwistFinite_ofList _)).concat ih

private theorem len_parallelClusterStep_le {p : Parity} {L : Type u} (step : ClusterMoveStep)
    (X Y : Set (Layer p L)) :
    (parallelClusterStep (p := p) step X Y).len ≤ (#X).ord + (#Y).ord + 1 := by
  rw [parallelClusterStep, BasicSeq.concat_len, BasicSeq.concat_len, BasicSeq.ofList_len]
  have h3 : (((step.2.2.toList : FinTwistSeq p .edgeless L).length : ℕ) : Ordinal.{u}) ≤ 1 := by
    exact_mod_cast FaceMoveType.length_toList_le_one (p := p) (k := .edgeless) (L := L) step.2.2
  exact add_le_add (add_le_add (len_parallelSliceSeq_le _ _) (len_parallelSliceSeq_le _ _)) h3

/-- Ordinal length bound on `parallelClusterSeq T X Y`: at most
`((#X).ord + (#Y).ord + 1) * (T.length : Ordinal.{u})`. -/
theorem len_parallelClusterSeq_le {p : Parity} {L : Type u} (T : ClusterMoveTemplate)
    (X Y : Set (Layer p L)) :
    (parallelClusterSeq (p := p) T X Y).len ≤
      ((#X).ord + (#Y).ord + 1) * (T.length : Ordinal.{u}) := by
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton Ts step ih =>
    rw [parallelClusterSeq_append, parallelClusterSeq_cons, parallelClusterSeq_nil,
      BasicSeq.concat_empty, BasicSeq.concat_len, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add ih (len_parallelClusterStep_le step X Y)

private theorem seq_moves_congr {p : Parity} {k : CubeKind} {L : Type u}
    {s₁ s₂ : BasicSeq p k L} (h : s₁ = s₂) {P : BasicTwist p k L → Prop}
    (hp : ∀ i : Set.Iio s₂.len, P (s₂.moves i)) : ∀ i : Set.Iio s₁.len, P (s₁.moves i) := by
  subst h; exact hp

private theorem moves_concat_prop {p : Parity} {k : CubeKind} {L : Type u}
    {s₁ s₂ : BasicSeq p k L} {P : BasicTwist p k L → Prop}
    (h₁ : ∀ j : Set.Iio s₁.len, P (s₁.moves j)) (h₂ : ∀ j : Set.Iio s₂.len, P (s₂.moves j)) :
    ∀ j : Set.Iio (s₁.concat s₂).len, P ((s₁.concat s₂).moves j) := by
  rintro ⟨η, hη⟩
  by_cases hlt : η < s₁.len
  · simpa [BasicSeq.concat_moves_left s₁ s₂ hlt] using h₁ ⟨η, hlt⟩
  · have hle : s₁.len ≤ η := not_lt.mp hlt
    have hξ : η - s₁.len < s₂.len :=
      (Ordinal.sub_lt_of_le hle).mpr (by simpa [BasicSeq.concat_len] using hη)
    have hj : (⟨s₁.len + (η - s₁.len),
        (Ordinal.isNormal_add_right _).strictMono.lt_iff_lt.mpr hξ⟩ :
        Set.Iio (s₁.concat s₂).len) = ⟨η, hη⟩ := Subtype.ext (Ordinal.add_sub_cancel_of_le hle)
    rw [← hj, BasicSeq.concat_moves_right s₁ s₂ hξ]; exact h₂ ⟨η - s₁.len, hξ⟩

private theorem moves_mem_ofList {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) : ∀ j : Set.Iio (BasicSeq.ofList l).len,
    (BasicSeq.ofList l).moves j ∈ l := by
  induction l with
  | nil =>
    exact seq_moves_congr BasicSeq.ofList_nil fun ⟨η, hη⟩ ↦
      absurd (by simp at hη : η < 0) (not_lt_of_ge zero_le)
  | cons t ts ih =>
    exact seq_moves_congr (BasicSeq.ofList_cons t ts) <|
      moves_concat_prop (fun _ ↦ List.mem_cons_self) fun i ↦ List.mem_cons_of_mem _ (ih i)

/-- Every basic twist in `parallelClusterSeq T X Y` is either a face twist or a slice twist of
layer `±z` for some `z ∈ X ∪ Y`. -/
theorem parallelClusterSeq_slices {p : Parity} {L : Type u} (T : ClusterMoveTemplate)
    (X Y : Set (Layer p L)) :
    ∀ i : Set.Iio (parallelClusterSeq (p := p) T X Y).len,
      let t := (parallelClusterSeq (p := p) T X Y).moves i
      t.slice.IsExtreme ∨ ∃ z ∈ X ∪ Y, t.slice = .inner z ∨ t.slice = .inner (-z) := by
  let P : BasicTwist p .edgeless L → Prop :=
    fun t ↦ t.slice.IsExtreme ∨ ∃ z ∈ X ∪ Y, t.slice = .inner z ∨ t.slice = .inner (-z)
  change ∀ i : Set.Iio (parallelClusterSeq (p := p) T X Y).len,
    P ((parallelClusterSeq (p := p) T X Y).moves i)
  have hsl : ∀ (a : SliceMoveType) (S : Set (Layer p L))
      (j : Set.Iio (parallelSliceSeq (p := p) (k := .edgeless) a S).len),
      ∃ z ∈ S, ((parallelSliceSeq (p := p) (k := .edgeless) a S).moves j).slice = .inner z ∨
        ((parallelSliceSeq (p := p) (k := .edgeless) a S).moves j).slice = .inner (-z) := by
    intro a S j; obtain ⟨z, hz, ht⟩ := parallelSliceSeq_moves_mem a S j; refine ⟨z, hz, ?_⟩
    cases a with
    | id => simp at ht
    | turn _ s _ =>
      simp only [SliceMoveType.toList_turn, List.mem_singleton] at ht; rw [ht]; cases s <;> simp
  have hfc : ∀ (fc : FaceMoveType) (k : Set.Iio (BasicSeq.ofList (fc.toList :
      FinTwistSeq p .edgeless L)).len),
      ((BasicSeq.ofList (fc.toList : FinTwistSeq p .edgeless L)).moves k).slice.IsExtreme := by
    intro fc k; have hm := moves_mem_ofList (fc.toList : FinTwistSeq p .edgeless L) k
    cases fc with
    | id => simp at hm
    | turn f _ =>
      simp only [FaceMoveType.toList_turn, List.mem_singleton] at hm
      exact hm ▸ ExtCoord.isExtreme_toExtCoord f.sign
  induction T with
  | nil =>
    exact seq_moves_congr (parallelClusterSeq_nil X Y) fun ⟨η, hη⟩ ↦
      absurd (by simp at hη : η < 0) (not_lt_of_ge zero_le)
  | cons step Ts ih =>
    exact seq_moves_congr (parallelClusterSeq_cons step Ts X Y) <|
      moves_concat_prop (P := P) (moves_concat_prop (P := P) (moves_concat_prop (P := P)
        (fun k ↦ let ⟨z, hz, h⟩ := hsl step.1 X k; Or.inr ⟨z, Or.inl hz, h⟩)
        (fun k ↦ let ⟨z, hz, h⟩ := hsl step.2.1 Y k; Or.inr ⟨z, Or.inr hz, h⟩))
        (fun k ↦ Or.inl (hfc step.2.2 k))) ih

/-! ### 3. Cluster Action of `parallelClusterSeq` -/

private theorem twist_fixes_cluster_of_layer_not_mem {p : Parity} {L : Type u}
    {c : Cell p .edgeless L} {a : SliceMoveType} {x : Layer p L}
    (h1 : ∀ i : Axis, c.coord i ≠ .inner x) (h2 : ∀ i : Axis, c.coord i ≠ .inner (-x)) :
    ∀ d ∈ clusterSet c, ∀ t ∈ (a.toList x : FinTwistSeq p .edgeless L), t.toPerm d = d := by
  intro d hd t ht; obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hd
  have hts : t.slice = .inner x ∨ t.slice = .inner (-x) := by
    cases a with | id => simp at ht | turn _ s _ =>
      simp only [SliceMoveType.toList_turn, List.mem_singleton] at ht; rw [ht]; cases s <;> simp
  have hcoord : ∀ j : Axis, t.slice ≠ (g • c).coord j := fun j heq ↦ by
    rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply] at heq
    have heq' : (g.flip j).actNeg t.slice = c.coord (g.perm⁻¹ j) := by
      rw [heq, ← Sign.actNeg_mul, Sign.mul_self, Sign.actNeg_pos]
    rcases hts with hts | hts <;> rw [hts] at heq' <;> cases hfl : g.flip j <;>
      simp only [hfl, Sign.actNeg_neg, Sign.actNeg_pos, ExtCoord.neg_inner, neg_neg] at heq'
    · exact h2 _ heq'.symm
    · exact h1 _ heq'.symm
    · exact h1 _ heq'.symm
    · exact h2 _ heq'.symm
  exact t.toPerm_apply_of_ne (hcoord _).symm

private theorem slice_fixes_mkFront_of_ne {p : Parity} {L : Type u} {x y z : Layer p L}
    (hx : x.IsPos) (hy : y.IsNonneg) (hz : z.IsNonneg) (hzx : z ≠ x) (hzy : z ≠ y)
    (a : SliceMoveType) (d : Cell p .edgeless L) (hd : d ∈ clusterSet (Cell.mkFront x y))
    (t : BasicTwist p .edgeless L) (ht : t ∈ (a.toList z : FinTwistSeq p .edgeless L)) :
    t.toPerm d = d := by
  have hnx : x ≠ -z := fun h ↦ by
    have gx := (Layer.isPos_def x).mp hx; have gz := (Layer.isNonneg_def z).mp hz
    have hg := congrArg Layer.grade h; rw [Layer.grade_neg] at hg; omega
  have hny : y ≠ -z := fun h ↦ by
    have gy := (Layer.isNonneg_def y).mp hy; have gz := (Layer.isNonneg_def z).mp hz
    have hg := congrArg Layer.grade h; rw [Layer.grade_neg] at hg
    obtain ⟨_, hy0⟩ := (Layer.isZero_iff_exists y).mp ((Layer.isZero_def y).mpr (by omega))
    obtain ⟨_, hz0⟩ := (Layer.isZero_iff_exists z).mp ((Layer.isZero_def z).mpr (by omega))
    exact hzy (hz0.trans hy0.symm)
  exact twist_fixes_cluster_of_layer_not_mem (fun i ↦ by cases i <;> simp [hzx.symm, hzy.symm])
    (fun i ↦ by cases i <;> simp [hnx, hny]) d hd t ht

private theorem slice_fixes_center_of_not_zero {p : Parity} {L : Type u} {c : Cell p .edgeless L}
    (hc : c.IsCenter) {z : Layer p L} (hz : ¬ z.IsZero) (a : SliceMoveType) :
    ∀ d ∈ clusterSet c, ∀ t ∈ (a.toList z : FinTwistSeq p .edgeless L), t.toPerm d = d := by
  refine twist_fixes_cluster_of_layer_not_mem ?_ ?_ <;> intro i heq <;>
    by_cases hi : i = c.face.axis
  · rw [hi, c.coord_face] at heq; cases hsg : c.face.sign <;> simp [hsg] at heq
  · exact hz (by simpa [heq] using hc i hi)
  · rw [hi, c.coord_face] at heq; cases hsg : c.face.sign <;> simp [hsg] at heq
  · exact hz (by simpa [heq] using hc i hi)

private theorem ofList_act_congr_cluster {p : Parity} {L : Type u} {V : Type v}
    (l : FinTwistSeq p .edgeless L) (c : Cell p .edgeless L)
    {g₁ g₂ : Labelling p .edgeless L V} (hg : ∀ d ∈ clusterSet c, g₁ d = g₂ d) :
    ∀ d ∈ clusterSet c, (BasicSeq.ofList l).act g₁ d = (BasicSeq.ofList l).act g₂ d := by
  intro d hd; rw [act_ofList_eq_permAct, act_ofList_eq_permAct, permAct_apply, permAct_apply]
  apply hg; induction l with
  | nil => simpa using hd
  | cons t ts ih =>
    rw [finSeqPerm_cons, mul_inv_rev, Equiv.Perm.mul_apply, ← BasicTwist.toPerm_inv]
    exact (clusterSet_eq_iff.mpr ih) ▸ t.inv.toPerm_mem_clusterSet _

private theorem parallelClusterSeq_act_eq_ofList_gen {p : Parity} {L : Type u} {V : Type v}
    (T : ClusterMoveTemplate) (X Y : Set (Layer p L)) (c : Cell p .edgeless L)
    (projX projY : ClusterMoveStep → FinTwistSeq p .edgeless L)
    (hX : ∀ (step : ClusterMoveStep) (g : Labelling p .edgeless L V) (d : Cell p .edgeless L),
      d ∈ clusterSet c →
      (parallelSliceSeq step.1 X).act g d = (BasicSeq.ofList (projX step)).act g d)
    (hY : ∀ (step : ClusterMoveStep) (g : Labelling p .edgeless L V) (d : Cell p .edgeless L),
      d ∈ clusterSet c →
      (parallelSliceSeq step.2.1 Y).act g d = (BasicSeq.ofList (projY step)).act g d)
    (f : Labelling p .edgeless L V) :
    ∀ d ∈ clusterSet c,
      (parallelClusterSeq T X Y).act f d =
        (BasicSeq.ofList (T.flatMap fun step ↦
          projX step ++ projY step ++ step.2.2.toList)).act f d := by
  induction T using List.reverseRecOn with
  | nil => intro d _; simp
  | append_singleton Ts step ih =>
    intro d hd
    rw [parallelClusterSeq_append, parallelClusterSeq_cons, parallelClusterSeq_nil,
      BasicSeq.concat_empty, BasicSeq.act_concat, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, BasicSeq.ofList_append, BasicSeq.act_concat,
      parallelClusterStep, BasicSeq.act_concat, BasicSeq.act_concat, BasicSeq.ofList_append,
      BasicSeq.ofList_append, BasicSeq.act_concat, BasicSeq.act_concat]
    refine ofList_act_congr_cluster step.2.2.toList c (fun w hw ↦ ?_) d hd
    rw [hY step _ w hw]
    exact ofList_act_congr_cluster (projY step) c (fun u hu ↦ by
      rw [hX step _ u hu]; exact ofList_act_congr_cluster (projX step) c ih u hu) w hw

private theorem parallelSliceSeq_mkFront_unique {p : Parity} {L : Type u}
    (a : SliceMoveType) (S : Set (Layer p L)) (hS : ∀ z ∈ S, z.IsNonneg)
    {v w z₀ : Layer p L} (hv : v.IsPos) (hw : w.IsNonneg) (hz₀ : z₀ ∈ S)
    (hvw : (z₀ = v ∧ w ∉ S) ∨ (z₀ = w ∧ v ∉ S))
    (g : Config p .edgeless L) (d : Cell p .edgeless L) (hd : d ∈ clusterSet (Cell.mkFront v w)) :
    (parallelSliceSeq a S).act g d = (BasicSeq.ofList (a.toList z₀)).act g d := by
  refine parallelSliceSeq_act_of_unique a S g hz₀ _ (fun z' hz' hne d' hd' t ht ↦ ?_) d hd
  rcases hvw with ⟨rfl, hwS⟩ | ⟨rfl, hvS⟩
  · exact slice_fixes_mkFront_of_ne hv hw (hS z' hz') hne (fun e ↦ hwS (e ▸ hz')) a d' hd' t ht
  · exact slice_fixes_mkFront_of_ne hv hw (hS z' hz') (fun e ↦ hvS (e ▸ hz')) hne a d' hd' t ht

private theorem parallelSliceSeq_mkFront_miss {p : Parity} {L : Type u}
    (a : SliceMoveType) (S : Set (Layer p L)) (hS : ∀ z ∈ S, z.IsNonneg)
    {v w : Layer p L} (hv : v.IsPos) (hw : w.IsNonneg) (hvS : v ∉ S) (hwS : w ∉ S)
    (g : Config p .edgeless L) (d : Cell p .edgeless L) (hd : d ∈ clusterSet (Cell.mkFront v w)) :
    (parallelSliceSeq a S).act g d = (BasicSeq.ofList ([] : FinTwistSeq p .edgeless L)).act g d :=
  parallelSliceSeq_act_of_empty_list a S g d fun z' hz' t ht ↦
    slice_fixes_mkFront_of_ne hv hw (hS z' hz') (fun e ↦ hvS (e ▸ hz')) (fun e ↦ hwS (e ▸ hz'))
      a d hd t ht

/-- Universal cluster action of `parallelClusterSeq T X Y` when `T` realizes an even cluster
permutation `π` (`IsClusterMovePermSolution`):
1. On `X × Y`, `parallelClusterSeq T X Y` applies `π` (`g • mkFront x y ↦ π g • mkFront x y`),
   so `(parallelClusterSeq T X Y).act f (g • mkFront x y) = f (π⁻¹ g • mkFront x y)`.
2. On every non-center cluster whose Front Upper-Right representative `(v, w)` lies outside
   `X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y` (including swapped pairs `(y, x) ∈ Y × X`), `f` is preserved.
3. On the center cluster (`d.IsCenter`), `f` is preserved. -/
theorem parallelClusterSeq_act_of_permSol {p : Parity} {L : Type u}
    {π : Equiv.Perm OctaRot} {T : ClusterMoveTemplate}
    (hsol : IsClusterMovePermSolution.{u} (p := p) π T)
    {X Y : Set (Layer p L)} (hX : ∀ x ∈ X, x.IsPos) (hY : ∀ y ∈ Y, y.IsNonneg)
    (hXY : Disjoint X Y) (f : Config p .edgeless L) :
    (∀ x ∈ X, ∀ y ∈ Y, ∀ g : OctaRot,
      (parallelClusterSeq T X Y).act f (g • Cell.mkFront x y) = f ((π⁻¹ g) • Cell.mkFront x y)) ∧
    (∀ d : Cell p .edgeless L, ¬ d.IsCenter →
      (∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
        ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
          (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y) →
      (parallelClusterSeq T X Y).act f d = f d) ∧
    (∀ d : Cell p .edgeless L, d.IsCenter → (parallelClusterSeq T X Y).act f d = f d) := by
  have hXnn : ∀ x ∈ X, x.IsNonneg := fun x hx ↦ layer_isNonneg_of_isPos (hX x hx)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy g
    have hact := parallelClusterSeq_act_eq_ofList_gen T X Y (Cell.mkFront x y)
      (fun s ↦ s.1.toList x) (fun s ↦ s.2.1.toList y)
      (fun s ↦ parallelSliceSeq_mkFront_unique s.1 X hXnn (hX x hx) (hY y hy) hx
        (Or.inl ⟨rfl, fun h ↦ Set.disjoint_right.mp hXY hy h⟩))
      (fun s ↦ parallelSliceSeq_mkFront_unique s.2.1 Y hY (hX x hx) (hY y hy) hy
        (Or.inr ⟨rfl, fun h ↦ Set.disjoint_left.mp hXY hx h⟩))
      f _ (smul_mem_clusterSet g _)
    have hinst : (T.flatMap fun s : ClusterMoveStep ↦
        (s.1.toList x : FinTwistSeq p .edgeless L) ++ s.2.1.toList y ++ s.2.2.toList) =
        T.instantiate x y := by rw [ClusterMoveTemplate.instantiate_def]
    rw [hact, hinst, act_ofList_eq_permAct, permAct_apply]
    exact congrArg f <| perm_inv_eq <| by
      rw [hsol.perm_eq x y (hX x hx) (hY y hy) (π⁻¹ g)]; simp
  · intro d hd_nc hout
    obtain ⟨c₀, ⟨hc₀_mem, hc₀_fur⟩, _⟩ := existsUnique_inFrontUpperRight_clusterSet hd_nc
    have hc₀_def := (Cell.inFrontUpperRight_def c₀).mp hc₀_fur
    obtain ⟨v, hv⟩ := (ExtCoord.isInner_iff (c₀.coord .x)).mp
      ((c₀.coord_edgeless_isInner_iff .x).mpr (by rw [hc₀_def.1]; decide))
    obtain ⟨w, hw⟩ := (ExtCoord.isInner_iff (c₀.coord .y)).mp
      ((c₀.coord_edgeless_isInner_iff .y).mpr (by rw [hc₀_def.1]; decide))
    have hc₀_eq : c₀ = Cell.mkFront v w := eq_mkFront_of_coords hc₀_def.1 hv hw
    have hv_pos : v.IsPos := (ExtCoord.isPos_inner v).mp (hv ▸ hc₀_def.2.1)
    have hw_nn : w.IsNonneg := (ExtCoord.isNonneg_inner w).mp (hw ▸ hc₀_def.2.2.1)
    have hvw_out : (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y := hout c₀ hc₀_mem hc₀_fur v w hv hw
    have hd_mem : d ∈ clusterSet (Cell.mkFront v w) :=
      hc₀_eq ▸ (clusterSet_eq_iff.mpr hc₀_mem) ▸ self_mem_clusterSet d
    have runId : ∀ (pX pY : ClusterMoveStep → FinTwistSeq p .edgeless L)
        (l : FinTwistSeq p .edgeless L),
        (∀ s g' z, z ∈ clusterSet (Cell.mkFront v w) →
          (parallelSliceSeq s.1 X).act g' z = (BasicSeq.ofList (pX s)).act g' z) →
        (∀ s g' z, z ∈ clusterSet (Cell.mkFront v w) →
          (parallelSliceSeq s.2.1 Y).act g' z = (BasicSeq.ofList (pY s)).act g' z) →
        (T.flatMap fun s ↦ pX s ++ pY s ++ s.2.2.toList) = l →
        (finSeqPerm l : Equiv.Perm (Cell p .edgeless L)) = 1 →
        (parallelClusterSeq T X Y).act f d = f d := fun pX pY l h1 h2 hl hid ↦ by
      rw [parallelClusterSeq_act_eq_ofList_gen T X Y (Cell.mkFront v w) pX pY h1 h2 f d hd_mem,
        hl, act_ofList_eq_permAct, permAct_apply, hid]; rfl
    by_cases hvX : v ∈ X
    · have hwX : w ∉ X := fun h ↦ hvw_out (Or.inl (Or.inr ⟨hvX, h⟩))
      have hwY : w ∉ Y := fun h ↦ hvw_out (Or.inl (Or.inl ⟨hvX, h⟩))
      exact runId (fun s ↦ s.1.toList v) (fun _ ↦ []) (T.instantiateXFace v)
        (fun s ↦ parallelSliceSeq_mkFront_unique s.1 X hXnn hv_pos hw_nn hvX (Or.inl ⟨rfl, hwX⟩))
        (fun s ↦ parallelSliceSeq_mkFront_miss s.2.1 Y hY hv_pos hw_nn
          (Set.disjoint_left.mp hXY hvX) hwY)
        (by rw [ClusterMoveTemplate.instantiateXFace_def]; simp) (hsol.subseq_id v w).1
    · by_cases hvY : v ∈ Y
      · have hwY : w ∉ Y := fun h ↦ hvw_out (Or.inr ⟨hvY, h⟩)
        by_cases hwX : w ∈ X
        · have hvw_ne : w ≠ v := fun e ↦ Set.disjoint_left.mp hXY hwX (e ▸ hvY)
          have hact := parallelClusterSeq_act_eq_ofList_gen T X Y (Cell.mkFront v w)
            (fun s ↦ s.1.toList w) (fun s ↦ s.2.1.toList v)
            (fun s ↦ parallelSliceSeq_mkFront_unique s.1 X hXnn hv_pos hw_nn hwX
              (Or.inr ⟨rfl, hvX⟩))
            (fun s ↦ parallelSliceSeq_mkFront_unique s.2.1 Y hY hv_pos hw_nn hvY
              (Or.inl ⟨rfl, hwY⟩)) f d hd_mem
          have hv_nz : ¬ v.IsZero := fun hvz ↦ by
            have g1 := (Layer.isPos_def v).mp hv_pos
            have g0 := (Layer.isZero_def v).mp hvz; omega
          have hinst : (T.flatMap fun s : ClusterMoveStep ↦
              (s.1.toList w : FinTwistSeq p .edgeless L) ++ s.2.1.toList v ++ s.2.2.toList) =
              T.instantiate w v := by rw [ClusterMoveTemplate.instantiate_def]
          rw [hact, hinst, act_ofList_eq_permAct, permAct_apply,
            perm_inv_eq (hsol.fixes_swap w v c₀ (hX w hwX) (hY v hvY) hvw_ne hv_nz hc₀_fur
              (hc₀_eq ▸ rfl) (hc₀_eq ▸ rfl) d (hc₀_eq ▸ hd_mem))]
        · exact runId (fun _ ↦ []) (fun s ↦ s.2.1.toList v) (T.instantiateYFace v)
            (fun s ↦ parallelSliceSeq_mkFront_miss s.1 X hXnn hv_pos hw_nn hvX hwX)
            (fun s ↦ parallelSliceSeq_mkFront_unique s.2.1 Y hY hv_pos hw_nn hvY
              (Or.inl ⟨rfl, hwY⟩))
            (by rw [ClusterMoveTemplate.instantiateYFace_def]; simp) (hsol.subseq_id w v).2.1
      · by_cases hwX : w ∈ X
        · exact runId (fun s ↦ s.1.toList w) (fun _ ↦ []) (T.instantiateXFace w)
            (fun s ↦ parallelSliceSeq_mkFront_unique s.1 X hXnn hv_pos hw_nn hwX
              (Or.inr ⟨rfl, hvX⟩))
            (fun s ↦ parallelSliceSeq_mkFront_miss s.2.1 Y hY hv_pos hw_nn hvY
              (Set.disjoint_left.mp hXY hwX))
            (by rw [ClusterMoveTemplate.instantiateXFace_def]; simp) (hsol.subseq_id w v).1
        · by_cases hwY : w ∈ Y
          · exact runId (fun _ ↦ []) (fun s ↦ s.2.1.toList w) (T.instantiateYFace w)
              (fun s ↦ parallelSliceSeq_mkFront_miss s.1 X hXnn hv_pos hw_nn hvX hwX)
              (fun s ↦ parallelSliceSeq_mkFront_unique s.2.1 Y hY hv_pos hw_nn hwY
                (Or.inr ⟨rfl, hvY⟩))
              (by rw [ClusterMoveTemplate.instantiateYFace_def]; simp) (hsol.subseq_id v w).2.1
          · exact runId (fun _ ↦ []) (fun _ ↦ []) T.instantiateFaceOnly
              (fun s ↦ parallelSliceSeq_mkFront_miss s.1 X hXnn hv_pos hw_nn hvX hwX)
              (fun s ↦ parallelSliceSeq_mkFront_miss s.2.1 Y hY hv_pos hw_nn hvY hwY)
              (by rw [ClusterMoveTemplate.instantiateFaceOnly_def]; simp)
              (hsol.subseq_id v w).2.2
  · intro d hd_c
    have hX_nz : ∀ x ∈ X, ¬ x.IsZero := fun x hx hz ↦ by
      have gx := (Layer.isPos_def x).mp (hX x hx); have g0 := (Layer.isZero_def x).mp hz; omega
    by_cases hy0 : ∃ y₀ ∈ Y, y₀.IsZero
    · obtain ⟨y₀, hy₀, hy₀z⟩ := hy0
      have hact := parallelClusterSeq_act_eq_ofList_gen T X Y d (fun _ ↦ [])
        (fun s ↦ s.2.1.toList y₀)
        (fun s g' z hz ↦ parallelSliceSeq_act_of_empty_list s.1 X g' z fun x' hx' t ht ↦
          slice_fixes_center_of_not_zero hd_c (hX_nz x' hx') s.1 z hz t ht)
        (fun s g' z hz ↦ parallelSliceSeq_act_of_unique s.2.1 Y g' hy₀ d
          (fun y' hy' hne z' hz' t ht ↦
            slice_fixes_center_of_not_zero hd_c (fun hy'z ↦ hne <| by
              obtain ⟨_, rfl⟩ := (Layer.isZero_iff_exists y').mp hy'z
              obtain ⟨_, rfl⟩ := (Layer.isZero_iff_exists y₀).mp hy₀z; rfl) s.2.1 z' hz' t ht)
          z hz) f d (self_mem_clusterSet d)
      have heq : (T.flatMap fun s : ClusterMoveStep ↦
          ([] : FinTwistSeq p .edgeless L) ++ s.2.1.toList y₀ ++ s.2.2.toList) =
          T.instantiateYFace y₀ := by rw [ClusterMoveTemplate.instantiateYFace_def]; simp
      rw [hact, heq, act_ofList_eq_permAct, permAct_apply, (hsol.subseq_id y₀ y₀).2.1]; rfl
    · have hact := parallelClusterSeq_act_eq_ofList_gen T X Y d (fun _ ↦ []) (fun _ ↦ [])
        (fun s g' z hz ↦ parallelSliceSeq_act_of_empty_list s.1 X g' z fun x' hx' t ht ↦
          slice_fixes_center_of_not_zero hd_c (hX_nz x' hx') s.1 z hz t ht)
        (fun s g' z hz ↦ parallelSliceSeq_act_of_empty_list s.2.1 Y g' z fun y' hy' t ht ↦
          slice_fixes_center_of_not_zero hd_c (fun hyz ↦ hy0 ⟨y', hy', hyz⟩) s.2.1 z hz t ht)
        f d (self_mem_clusterSet d)
      have heq : (T.flatMap fun s : ClusterMoveStep ↦
          ([] : FinTwistSeq p .edgeless L) ++ [] ++ s.2.2.toList) = T.instantiateFaceOnly := by
        rw [ClusterMoveTemplate.instantiateFaceOnly_def]; simp
      rw [hact, heq, act_ofList_eq_permAct, permAct_apply]; cases p
      · exact congrArg (fun σ ↦ f (σ⁻¹ d)) (hsol.subseq_id 0 0).2.2 ▸ rfl
      · exact absurd hd_c (Cell.not_isCenter_even d)

/-! ### 4. Lemma 15 (`lemma:cluster_product_soln`), Target Generalization, and Counterexample -/

/-- **Target-relative parallelization**: given `π ∈ alternatingGroup OctaRot` matching a source
`f₀` to a target `fTarget` on every cluster `(x, y) ∈ X × Y` (`f₀ (π⁻¹ g • mkFront x y) = fTarget
(g • mkFront x y)`), there is a twist-finite basic sequence `s` of length at most
`((#X).ord + (#Y).ord + 1) * universalClusterSteps` using only face twists and slice twists in
`X ∪ Y`, transforming `f₀` to `fTarget` on every cluster intersecting `X × Y` while preserving `f₀`
outside `(X × Y) ∪ (X × X) ∪ (Y × Y)` and on the center cluster. -/
theorem lemma_cluster_product_target {p : Parity} {L : Type u} (f₀ fTarget : Config p .edgeless L)
    {X Y : Set (Layer p L)} (hX : ∀ x ∈ X, x.IsPos) (hY : ∀ y ∈ Y, y.IsNonneg)
    (hXY : Disjoint X Y) {π : Equiv.Perm OctaRot} (hπ : π ∈ alternatingGroup OctaRot)
    (hmatch : ∀ x ∈ X, ∀ y ∈ Y, ∀ g : OctaRot,
      f₀ ((π⁻¹ g) • Cell.mkFront x y) = fTarget (g • Cell.mkFront x y)) :
    ∃ s : BasicSeq p .edgeless L,
      s.IsTwistFinite ∧
      s.len ≤ ((#X).ord + (#Y).ord + 1) * (universalClusterSteps : Ordinal.{u}) ∧
      (∀ i : Set.Iio s.len, (s.moves i).slice.IsExtreme ∨
        ∃ z ∈ X ∪ Y, (s.moves i).slice = .inner z ∨ (s.moves i).slice = .inner (-z)) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ d ∈ clusterSet (Cell.mkFront x y), s.act f₀ d = fTarget d) ∧
      (∀ d : Cell p .edgeless L, ¬ d.IsCenter →
        (∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
          ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
            (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y) →
        s.act f₀ d = f₀ d) ∧
      (∀ d : Cell p .edgeless L, d.IsCenter → s.act f₀ d = f₀ d) := by
  obtain ⟨T, hT_len, hsol⟩ := exists_clusterMovePerm_of_alternating.{u} (p := p) π hπ
  have hact := parallelClusterSeq_act_of_permSol hsol hX hY hXY f₀
  refine ⟨parallelClusterSeq T X Y, isTwistFinite_parallelClusterSeq T X Y,
    (len_parallelClusterSeq_le T X Y).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT_len)
      zero_le),
    parallelClusterSeq_slices T X Y, ?_, hact.2.1, hact.2.2⟩
  intro x hx y hy d hd; obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hd
  exact (hact.1 x hx y hy g).trans (hmatch x hx y hy g)

/-- **Lemma 15** (`lemma:cluster_product_soln`, `arXiv:2502.01650v1`, Section 5, lines 549–552):
corrected with the implicit 4-per-color hypothesis `hh : h.HasFourPerColor` on the shared
cluster pattern `h`. -/
theorem lemma_cluster_product_soln {p : Parity} {L : Type u} (f : Config p .edgeless L)
    (h : ClusterPattern) (hh : h.HasFourPerColor)
    {X Y : Set (Layer p L)} (hX : ∀ x ∈ X, x.IsPos) (hY : ∀ y ∈ Y, y.IsNonneg)
    (hXY : Disjoint X Y)
    (hpat : ∀ x ∈ X, ∀ y ∈ Y, ∀ g : OctaRot, f (g • Cell.mkFront x y) = some (h g)) :
    ∃ (k : ℕ) (s : BasicSeq p .edgeless L),
      k ≤ universalClusterSteps ∧
      s.IsTwistFinite ∧
      s.len ≤ ((#X).ord + (#Y).ord + 1) * (k : Ordinal.{u}) ∧
      (∀ i : Set.Iio s.len, (s.moves i).slice.IsExtreme ∨
        ∃ z ∈ X ∪ Y, (s.moves i).slice = .inner z ∨ (s.moves i).slice = .inner (-z)) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ d ∈ clusterSet (Cell.mkFront x y), s.act f d = fSolved d) ∧
      (∀ d : Cell p .edgeless L, ¬ d.IsCenter →
        (∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
          ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
            (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y) →
        s.act f d = f d) ∧
      (∀ d : Cell p .edgeless L, d.IsCenter → s.act f d = f d) := by
  obtain ⟨π, hπ_alt, hπ⟩ := (ClusterPattern.hasFourPerColor_iff_exists_alternating h).mp hh
  obtain ⟨s, hs⟩ := lemma_cluster_product_target f fSolved hX hY hXY (Subgroup.inv_mem _ hπ_alt)
    fun x hx y hy g ↦ by
      have hfur : (Cell.mkFront (k := .edgeless) x y).InFrontUpperRight :=
        (Cell.inFrontUpperRight_def _).mpr ⟨rfl, (ExtCoord.isPos_inner x).mpr (hX x hx),
          (ExtCoord.isNonneg_inner y).mpr (hY y hy), not_isCenter_mkFront_of_isPos (hX x hx) y⟩
      rw [inv_inv, hpat x hx y hy (π g), hπ (π g), perm_inv_apply,
        fSolved_smul_of_inFrontUpperRight hfur]
  exact ⟨universalClusterSteps, s, le_rfl, hs⟩

/-- Corollary of Lemma 15 when `f` is legal and accessible and `X × Y` is nonempty (automatically
supplying `h.HasFourPerColor` via Observation 13). -/
theorem lemma_cluster_product_soln_of_accessible {p : Parity} {L : Type u}
    {f : Config p .edgeless L} (hacc : IsAccessible f) (hleg : f.IsLegal)
    (h : ClusterPattern) {X Y : Set (Layer p L)}
    (hX : ∀ x ∈ X, x.IsPos) (hY : ∀ y ∈ Y, y.IsNonneg) (hXY : Disjoint X Y)
    (hneX : X.Nonempty) (hneY : Y.Nonempty)
    (hpat : ∀ x ∈ X, ∀ y ∈ Y, ∀ g : OctaRot, f (g • Cell.mkFront x y) = some (h g)) :
    ∃ (k : ℕ) (s : BasicSeq p .edgeless L),
      k ≤ universalClusterSteps ∧
      s.IsTwistFinite ∧
      s.len ≤ ((#X).ord + (#Y).ord + 1) * (k : Ordinal.{u}) ∧
      (∀ i : Set.Iio s.len, (s.moves i).slice.IsExtreme ∨
        ∃ z ∈ X ∪ Y, (s.moves i).slice = .inner z ∨ (s.moves i).slice = .inner (-z)) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ d ∈ clusterSet (Cell.mkFront x y), s.act f d = fSolved d) ∧
      (∀ d : Cell p .edgeless L, ¬ d.IsCenter →
        (∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
          ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
            (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y) →
        s.act f d = f d) ∧
      (∀ d : Cell p .edgeless L, d.IsCenter → s.act f d = f d) := by
  obtain ⟨x₀, hx₀⟩ := hneX; obtain ⟨y₀, hy₀⟩ := hneY
  have h4 := hasFourPerColor_clusterPatternOf hacc hleg
    (not_isCenter_mkFront_of_isPos (hX x₀ hx₀) y₀)
  have heq : clusterPatternOf f (Cell.mkFront x₀ y₀) = h := funext fun g ↦ by
    have hg := hpat x₀ hx₀ y₀ hy₀ g; rw [eq_some_clusterPatternOf_of_isLegal hleg] at hg
    exact Option.some.inj hg
  exact lemma_cluster_product_soln f h (heq ▸ h4) hX hY hXY hpat

/-- Given two 4-per-color cluster patterns `h₀` and `h₁`, there exists an even permutation
`π ∈ alternatingGroup OctaRot` transporting `h₀` to `h₁` (`h₀ (π⁻¹ g) = h₁ g`). -/
theorem exists_alternating_of_hasFourPerColor_pair {h₀ h₁ : ClusterPattern}
    (hh₀ : h₀.HasFourPerColor) (hh₁ : h₁.HasFourPerColor) :
    ∃ π ∈ alternatingGroup OctaRot, ∀ g : OctaRot, h₀ (π⁻¹ g) = h₁ g := by
  obtain ⟨π₀, hπ₀, hp₀⟩ := (ClusterPattern.hasFourPerColor_iff_exists_alternating h₀).mp hh₀
  obtain ⟨π₁, hπ₁, hp₁⟩ := (ClusterPattern.hasFourPerColor_iff_exists_alternating h₁).mp hh₁
  refine ⟨π₁ * π₀⁻¹, Subgroup.mul_mem _ hπ₁ (Subgroup.inv_mem _ hπ₀), fun g ↦ ?_⟩
  rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hp₀, perm_inv_apply, ← hp₁]

/-- **Counterexample to unconstrained Lemma 15**: on the odd edgeless cube `EdgelessCube ℕ`, the
constant-`.red` legal configuration `f` has every cluster in `{.pos 1} × {.pos 2}` sharing the
pattern `fun _ => .red`, yet **no** basic sequence `s : BasicSeq .odd .edgeless ℕ` can solve
`clusterSet (Cell.mkFront (.pos 1) (.pos 2))` from `f`. -/
theorem lemma_cluster_product_soln_unconstrained_counterexample :
    ∃ (f : Config .odd .edgeless ℕ) (h : ClusterPattern) (X Y : Set (Layer .odd ℕ)),
      f.IsLegal ∧
      (∀ x ∈ X, x.IsPos) ∧ (∀ y ∈ Y, y.IsNonneg) ∧ Disjoint X Y ∧
      X.Nonempty ∧ Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ g : OctaRot, f (g • Cell.mkFront x y) = some (h g)) ∧
      ¬ ∃ s : BasicSeq .odd .edgeless ℕ,
          ∀ x ∈ X, ∀ y ∈ Y, ∀ d ∈ clusterSet (Cell.mkFront x y), s.act f d = fSolved d := by
  let f : Config .odd .edgeless ℕ := fun _ ↦ some .red
  let X : Set (Layer .odd ℕ) := {.pos 1}; let Y : Set (Layer .odd ℕ) := {.pos 2}
  refine ⟨f, fun _ ↦ .red, X, Y, (Labelling.isLegal_def f).mpr fun _ ↦ Option.some_ne_none _,
    fun x hx ↦ by simp [X] at hx; simp [hx], fun y hy ↦ by simp [Y] at hy; simp [hy],
    Set.disjoint_singleton.mpr (by decide), ⟨.pos 1, rfl⟩, ⟨.pos 2, rfl⟩,
    fun _ _ _ _ _ ↦ rfl, ?_⟩
  rintro ⟨s, hs⟩
  have hconst : ∀ (η : Ordinal.{0}) (d : Cell .odd .edgeless ℕ), s.trace f η d = some .red := by
    intro η; refine Ordinal.limitRecOn η (fun d ↦ by rw [s.trace_zero]) (fun ξ ih d ↦ ?_)
      fun l hl ih d ↦ ?_
    · by_cases hξ : ξ < s.len
      · rw [s.trace_add_one_of_lt f hξ, permAct_apply, ih]
      · rw [s.trace_add_one_of_ge f (le_of_not_gt hξ), ih]
    · rw [s.trace_limit f hl d, limitCellVal_eq_some_iff]
      exact ⟨0, hl.bot_lt, fun ξ hξ _ ↦ ih ξ hξ d⟩
  have hc := hs (.pos 1) rfl (.pos 2) rfl (Cell.mkFront (.pos 1) (.pos 2)) (self_mem_clusterSet _)
  rw [s.act_def, hconst s.len, fSolved_apply, Cell.mkFront_face, faceColor_front] at hc
  cases hc

/-! ### 5. Standard Configurations, Face-Twist Invariance, and Center Alignment -/

/-- A labelling/configuration `f` of `Cell p k L` is *face-twist invariant* if it is unchanged by
every quarter-turn face twist (`arXiv:2502.01650v1`, Section 5, line 704). -/
def Labelling.IsFaceTwistInvariant {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f : Labelling p k L X) : Prop :=
  ∀ (ax : Axis) (sg : Sign), permAct (quarterTurn ax sg.toExtCoord) f = f

theorem Labelling.isFaceTwistInvariant_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f : Labelling p k L X) :
    f.IsFaceTwistInvariant ↔
      ∀ (ax : Axis) (sg : Sign), permAct (quarterTurn ax sg.toExtCoord) f = f := Iff.rfl

/-- The solved configuration `fSolved` on the edgeless cube `Cell p .edgeless L` is invariant under
all face twists. -/
theorem isFaceTwistInvariant_fSolved {p : Parity} {L : Type u} :
    (fSolved : Config p .edgeless L).IsFaceTwistInvariant := by
  intro ax sg; funext c; rw [permAct_apply, fSolved_apply, fSolved_apply]
  have hfwd : ∀ d : Cell p .edgeless L, (quarterTurn ax sg.toExtCoord d).face = d.face := fun d ↦ by
    by_cases h : d.coord ax = sg.toExtCoord
    · rw [quarterTurn_apply_of_eq ax sg.toExtCoord h, rotCell_face]
      have hsame : d.face.axis = ax :=
        ((d.coord_edgeless_isExtreme_iff ax).mp (h ▸ ExtCoord.isExtreme_toExtCoord sg)).symm
      rcases hf : d.face with ⟨_, fsg⟩
      rw [hf] at hsame; subst hsame; exact rotFace_self_axis _ fsg
    · rw [quarterTurn_apply_of_ne ax sg.toExtCoord h]
  rw [← hfwd ((quarterTurn ax sg.toExtCoord)⁻¹ c), perm_apply_inv]

/-- A configuration `f` of the edgeless cube `Cell p .edgeless L` is *standard*
(`arXiv:2502.01650v1`, Section 5, line 701) if `f.IsLegal`, every non-center cluster has 4 of each
of the 6 colors (`HasFourPerColor`), and (when `p = .odd`) the center cluster is a global rotation
`g : OctaRot` of the solved center cluster. -/
def Labelling.IsStandard {p : Parity} {L : Type u} (f : Config p .edgeless L) : Prop :=
  f.IsLegal ∧
  (∀ c : Cell p .edgeless L, ¬ c.IsCenter → (clusterPatternOf f c).HasFourPerColor) ∧
  (∀ c : Cell p .edgeless L, c.IsCenter → ∃ g : OctaRot, ∀ d : Cell p .edgeless L,
    d.IsCenter → f d = fSolved (g • d))

theorem Labelling.isStandard_def {p : Parity} {L : Type u} (f : Config p .edgeless L) :
    f.IsStandard ↔ f.IsLegal ∧
      (∀ c : Cell p .edgeless L, ¬ c.IsCenter → (clusterPatternOf f c).HasFourPerColor) ∧
      (∀ c : Cell p .edgeless L, c.IsCenter → ∃ g : OctaRot, ∀ d : Cell p .edgeless L,
        d.IsCenter → f d = fSolved (g • d)) := Iff.rfl

/-- `fSolved` is standard at both parities. -/
theorem isStandard_fSolved {p : Parity} {L : Type u} :
    (fSolved : Config p .edgeless L).IsStandard := by
  refine ⟨isLegal_fSolved, fun c hc ↦ (ClusterPattern.hasFourPerColor_def _).mpr fun col ↦ ?_,
    fun _ _ ↦ ⟨1, fun _ _ ↦ by simp⟩⟩
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_fur⟩, _⟩ := existsUnique_inFrontUpperRight_clusterSet hc
  obtain ⟨g₀, hg₀⟩ := mem_clusterSet_iff.mp hc₀_mem
  have hbij : (Finset.univ.filter fun g : OctaRot ↦ clusterPatternOf fSolved c g = col).card =
      (Finset.univ.filter fun g : OctaRot ↦ solvedClusterPattern g = col).card :=
    Finset.card_bij (fun g _ ↦ g * g₀⁻¹)
      (fun g hg ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have heq := eq_some_clusterPatternOf_of_isLegal
          (isLegal_fSolved (p := p) (k := .edgeless) (L := L)) c g
        rw [hg, show g • c = (g * g₀⁻¹) • c₀ from by rw [← hg₀, ← mul_smul, inv_mul_cancel_right],
          fSolved_smul_of_inFrontUpperRight hc₀_fur] at heq
        exact Option.some.inj heq)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun g hg ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        refine ⟨g * g₀, ?_, mul_inv_cancel_right g g₀⟩
        have heq := eq_some_clusterPatternOf_of_isLegal
          (isLegal_fSolved (p := p) (k := .edgeless) (L := L)) c (g * g₀)
        rw [mul_smul, hg₀, fSolved_smul_of_inFrontUpperRight hc₀_fur, hg] at heq
        exact (Option.some.inj heq).symm)
  exact hbij.trans
    ((ClusterPattern.hasFourPerColor_def _).mp hasFourPerColor_solvedClusterPattern col)

private theorem rotCell_center_eq_self {L : Type u} {d : Cell .odd .edgeless L}
    (hd : d.IsCenter) {ax : Axis} (hax : d.face.axis = ax) : rotCell ax d = d := by
  apply Cell.ext_coord_edgeless; ext i; rw [rotCell_coord]
  have hz : ∀ j : Axis, j ≠ ax → d.coord j = 0 :=
    fun j hj ↦ (ExtCoord.isZero_odd_iff _).mp (hd j (hax.symm ▸ hj))
  cases ax <;> cases i <;> simp [hz]

private theorem twist_center_action {p : Parity} {L : Type u} (t : BasicTwist p .edgeless L) :
    ∃ r : OctaRot, ∀ d : Cell p .edgeless L, d.IsCenter → t.toPerm⁻¹ d = r • d := by
  cases p with
  | even => exact ⟨1, fun d hd ↦ absurd hd (Cell.not_isCenter_even d)⟩
  | odd =>
    by_cases hzero : t.slice.IsZero
    · refine ⟨(axisOctaRot t.axis)⁻¹ ^ t.power.toNat, fun d hd ↦ ?_⟩
      by_cases hax : t.axis = d.face.axis
      · have hne : d.coord t.axis ≠ t.slice := fun h ↦ by
          have hext : t.slice.IsExtreme := h ▸ hax ▸ d.coord_face_isExtreme
          obtain ⟨_, hz⟩ := (ExtCoord.isZero_iff_exists t.slice).mp hzero
          rw [hz] at hext; simp at hext
        have hfix : (axisOctaRot t.axis)⁻¹ • d = d :=
          inv_smul_eq_iff.mpr (by rw [axisOctaRot_smul_cell, rotCell_center_eq_self hd hax.symm])
        have hpow : ∀ n : ℕ, (((axisOctaRot t.axis)⁻¹) ^ n) • d = d := fun n ↦ by
          induction n with | zero => simp | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
        rw [← BasicTwist.toPerm_inv, t.inv.toPerm_apply_of_ne (by simpa using hne), hpow]
      · have hcoord : d.coord t.axis = t.slice := ExtCoord.eq_of_isZero (hd t.axis hax) hzero
        have hinv_eq : t.toPerm⁻¹ d = (((rotCell t.axis)⁻¹) ^ t.power.toNat) d := by
          rw [← BasicTwist.toPerm_inv, BasicTwist.inv_def,
            BasicTwist.toPerm_apply_of_eq _ (by simpa using hcoord)]
          change ((rotCell t.axis) ^ t.power.inv.toNat) d = _
          have h4 : (rotCell t.axis : Equiv.Perm (Cell .odd .edgeless L)) ^ 4 = 1 :=
            rotCell_pow_four t.axis
          cases t.power <;> simp only [TwistPower.inv_one, TwistPower.inv_two, TwistPower.inv_three,
            TwistPower.toNat_one, TwistPower.toNat_two, TwistPower.toNat_three] <;>
            (rw [← mul_one (((rotCell t.axis)⁻¹) ^ _), ← h4]; group)
        have hpow : ∀ (n : ℕ) (c : Cell .odd .edgeless L),
            (((rotCell t.axis)⁻¹) ^ n) c = (((axisOctaRot t.axis)⁻¹) ^ n) • c := fun n ↦ by
          induction n with
          | zero => intro c; simp
          | succ n ih =>
            intro c; rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, mul_smul, ih]
            congr 1; apply perm_inv_eq; rw [← axisOctaRot_smul_cell, smul_inv_smul]
        rw [hinv_eq, hpow]
    · refine ⟨1, fun d hd ↦ ?_⟩; rw [one_smul]; apply perm_inv_eq; symm
      by_cases hcoord : d.coord t.axis = t.slice
      · have hax : d.face.axis = t.axis :=
          ((d.coord_edgeless_isExtreme_iff t.axis).mp (by
            by_contra hnot
            exact hzero (hcoord ▸ hd t.axis fun e ↦
              hnot (by rw [e, d.coord_face]; exact ExtCoord.isExtreme_toExtCoord _)))).symm
        have hfix := rotCell_center_eq_self hd hax
        have hpow : ∀ n : ℕ, ((rotCell t.axis) ^ n) d = d := fun n ↦ by
          induction n with
          | zero => simp | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        rw [BasicTwist.toPerm_apply_of_eq t hcoord, hpow]
      · exact (t.toPerm_apply_of_ne hcoord).symm

private theorem trace_limit_center {p : Parity} {L : Type u} (s : BasicSeq p .edgeless L)
    (f₀ : Config p .edgeless L) {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (hstab : ∀ d : Cell p .edgeless L, ∃ α < l, ∀ ξ < l, α ≤ ξ → s.trace f₀ ξ d = s.trace f₀ l d)
    (ih : ∀ η < l, ∃ g : OctaRot, ∀ d : Cell p .edgeless L, d.IsCenter →
      s.trace f₀ η d = fSolved (g • d))
    (c : Cell p .edgeless L) (hc : c.IsCenter) :
    ∃ g : OctaRot, ∀ d : Cell p .edgeless L, d.IsCenter → s.trace f₀ l d = fSolved (g • d) := by
  cases p with
  | even => exact absurd hc (Cell.not_isCenter_even c)
  | odd =>
    let αOf : Face → Ordinal.{u} := fun fc ↦ (hstab (Cell.centerOfFace fc)).choose
    have hsup : (Finset.univ : Finset Face).sup αOf < l :=
      (Finset.sup_lt_iff hl.pos).mpr fun fc _ ↦ (hstab (Cell.centerOfFace fc)).choose_spec.1
    obtain ⟨g, hg⟩ := ih ((Finset.univ : Finset Face).sup αOf) hsup
    refine ⟨g, fun d hd ↦ ?_⟩
    have hd_eq : d = Cell.centerOfFace d.face := Cell.eq_centerOfFace_of_isCenter hd
    have h1 := (hstab (Cell.centerOfFace d.face)).choose_spec.2 _ hsup
      (Finset.le_sup (f := αOf) (Finset.mem_univ d.face))
    rw [hd_eq]; exact h1.symm.trans (hg _ (Cell.isCenter_centerOfFace d.face))

private theorem trace_isLegal_and_cluster_inv {p : Parity} {L : Type u}
    (s : BasicSeq p .edgeless L) {f₀ : Config p .edgeless L} (hf₀ : f₀.IsStandard)
    (hs : s.IsConvergentOver f₀) (η : Ordinal.{u}) (hη : η ≤ s.len) :
    (s.trace f₀ η).IsLegal ∧
    (∀ c : Cell p .edgeless L, ¬ c.IsCenter →
      (clusterPatternOf (s.trace f₀ η) c).HasFourPerColor) ∧
    (∀ c : Cell p .edgeless L, c.IsCenter → ∃ g : OctaRot, ∀ d : Cell p .edgeless L,
      d.IsCenter → s.trace f₀ η d = fSolved (g • d)) := by
  refine Ordinal.limitRecOn η ?_ (fun ξ ih hξ1 ↦ ?_) (fun l hl ih hl_le ↦ ?_) hη
  · intro _; rw [s.trace_zero]; exact (Labelling.isStandard_def f₀).mp hf₀
  · have hξ : ξ < s.len := (Order.lt_succ ξ).trans_le (Order.succ_eq_add_one ξ ▸ hξ1)
    obtain ⟨hleg, h4, hcent⟩ := ih hξ.le
    set t := s.moves ⟨ξ, hξ⟩
    have hstep : s.trace f₀ (ξ + 1) = permAct t.toPerm (s.trace f₀ ξ) :=
      s.trace_add_one_of_lt f₀ hξ
    have hleg' : (s.trace f₀ (ξ + 1)).IsLegal := by rw [hstep, isLegal_permAct_iff]; exact hleg
    refine ⟨hleg', fun c hc ↦ (ClusterPattern.hasFourPerColor_def _).mpr fun col ↦ ?_,
      fun c hc ↦ ?_⟩
    · let φ : OctaRot → OctaRot := fun g ↦ (octaRotEquivClusterSet hc).symm
        ⟨t.toPerm⁻¹ (g • c), (clusterSet_smul g c) ▸ (t.toPerm_inv ▸ t.inv.toPerm_mem_clusterSet _)⟩
      have hφ : ∀ g : OctaRot, φ g • c = t.toPerm⁻¹ (g • c) := fun g ↦
        congrArg Subtype.val ((octaRotEquivClusterSet hc).apply_symm_apply _)
      have hbij : (Finset.univ.filter fun g : OctaRot ↦
            clusterPatternOf (s.trace f₀ (ξ + 1)) c g = col).card =
          (Finset.univ.filter fun g : OctaRot ↦
            clusterPatternOf (s.trace f₀ ξ) c g = col).card :=
        Finset.card_bij (fun g _ ↦ φ g)
          (fun g hg ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            have he1 := eq_some_clusterPatternOf_of_isLegal hleg' c g
            rw [hg, hstep, permAct_apply, ← hφ g,
              eq_some_clusterPatternOf_of_isLegal hleg c (φ g)] at he1
            exact Option.some.inj he1)
          (fun g₁ _ g₂ _ h ↦ OctaRot.smul_left_cancel_of_not_isCenter hc
            (t.toPerm⁻¹.injective (by simpa [hφ] using congrArg (fun x : OctaRot ↦ x • c) h)))
          (fun g hg ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            let g' : OctaRot := (octaRotEquivClusterSet hc).symm
              ⟨t.toPerm (g • c), (clusterSet_smul g c) ▸ t.toPerm_mem_clusterSet (g • c)⟩
            have hg' : g' • c = t.toPerm (g • c) :=
              congrArg Subtype.val ((octaRotEquivClusterSet hc).apply_symm_apply _)
            refine ⟨g', ?_, OctaRot.smul_left_cancel_of_not_isCenter hc (by
              rw [hφ, hg', perm_inv_apply])⟩
            have he0 := eq_some_clusterPatternOf_of_isLegal hleg c g
            have he1 := eq_some_clusterPatternOf_of_isLegal hleg' c g'
            rw [hg] at he0
            rw [hstep, permAct_apply, hg', perm_inv_apply, he0] at he1
            rw [hstep]; exact (Option.some.inj he1).symm)
      exact hbij.trans ((ClusterPattern.hasFourPerColor_def _).mp (h4 c hc) col)
    · obtain ⟨g, hg⟩ := hcent c hc; obtain ⟨r, hr⟩ := twist_center_action t
      refine ⟨g * r, fun d hd ↦ ?_⟩
      rw [hstep, permAct_apply, hr d hd, mul_smul]
      exact hg (r • d) ((OctaRot.isCenter_smul_iff r d).mpr hd)
  · have hleg_l : (s.trace f₀ l).IsLegal := hs.trace_isLegal hl_le
    have hstab : ∀ d : Cell p .edgeless L, ∃ α < l, ∀ ξ < l, α ≤ ξ →
        s.trace f₀ ξ d = s.trace f₀ l d := fun d ↦ by
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def _).mp hleg_l d)
      have hx' : limitCellVal l (fun ξ _ ↦ s.trace f₀ ξ d) = some x :=
        (s.trace_limit f₀ hl d).symm.trans hx
      rw [limitCellVal_eq_some_iff] at hx'
      obtain ⟨α, hα, hs⟩ := hx'; exact ⟨α, hα, fun ξ hξ hαξ ↦ (hs ξ hξ hαξ).trans hx.symm⟩
    refine ⟨hleg_l, fun c hc ↦ (ClusterPattern.hasFourPerColor_def _).mpr fun col ↦ ?_,
      fun c hc ↦ trace_limit_center s f₀ hl hstab
        (fun ξ hξ ↦ (ih ξ hξ (hξ.le.trans hl_le)).2.2 c hc) c hc⟩
    let αOf : OctaRot → Ordinal.{u} := fun g ↦ (hstab (g • c)).choose
    have hsup : (Finset.univ : Finset OctaRot).sup αOf < l :=
      (Finset.sup_lt_iff hl.pos).mpr fun g _ ↦ (hstab (g • c)).choose_spec.1
    have heq_pat : clusterPatternOf (s.trace f₀ l) c =
        clusterPatternOf (s.trace f₀ ((Finset.univ : Finset OctaRot).sup αOf)) c :=
      funext fun g ↦ by
        have h1 := (hstab (g • c)).choose_spec.2 _ hsup
          (Finset.le_sup (f := αOf) (Finset.mem_univ g))
        have hl1 := eq_some_clusterPatternOf_of_isLegal hleg_l c g
        have hl2 := eq_some_clusterPatternOf_of_isLegal (ih _ hsup (hsup.le.trans hl_le)).1 c g
        exact Option.some.inj (hl1.symm.trans (h1.symm.trans hl2))
    rw [heq_pat]
    exact (ClusterPattern.hasFourPerColor_def _).mp ((ih _ hsup (hsup.le.trans hl_le)).2.1 c hc) col

/-- **Preservation of `IsStandard`** (`arXiv:2502.01650v1`, lines 709, 760): if `f₀` is standard
and `s` converges over `f₀`, then `s.act f₀` is standard. -/
theorem Labelling.IsStandard.preserved_of_isConvergentOver {p : Parity} {L : Type u}
    {f₀ : Config p .edgeless L} (hf₀ : f₀.IsStandard) {s : BasicSeq p .edgeless L}
    (hs : s.IsConvergentOver f₀) : (s.act f₀).IsStandard := by
  rw [BasicSeq.act_def]; exact trace_isLegal_and_cluster_inv s hf₀ hs s.len le_rfl

/-- Every legal accessible configuration of `Cell p .edgeless L` is standard (`Le[fSolved] ⊆ S`). -/
theorem IsAccessible.isStandard {p : Parity} {L : Type u} {f : Config p .edgeless L}
    (hacc : IsAccessible f) (hleg : f.IsLegal) : f.IsStandard := by
  rw [isAccessible_def, isAccessibleFrom_def] at hacc; obtain ⟨s, rfl⟩ := hacc
  exact Labelling.IsStandard.preserved_of_isConvergentOver isStandard_fSolved
    ((s.isConvergentOver_def fSolved).mpr hleg)

private theorem exists_word_octaRot (g : OctaRot) :
    ∃ l : List Axis, (l.map axisOctaRot).prod = g := by
  have hinv_ax : ∀ i : Axis, (axisOctaRot i)⁻¹ = axisOctaRot i * axisOctaRot i * axisOctaRot i :=
    by decide
  have hinv_list : ∀ l : List Axis,
      ∃ l' : List Axis, (l'.map axisOctaRot).prod = ((l.map axisOctaRot).prod)⁻¹ := by
    intro l; induction l with
    | nil => exact ⟨[], by simp⟩
    | cons i is ih =>
      obtain ⟨is', his'⟩ := ih; exact ⟨is' ++ [i, i, i], by simp [his', hinv_ax, mul_assoc]⟩
  have hg : g ∈ Subgroup.closure (Set.range axisOctaRot) :=
    subgroup_closure_axisOctaRot.symm ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (fun _ ⟨i, hi⟩ ↦ ⟨[i], by simp [hi]⟩) ⟨[], rfl⟩
    (fun _ _ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ ↦ ⟨l₁ ++ l₂, by simp [h₁, h₂]⟩) ?_ hg
  rintro _ _ ⟨l, rfl⟩; exact hinv_list l

/-- **Finite center alignment** (`arXiv:2502.01650v1`, line 592): for any standard configuration
`f₀` of `Cell p .edgeless L`, there is a finite twist sequence `l` using only central slice twists
(at layer `0`) whose action aligns the center cluster with `fSolved` (on `.even`, `l = []`
vacuously). -/
theorem exists_finSeq_align_center {p : Parity} {L : Type u} {f₀ : Config p .edgeless L}
    (hf₀ : f₀.IsStandard) :
    ∃ l : FinTwistSeq p .edgeless L,
      (∀ t ∈ l, t.slice.IsZero) ∧
      ∀ d : Cell p .edgeless L, d.IsCenter → (BasicSeq.ofList l).act f₀ d = fSolved d := by
  cases p with
  | even => exact ⟨[], fun _ h ↦ by simp at h, fun d hd ↦ absurd hd (Cell.not_isCenter_even d)⟩
  | odd =>
    obtain ⟨g, hg⟩ := hf₀.2.2 (Cell.centerOfFace Face.front) (Cell.isCenter_centerOfFace Face.front)
    obtain ⟨w, hw⟩ := exists_word_octaRot g
    let l : FinTwistSeq .odd .edgeless L := w.reverse.map fun ax ↦ ⟨ax, .inner 0, .one⟩
    have hact_center : ∀ (u : List Axis) (d : Cell .odd .edgeless L), d.IsCenter →
        finSeqPerm (u.reverse.map fun ax ↦ (⟨ax, .inner (0 : Layer .odd L), .one⟩ :
          BasicTwist .odd .edgeless L)) d = (u.map axisOctaRot).prod • d := by
      intro u; induction u with
      | nil => intro d _; simp
      | cons ax us ih =>
        intro d hd
        rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, finSeqPerm_append,
          finSeqPerm_cons, finSeqPerm_nil, one_mul, Equiv.Perm.mul_apply, List.map_cons,
          List.prod_cons, mul_smul, ih d hd]
        set d' := (us.map axisOctaRot).prod • d
        have hd' : d'.IsCenter := (OctaRot.isCenter_smul_iff _ _).mpr hd
        rw [BasicTwist.toPerm_def, TwistPower.toNat_one, pow_one, axisOctaRot_smul_cell]
        by_cases hcoord : d'.coord ax = .inner 0
        · exact quarterTurn_apply_of_eq ax (.inner 0) hcoord
        · rw [quarterTurn_apply_of_ne ax (.inner 0) hcoord]
          have hax_eq : ax = d'.face.axis := by
            by_contra hne; exact hcoord ((ExtCoord.isZero_odd_iff _).mp (hd' ax hne))
          exact (rotCell_center_eq_self hd' hax_eq.symm).symm
    refine ⟨l, fun t ht ↦ ?_, fun d hd ↦ ?_⟩
    · obtain ⟨ax, _, rfl⟩ := List.mem_map.mp ht; exact ExtCoord.isZero_zero_odd
    · rw [act_ofList_eq_permAct, permAct_apply]
      have hfwd : finSeqPerm l (g⁻¹ • d) = d := by
        dsimp only [l]; rw [hact_center w (g⁻¹ • d) ((OctaRot.isCenter_smul_iff g⁻¹ d).mpr hd),
          hw, smul_inv_smul]
      rw [perm_inv_eq hfwd, hg (g⁻¹ • d) ((OctaRot.isCenter_smul_iff g⁻¹ d).mpr hd), smul_inv_smul]

end Papers.arxiv_2502_01650
