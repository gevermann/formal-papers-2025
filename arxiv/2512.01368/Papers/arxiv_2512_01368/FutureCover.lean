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

public import Papers.arxiv_2512_01368.Regularity

/-!
# The Future Cover `(\mathbb{K}(Y), L_{\mathbb{K}(Y)})` (§2.3)

Formalization of §2.3 (through Lemma 2.13 / `\label{02-09-25dx}`) of Klaus Thomsen,
*On the future cover of a sofic shift* (`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* `FutureCoverVertex`, `FutureCoverEdge`, `futureCoverGraph` (`\mathbb{K}(Y)`),
  `finite_futureCoverVertex`, and `finite_futureCoverEdge`.
* `alphaMap` (`\alpha_Y`), `futureCoverLabelMap` (`L_{\mathbb{K}(Y)}`), and
  `lemma_04_09_25f` (`L_{\mathbb{K}(Y)}(X_{\mathbb{K}(Y)}) = Y`).
* `lemma_02_10_24fx` (`f_{\mathbb{K}(Y)}(F(y)) = F(y)` and follower-separatedness),
  `lemma_04_09_25h` (regularity of `\mathbb{K}(Y)`), `lemma_11_09_25g`, and `lemma_12_09_25j`.
* `lemma_11_09_25ix`, `cor_12_09_25`, `dense_regularRays_futureCoverGraph`,
  `IsRegularGraph.isEssential`, and `lemma_02_09_25dx`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v w

/-! ### 1. Future cover graph `\mathbb{K}(Y)` -/

section FutureCoverDef

/-- Vertex type `V_{\mathbb{K}(Y)} = {F(y) | y ∈ Y}` of the future cover of `Y`. -/
abbrev FutureCoverVertex {A : Type u} (Y : Set (ℤ → A)) : Type u :=
  {D : Set (ℕ → A) // ∃ y ∈ Y, rayFollowerSet Y y = D}
theorem FutureCoverVertex.nonempty_coe {A : Type u} {Y : Set (ℤ → A)} (v : FutureCoverVertex Y) :
    v.1.Nonempty :=
  let ⟨_, hy, h⟩ := v.2; h ▸ rayFollowerSet_nonempty hy

/-- Directed edge `F(y) --a--> F(z)` in `\mathbb{K}(Y)`, where `F(z) = a⁻¹ F(y)`. -/
@[ext] structure FutureCoverEdge {A : Type u} (Y : Set (ℤ → A)) : Type u where
  /-- Source ray-follower vertex. -/
  src : FutureCoverVertex Y
  /-- Edge label in the alphabet `A`. -/
  label : A
  /-- Target ray-follower vertex. -/
  tgt : FutureCoverVertex Y
  /-- Target equals the single-letter left quotient of `src` by `label`. -/
  tgt_eq : tgt.1 = seqLeftQuotient label src.1

instance instTopologicalSpaceFutureCoverEdge {A : Type u} (Y : Set (ℤ → A)) :
    TopologicalSpace (FutureCoverEdge Y) := ⊥
instance instDiscreteTopologyFutureCoverEdge {A : Type u} (Y : Set (ℤ → A)) :
    DiscreteTopology (FutureCoverEdge Y) := ⟨rfl⟩
instance instFiniteFutureCoverEdge {A : Type u} (Y : Set (ℤ → A)) [Finite A]
    [Finite (FutureCoverVertex Y)] : Finite (FutureCoverEdge Y) :=
  Finite.of_injective (fun e : FutureCoverEdge Y ↦ (e.src, e.label)) fun e₁ e₂ h ↦ by
    obtain ⟨hs, hl⟩ := Prod.mk.inj h
    exact FutureCoverEdge.ext hs hl (Subtype.ext (e₁.tgt_eq.trans
      (by rw [hl, hs, ← e₂.tgt_eq])))

/-- **The future cover** `(\mathbb{K}(Y), L_{\mathbb{K}(Y)})` of `Y`. -/
def futureCoverGraph {A : Type u} (Y : Set (ℤ → A)) :
    LabeledGraph (FutureCoverVertex Y) (FutureCoverEdge Y) A where
  src := FutureCoverEdge.src; tgt := FutureCoverEdge.tgt; label := FutureCoverEdge.label

theorem futureCoverGraph_def {A : Type u} (Y : Set (ℤ → A)) : futureCoverGraph Y =
    ⟨FutureCoverEdge.src, FutureCoverEdge.tgt, FutureCoverEdge.label⟩ := by rfl
@[simp, grind =] theorem futureCoverGraph_src {A : Type u} (Y : Set (ℤ → A))
    (e : FutureCoverEdge Y) : (futureCoverGraph Y).src e = e.src := by rfl
@[simp, grind =] theorem futureCoverGraph_tgt {A : Type u} (Y : Set (ℤ → A))
    (e : FutureCoverEdge Y) : (futureCoverGraph Y).tgt e = e.tgt := by rfl
@[simp, grind =] theorem futureCoverGraph_label {A : Type u} (Y : Set (ℤ → A))
    (e : FutureCoverEdge Y) : (futureCoverGraph Y).label e = e.label := by rfl

/-- `(futureCoverGraph Y)` is always right-resolving. -/
theorem futureCoverGraph_isRightResolving {A : Type u} (Y : Set (ℤ → A)) :
    (futureCoverGraph Y).IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦ by
    change e₁.src = e₂.src at hs; change e₁.label = e₂.label at hl
    exact FutureCoverEdge.ext hs hl (Subtype.ext (e₁.tgt_eq.trans (by rw [hs, hl, ← e₂.tgt_eq])))

/-- `(futureCoverGraph Y)` has no sinks when `Y` is shift-invariant. -/
theorem futureCoverGraph_hasNoSinks {A : Type u} {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) : (futureCoverGraph Y).HasNoSinks := by
  rw [LabeledGraph.hasNoSinks_iff]; rintro ⟨D, y, hy, rfl⟩
  refine ⟨⟨⟨_, y, hy, rfl⟩, y 0, ⟨_, shift 1 y, hinv 1 hy, rfl⟩,
    rayFollowerSet_shift_succ hinv y⟩, rfl⟩

/-- `(futureCoverGraph Y)` has no sources when `Y` is shift-invariant. -/
theorem futureCoverGraph_hasNoSources {A : Type u} {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) : (futureCoverGraph Y).HasNoSources := by
  rw [LabeledGraph.hasNoSources_iff]; rintro ⟨D, y, hy, rfl⟩
  have hsh : shift 1 (shift (-1) y) = y := by rw [← shift_add]; simp
  refine ⟨⟨⟨_, shift (-1) y, hinv (-1) hy, rfl⟩, (shift (-1) y) 0, ⟨_, y, hy, rfl⟩,
    by rw [← rayFollowerSet_shift_succ hinv, hsh]⟩, rfl⟩

/-- `(futureCoverGraph Y)` is essential when `Y` is shift-invariant. -/
theorem futureCoverGraph_isEssential {A : Type u} {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) : (futureCoverGraph Y).IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨futureCoverGraph_hasNoSinks hinv, futureCoverGraph_hasNoSources hinv⟩

/-- For any sofic shift `Y`, `FutureCoverVertex Y` is finite
(via stabilization Lemma `27e-09-25`). -/
theorem finite_futureCoverVertex {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    Finite (FutureCoverVertex (Y : Set (ℤ → A))) := by
  have _ : Finite (FollowerSetVertex (Y : Set (ℤ → A))) := hY.finite_followerSetVertex
  let g : FutureCoverVertex (Y : Set (ℤ → A)) → FollowerSetVertex (Y : Set (ℤ → A)) := fun v ↦
    let y := Classical.choose v.2; have hy := (Classical.choose_spec v.2).1
    let N := Classical.choose (lemma_27e_09_25 hY hy)
    have hN := Classical.choose_spec (lemma_27e_09_25 hY hy)
    let w := List.ofFn fun i : Fin N ↦ y (-(N : ℤ) + (i.1 : ℤ))
    ⟨twoSidedWordFollowerSet (Y : Set (ℤ → A)) w, w,
      mem_biLanguage_iff.mpr ⟨shift (-(N : ℤ)) y, Y.mapsTo _ hy,
        List.ext_getElem (by simp [w]) fun i hi _ ↦ by simp [w, shift_apply]⟩,
      by simp [w]; omega, rfl⟩
  refine Finite.of_injective g fun v₁ v₂ h ↦ Subtype.ext ?_
  have hg : ∀ v : FutureCoverVertex (Y : Set (ℤ → A)), (g v).1 = v.1 := fun v ↦
    (Classical.choose_spec (lemma_27e_09_25 hY (Classical.choose_spec v.2).1)).2 _ le_rfl |>.trans
      (Classical.choose_spec v.2).2
  rw [← hg v₁, ← hg v₂, h]

theorem finite_futureCoverEdge {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    Finite (FutureCoverEdge (Y : Set (ℤ → A))) :=
  let _ := finite_futureCoverVertex hY; inferInstance

end FutureCoverDef

/-! ### 2. Canonical section `\alpha_Y`, label map `L_{\mathbb{K}(Y)}`, and §2.3 lemmas -/

section AlphaAndLabelMap

variable {A : Type u} [TopologicalSpace A]

private theorem subshift_hinv (Y : Subshift A ℤ) :
    ∀ k : ℤ, MapsTo (shift k) (Y : Set (ℤ → A)) (Y : Set (ℤ → A)) :=
  fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k (SetLike.mem_coe.mp hx))

/-- The canonical right-inverse `\alpha_Y : Y → X_{\mathbb{K}(Y)}` sending `y` to the sequence
of edges `F(\sigma^i y) --y_i--> F(\sigma^{i+1} y)`. -/
def alphaMap (Y : Subshift A ℤ) (y : Y) :
    (futureCoverGraph (Y : Set (ℤ → A))).edgeShift :=
  ⟨fun i ↦
    ⟨⟨rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift i y).1,
        _, (Y.restrictShift i y).2, rfl⟩,
      y.1 i,
      ⟨rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift (i + 1) y).1,
        _, (Y.restrictShift (i + 1) y).2, rfl⟩,
      by simpa [Subshift.coe_restrictShift] using
        rayFollowerSet_shift_int_succ (subshift_hinv Y) y.1 i⟩,
    LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl⟩

theorem alphaMap_def (Y : Subshift A ℤ) (y : Y) (i : ℤ) :
    ((futureCoverGraph (Y : Set (ℤ → A))).src ((alphaMap Y y).1 i)).1 =
        rayFollowerSet (Y : Set (ℤ → A)) (shift i y.1) ∧
      (futureCoverGraph (Y : Set (ℤ → A))).label ((alphaMap Y y).1 i) = y.1 i := ⟨rfl, rfl⟩

@[simp, grind =] theorem coe_alphaMap_src (Y : Subshift A ℤ) (y : Y) (i : ℤ) :
    ((alphaMap Y y).1 i).src.1 =
      rayFollowerSet (Y : Set (ℤ → A)) (shift i y.1) := by rfl
@[simp, grind =] theorem coe_alphaMap_tgt (Y : Subshift A ℤ) (y : Y) (i : ℤ) :
    ((alphaMap Y y).1 i).tgt.1 =
      rayFollowerSet (Y : Set (ℤ → A)) (shift (i + 1) y.1) := by rfl
@[simp, grind =] theorem coe_alphaMap_label (Y : Subshift A ℤ) (y : Y) (i : ℤ) :
    ((alphaMap Y y).1 i).label = y.1 i := by rfl

theorem alphaMap_restrictShift (Y : Subshift A ℤ) (k : ℤ) (y : Y) :
    alphaMap Y (Y.restrictShift k y) =
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.restrictShift k (alphaMap Y y) :=
  Subtype.ext <| funext fun i ↦ FutureCoverEdge.ext
    (Subtype.ext (by simp [Subshift.coe_restrictShift, shift_add]))
    (by simp [Subshift.coe_restrictShift, shift_apply])
    (Subtype.ext (by simp [Subshift.coe_restrictShift, shift_add, add_assoc]))

theorem oneBlockCode_alphaMap (Y : Subshift A ℤ) (y : Y) :
    oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label (alphaMap Y y).1 = y.1 :=
  funext fun i ↦ by rw [oneBlockCode_apply, futureCoverGraph_label, coe_alphaMap_label]

theorem injective_alphaMap (Y : Subshift A ℤ) : Injective (alphaMap Y) := fun y₁ y₂ h ↦
  Subtype.ext <| (oneBlockCode_alphaMap Y y₁).symm.trans <|
    (congrArg (fun x ↦ oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x.1) h).trans
      (oneBlockCode_alphaMap Y y₂)

omit [TopologicalSpace A] in
private theorem exists_word_mem_rayFollowerSet {Y : Set (ℤ → A)} (D : FutureCoverVertex Y)
    {n : ℕ} {w : Fin n → A}
    (hw : ∃ (γ : ℕ → FutureCoverEdge Y),
      (∀ k : ℕ, (futureCoverGraph Y).tgt (γ k) = (futureCoverGraph Y).src (γ (k + 1))) ∧
      (futureCoverGraph Y).src (γ 0) = D ∧
      ∀ k : Fin n, (futureCoverGraph Y).label (γ k.1) = w k) :
    ∃ r ∈ D.1, ∀ k : Fin n, r k.1 = w k := by
  induction n generalizing D with
  | zero => obtain ⟨r, hr⟩ := D.nonempty_coe; exact ⟨r, hr, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨γ, hγ, hsrc, hlbl⟩ := hw
    obtain ⟨r', hr', hrm⟩ := ih ((futureCoverGraph Y).tgt (γ 0))
      ⟨fun k ↦ γ (k + 1), fun k ↦ hγ (k + 1), (hγ 0).symm, fun k ↦ hlbl k.succ⟩
    have hr'q : r' ∈ seqLeftQuotient (γ 0).label D.1 := by
      rw [← hsrc]; change r' ∈ seqLeftQuotient (γ 0).label (γ 0).src.1
      rw [← (γ 0).tgt_eq]; exact hr'
    rw [mem_seqLeftQuotient_iff] at hr'q
    refine ⟨PiNat.prependWord [(γ 0).label] r', hr'q, fun k ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp only [Fin.val_zero, PiNat.prependWord_apply_of_lt (by simp : 0 < [(γ 0).label].length),
        List.getElem_singleton]
      exact hlbl 0
    · have hk := PiNat.prependWord_apply_length_add [(γ 0).label] r' j.1
      rw [List.length_singleton, Nat.add_comm] at hk
      simpa [hk] using hrm j

variable [DiscreteTopology A] [Finite A]

/-- Vertex follower sets in `\mathbb{K}(Y)` coincide with the vertices themselves
(Equation `\eqref{11-09-25h}` and Lemma `\label{02-10-24fx}`). -/
theorem lemma_02_10_24fx (Y : Subshift A ℤ) :
    (∀ v : FutureCoverVertex (Y : Set (ℤ → A)),
      (futureCoverGraph (Y : Set (ℤ → A))).vertexFollowerSet v = v.1) ∧
    (futureCoverGraph (Y : Set (ℤ → A))).IsFollowerSeparated := by
  have hvfs : ∀ v : FutureCoverVertex (Y : Set (ℤ → A)),
      (futureCoverGraph (Y : Set (ℤ → A))).vertexFollowerSet v = v.1 := by
    rintro ⟨D, y, hy, rfl⟩; refine Subset.antisymm ?_ ?_
    · intro w hw
      obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
      have hsub : ∀ n : ℕ, ∃ z ∈ (Y : Set (ℤ → A)),
          (∀ i ≤ (-1 : ℤ), z i = y i) ∧ ∀ k < n, z (k : ℤ) = w k := fun n ↦ by
        obtain ⟨r, hr, hrm⟩ := exists_word_mem_rayFollowerSet ⟨_, y, hy, rfl⟩
          (n := n) (w := fun k : Fin n ↦ w k.1)
          ⟨γ, fun k ↦ LabeledGraph.mem_oneSidedShift_iff.mp hγ k, hsrc, fun k ↦ by
            simpa [oneBlockCode_apply] using congrFun hlbl k.1⟩
        obtain ⟨z, hz, hzn, hzp⟩ := mem_rayFollowerSet_iff.mp hr
        exact ⟨z, hz, hzn, fun k hk ↦ (hzp k).trans (hrm ⟨k, hk⟩)⟩
      let S : ℕ → Set (ℤ → A) := fun n ↦ (Y : Set (ℤ → A)) ∩
        (⋂ i : {i : ℤ // i ≤ -1}, (fun z : ℤ → A ↦ z i.1) ⁻¹' {y i.1}) ∩
        (⋂ k : Fin n, (fun z : ℤ → A ↦ z (k.1 : ℤ)) ⁻¹' {w k.1})
      have hS_cl (n : ℕ) : IsClosed (S n) :=
        (Y.isClosed.inter (isClosed_iInter fun _ ↦
          (isClosed_discrete _).preimage (continuous_apply _))).inter
        (isClosed_iInter fun _ ↦ (isClosed_discrete _).preimage (continuous_apply _))
      have _ : CompactSpace A := Finite.compactSpace
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
        (fun n _ ⟨⟨hz, hn⟩, hp⟩ ↦ ⟨⟨hz, hn⟩, mem_iInter.mpr fun k ↦
          mem_iInter.mp hp ⟨k.1, Nat.lt_succ_of_lt k.2⟩⟩)
        (fun n ↦ let ⟨z, hz, hn, hp⟩ := hsub n; ⟨z, ⟨hz, mem_iInter.mpr fun i ↦ hn i.1 i.2⟩,
          mem_iInter.mpr fun k ↦ hp k.1 k.2⟩)
        (isCompact_univ.of_isClosed_subset (hS_cl 0) (subset_univ _)) hS_cl
      exact mem_rayFollowerSet_iff.mpr ⟨z, (mem_iInter.mp hz 0).1.1,
        fun i hi ↦ mem_iInter.mp (mem_iInter.mp hz 0).1.2 ⟨i, hi⟩,
        fun k ↦ mem_iInter.mp (mem_iInter.mp hz (k + 1)).2 ⟨k, Nat.lt_succ_self k⟩⟩
    · intro w hw; obtain ⟨z, hz, hzn, hzp⟩ := mem_rayFollowerSet_iff.mp hw
      refine LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun n ↦ (alphaMap Y ⟨z, hz⟩).1 (n : ℤ),
          LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦
            by simpa [Nat.cast_add, Nat.cast_one] using
              LabeledGraph.mem_edgeShift_iff.mp (alphaMap Y ⟨z, hz⟩).2 (n : ℤ),
          Subtype.ext (by
            change rayFollowerSet (Y : Set (ℤ → A)) (Y.restrictShift 0 ⟨z, hz⟩).1 = _
            simpa [Subshift.coe_restrictShift] using rayFollowerSet_eq_of_eq_on_neg hzn),
          funext fun n ↦ by simpa [oneBlockCode_apply] using hzp n⟩
  exact ⟨hvfs, LabeledGraph.isFollowerSeparated_iff.mpr fun u v huv ↦
    Subtype.ext ((hvfs u).symm.trans (huv.trans (hvfs v)))⟩

omit [DiscreteTopology A] in
theorem mem_presentedShift_futureCoverGraph (Y : Subshift A ℤ)
    {x : ℤ → FutureCoverEdge (Y : Set (ℤ → A))}
    (hx : x ∈ (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x ∈ Y := by
  have _ : CompactSpace (ℤ → A) := inferInstance
  have hcl : closure (Y : Set (ℤ → A)) = (Y : Set (ℤ → A)) := Y.isClosed.closure_eq
  suffices h : oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x ∈
      closure (Y : Set (ℤ → A)) from SetLike.mem_coe.mp (hcl.le h)
  rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨U', hU'_sub, hU'_open, hyU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hU'_open _ hyU'
  let N : ℕ := I.sup Int.natAbs; let L : ℕ := 2 * N + 1
  obtain ⟨y₀, hy₀, hFy₀⟩ := ((futureCoverGraph (Y : Set (ℤ → A))).src (x (-(N : ℤ)))).2
  have hstep : ∀ k : ℕ, (futureCoverGraph (Y : Set (ℤ → A))).tgt (x (-(N : ℤ) + (k : ℤ))) =
      (futureCoverGraph (Y : Set (ℤ → A))).src (x (-(N : ℤ) + ((k + 1 : ℕ) : ℤ))) := fun k ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      LabeledGraph.mem_edgeShift_iff.mp hx (-(N : ℤ) + (k : ℤ))
  obtain ⟨r, hr, hrm⟩ := exists_word_mem_rayFollowerSet
    ((futureCoverGraph (Y : Set (ℤ → A))).src (x (-(N : ℤ))))
    ⟨fun k ↦ x (-(N : ℤ) + (k : ℤ)), hstep, by simp, fun k ↦ rfl⟩
  rw [← hFy₀] at hr; obtain ⟨z, hz, _, hzp⟩ := mem_rayFollowerSet_iff.mp hr
  refine ⟨shift (N : ℤ) z, hU'_sub (hpi fun i hi ↦ ?_), Y.mapsTo (N : ℤ) hz⟩
  have hi_le : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
  have hk : (i + (N : ℤ)).toNat < L := by dsimp [L]; omega
  have hid : (N : ℤ) + i = ((i + (N : ℤ)).toNat : ℤ) := by omega
  have h1 := (hzp (i + (N : ℤ)).toNat).trans (hrm ⟨(i + (N : ℤ)).toNat, hk⟩)
  dsimp only at h1
  rw [shift_apply, hid, h1, futureCoverGraph_label,
    show -(N : ℤ) + ((i + (N : ℤ)).toNat : ℤ) = i by omega]
  exact (hs i hi).2

/-- The factor map `L_{\mathbb{K}(Y)} : X_{\mathbb{K}(Y)} → Y`. -/
def futureCoverLabelMap (Y : Subshift A ℤ)
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) : Y :=
  ⟨oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x.1,
    mem_presentedShift_futureCoverGraph Y x.2⟩

omit [DiscreteTopology A] in
theorem futureCoverLabelMap_def (Y : Subshift A ℤ)
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    (futureCoverLabelMap Y x : ℤ → A) =
      oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x.1 := by rfl
omit [DiscreteTopology A] in
@[simp, grind =] theorem coe_futureCoverLabelMap (Y : Subshift A ℤ)
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    (futureCoverLabelMap Y x : ℤ → A) =
      oneBlockCode (futureCoverGraph (Y : Set (ℤ → A))).label x.1 := by rfl
omit [DiscreteTopology A] in
@[simp, grind =] theorem futureCoverLabelMap_alphaMap (Y : Subshift A ℤ) (y : Y) :
    futureCoverLabelMap Y (alphaMap Y y) = y := Subtype.ext (oneBlockCode_alphaMap Y y)

omit [DiscreteTopology A] in
theorem isFactorMap_futureCoverLabelMap (Y : Subshift A ℤ) :
    (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsFactorMap Y (futureCoverLabelMap Y) :=
  ⟨⟨((continuous_oneBlockCode_of_discrete _).comp continuous_subtype_val).subtype_mk _,
      fun k x ↦ Subtype.ext
        (oneBlockCode_shift (futureCoverGraph (Y : Set (ℤ → A))).label k x.1)⟩,
    fun y ↦ ⟨alphaMap Y y, futureCoverLabelMap_alphaMap Y y⟩⟩

omit [DiscreteTopology A] in
theorem isRightClosing_futureCoverLabelMap (Y : Subshift A ℤ) :
    (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsRightClosing Y (futureCoverLabelMap Y) :=
  (futureCoverGraph_isRightResolving _).isRightClosing_of_oneBlockCode (coe_futureCoverLabelMap Y)

/-- **Lemma 2.8**: `(\mathbb{K}(Y), L_{\mathbb{K}(Y)})` presents `Y`. -/
@[simp] theorem lemma_04_09_25f (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCoverGraph (Y : Set (ℤ → A))).presentedShift = Y := by
  ext y; rw [LabeledGraph.mem_presentedShift_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ mem_presentedShift_futureCoverGraph Y hx,
    fun hy ↦ ⟨(alphaMap Y ⟨y, hy⟩).1, (alphaMap Y ⟨y, hy⟩).2, oneBlockCode_alphaMap Y ⟨y, hy⟩⟩⟩

theorem presentedShift_futureCoverGraph_eq {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    @LabeledGraph.presentedShift _ _ _ _ _ (finite_futureCoverEdge hY) _ _
      (futureCoverGraph (Y : Set (ℤ → A))) = Y :=
  let _ := finite_futureCoverVertex hY; lemma_04_09_25f Y

theorem coe_futureCoverLabelMap_eq_labelMap (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    ((futureCoverGraph (Y : Set (ℤ → A))).labelMap x : ℤ → A) =
      (futureCoverLabelMap Y x : ℤ → A) := by
  simp [LabeledGraph.coe_labelMap]

theorem mem_regularRays_futureCoverGraph_iff (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    {x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift} :
    x ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))) ↔
      Subshift.IsRegularPoint (futureCoverGraph (Y : Set (ℤ → A))).edgeShift Y
        (futureCoverLabelMap Y) x := by
  rw [mem_regularRays_iff, Subshift.isRegularPoint_iff, Subshift.isRegularPoint_iff]
  have hY : (futureCoverGraph (Y : Set (ℤ → A))).presentedShift = Y := lemma_04_09_25f Y
  constructor <;> intro h y hy
  · let y' : (futureCoverGraph (Y : Set (ℤ → A))).presentedShift := ⟨y.1, hY.ge y.2⟩
    have hy' : y' ∈ (futureCoverGraph (Y : Set (ℤ → A))).presentedShift.unstableSet
        ((futureCoverGraph (Y : Set (ℤ → A))).labelMap x) := by
      obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hy)
      refine Subshift.mem_unstableSet_iff.mpr
        (Subshift.isBackwardAsymptotic_iff.mpr ⟨N, fun i hi ↦ ?_⟩)
      simpa [y', coe_futureCoverLabelMap_eq_labelMap Y x] using hN i hi
    obtain ⟨z, hz, hzx⟩ := h hy'
    exact ⟨z, hz, Subtype.ext <|
      (coe_futureCoverLabelMap_eq_labelMap Y z).symm.trans (congrArg Subtype.val hzx)⟩
  · let y' : Y := ⟨y.1, hY.le y.2⟩
    have hy' : y' ∈ Y.unstableSet (futureCoverLabelMap Y x) := by
      obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hy)
      refine Subshift.mem_unstableSet_iff.mpr
        (Subshift.isBackwardAsymptotic_iff.mpr ⟨N, fun i hi ↦ ?_⟩)
      simpa [y', coe_futureCoverLabelMap_eq_labelMap Y x] using hN i hi
    obtain ⟨z, hz, hzx⟩ := h hy'
    exact ⟨z, hz, Subtype.ext <|
      (coe_futureCoverLabelMap_eq_labelMap Y z).trans (congrArg Subtype.val hzx)⟩

/-- **Lemma 2.10**: `(\mathbb{K}(Y), L_{\mathbb{K}(Y)})` is regular. -/
theorem lemma_04_09_25h (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    IsRegularGraph (futureCoverGraph (Y : Set (ℤ → A))) := by
  rw [isRegularGraph_iff]; rintro ⟨D, y, hy, rfl⟩; rw [isRegularVertex_iff]
  refine ⟨(alphaMap Y ⟨y, hy⟩).1, (alphaMap Y ⟨y, hy⟩).2, Subtype.ext (by simp), ?_⟩
  rw [(lemma_02_10_24fx Y).1 ⟨_, y, hy, rfl⟩, oneBlockCode_alphaMap, lemma_04_09_25f Y]

/-- **Lemma 2.11**: every `\alpha_Y(y)` is a regular ray in
`X_{\mathbb{K}(Y)}`. -/
theorem lemma_11_09_25g (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (y : Y) : alphaMap Y y ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))) := by
  rw [lemma_02_09_25x (futureCoverGraph_isRightResolving _)]
  intro k; rw [oneBlockCode_alphaMap, lemma_04_09_25f Y, (lemma_02_10_24fx Y).1]
  rw [futureCoverGraph_tgt, coe_alphaMap_tgt]

/-- **Lemma 2.12**: `\alpha_Y` is the unique regular section of
`L_{\mathbb{K}(Y)}`. -/
theorem lemma_12_09_25j (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    {γ : Y → (futureCoverGraph (Y : Set (ℤ → A))).edgeShift}
    (hreg : ∀ y : Y, γ y ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))))
    (hsec : ∀ y : Y, futureCoverLabelMap Y (γ y) = y) : γ = alphaMap Y := funext fun y ↦ by
  refine lemma_02_09_25bx (futureCoverGraph_isRightResolving _) (lemma_02_10_24fx Y).2
    (hreg y) (lemma_11_09_25g Y y) (Subtype.ext ?_)
  have h1 := coe_futureCoverLabelMap_eq_labelMap Y (γ y)
  have h2 := coe_futureCoverLabelMap_eq_labelMap Y (alphaMap Y y)
  rw [hsec y] at h1; rw [futureCoverLabelMap_alphaMap] at h2
  exact h1.trans h2.symm

end AlphaAndLabelMap

/-! ### 3. Density of regular rays and universal homomorphism (§2.3) -/

section RegularPresAndDensity

/-- Backward-asymptotic points preserve regularity under any subshift morphism. -/
theorem Subshift.IsMorphism.isRegularPoint_of_isBackwardAsymptotic {B : Type*} {A : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift B ℤ} {Y : Subshift A ℤ} {π : X → Y} (hπ : X.IsMorphism Y π)
    {x z : X} (hxz : X.IsBackwardAsymptotic x z) (hz : Subshift.IsRegularPoint X Y π z) :
    Subshift.IsRegularPoint X Y π x := by
  rw [Subshift.isRegularPoint_iff] at hz ⊢; intro y hy
  have hyz : y ∈ Y.unstableSet (π z) := Subshift.mem_unstableSet_iff.mpr
    ((hπ.isBackwardAsymptotic hxz).symm.trans (Subshift.mem_unstableSet_iff.mp hy))
  obtain ⟨w, hw, rfl⟩ := hz hyz
  exact ⟨w, Subshift.mem_unstableSet_iff.mpr
    (hxz.trans (Subshift.mem_unstableSet_iff.mp hw)), rfl⟩

variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]

private def prependRep {A : Type u} (q : List A) (k : ℕ) (w : ℕ → A) : ℕ → A :=
  Nat.rec w (fun _ cur ↦ PiNat.prependWord q cur) k

private theorem prependRep_mem {A : Type u} {q : List A} {D : Set (ℕ → A)}
    (hq : wordSeqLeftQuotient q D = D) (k : ℕ) {w : ℕ → A} (hw : w ∈ D) :
    prependRep q k w ∈ D := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    change PiNat.prependWord q (prependRep q k w) ∈ D
    rw [← hq] at ih
    exact mem_wordSeqLeftQuotient_iff.mp ih

private theorem prependRep_lt {A : Type u} (q : List A) (hq : 0 < q.length) (k : ℕ) (w : ℕ → A)
    {t : ℕ} (ht : t < k * q.length) :
    prependRep q k w t = q[((t : ℤ) % (q.length : ℤ)).toNat]'(by
      have _ : 0 ≤ (t : ℤ) % (q.length : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : (t : ℤ) % (q.length : ℤ) < (q.length : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega) := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    change PiNat.prependWord q (prependRep q k w) t = _
    by_cases hlt : t < q.length
    · rw [PiNat.prependWord_apply_of_lt hlt]
      congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    · rw [Nat.succ_mul] at ht
      rw [show t = q.length + (t - q.length) by omega, PiNat.prependWord_apply_length_add,
        ih (by omega)]
      congr 1; apply congrArg Int.toNat
      rw [Nat.cast_add, add_comm (q.length : ℤ), Int.add_emod_right]

private theorem prependRep_add {A : Type u} (q : List A) (k : ℕ) (w : ℕ → A) (r : ℕ) :
    prependRep q k w (k * q.length + r) = w r := by
  induction k with
  | zero => simp [prependRep]
  | succ k ih =>
    change PiNat.prependWord q (prependRep q k w) ((k + 1) * q.length + r) = w r
    rw [show (k + 1) * q.length + r = q.length + (k * q.length + r) by ring,
      PiNat.prependWord_apply_length_add, ih]

private theorem exists_periodic_rayFollowerSet_eq (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] (y : Y) :
    ∃ (n₀ : ℤ) (k : ℕ) (p : Y), n₀ < 0 ∧ 0 < k ∧ Y.restrictShift (k : ℤ) p = p ∧
      rayFollowerSet (Y : Set (ℤ → A)) p.1 =
        rayFollowerSet (Y : Set (ℤ → A)) (shift n₀ y.1) := by
  have hinv := subshift_hinv Y
  obtain ⟨v₀, hinf⟩ := Finite.exists_infinite_fiber
    (fun m : ℕ ↦ (futureCoverGraph (Y : Set (ℤ → A))).src
      ((alphaMap Y y).1 (-((m + 1 : ℕ) : ℤ))))
  let S : Set ℕ := (fun m : ℕ ↦ (futureCoverGraph (Y : Set (ℤ → A))).src
    ((alphaMap Y y).1 (-((m + 1 : ℕ) : ℤ)))) ⁻¹' {v₀}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hinf
  let m : ℕ → ℕ := Nat.rec (Classical.choose hS.nonempty)
    fun _ prev ↦ Classical.choose (hS.exists_gt prev)
  have hm_mem (j : ℕ) : m j ∈ S := by
    induction j with
    | zero => exact Classical.choose_spec hS.nonempty
    | succ j _ => exact (Classical.choose_spec (hS.exists_gt (m j))).1
  have hm_lt : StrictMono m := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hS.exists_gt (m j))).2
  have hm_ge (j : ℕ) : j ≤ m j := hm_lt.id_le j
  let n₀ : ℤ := -((m 0 + 1 : ℕ) : ℤ)
  let F0 : Set (ℕ → A) := rayFollowerSet (Y : Set (ℤ → A)) (shift n₀ y.1)
  have hFv (j : ℕ) : rayFollowerSet (Y : Set (ℤ → A)) (shift (-((m j + 1 : ℕ) : ℤ)) y.1) = F0 :=
    congrArg Subtype.val ((hm_mem j).trans (hm_mem 0).symm)
  let len (j : ℕ) : ℕ := m (j + 1) - m 0
  have hlen_pos (j : ℕ) : 0 < len j := Nat.sub_pos_of_lt (hm_lt (Nat.succ_pos j))
  have hlen_le (j : ℕ) : m 0 ≤ m (j + 1) := (hm_lt (Nat.succ_pos j)).le
  let q (j : ℕ) : List A :=
    List.ofFn fun i : Fin (len j) ↦ y.1 (-((m (j + 1) + 1 : ℕ) : ℤ) + (i.1 : ℤ))
  have hq_len (j : ℕ) : (q j).length = len j := by simp [q]
  let pj (j : ℕ) : ℤ → A := fun i ↦
    y.1 (-((m (j + 1) + 1 : ℕ) : ℤ) + i % (len j : ℤ))
  have hq_quot (j : ℕ) : wordSeqLeftQuotient (q j) F0 = F0 := by
    have h1 := rayFollowerSet_shift_add_nat hinv
      (shift (-((m (j + 1) + 1 : ℕ) : ℤ)) y.1) (len j)
    have hsh : shift (len j : ℤ) (shift (-((m (j + 1) + 1 : ℕ) : ℤ)) y.1) = shift n₀ y.1 := by
      rw [← shift_add]; ext i; simp only [shift_apply]
      dsimp only [len, n₀]; rw [Nat.cast_sub (hlen_le j)]; push_cast; ring
    have hqeq : q j = List.ofFn fun i : Fin (len j) ↦
        (shift (-((m (j + 1) + 1 : ℕ) : ℤ)) y.1) (i.1 : ℤ) :=
      List.ext_getElem (by simp [q]) fun _ _ _ ↦ by simp [q, shift_apply]
    rw [hsh, ← hqeq, hFv (j + 1)] at h1; exact h1.symm
  have hrep_eq (j k : ℕ) (w : ℕ → A) {t : ℕ} (ht : t < k * len j) :
      prependRep (q j) k w t = pj j (t : ℤ) := by
    rw [prependRep_lt (q j) (hq_len j ▸ hlen_pos j) k w (hq_len j ▸ ht)]
    have h0 : 0 ≤ (t : ℤ) % ((q j).length : ℤ) :=
      Int.emod_nonneg _ (by rw [hq_len]; have := hlen_pos j; omega)
    simp only [q, List.getElem_ofFn, pj, hq_len]; rw [Int.toNat_of_nonneg (hq_len j ▸ h0)]
  have hpj_mem (j : ℕ) : pj j ∈ Y := by
    have _ : CompactSpace (ℤ → A) := inferInstance
    have hcl : closure (Y : Set (ℤ → A)) = (Y : Set (ℤ → A)) := Y.isClosed.closure_eq
    rw [← SetLike.mem_coe, ← hcl, mem_closure_iff_nhds]; intro U hU
    obtain ⟨U', hU'_sub, hU'_open, hpjU'⟩ := mem_nhds_iff.mp hU
    obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hU'_open _ hpjU'
    let K₀ : ℕ := I.sup Int.natAbs + 1
    obtain ⟨w₀, hw₀⟩ := rayFollowerSet_nonempty (Y.mapsTo n₀ y.2)
    have hmemF := prependRep_mem (hq_quot j) (2 * K₀) hw₀
    obtain ⟨z, hz, _, hzp⟩ := mem_rayFollowerSet_iff.mp hmemF
    refine ⟨shift ((K₀ * len j : ℕ) : ℤ) z, hU'_sub (hpi fun i hi ↦ ?_), Y.mapsTo _ hz⟩
    have hi_le : i.natAbs ≤ K₀ - 1 := Finset.le_sup (f := Int.natAbs) hi
    have hi_abs : -(K₀ : ℤ) < i ∧ i < (K₀ : ℤ) := by dsimp [K₀] at hi_le ⊢; omega
    have hkl : (K₀ : ℤ) ≤ ((K₀ * len j : ℕ) : ℤ) := by
      have h1 : (1 : ℤ) ≤ (len j : ℤ) := by exact_mod_cast hlen_pos j
      push_cast; nlinarith
    have hnonneg : 0 ≤ ((K₀ * len j : ℕ) : ℤ) + i := by omega
    have hlt : (((K₀ * len j : ℕ) : ℤ) + i).toNat < 2 * K₀ * len j := by
      have : ((2 * K₀ * len j : ℕ) : ℤ) = 2 * ((K₀ * len j : ℕ) : ℤ) := by push_cast; ring
      omega
    have h1 : (shift ((K₀ * len j : ℕ) : ℤ) z) i =
        prependRep (q j) (2 * K₀) w₀ (((K₀ * len j : ℕ) : ℤ) + i).toNat := by
      rw [shift_apply, ← hzp _, Int.toNat_of_nonneg hnonneg]
    rw [h1, hrep_eq j (2 * K₀) w₀ hlt, Int.toNat_of_nonneg hnonneg]
    have hmod : (i + ((K₀ * len j : ℕ) : ℤ)) % (len j : ℤ) = i % (len j : ℤ) := by
      rw [show ((K₀ * len j : ℕ) : ℤ) = (K₀ : ℤ) * (len j : ℤ) by push_cast; ring,
        Int.add_mul_emod_self_right]
    have hp_eq : pj j (((K₀ * len j : ℕ) : ℤ) + i) = pj j i := by
      dsimp only [pj]; rw [add_comm ((K₀ * len j : ℕ) : ℤ) i, hmod]
    rw [hp_eq]; exact (hs i hi).2
  have hF0_sub (j : ℕ) : F0 ⊆ rayFollowerSet (Y : Set (ℤ → A)) (pj j) := by
    intro w hw; have _ : CompactSpace A := Finite.compactSpace
    let C : ℕ → Set (ℤ → A) := fun k ↦ (Y : Set (ℤ → A)) ∩
      (⋂ i : {i : ℤ // -((k * len j : ℕ) : ℤ) ≤ i ∧ i ≤ -1},
        (fun z : ℤ → A ↦ z i.1) ⁻¹' {pj j i.1}) ∩
      (⋂ r : ℕ, (fun z : ℤ → A ↦ z (r : ℤ)) ⁻¹' {w r})
    have hC_cl (k : ℕ) : IsClosed (C k) :=
      (Y.isClosed.inter (isClosed_iInter fun _ ↦
        (isClosed_discrete _).preimage (continuous_apply _))).inter
      (isClosed_iInter fun _ ↦ (isClosed_discrete _).preimage (continuous_apply _))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun k _ ⟨⟨hz, hn⟩, hp⟩ ↦ ⟨⟨hz, mem_iInter.mpr fun i ↦ mem_iInter.mp hn ⟨i.1, by
        have : k * len j ≤ (k + 1) * len j := Nat.mul_le_mul_right _ (Nat.le_succ k)
        omega, i.2.2⟩⟩, hp⟩)
      (fun k ↦ by
        obtain ⟨z, hz, _, hzp⟩ := mem_rayFollowerSet_iff.mp (prependRep_mem (hq_quot j) k hw)
        refine ⟨shift ((k * len j : ℕ) : ℤ) z, ⟨Y.mapsTo _ hz, mem_iInter.mpr fun i ↦ ?_⟩,
          mem_iInter.mpr fun r ↦ ?_⟩
        · have ht_nn : 0 ≤ ((k * len j : ℕ) : ℤ) + i.1 := by have := i.2.1; omega
          have ht_lt : (((k * len j : ℕ) : ℤ) + i.1).toNat < k * len j := by
            have := i.2.2; omega
          change shift ((k * len j : ℕ) : ℤ) z i.1 = pj j i.1
          rw [shift_apply, show ((k * len j : ℕ) : ℤ) + i.1 =
              ((((k * len j : ℕ) : ℤ) + i.1).toNat : ℤ) by omega,
            hzp, hrep_eq j k w ht_lt, Int.toNat_of_nonneg ht_nn]
          dsimp only [pj]
          have hmod : (i.1 + ((k * len j : ℕ) : ℤ)) % (len j : ℤ) = i.1 % (len j : ℤ) :=
            (congrArg (fun t : ℤ ↦ (i.1 + t) % (len j : ℤ))
              (by push_cast; ring : ((k * len j : ℕ) : ℤ) = (k : ℤ) * (len j : ℤ))).trans
              (Int.add_mul_emod_self_right i.1 (k : ℤ) (len j : ℤ))
          rw [add_comm ((k * len j : ℕ) : ℤ) i.1, hmod]
        · change shift ((k * len j : ℕ) : ℤ) z (r : ℤ) = w r
          rw [shift_apply, ← Nat.cast_add, hzp, ← hq_len j, prependRep_add])
      (isCompact_univ.of_isClosed_subset (hC_cl 0) (subset_univ _)) hC_cl
    exact mem_rayFollowerSet_iff.mpr ⟨z, (mem_iInter.mp hz 0).1.1, fun i hi ↦
      mem_iInter.mp (mem_iInter.mp hz (-i).toNat).1.2 ⟨i, by
        have hlen1 : 1 ≤ len j := hlen_pos j
        have hmul := Nat.mul_le_mul_left (-i).toNat hlen1
        omega, hi⟩,
      fun r ↦ mem_iInter.mp (mem_iInter.mp hz 0).2 r⟩
  let vf : ℕ → FutureCoverVertex (Y : Set (ℤ → A)) := fun j ↦
    ⟨rayFollowerSet (Y : Set (ℤ → A)) (pj j), pj j, hpj_mem j, rfl⟩
  obtain ⟨V₀, hV_inf⟩ := Finite.exists_infinite_fiber vf
  have hV_set : (vf ⁻¹' {V₀}).Infinite := Set.infinite_coe_iff.mp hV_inf
  obtain ⟨l, hl⟩ := hV_set.nonempty
  have hV0_eq : rayFollowerSet (Y : Set (ℤ → A)) (pj l) = V₀.1 := congrArg Subtype.val hl
  have hV_sub : V₀.1 ⊆ F0 := fun w hw ↦ by
    have _ : CompactSpace A := Finite.compactSpace
    let D : ℕ → Set (ℤ → A) := fun k ↦ (Y : Set (ℤ → A)) ∩
      (⋂ i : {i : ℤ // -(k : ℤ) ≤ i ∧ i ≤ -1},
        (fun z : ℤ → A ↦ z i.1) ⁻¹' {(shift n₀ y.1) i.1}) ∩
      (⋂ r : ℕ, (fun z : ℤ → A ↦ z (r : ℤ)) ⁻¹' {w r})
    have hD_cl (k : ℕ) : IsClosed (D k) :=
      (Y.isClosed.inter (isClosed_iInter fun _ ↦
        (isClosed_discrete _).preimage (continuous_apply _))).inter
      (isClosed_iInter fun _ ↦ (isClosed_discrete _).preimage (continuous_apply _))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
      (fun k _ ⟨⟨hz, hn⟩, hp⟩ ↦ ⟨⟨hz, mem_iInter.mpr fun i ↦
        mem_iInter.mp hn ⟨i.1, by omega, i.2.2⟩⟩, hp⟩)
      (fun k ↦ by
        obtain ⟨j, hj_mem, hj_gt⟩ := hV_set.exists_gt (k + m 0)
        have hlj : k < len j := by
          have := hm_ge (j + 1); dsimp only [len]; omega
        have hwj : w ∈ rayFollowerSet (Y : Set (ℤ → A)) (pj j) := by
          rw [show rayFollowerSet (Y : Set (ℤ → A)) (pj j) = V₀.1 from congrArg Subtype.val hj_mem]
          exact hw
        obtain ⟨z, hz, hzn, hzp⟩ := mem_rayFollowerSet_iff.mp hwj
        refine ⟨z, ⟨hz, mem_iInter.mpr fun i ↦ ?_⟩, mem_iInter.mpr hzp⟩
        change z i.1 = (shift n₀ y.1) i.1
        rw [hzn i.1 i.2.2]; dsimp only [pj, shift_apply, n₀]
        have hi1 := i.2.1; have hi2 := i.2.2
        have hmod : i.1 % (len j : ℤ) = i.1 + (len j : ℤ) := by
          rw [← Int.add_emod_right i.1 (len j : ℤ)]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]; dsimp only [len]
        rw [Nat.cast_sub (hlen_le j)]; push_cast; ring)
      (isCompact_univ.of_isClosed_subset (hD_cl 0) (subset_univ _)) hD_cl
    exact mem_rayFollowerSet_iff.mpr ⟨z, (mem_iInter.mp hz 0).1.1,
      fun i hi ↦ mem_iInter.mp (mem_iInter.mp hz (-i).toNat).1.2 ⟨i, by omega, hi⟩,
      fun r ↦ mem_iInter.mp (mem_iInter.mp hz 0).2 r⟩
  have hper : Y.restrictShift (len l : ℤ) ⟨pj l, hpj_mem l⟩ = ⟨pj l, hpj_mem l⟩ :=
    Subtype.ext <| funext fun i ↦ by
      simp only [Subshift.coe_restrictShift, shift_apply, pj]
      rw [Int.add_comm (len l : ℤ) i, Int.add_emod_right]
  exact ⟨n₀, len l, ⟨pj l, hpj_mem l⟩, by dsimp [n₀]; omega, hlen_pos l, hper,
    Subset.antisymm (hV0_eq ▸ hV_sub) (hF0_sub l)⟩

/-- **Lemma 2.13**: for any compatible metric `d` on `X_{\mathbb{K}(Y)}`,
every `x ∈ X_{\mathbb{K}(Y)}` and `N ∈ ℤ`, there exist a periodic `p ∈ \mathrm{Per}(Y)` and a
regular ray `x' ∈ \mathcal{R}(L_{\mathbb{K}(Y)})` agreeing with `x` on `[N, ∞)` and backward
asymptotic to `\alpha_Y(p)` (i.e. `d(\sigma^i x', \sigma^i \alpha_Y(p)) \to 0` as
`i \to -\infty`). -/
theorem lemma_11_09_25ix (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (ms : MetricSpace (futureCoverGraph (Y : Set (ℤ → A))).edgeShift)
    (hms : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (futureCoverGraph (Y : Set (ℤ → A))).edgeShift))
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) (N : ℤ) :
    ∃ (p : Y) (k : ℕ) (x' : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift),
      0 < k ∧ Y.restrictShift (k : ℤ) p = p ∧
      (∀ i ≥ N, x'.1 i = x.1 i) ∧
      Tendsto (fun i : ℤ ↦ @dist _ ms.toDist
          ((futureCoverGraph (Y : Set (ℤ → A))).edgeShift.restrictShift i x')
          ((futureCoverGraph (Y : Set (ℤ → A))).edgeShift.restrictShift i (alphaMap Y p)))
        atBot (𝓝 0) ∧
      x' ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))) := by
  obtain ⟨y, hy, hFy⟩ := ((futureCoverGraph (Y : Set (ℤ → A))).src (x.1 N)).2
  obtain ⟨n₀, k, p₀, hn₀, hk, hp₀, hFp⟩ := exists_periodic_rayFollowerSet_eq Y ⟨y, hy⟩
  let M₀ : ℤ := N + n₀; have hMN : M₀ < N := by dsimp [M₀]; omega
  let p : Y := Y.restrictShift (-M₀) p₀
  have hp_per : Y.restrictShift (k : ℤ) p = p := by
    dsimp only [p]
    rw [← Y.restrictShift_add, Int.add_comm (-M₀) (k : ℤ), Y.restrictShift_add, hp₀]
  let ay := alphaMap Y ⟨y, hy⟩; let ap := alphaMap Y p
  have hay_N : (futureCoverGraph (Y : Set (ℤ → A))).src (ay.1 0) =
      (futureCoverGraph (Y : Set (ℤ → A))).src (x.1 N) := by
    refine Subtype.ext ?_; change rayFollowerSet (Y : Set (ℤ → A)) (shift 0 y) = _
    rw [shift_zero, hFy]
  have hmid : (futureCoverGraph (Y : Set (ℤ → A))).src (ay.1 n₀) =
      (futureCoverGraph (Y : Set (ℤ → A))).src (ap.1 M₀) := by
    refine Subtype.ext ?_; dsimp only [ay, ap, p]
    rw [futureCoverGraph_src, futureCoverGraph_src, coe_alphaMap_src, coe_alphaMap_src,
      Subshift.coe_restrictShift, ← shift_add, show -M₀ + M₀ = 0 by omega, shift_zero]
    exact hFp.symm
  let x'f : ℤ → FutureCoverEdge (Y : Set (ℤ → A)) := fun i ↦
    if i < M₀ then ap.1 i else if i < N then ay.1 (i - N) else x.1 i
  have hx' : x'f ∈ (futureCoverGraph (Y : Set (ℤ → A))).edgeShift := by
    rw [LabeledGraph.mem_edgeShift_iff]; intro i; dsimp only [x'f]
    by_cases hiM1 : i + 1 < M₀
    · simp only [show i < M₀ by omega, hiM1, ↓reduceIte]
      exact LabeledGraph.mem_edgeShift_iff.mp ap.2 i
    · by_cases hiM0 : i < M₀
      · obtain rfl : i = M₀ - 1 := by omega
        simp only [hiM0, hiM1, show M₀ - 1 + 1 < N by omega, ↓reduceIte,
          show M₀ - 1 + 1 - N = n₀ by dsimp [M₀]; omega]
        exact (LabeledGraph.mem_edgeShift_iff.mp ap.2 (M₀ - 1)).trans (by
          rw [show M₀ - 1 + 1 = M₀ by omega, ← hmid])
      · by_cases hiN1 : i + 1 < N
        · simp only [hiM0, hiM1, show i < N by omega, hiN1, ↓reduceIte,
            show i + 1 - N = (i - N) + 1 by omega]
          exact LabeledGraph.mem_edgeShift_iff.mp ay.2 (i - N)
        · by_cases hiN0 : i < N
          · obtain rfl : i = N - 1 := by omega
            simp only [hiM0, hiN0, hiM1, hiN1, ↓reduceIte]
            have h1 := LabeledGraph.mem_edgeShift_iff.mp ay.2 (N - 1 - N)
            rw [show N - 1 - N + 1 = 0 by omega] at h1
            rw [show N - 1 + 1 = N by omega]
            exact h1.trans hay_N
          · simp only [hiM0, hiN0, hiM1, hiN1, ↓reduceIte]
            exact LabeledGraph.mem_edgeShift_iff.mp x.2 i
  let x' : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift := ⟨x'f, hx'⟩
  have hasymp : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsBackwardAsymptotic x' ap :=
    Subshift.isBackwardAsymptotic_iff.mpr ⟨M₀ - 1, fun i hi ↦ by
      simp [x', x'f, show i < M₀ by omega]⟩
  have htend :=
    ((futureCoverGraph (Y : Set (ℤ → A))).edgeShift.isBackwardAsymptotic_iff_tendsto_dist
      ms hms ap x').mp hasymp.symm
  have hreg_ap : Subshift.IsRegularPoint (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Y : Set (ℤ → A))).presentedShift
      (futureCoverGraph (Y : Set (ℤ → A))).labelMap ap :=
    mem_regularRays_iff.mp (lemma_11_09_25g Y p)
  have hmorf := (futureCoverGraph (Y : Set (ℤ → A))).isFactorMap_labelMap.1
  have hreg_x' : x' ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))) :=
    mem_regularRays_iff.mpr
      (Subshift.IsMorphism.isRegularPoint_of_isBackwardAsymptotic hmorf hasymp hreg_ap)
  exact ⟨p, k, x', hk, hp_per, fun i hi ↦ by simp [x', x'f, show ¬ i < M₀ by omega,
    show ¬ i < N by omega], htend, hreg_x'⟩

/-- **Corollary 2.14**: for any `x ∈ X_{\mathbb{K}(Y)}` and `N ∈ ℤ`, there
exists a regular ray `x' ∈ \mathcal{R}(L_{\mathbb{K}(Y)})` agreeing with `x` on `[N, ∞)`. -/
theorem cor_12_09_25 (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) (N : ℤ) :
    ∃ x' ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))), ∀ i ≥ N, x'.1 i = x.1 i := by
  obtain ⟨ms, hms⟩ := (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.exists_compatible_metricSpace
  obtain ⟨_, _, x', _, _, hagree, _, hreg⟩ := lemma_11_09_25ix Y ms hms x N
  exact ⟨x', hreg, hagree⟩

/-- Regular rays `\mathcal{R}(L_{\mathbb{K}(Y)})` are dense in `X_{\mathbb{K}(Y)}`. -/
theorem dense_regularRays_futureCoverGraph (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    Dense (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) := by
  rw [dense_iff_inter_open]; rintro O hO_open ⟨x, hxO⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO_open
  obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hW x.1 hxO
  let L : ℕ := I.sup Int.natAbs
  obtain ⟨x', hx'_reg, hagree⟩ := cor_12_09_25 Y x (-(L : ℤ))
  refine ⟨x', hpi fun i hi ↦ ?_, hx'_reg⟩
  have hi_le : i.natAbs ≤ L := Finset.le_sup (f := Int.natAbs) hi
  change x'.1 i ∈ s i; rw [hagree i (by omega)]; exact (hs i hi).2

end RegularPresAndDensity

section RegularHom

/-- Every regular labeled graph is essential (since regularity at `v` supplies a ray passing
through `v`). -/
theorem IsRegularGraph.isEssential {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E]
    [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A}
    (hreg : IsRegularGraph G) : G.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
        let ⟨z, hz, htgt, _⟩ := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
        ⟨z 0, ((by simpa using LabeledGraph.mem_edgeShift_iff.mp hz (-1) :
          G.tgt (z (-1)) = G.src (z 0)).symm.trans htgt)⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
        let ⟨z, _, htgt, _⟩ := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
        ⟨z (-1), htgt⟩⟩

/-- Concrete canonical graph homomorphism `θ : G → \mathbb{K}(Y)` for a right-resolving regular
presentation `(G, L_G)` of `Y`. -/
def regularPresentationHom {V : Type v} {E : Type u} {A : Type w} [TopologicalSpace E]
    [DiscreteTopology E] [Finite E] [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} (hrr : G.IsRightResolving)
    (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) :
    LabeledGraphHom G (futureCoverGraph (Y : Set (ℤ → A))) where
  vertMap v :=
    ⟨G.vertexFollowerSet v,
      let hrv := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
      let z := Classical.choose hrv
      let hz := Classical.choose_spec hrv
      ⟨oneBlockCode G.label z,
        hpres ▸ LabeledGraph.mem_presentedShift_iff.mpr ⟨z, hz.1, rfl⟩,
        by rw [← hpres]; exact hz.2.2.symm⟩⟩
  edgeMap e :=
    ⟨⟨G.vertexFollowerSet (G.src e), _⟩, G.label e, ⟨G.vertexFollowerSet (G.tgt e), _⟩,
      (hrr.seqLeftQuotient_vertexFollowerSet e).symm⟩
  map_src _ := rfl
  map_tgt _ := rfl
  map_label _ := rfl

@[simp, grind =] theorem coe_regularPresentationHom_vertMap {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A]
    [DiscreteTopology A] {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) (v : V) :
    ((regularPresentationHom hrr hreg hpres).vertMap v).1 = G.vertexFollowerSet v := by rfl

@[simp, grind =] theorem regularPresentationHom_edgeMap_label {V : Type v} {E : Type u}
    {A : Type w} [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A]
    [DiscreteTopology A] {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) (e : E) :
    ((regularPresentationHom hrr hreg hpres).edgeMap e).label = G.label e := by rfl

/-- **Lemma 2.15**: any right-resolving regular presentation `(G, L_G)` of
`Y` admits a labeled-graph homomorphism `θ : G → \mathbb{K}(Y)` sending `\mathcal{R}(L_G)` into
`\mathcal{R}(L_{\mathbb{K}(Y)})`; if `(G, L_G)` is also follower-separated, `θ` is injective on
both vertices and edges. -/
theorem lemma_02_09_25dx {V : Type v} {E : Type u} {A : Type w} [TopologicalSpace E]
    [DiscreteTopology E] [Finite E] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) :
    ∃ θ : LabeledGraphHom G (futureCoverGraph (Y : Set (ℤ → A))),
      MapsTo θ.edgeShiftMap (regularRays G) (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) ∧
      (G.IsFollowerSeparated → Injective θ.vertMap ∧ Injective θ.edgeMap) := by
  let θ := regularPresentationHom hrr hreg hpres
  refine ⟨θ, fun x hx ↦ ?_, fun hsep ↦ ?_⟩
  · have hxe : θ.edgeShiftMap x =
        alphaMap Y ⟨oneBlockCode G.label x.1,
          hpres ▸ LabeledGraph.mem_presentedShift_iff.mpr ⟨x.1, x.2, rfl⟩⟩ := by
      refine Subtype.ext <| funext fun i ↦ FutureCoverEdge.ext (Subtype.ext ?_) ?_ (Subtype.ext ?_)
      · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_src]
        have h1 := (lemma_02_09_25x hrr x).mp hx (i - 1)
        have hs := LabeledGraph.mem_edgeShift_iff.mp x.2 (i - 1)
        rw [show i - 1 + 1 = i by omega] at h1 hs
        change G.vertexFollowerSet (G.src (x.1 i)) =
          rayFollowerSet (Y : Set (ℤ → A)) (shift i (oneBlockCode G.label x.1))
        simpa [hpres, oneBlockCode_shift, hs] using h1
      · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_label]; rfl
      · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_tgt]
        change G.vertexFollowerSet (G.tgt (x.1 i)) =
          rayFollowerSet (Y : Set (ℤ → A)) (shift (i + 1) (oneBlockCode G.label x.1))
        simpa [hpres, oneBlockCode_shift] using (lemma_02_09_25x hrr x).mp hx i
    rw [hxe]; exact lemma_11_09_25g Y _
  · have hv : Injective θ.vertMap := fun u v huv ↦ by
      exact (LabeledGraph.isFollowerSeparated_iff.mp hsep) (congrArg Subtype.val huv)
    exact ⟨hv, θ.edgeMap_injective_of_isRightResolving hrr hv⟩

end RegularHom

end Papers.arxiv_2512_01368
