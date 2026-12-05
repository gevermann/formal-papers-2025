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

public import Papers.arxiv_2512_01368.FutureCover

/-!
# Universal Characterization of Minimal Right-Resolving and Future Covers (§3.2)

Formalization of §3.2 (`prop_20_11_25`, `lemma_21_06_26`, `prop_20_11_25a`,
`prop_20_11_25a_of_sft`, `lemma_17_11_25g`, `lemma_17_11_25h`, `Subshift.IsRegularCode`,
`prop_18_11_25a`, `lemma_18_11_25b`, `prop_20_11_25ax`) of Klaus Thomsen, *On the future cover
of a sofic shift* (`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* **Minimal right-resolving cover (§3.2)**:
  `prop_20_11_25`, `lemma_21_06_26`, `prop_20_11_25a` (directly matching `v4`'s "irreducible
  sofic shift" statement), and `prop_20_11_25a_of_sft`.
* **Density of regular rays & regular codes (§3.2)**:
  `lemma_17_11_25g`, `lemma_17_11_25h`, `Subshift.IsRegularCode`, `Subshift.isRegularCode_def`,
  and `Subshift.isRegularCode_iff`.
* **Universal property & characterization of `\mathbb{K}(Y)` (§3.2)**:
  `prop_18_11_25a`, `lemma_18_11_25b`, and `prop_20_11_25ax`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v w u₁ v₁

/-! ### 1. Universal property & characterization of the minimal right-resolving cover -/

section MinimalRightResolvingCover

private theorem isIrreducible_of_isFactorMap {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift B ℤ} {Y : Subshift A ℤ} {π : X → Y}
    (hπ : X.IsFactorMap Y π) (hX : X.IsIrreducible) : Y.IsIrreducible := by
  obtain ⟨⟨x₀⟩, htr⟩ := Subshift.isIrreducible_iff_isTopologicallyTransitive.mp hX
  obtain ⟨hπm, hπs⟩ := Subshift.isFactorMap_iff.mp hπ
  obtain ⟨hπc, hπe⟩ := Subshift.isMorphism_iff.mp hπm
  refine Subshift.isIrreducible_iff_isTopologicallyTransitive.mpr
    ⟨⟨π x₀⟩, fun U V hU hUne hV hVne ↦ ?_⟩
  obtain ⟨n, z, ⟨x, hxU, hzx⟩, hzV⟩ := htr (π ⁻¹' U) (π ⁻¹' V)
    (hU.preimage hπc) (hUne.preimage hπs) (hV.preimage hπc) (hVne.preimage hπs)
  have hcomm : ∀ (k : ℕ) (w : X),
      π ((X.restrictShift 1)^[k] w) = (Y.restrictShift 1)^[k] (π w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hπe 1 w]
  exact ⟨n, π z, ⟨π x, hxU, hcomm n x ▸ congrArg π hzx⟩, hzV⟩

private theorem hasPosPath_map {V₁ V₂ E₁ E₂ A : Type*}
    {G₁ : LabeledGraph V₁ E₁ A} {G₂ : LabeledGraph V₂ E₂ A}
    (φ : LabeledGraphHom G₁ G₂) {u v : V₁} (h : G₁.HasPosPath u v) :
    G₂.HasPosPath (φ.vertMap u) (φ.vertMap v) := by
  obtain ⟨n, hn, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp h
  refine LabeledGraph.hasPosPath_iff.mpr ⟨n, hn, ⟨⟨φ.mapWalk p.toWalk, fun h0 ↦ ?_, fun h0 ↦ ?_,
    fun h0 ↦ absurd h0 hn.ne'⟩⟩⟩
  · simpa [LabeledGraph.Walk.src_apply, LabeledGraphHom.mapWalk_def] using
      congrArg φ.vertMap (p.src_eq h0)
  · simpa [LabeledGraph.Walk.tgt_apply, LabeledGraphHom.mapWalk_def] using
      congrArg φ.vertMap (p.tgt_eq h0)

private theorem mergedGraph_isStronglyConnected {V E A : Type*}
    [TopologicalSpace E] [DiscreteTopology E] {H : LabeledGraph V E A}
    (hH : H.IsStronglyConnected) : (mergedGraph H).IsStronglyConnected := by
  obtain ⟨⟨v₀⟩, hreach⟩ := LabeledGraph.isStronglyConnected_iff.mp hH
  refine LabeledGraph.isStronglyConnected_iff.mpr ⟨⟨(mergedGraphHom H).vertMap v₀⟩, fun U₁ U₂ ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := mergedGraphHom_vertMap_surjective H U₁
  obtain ⟨u₂, rfl⟩ := mergedGraphHom_vertMap_surjective H U₂
  exact hasPosPath_map (mergedGraphHom H) (hreach u₁ u₂)

private theorem getElem_of_ofFn_eq {α : Type*} {n : ℕ} {f : Fin n → α} {w : List α}
    (h : List.ofFn f = w) (k : ℕ) (hk : k < w.length) :
    f ⟨k, by have := congrArg List.length h; simp at this; omega⟩ = w[k] := by subst h; simp

private def walkCast {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : G.Walk m := ⟨fun i ↦ w.edges ⟨i.1, h ▸ i.2⟩, fun i hi ↦ w.adj i (h ▸ hi)⟩

private theorem walkCast_label {V E A : Type*} {G : LabeledGraph V E A} {n m : ℕ} (h : n = m)
    (w : G.Walk n) : (walkCast h w).label = w.label := by
  subst h; ext; simp [walkCast, LabeledGraph.Walk.label_def]

private theorem eq_edgeShift_of_isStronglyConnected_of_surjective {V' E' A : Type*}
    [Finite V'] [Finite E'] [TopologicalSpace E'] [DiscreteTopology E']
    [TopologicalSpace A] [T2Space A] {H : LabeledGraph V' E' A}
    (hH_sc : H.IsStronglyConnected) (hH_rr : H.IsRightResolving)
    {Z : Subshift E' ℤ} (hZ_le : Z ≤ H.edgeShift)
    (hZ_surj : ∀ y : H.presentedShift, ∃ z ∈ Z, oneBlockCode H.label z = y.1) :
    Z = H.edgeShift := by
  classical
  by_contra hne
  obtain ⟨x₀, hx₀H, hx₀Z⟩ := Set.not_subset.mp fun hsub ↦ hne (le_antisymm hZ_le hsub)
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem Z.isClosed hx₀Z
  let R : ℕ := U.sup Int.natAbs; let M : ℕ := 2 * R + 1; have hM : 0 < M := by omega
  let w₀ : H.Walk M := LabeledGraph.Walk.ofEdgeShift hx₀H (-(R : ℤ)) M
  let u₀ : V' := w₀.src hM
  have hw₀_forb : ∀ (z : Z), H.src (z.1 0) = u₀ →
      List.ofFn (fun i : Fin M ↦ H.label (z.1 (i.1 : ℤ))) ≠ w₀.label := by
    intro z hzsrc hlbl
    let wz : H.Walk M := LabeledGraph.Walk.ofEdgeShift (hZ_le z.2) 0 M
    have hweq : wz = w₀ := hH_rr.walk_eq_of_src_eq_of_label_eq
      (fun _ ↦ by simpa [wz, LabeledGraph.Walk.src_apply, u₀] using hzsrc)
      (by rw [← hlbl]; simp [wz, LabeledGraph.Walk.label_def])
    refine hdisj.le_bot ⟨fun j hj ↦ ?_, (Z.restrictShift (R : ℤ) z).2⟩
    have hj_le : j.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hj)
    let idx : ℕ := (j + (R : ℤ)).toNat; have hidx : idx < M := by dsimp [idx, M]; omega
    have hedge := congrArg (fun w : H.Walk M ↦ w.edges ⟨idx, hidx⟩) hweq
    simp only [wz, w₀, LabeledGraph.Walk.edges_ofEdgeShift, zero_add] at hedge
    have hid1 : (R : ℤ) + j = (idx : ℤ) := by dsimp [idx]; omega
    have hid2 : -(R : ℤ) + (idx : ℤ) = j := by dsimp [idx]; omega
    rw [Subshift.coe_restrictShift, shift_apply, hid1, hedge, hid2]
  have hind : ∀ S : Finset V', ∃ W : List A, 0 < W.length ∧
      W ∈ biLanguage (H.presentedShift : Set (ℤ → A)) ∧
      ∀ v ∈ S, ∀ z : Z, H.src (z.1 0) = v →
        List.ofFn (fun i : Fin W.length ↦ H.label (z.1 (i.1 : ℤ))) ≠ W := by
    intro S; induction S using Finset.induction with
    | empty =>
      exact ⟨w₀.label, by simpa using hM,
        (hH_sc.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil
          (List.length_pos_iff.mp (by simpa using hM))).mpr
          ⟨walkCast (by simp) w₀, walkCast_label _ _⟩,
        fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩
    | @insert v₀ S hv₀ ih =>
      obtain ⟨W, hWpos, hWmem, hWforb⟩ := ih
      by_cases hex : ∃ z : Z, H.src (z.1 0) = v₀ ∧
          List.ofFn (fun i : Fin W.length ↦ H.label (z.1 (i.1 : ℤ))) = W
      · obtain ⟨z, hzsrc, hzlbl⟩ := hex
        let q₀ : H.Walk W.length := LabeledGraph.Walk.ofEdgeShift (hZ_le z.2) 0 W.length
        let v₁ : V' := q₀.tgt hWpos
        have hv₁_src : H.src (z.1 (W.length : ℤ)) = v₁ := by
          have hs := LabeledGraph.mem_edgeShift_iff.mp (hZ_le z.2) ((W.length - 1 : ℕ) : ℤ)
          rw [show ((W.length - 1 : ℕ) : ℤ) + 1 = (W.length : ℤ) by omega] at hs
          simpa [q₀, v₁, LabeledGraph.Walk.tgt_apply] using hs.symm
        obtain ⟨k, hk, ⟨p⟩⟩ :=
          LabeledGraph.hasPosPath_iff.mp ((LabeledGraph.isStronglyConnected_iff.mp hH_sc).2 v₁ u₀)
        let qa : H.AnchoredWalk v₀ v₁ W.length :=
          ⟨q₀, fun _ ↦ by simpa [q₀] using hzsrc, fun _ ↦ rfl, fun h0 ↦ absurd h0 hWpos.ne'⟩
        let Wa : H.AnchoredWalk v₀ (w₀.tgt hM) ((W.length + k) + M) :=
          (qa.append p).append ⟨w₀, fun _ ↦ rfl, fun _ ↦ rfl, fun h0 ↦ absurd h0 hM.ne'⟩
        let W' : List A := W ++ p.toWalk.label ++ w₀.label
        have hq₀lbl : q₀.label = W := by simpa [q₀, LabeledGraph.Walk.label_def] using hzlbl
        have hWa_lbl : Wa.toWalk.label = W' := by
          simp only [Wa, W', qa, LabeledGraph.AnchoredWalk.label_append, hq₀lbl]
        have hW'len : W'.length = (W.length + k) + M := by simp [W', add_assoc]
        refine ⟨W', by omega,
          (hH_sc.isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil
            (List.length_pos_iff.mp (by omega))).mpr
            ⟨walkCast hW'len.symm Wa.toWalk, (walkCast_label _ _).trans hWa_lbl⟩,
          fun v hv z' hz'src hz'lbl ↦ ?_⟩
        have hz'W : List.ofFn (fun i : Fin W.length ↦ H.label (z'.1 (i.1 : ℤ))) = W := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          have h1 := getElem_of_ofFn_eq hz'lbl i (by simp [W']; omega); dsimp only at h1
          simp only [List.getElem_ofFn]
          rwa [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simpa using hi)] at h1
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · let q' : H.Walk W.length := LabeledGraph.Walk.ofEdgeShift (hZ_le z'.2) 0 W.length
          have hq'q₀ : q' = q₀ := hH_rr.walk_eq_of_src_eq_of_label_eq
            (fun _ ↦ by simpa [q', q₀] using hz'src.trans hzsrc.symm)
            ((by simpa [q', LabeledGraph.Walk.label_def] using hz'W : q'.label = W).trans
              hq₀lbl.symm)
          have hz'v₁ : H.src (z'.1 (W.length : ℤ)) = v₁ := by
            have hs := LabeledGraph.mem_edgeShift_iff.mp (hZ_le z'.2) ((W.length - 1 : ℕ) : ℤ)
            rw [show ((W.length - 1 : ℕ) : ℤ) + 1 = (W.length : ℤ) by omega] at hs
            have ht : q'.tgt hWpos = v₁ := by rw [hq'q₀]
            rw [LabeledGraph.Walk.tgt_apply] at ht
            simp only [q', LabeledGraph.Walk.edges_ofEdgeShift, zero_add] at ht
            exact hs.symm.trans ht
          let p' : H.Walk k := LabeledGraph.Walk.ofEdgeShift (hZ_le z'.2) (W.length : ℤ) k
          have hp'p : p' = p.toWalk := hH_rr.walk_eq_of_src_eq_of_label_eq
            (fun _ ↦ by simpa [p'] using hz'v₁.trans (p.src_eq hk).symm)
            (by
              refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
              have hik : i < k := by simpa using hi
              have h1 := getElem_of_ofFn_eq hz'lbl (W.length + i) (by simp [W']; omega)
              dsimp only at h1
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (Nat.le_add_right _ _)] at h1
              simp only [Nat.add_sub_cancel_left] at h1
              simpa [p', Nat.cast_add, hik] using h1)
          have hz'u₀ : H.src (z'.1 ((W.length + k : ℕ) : ℤ)) = u₀ := by
            have hs := LabeledGraph.mem_edgeShift_iff.mp (hZ_le z'.2)
              ((W.length + k - 1 : ℕ) : ℤ)
            rw [show ((W.length + k - 1 : ℕ) : ℤ) + 1 = ((W.length + k : ℕ) : ℤ) by omega] at hs
            have ht : p'.tgt hk = u₀ := by rw [hp'p]; exact p.tgt_eq hk
            rw [LabeledGraph.Walk.tgt_apply] at ht
            simp only [p', LabeledGraph.Walk.edges_ofEdgeShift, show (W.length : ℤ) +
              ((k - 1 : ℕ) : ℤ) = ((W.length + k - 1 : ℕ) : ℤ) by omega] at ht
            exact hs.symm.trans ht
          have hw₀lbl : List.ofFn (fun i : Fin M ↦
              H.label ((Z.restrictShift ((W.length + k : ℕ) : ℤ) z').1 (i.1 : ℤ))) =
              w₀.label := by
            refine List.ext_getElem (by simp [M]) fun i hi _ ↦ ?_
            have hiM : i < M := by simpa [M] using hi
            have h1 := getElem_of_ofFn_eq hz'lbl ((W.length + k) + i) (by simp [W']; omega)
            dsimp only at h1
            have hlenpk : (W ++ p.toWalk.label).length = W.length + k := by simp
            rw [List.getElem_append_right (by omega)] at h1
            simp only [hlenpk, Nat.add_sub_cancel_left] at h1
            simp only [List.getElem_ofFn, Subshift.coe_restrictShift, shift_apply]
            rwa [show ((W.length + k + i : ℕ) : ℤ) =
              ((W.length + k : ℕ) : ℤ) + (i : ℤ) by omega] at h1
          exact hw₀_forb (Z.restrictShift ((W.length + k : ℕ) : ℤ) z')
            (by simpa [Subshift.coe_restrictShift, shift_apply] using hz'u₀) hw₀lbl
        · exact hWforb v hvS z' hz'src hz'W
      · refine ⟨W, hWpos, hWmem, fun v hv z' hz'src hz'lbl ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hex ⟨z', hz'src, hz'lbl⟩
        · exact hWforb v hvS z' hz'src hz'lbl
  let _ : Fintype V' := Fintype.ofFinite V'
  obtain ⟨W, _, hWmem, hWforb⟩ := hind Finset.univ
  obtain ⟨y, hy, hyW⟩ := mem_biLanguage_iff.mp hWmem
  obtain ⟨z, hzZ, hzy⟩ := hZ_surj ⟨y, hy⟩
  refine hWforb (H.src (z 0)) (Finset.mem_univ _) ⟨z, hzZ⟩ rfl (hyW ▸ List.ext_getElem
    (by simp) fun i hi _ ↦ ?_)
  simpa [show i < W.length by simpa using hi, oneBlockCode_apply] using congrFun hzy (i : ℤ)

/-- **Proposition**: Any right-closing factor map from an irreducible SFT
`X` onto an irreducible sofic shift `Y` lifts through the minimal right-resolving presentation
`G` of `Y`. -/
theorem prop_20_11_25 {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (_hY : Y.IsSofic) (_hY_irr : Y.IsIrreducible)
    {V : Type u₁} {E : Type v₁} [Finite V] [Finite E]
    [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} (hG : IsMinimalRightResolvingPresentation G Y)
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType) (hX_irr : X.IsIrreducible)
    {π : X → Y} (hπ : X.IsFactorMap Y π) (hrc : X.IsRightClosing Y π) :
    ∃ ρ : X → G.edgeShift, X.IsMorphism G.edgeShift ρ ∧
      ∀ x : X, (G.labelMap (ρ x) : ℤ → A) = (π x : ℤ → A) := by
  obtain ⟨_, _, _, _, _, _, H, ψ, hHess, hHrr, hHpres, hψcode⟩ := lemma_05_05_25x hX hπ hrc
  have hH_sc : H.IsStronglyConnected := hHess.isIrreducible_edgeShift_iff_isStronglyConnected.mp
    (isIrreducible_of_isFactorMap ψ.isFactorMap hX_irr)
  have hM : IsMinimalRightResolvingPresentation (mergedGraph H) Y :=
    isMinimalRightResolvingPresentation_iff.mpr
      ⟨mergedGraph_isStronglyConnected hH_sc, mergedGraph_isRightResolving hHrr,
        mergedGraph_isFollowerSeparated hHrr hHess.hasNoSinks,
        (presentedShift_mergedGraph hHrr hHess.hasNoSinks).trans hHpres⟩
  let φ : LabeledGraphHom H G := (hM.equiv hG).toHom.comp (mergedGraphHom H)
  refine ⟨φ.edgeShiftMap ∘ ψ, φ.isMorphism_edgeShiftMap.comp ψ.isMorphism, fun x ↦ ?_⟩
  rw [Function.comp_apply, G.coe_labelMap, φ.oneBlockCode_label_edgeShiftMap (ψ x), hψcode x]

/-- **Lemma**: in any irreducible subshift `Y` over a finite discrete
alphabet, the doubly transitive points of `Y` are dense in `Y`. -/
theorem lemma_21_06_26 {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsIrreducible) :
    Dense {y : Y | Y.IsDoublyTransitivePoint y} :=
  hY.dense_setOf_isDoublyTransitivePoint

/-- **Proposition (`\label{20-11-25a}`, general irreducible sofic `Y`)**: Characterization of the
minimal right-resolving cover of an irreducible sofic shift `Y` up to conjugacy. -/
theorem prop_20_11_25a {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    {V : Type u₁} {E : Type v₁} [Finite V] [Finite E]
    [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} (hG : IsMinimalRightResolvingPresentation G Y)
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType)
    {π : X → Y} (hπ : X.IsFactorMap Y π) :
    (∃ φ : SubshiftEquiv X G.edgeShift,
      ∀ x : X, (G.labelMap (φ x) : ℤ → A) = (π x : ℤ → A)) ↔
      X.IsIrreducible ∧
      X.IsRightClosing Y π ∧
      InjOn π {x : X | X.IsDoublyTransitivePoint x} ∧
      (∀ (C : Type v) [TopologicalSpace C] [DiscreteTopology C] [Finite C] [Inhabited C]
        (X' : Subshift C ℤ), X'.IsOfFiniteType → X'.IsIrreducible →
        ∀ π' : X' → Y, X'.IsFactorMap Y π' → X'.IsRightClosing Y π' →
          ∃ ρ : X' → X, X'.IsMorphism X ρ ∧ ∀ x' : X', π (ρ x') = π' x') := by
  obtain ⟨hG_sc, hG_rr, _, hG_pres⟩ := isMinimalRightResolvingPresentation_iff.mp hG
  constructor
  · rintro ⟨φ, hφ⟩
    have hX_irr : X.IsIrreducible := isIrreducible_of_isFactorMap φ.symm.isFactorMap
      ((hG_sc.isEssential.isIrreducible_edgeShift_iff_isStronglyConnected).mpr hG_sc)
    let f : G.edgeShift → Y := fun z ↦ ⟨(G.labelMap z).1, hG_pres.le (G.labelMap z).2⟩
    have hrc : X.IsRightClosing Y π := by
      rw [show π = f ∘ φ from funext fun x ↦ Subtype.ext (hφ x).symm]
      exact (Subshift.isRightClosing_comp_subshiftEquiv_iff φ).mpr
        (hG_rr.isRightClosing_of_oneBlockCode fun z ↦ G.coe_labelMap z)
    have hinj : InjOn π {x : X | X.IsDoublyTransitivePoint x} := fun x₁ hx₁ x₂ hx₂ h12 ↦
      EquivLike.injective φ <| hG.injOn_isDoublyTransitivePoint
        (φ.isFactorMap.isDoublyTransitivePoint hx₁) (φ.isFactorMap.isDoublyTransitivePoint hx₂)
        (Subtype.ext <| (hφ x₁).trans ((congrArg Subtype.val h12).trans (hφ x₂).symm))
    refine ⟨hX_irr, hrc, hinj, fun C _ _ _ _ X' hX' hX'_irr π' hπ' hrc' ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀_morf, hρ₀_lbl⟩ := prop_20_11_25 hY hY_irr hG hX' hX'_irr hπ' hrc'
    refine ⟨φ.symm ∘ ρ₀, φ.symm.isMorphism.comp hρ₀_morf, fun x' ↦ Subtype.ext ?_⟩
    have h1 := (hφ (φ.symm (ρ₀ x'))).symm; rw [φ.apply_symm_apply] at h1
    exact h1.trans (hρ₀_lbl x')
  · rintro ⟨hX_irr, hrc, hinj, hmin⟩
    obtain ⟨ρ, hρ_morf, hρ_lbl⟩ := prop_20_11_25 hY hY_irr hG hX hX_irr hπ hrc
    obtain ⟨hρc, hρe⟩ := Subshift.isMorphism_iff.mp hρ_morf
    let _ := (hY.finite_twoSidedFischerVertex_and_edge).1
    let _ := (hY.finite_twoSidedFischerVertex_and_edge).2
    let _ : TopologicalSpace (TwoSidedFischerEdge (Y : Set (ℤ → A))) := ⊥
    let _ : DiscreteTopology (TwoSidedFischerEdge (Y : Set (ℤ → A))) := ⟨rfl⟩
    let F := twoSidedFischerGraph (Y : Set (ℤ → A))
    have hF := twoSidedFischerGraph_isMinimalRightResolvingPresentation hY hY_irr
    obtain ⟨hF_sc, hF_rr, _, hF_pres⟩ := isMinimalRightResolvingPresentation_iff.mp hF
    obtain ⟨vF⟩ := (LabeledGraph.isStronglyConnected_iff.mp hF_sc).1
    obtain ⟨eF, _⟩ := (LabeledGraph.hasNoSinks_iff.mp hF_sc.isEssential.hasNoSinks) vF
    let _ : Inhabited (TwoSidedFischerEdge (Y : Set (ℤ → A))) := ⟨eF⟩
    let πF : F.edgeShift → Y := fun z ↦
      ⟨oneBlockCode F.label z.1,
        hF_pres.le (LabeledGraph.mem_presentedShift_iff.mpr ⟨z.1, z.2, rfl⟩)⟩
    have hπF_fac : F.edgeShift.IsFactorMap Y πF := Subshift.isFactorMap_iff.mpr
      ⟨Subshift.isMorphism_iff.mpr
          ⟨((continuous_oneBlockCode_of_discrete F.label).comp continuous_subtype_val).subtype_mk _,
            fun k z ↦ Subtype.ext (oneBlockCode_shift F.label k z.1)⟩,
        fun y ↦ by
          obtain ⟨z, hz⟩ :=
            (Subshift.isFactorMap_iff.mp F.isFactorMap_labelMap).2 ⟨y.1, hF_pres.ge y.2⟩
          exact ⟨z, Subtype.ext ((F.coe_labelMap z).symm.trans (congrArg Subtype.val hz))⟩⟩
    obtain ⟨ρ₀, hρ₀_morf, hρ₀_lbl⟩ := hmin (TwoSidedFischerEdge (Y : Set (ℤ → A)))
      F.edgeShift F.edgeShift_isOfFiniteType
      ((hF_sc.isEssential.isIrreducible_edgeShift_iff_isStronglyConnected).mpr hF_sc)
      πF hπF_fac (hF_rr.isRightClosing_of_oneBlockCode fun _ ↦ rfl)
    let eGF : LabeledGraphEquiv G F := hG.equiv hF
    let ρ' : G.edgeShift → X := ρ₀ ∘ eGF.edgeShiftEquiv
    have hρ'_morf : G.edgeShift.IsMorphism X ρ' := hρ₀_morf.comp eGF.edgeShiftEquiv.isMorphism
    obtain ⟨hρ'c, hρ'e⟩ := Subshift.isMorphism_iff.mp hρ'_morf
    have hρ'_lbl : ∀ z : G.edgeShift, (π (ρ' z) : ℤ → A) = (G.labelMap z : ℤ → A) := fun z ↦ by
      change (π (ρ₀ (eGF.edgeShiftEquiv z)) : ℤ → A) = (G.labelMap z : ℤ → A)
      rw [hρ₀_lbl]; dsimp only [πF]; rw [eGF.oneBlockCode_label_edgeShiftEquiv, G.coe_labelMap]
    have hright : ∀ z : G.edgeShift, ρ (ρ' z) = z := fun z ↦
      congrFun (Continuous.ext_on hG.dense_unique_preimage_labelMap (hρc.comp hρ'c) continuous_id
        fun w hw ↦ by
          have hmem : ρ (ρ' w) ∈ G.labelMap ⁻¹' {G.labelMap w} :=
            Subtype.ext ((hρ_lbl (ρ' w)).trans (hρ'_lbl w))
          rwa [hw] at hmem) z
    have hρ_fac : X.IsFactorMap G.edgeShift ρ :=
      Subshift.isFactorMap_iff.mpr ⟨hρ_morf, fun z ↦ ⟨ρ' z, hright z⟩⟩
    have hρ'_surj : Surjective ρ' := by
      obtain ⟨V', E', _, _, _, _, H, ψ, hHess, hHrr, hHpres, hψcode⟩ :=
        lemma_05_05_25x hX hπ hrc
      have hH_sc : H.IsStronglyConnected := hHess.isIrreducible_edgeShift_iff_isStronglyConnected.mp
        (isIrreducible_of_isFactorMap ψ.isFactorMap hX_irr)
      let Φ : G.edgeShift → (ℤ → E') := fun z ↦ (ψ (ρ' z)).1
      let Z : Subshift E' ℤ := G.edgeShift.imageOfMorphism Φ
        (continuous_subtype_val.comp (ψ.continuous.comp hρ'c))
        fun k z ↦ by simp [Φ, hρ'e k z, ψ.map_restrictShift]
      have hZ_eq : Z = H.edgeShift := eq_edgeShift_of_isStronglyConnected_of_surjective hH_sc hHrr
        (by rintro _ ⟨z, rfl⟩; exact (ψ (ρ' z)).2) fun y ↦ by
          obtain ⟨z₀, hz₀⟩ := (Subshift.isFactorMap_iff.mp G.isFactorMap_labelMap).2
            ⟨y.1, hG_pres.ge (hHpres.le y.2)⟩
          exact ⟨Φ z₀, ⟨z₀, rfl⟩, by
            rw [show Φ z₀ = (ψ (ρ' z₀)).1 from rfl, hψcode (ρ' z₀), hρ'_lbl z₀,
              congrArg Subtype.val hz₀]⟩
      exact fun x ↦ let ⟨z, hz⟩ := hZ_eq.ge (ψ x).2; ⟨z, EquivLike.injective ψ (Subtype.ext hz)⟩
    have hρ'_fac : G.edgeShift.IsFactorMap X ρ' := Subshift.isFactorMap_iff.mpr ⟨hρ'_morf, hρ'_surj⟩
    have hleft : ∀ x : X, ρ' (ρ x) = x := fun x ↦
      congrFun (Continuous.ext_on hX_irr.dense_setOf_isDoublyTransitivePoint (hρ'c.comp hρc)
        continuous_id fun y hy ↦ hinj
          (hρ'_fac.isDoublyTransitivePoint (hρ_fac.isDoublyTransitivePoint hy)) hy
          (Subtype.ext <| (hρ'_lbl (ρ y)).trans (hρ_lbl y))) x
    exact ⟨SubshiftEquiv.ofEquiv ⟨ρ, ρ', hleft, hright⟩ hρc hρ'c hρe, hρ_lbl⟩

/-- **Proposition (`\label{20-11-25a}`, SFT specialization)**: Characterization of the minimal
right-resolving cover of an irreducible SFT `Y` up to conjugacy. -/
theorem prop_20_11_25a_of_sft {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {Y : Subshift A ℤ} (hY : Y.IsOfFiniteType) (hY_irr : Y.IsIrreducible)
    {V : Type u₁} {E : Type v₁} [Finite V] [Finite E]
    [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} (hG : IsMinimalRightResolvingPresentation G Y)
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType)
    {π : X → Y} (hπ : X.IsFactorMap Y π) :
    (∃ φ : SubshiftEquiv X G.edgeShift,
      ∀ x : X, (G.labelMap (φ x) : ℤ → A) = (π x : ℤ → A)) ↔
      X.IsIrreducible ∧
      X.IsRightClosing Y π ∧
      InjOn π {x : X | X.IsDoublyTransitivePoint x} ∧
      (∀ (C : Type v) [TopologicalSpace C] [DiscreteTopology C] [Finite C] [Inhabited C]
        (X' : Subshift C ℤ), X'.IsOfFiniteType → X'.IsIrreducible →
        ∀ π' : X' → Y, X'.IsFactorMap Y π' → X'.IsRightClosing Y π' →
          ∃ ρ : X' → X, X'.IsMorphism X ρ ∧ ∀ x' : X', π (ρ x') = π' x') :=
  prop_20_11_25a hY.isSofic hY_irr hG hX hπ

end MinimalRightResolvingCover

/-! ### 2. Regularity characterization & future-cover universal property (§3.2) -/

section RegularCodesAndFutureCover

private theorem exists_regular_backward_walk {V : Type u} {E : Type v} {A : Type w}
    [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {H : LabeledGraph V E A} (hreg : IsRegularGraph H) (v : V) :
    ∃ (u : V) (M : ℕ) (_ : 0 < M) (w : H.AnchoredWalk u v M),
      twoSidedWordFollowerSet (H.presentedShift : Set (ℤ → A)) w.toWalk.label =
        H.vertexFollowerSet v := by
  obtain ⟨z, hz, hztgt, hzeq⟩ := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
  obtain ⟨M, hM, hstab⟩ := lemma_27e_09_25 H.presentedShift_isSofic
    (LabeledGraph.mem_presentedShift_iff.mpr ⟨z, hz, rfl⟩)
  let w₀ : H.Walk M := LabeledGraph.Walk.ofEdgeShift hz (-(M : ℤ)) M
  let w : H.AnchoredWalk (w₀.src hM) v M :=
    ⟨w₀, fun _ ↦ rfl, fun _ ↦ by
      simp only [w₀, LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.edges_ofEdgeShift]
      rwa [show -(M : ℤ) + ((M - 1 : ℕ) : ℤ) = -1 by omega], fun h0 ↦ absurd h0 hM.ne'⟩
  have hlbl : w.toWalk.label =
      List.ofFn fun i : Fin M ↦ (oneBlockCode H.label z) (-(M : ℤ) + (i.1 : ℤ)) :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp [w, w₀, oneBlockCode_apply]
  exact ⟨w₀.src hM, M, hM, w, by rw [hlbl, hstab M le_rfl, ← hzeq]⟩

private theorem rayFollowerSet_eq_propagate_forward {V : Type u} {E : Type v} {A : Type w}
    [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) {y : ℤ → E} (hy : y ∈ H.edgeShift)
    (m : ℤ)
    (hm : H.vertexFollowerSet (H.tgt (y m)) =
      rayFollowerSet (H.presentedShift : Set (ℤ → A)) (shift (m + 1) (oneBlockCode H.label y))) :
    ∀ n : ℕ, H.vertexFollowerSet (H.tgt (y (m + (n : ℤ)))) =
      rayFollowerSet (H.presentedShift : Set (ℤ → A))
        (shift (m + (n : ℤ) + 1) (oneBlockCode H.label y)) := fun n ↦ by
  induction n with
  | zero => simpa using hm
  | succ k ih =>
    have hstep := (LabeledGraph.mem_edgeShift_iff.mp hy (m + (k : ℤ))).symm
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 by omega]
    rw [← hrr.seqLeftQuotient_vertexFollowerSet (y (m + (k : ℤ) + 1)), hstep, ih]
    exact (rayFollowerSet_shift_int_succ (fun j _ hx ↦ H.presentedShift.mapsTo j hx)
      (oneBlockCode H.label y) (m + (k : ℤ) + 1)).symm

/-- **Lemma**: On a finite regular right-resolving graph `H`, every
bi-infinite edge ray `x ∈ X_H` can be modified before `-N` to produce a regular ray
`y ∈ \mathcal{R}(L_H)` agreeing with `x` on `[-N, ∞)`. -/
theorem lemma_17_11_25g {V : Type u} {E : Type v} {A : Type w}
    [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {H : LabeledGraph V E A} (hrr : H.IsRightResolving) (hreg : IsRegularGraph H)
    (x : H.edgeShift) (N : ℕ) :
    ∃ y ∈ regularRays H, ∀ i : ℤ, -(N : ℤ) ≤ i → y.1 i = x.1 i := by
  classical
  choose stepV stepLen stepLen_pos stepWalk stepFoll using
    fun v : V ↦ exists_regular_backward_walk hreg v
  let vertSeq : ℕ → V := Nat.rec (H.src (x.1 (-(N : ℤ)))) fun _ v ↦ stepV v
  let cumLen : ℕ → ℕ := Nat.rec 0 fun k s ↦ s + stepLen (vertSeq k)
  let bdry : ℕ → ℤ := fun k ↦ -(N : ℤ) - (Nat.cast (cumLen k) : ℤ)
  have hbdry_succ : ∀ k : ℕ, bdry (k + 1) = bdry k - (Nat.cast (stepLen (vertSeq k)) : ℤ) :=
    fun k ↦ by change -(N : ℤ) - (Nat.cast (cumLen k + stepLen (vertSeq k)) : ℤ) = _
               dsimp only [bdry]; push_cast; ring
  have hcum_lt : ∀ k : ℕ, cumLen k < cumLen (k + 1) := fun k ↦ by
    change cumLen k < cumLen k + stepLen (vertSeq k); have := stepLen_pos (vertSeq k); omega
  have hcum_ge : ∀ k : ℕ, k ≤ cumLen k := fun k ↦ by
    induction k with | zero => exact le_rfl | succ k ih => have := hcum_lt k; omega
  have hbdry_lt : ∀ k : ℕ, bdry (k + 1) < bdry k := fun k ↦ by
    rw [hbdry_succ]; have := stepLen_pos (vertSeq k); omega
  have hbdry_anti : Antitone bdry := antitone_nat_of_succ_le fun k ↦ (hbdry_lt k).le
  have hex_k : ∀ i : ℤ, i < -(N : ℤ) → ∃ k : ℕ, bdry (k + 1) ≤ i := fun i hi ↦
    ⟨(-(N : ℤ) - i).toNat, by have := hcum_ge ((-(N : ℤ) - i).toNat + 1); dsimp only [bdry]; omega⟩
  let blkIdx : ∀ {i : ℤ}, i < -(N : ℤ) → ℕ := fun hi ↦ Nat.find (hex_k _ hi)
  have hblk_spec : ∀ {i : ℤ} (hi : i < -(N : ℤ)),
      bdry (blkIdx hi + 1) ≤ i ∧ i < bdry (blkIdx hi) := fun {i} hi ↦ by
    refine ⟨Nat.find_spec (hex_k i hi), ?_⟩
    rcases Nat.eq_zero_or_pos (blkIdx hi) with h0 | hpos
    · simpa [bdry, h0, cumLen] using hi
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hmin : ¬ bdry (m + 1) ≤ i :=
        Nat.find_min (hex_k i hi) (m := m) (by change Nat.find (hex_k i hi) = m + 1 at hm; omega)
      rw [hm]; exact not_le.mp hmin
  have hblk_uniq : ∀ {i : ℤ} (hi : i < -(N : ℤ)) {k : ℕ},
      bdry (k + 1) ≤ i → i < bdry k → blkIdx hi = k := fun {i} hi k hk1 hk2 ↦ by
    refine le_antisymm (Nat.find_le hk1) ?_; by_contra hlt
    have := hbdry_anti (show blkIdx hi + 1 ≤ k by omega); have := (hblk_spec hi).1; omega
  let yf : ℤ → E := fun i ↦ if hi : -(N : ℤ) ≤ i then x.1 i else
    let hi' : i < -(N : ℤ) := not_le.mp hi; let k : ℕ := blkIdx hi'
    let r : ℕ := (i - bdry (k + 1)).toNat
    (stepWalk (vertSeq k)).toWalk.edges ⟨r, by
      have hk := hblk_spec hi'; change bdry (k + 1) ≤ i ∧ i < bdry k at hk
      have hstep := hbdry_succ k; dsimp only [r]; omega⟩
  have hyf_blk : ∀ (k r : ℕ) (hr : r < stepLen (vertSeq k)),
      yf (bdry (k + 1) + (r : ℤ)) = (stepWalk (vertSeq k)).toWalk.edges ⟨r, hr⟩ := by
    intro k r hr; have hstep_b := hbdry_succ k
    have hi_lt : bdry (k + 1) + (r : ℤ) < -(N : ℤ) := by
      have : bdry k ≤ bdry 0 := hbdry_anti (Nat.zero_le k)
      change bdry k ≤ -(N : ℤ) - (Nat.cast (cumLen 0) : ℤ) at this
      dsimp only [cumLen] at this; omega
    have hk_eq : blkIdx hi_lt = k := hblk_uniq hi_lt (by omega) (by omega)
    simp only [yf, not_le.mpr hi_lt, ↓reduceDIte]
    have h_edge : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (r₁ r₂ : ℕ)
        (h₁ : r₁ < stepLen (vertSeq k₁)) (h₂ : r₂ < stepLen (vertSeq k₂)),
        r₁ = r₂ → (stepWalk (vertSeq k₁)).toWalk.edges ⟨r₁, h₁⟩ =
          (stepWalk (vertSeq k₂)).toWalk.edges ⟨r₂, h₂⟩ := by rintro _ _ rfl _ _ _ _ rfl; rfl
    exact h_edge hk_eq _ r _ hr (by simp [hk_eq])
  have hyf_src_bdry : ∀ k : ℕ, H.src (yf (bdry k)) = vertSeq k := fun k ↦ by
    cases k with
    | zero => rw [show bdry 0 = -(N : ℤ) by simp [bdry, cumLen]]; simp [yf, vertSeq]
    | succ m =>
      have h0 : 0 < stepLen (vertSeq m) := stepLen_pos (vertSeq m)
      have h1 := hyf_blk m 0 h0; rw [Nat.cast_zero, add_zero] at h1
      rw [h1, ← LabeledGraph.Walk.src_apply]; exact (stepWalk (vertSeq m)).src_eq h0
  have hyf_edge : yf ∈ H.edgeShift := by
    rw [LabeledGraph.mem_edgeShift_iff]; intro i
    by_cases hi : -(N : ℤ) ≤ i
    · simp only [yf, hi, show -(N : ℤ) ≤ i + 1 by omega, ↓reduceDIte]
      exact LabeledGraph.mem_edgeShift_iff.mp x.2 i
    · have hi' : i < -(N : ℤ) := not_le.mp hi
      obtain ⟨hk1, hk2⟩ := hblk_spec hi'; let k := blkIdx hi'
      change bdry (k + 1) ≤ i at hk1; change i < bdry k at hk2
      have hstep_b := hbdry_succ k; let r : ℕ := (i - bdry (k + 1)).toNat
      have hr : r < stepLen (vertSeq k) := by dsimp [r]; omega
      rw [show i = bdry (k + 1) + (r : ℤ) by dsimp [r]; omega, hyf_blk k r hr]
      by_cases hr1 : r + 1 < stepLen (vertSeq k)
      · rw [show bdry (k + 1) + (r : ℤ) + 1 = bdry (k + 1) + ((r + 1 : ℕ) : ℤ) by omega,
          hyf_blk k (r + 1) hr1]
        exact (stepWalk (vertSeq k)).toWalk.adj r hr1
      · rw [show bdry (k + 1) + (r : ℤ) + 1 = bdry k by omega, hyf_src_bdry k]
        have htgt := (stepWalk (vertSeq k)).tgt_eq (stepLen_pos (vertSeq k))
        rw [LabeledGraph.Walk.tgt_apply] at htgt
        simpa [show r = stepLen (vertSeq k) - 1 by omega] using htgt
  let y : H.edgeShift := ⟨yf, hyf_edge⟩
  have hy_reg : y ∈ regularRays H := by
    rw [lemma_02_09_25x hrr y]; intro j
    let m : ℕ := (-(N : ℤ) - j).toNat
    have hmj : -(N : ℤ) - (m : ℤ) ≤ j := by dsimp only [m]; omega
    have hle : bdry (m + 1) - 1 ≤ j := by have := hcum_ge (m + 1); dsimp only [bdry]; omega
    have hbd_eq : H.vertexFollowerSet (H.tgt (y.1 (bdry (m + 1) - 1))) =
        rayFollowerSet (H.presentedShift : Set (ℤ → A))
          (shift (bdry (m + 1)) (oneBlockCode H.label y.1)) := by
      have htgt_eq : H.tgt (y.1 (bdry (m + 1) - 1)) = vertSeq (m + 1) := by
        have h1 := LabeledGraph.mem_edgeShift_iff.mp y.2 (bdry (m + 1) - 1)
        rw [show bdry (m + 1) - 1 + 1 = bdry (m + 1) by omega] at h1
        exact h1.trans (hyf_src_bdry (m + 1))
      refine Subset.antisymm (by
        simpa [oneBlockCode_shift] using vertexFollowerSet_subset_rayFollowerSet
          (H.edgeShift.mapsTo (bdry (m + 1)) y.2)
          (by simp only [shift_apply]; rw [← sub_eq_add_neg])) ?_
      let L : ℕ := stepLen (vertSeq (m + 1))
      have hinv : ∀ c : ℤ,
          MapsTo (shift c) (H.presentedShift : Set (ℤ → A)) (H.presentedShift : Set (ℤ → A)) :=
        fun c _ hc ↦ H.presentedShift.mapsTo c hc
      have hsub := rayFollowerSet_subset_twoSidedWordFollowerSet hinv
        (shift (bdry (m + 1)) (oneBlockCode H.label y.1)) L
      have hword : (List.ofFn fun i : Fin L ↦
          (shift (bdry (m + 1)) (oneBlockCode H.label y.1)) (-(L : ℤ) + (i.1 : ℤ))) =
          (stepWalk (vertSeq (m + 1))).toWalk.label := by
        refine List.ext_getElem (by simp [L]) fun i hi _ ↦ ?_
        simp only [List.getElem_ofFn, shift_apply, oneBlockCode_apply,
          LabeledGraph.Walk.getElem_label]
        rw [show bdry (m + 1) + (-(L : ℤ) + (i : ℤ)) = bdry (m + 2) + (i : ℤ) by
          dsimp only [L]; rw [hbdry_succ (m + 1)]; ring]
        exact congrArg H.label (hyf_blk (m + 1) i (by simpa using hi))
      rw [hword, stepFoll (vertSeq (m + 1))] at hsub; exact htgt_eq.symm ▸ hsub
    have hprop := rayFollowerSet_eq_propagate_forward hrr y.2 (bdry (m + 1) - 1)
      (by simpa [sub_add_cancel] using hbd_eq) (j - (bdry (m + 1) - 1)).toNat
    rwa [show bdry (m + 1) - 1 + ((j - (bdry (m + 1) - 1)).toNat : ℤ) = j by omega] at hprop
  exact ⟨y, hy_reg, fun i hi ↦ by simp [y, yf, hi]⟩

/-- **Lemma**: An essential right-resolving finite labeled graph `H` is
regular if and only if `\mathcal{R}(L_H)` is dense in `X_H`. -/
theorem lemma_17_11_25h {V : Type u} {E : Type v} {A : Type w}
    [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {H : LabeledGraph V E A} (hess : H.IsEssential) (hrr : H.IsRightResolving) :
    IsRegularGraph H ↔ Dense (regularRays H) := by
  constructor
  · intro hreg; rw [dense_iff_inter_open]; rintro O hO_open ⟨x, hxO⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO_open
    obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hW x.1 hxO
    let N : ℕ := I.sup Int.natAbs
    obtain ⟨y, hy_reg, hagree⟩ := lemma_17_11_25g hrr hreg x N
    refine ⟨y, hpi fun i hi ↦ ?_, hy_reg⟩
    have hi_le : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
    change y.1 i ∈ s i; rw [hagree i (by omega)]; exact (hs i hi).2
  · intro hdense; rw [isRegularGraph_iff]; intro v
    obtain ⟨e, he⟩ := (LabeledGraph.hasNoSinks_iff.mp hess.hasNoSinks) v
    obtain ⟨x₀, hx₀, hx₀0⟩ :=
      hess.exists_mem_edgeShift_extending_walk (LabeledGraph.Walk.single H e) Nat.one_pos
    let O : Set H.edgeShift := Subtype.val ⁻¹' ((fun z : ℤ → E ↦ z 0) ⁻¹' {e})
    obtain ⟨y, hyO, hy_reg⟩ := dense_iff_inter_open.mp hdense O
      (((isOpen_discrete {e}).preimage (continuous_apply 0)).preimage continuous_subtype_val)
      ⟨⟨x₀, hx₀⟩, by simpa [O] using hx₀0 0⟩
    rw [← he, ← (hyO : y.1 0 = e)]; exact lemma_12_09_25b hrr hy_reg 0

/-- A morphism `π : X → Y` is a **regular code** if `\mathcal{R}(\pi)` is dense in `X`. -/
def Subshift.IsRegularCode {B : Type u} {A : Type v} [TopologicalSpace B] [TopologicalSpace A]
    (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) : Prop :=
  Dense (Subshift.regularPoints X Y π)

theorem Subshift.isRegularCode_def {B : Type u} {A : Type v} [TopologicalSpace B]
    [TopologicalSpace A] (X : Subshift B ℤ) (Y : Subshift A ℤ) (π : X → Y) :
    Subshift.IsRegularCode X Y π = Dense (Subshift.regularPoints X Y π) := by rfl

@[simp, grind =] theorem Subshift.isRegularCode_iff {B : Type u} {A : Type v}
    [TopologicalSpace B] [TopologicalSpace A] {X : Subshift B ℤ} {Y : Subshift A ℤ}
    {π : X → Y} : Subshift.IsRegularCode X Y π ↔ Dense (Subshift.regularPoints X Y π) := by rfl

/-- **Lemma**: Morphisms commuting over `Y` preserve regular points. -/
theorem lemma_18_11_25b {B₁ : Type u} {B₂ : Type v} {A : Type w}
    [TopologicalSpace B₁] [CompactSpace B₁] [TopologicalSpace B₂] [DiscreteTopology B₂]
    [TopologicalSpace A] {X : Subshift B₁ ℤ} {X' : Subshift B₂ ℤ} {Y : Subshift A ℤ}
    {π : X → Y} {π' : X' → Y} {ρ : X → X'}
    (hρ : X.IsMorphism X' ρ) (hcomm : ∀ x : X, π' (ρ x) = π x) :
    MapsTo ρ (Subshift.regularPoints X Y π) (Subshift.regularPoints X' Y π') := by
  intro x hx
  rw [Subshift.mem_regularPoints_iff, Subshift.isRegularPoint_iff] at hx ⊢
  intro y hy; rw [hcomm x] at hy; obtain ⟨z, hz, rfl⟩ := hx hy
  exact ⟨ρ z, hρ.mapsTo_unstableSet x hz, hcomm z⟩

/-- **Proposition**: Any regular right-closing factor map from an SFT `X`
onto `Y` lifts through the future cover `L_{\mathbb{K}(Y)} : X_{\mathbb{K}(Y)} → Y`. -/
theorem prop_18_11_25a {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType) {Y : Subshift A ℤ}
    {π : X → Y} (hπ : X.IsFactorMap Y π) (hrc : X.IsRightClosing Y π)
    (hreg : Subshift.IsRegularCode X Y π) :
    ∃ ρ : X → (futureCoverGraph (Y : Set (ℤ → A))).edgeShift,
      X.IsMorphism (futureCoverGraph (Y : Set (ℤ → A))).edgeShift ρ ∧
      ∀ x : X, futureCoverLabelMap Y (ρ x) = π x := by
  have _ : Finite (FutureCoverVertex (Y : Set (ℤ → A))) :=
    finite_futureCoverVertex (hX.isSofic.of_isFactorMap hπ)
  obtain ⟨_, _, _, _, _, _, G, ψ, hG_ess, hG_rr, hG_pres, hψ_code⟩ := lemma_05_05_25x hX hπ hrc
  have hmaps : MapsTo ψ (Subshift.regularPoints X Y π) (regularRays G) := by
    intro x hx
    rw [Subshift.mem_regularPoints_iff, Subshift.isRegularPoint_iff] at hx
    rw [mem_regularRays_iff, Subshift.isRegularPoint_iff]
    intro y' hy'
    obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hy')
    have hy_unst : (⟨y'.1, hG_pres ▸ y'.2⟩ : Y) ∈ Y.unstableSet (π x) :=
      Subshift.mem_unstableSet_iff.mpr (Subshift.isBackwardAsymptotic_iff.mpr ⟨N, fun i hi ↦ by
        have h1 := hN i hi; rwa [G.coe_labelMap, hψ_code x] at h1⟩)
    obtain ⟨z, hz, hzx⟩ := hx hy_unst
    refine ⟨ψ z, ψ.isMorphism.mapsTo_unstableSet x hz, Subtype.ext ?_⟩
    rw [G.coe_labelMap, hψ_code z, hzx]
  have hG_reg : IsRegularGraph G := (lemma_17_11_25h hG_ess hG_rr).mpr
    (((EquivLike.surjective ψ).denseRange.dense_image ψ.continuous
      (Subshift.isRegularCode_iff.mp hreg)).mono (image_subset_iff.mpr hmaps))
  obtain ⟨θ, _, _⟩ := lemma_02_09_25dx hG_rr hG_reg hG_pres
  exact ⟨θ.edgeShiftMap ∘ ψ, θ.isMorphism_edgeShiftMap.comp ψ.isMorphism, fun x ↦ Subtype.ext <| by
    rw [Function.comp_apply, coe_futureCoverLabelMap, θ.oneBlockCode_label_edgeShiftMap (ψ x),
      hψ_code x]⟩

/-- **Proposition**: Characterization of the future cover
`L_{\mathbb{K}(Y)} : X_{\mathbb{K}(Y)} → Y` up to conjugacy. -/
theorem prop_20_11_25ax {B : Type u} {A : Type v}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : Subshift B ℤ} (hX : X.IsOfFiniteType) {Y : Subshift A ℤ}
    {π : X → Y} (hπ : X.IsFactorMap Y π) :
    (∃ φ : SubshiftEquiv X (futureCoverGraph (Y : Set (ℤ → A))).edgeShift,
      ∀ x : X, futureCoverLabelMap Y (φ x) = π x) ↔
      Subshift.IsRegularCode X Y π ∧
      X.IsRightClosing Y π ∧
      InjOn π (Subshift.regularPoints X Y π) ∧
      (∀ (C : Type v) [TopologicalSpace C] [DiscreteTopology C] [Finite C] [Inhabited C]
        (X' : Subshift C ℤ), X'.IsOfFiniteType →
        ∀ π' : X' → Y, X'.IsFactorMap Y π' → X'.IsRightClosing Y π' →
          Subshift.IsRegularCode X' Y π' →
          ∃ ρ : X' → X, X'.IsMorphism X ρ ∧ ∀ x' : X', π (ρ x') = π' x') := by
  have _ : Finite (FutureCoverVertex (Y : Set (ℤ → A))) :=
    finite_futureCoverVertex (hX.isSofic.of_isFactorMap hπ)
  let K := futureCoverGraph (Y : Set (ℤ → A))
  have hreg_eq : regularRays K = Subshift.regularPoints K.edgeShift Y (futureCoverLabelMap Y) :=
    Set.ext fun _ ↦ (mem_regularRays_futureCoverGraph_iff Y).trans
      Subshift.mem_regularPoints_iff.symm
  constructor
  · rintro ⟨φ, hφ⟩
    have hdenseK : Dense (Subshift.regularPoints K.edgeShift Y (futureCoverLabelMap Y)) := by
      rw [← hreg_eq]; exact dense_regularRays_futureCoverGraph Y
    have hmaps_symm : MapsTo φ.symm (Subshift.regularPoints K.edgeShift Y (futureCoverLabelMap Y))
        (Subshift.regularPoints X Y π) :=
      lemma_18_11_25b φ.symm.isMorphism fun z ↦ by rw [← hφ (φ.symm z), φ.apply_symm_apply]
    have hreg : Subshift.IsRegularCode X Y π :=
      ((EquivLike.surjective φ.symm).denseRange.dense_image φ.symm.continuous hdenseK).mono
        (image_subset_iff.mpr hmaps_symm)
    have hrc : X.IsRightClosing Y π := by
      rw [show π = futureCoverLabelMap Y ∘ φ from funext fun x ↦ (hφ x).symm]
      exact (Subshift.isRightClosing_comp_subshiftEquiv_iff φ).mpr
        (isRightClosing_futureCoverLabelMap Y)
    have hinj : InjOn π (Subshift.regularPoints X Y π) := fun x₁ hx₁ x₂ hx₂ h12 ↦ by
      have hmaps_fwd := lemma_18_11_25b φ.isMorphism fun x ↦ hφ x
      exact EquivLike.injective φ <| lemma_02_09_25bx (futureCoverGraph_isRightResolving _)
        (lemma_02_10_24fx Y).2 (hreg_eq ▸ hmaps_fwd hx₁) (hreg_eq ▸ hmaps_fwd hx₂) <| Subtype.ext <|
          by rw [coe_futureCoverLabelMap_eq_labelMap, coe_futureCoverLabelMap_eq_labelMap,
            hφ x₁, hφ x₂, h12]
    refine ⟨hreg, hrc, hinj, fun C _ _ _ _ X' hX' π' hπ' hrc' hreg' ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀_morf, hρ₀_lbl⟩ := prop_18_11_25a hX' hπ' hrc' hreg'
    exact ⟨φ.symm ∘ ρ₀, φ.symm.isMorphism.comp hρ₀_morf, fun x' ↦ by
      rw [Function.comp_apply, ← hφ (φ.symm (ρ₀ x')), φ.apply_symm_apply, hρ₀_lbl x']⟩
  · rintro ⟨hreg, hrc, hinj, hmin⟩
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      let _ : Inhabited (FutureCoverEdge (Y : Set (ℤ → A))) := ⟨(alphaMap Y (π x₀)).1 0⟩
      obtain ⟨ρ, hρ_morf, hρ_lbl⟩ := prop_18_11_25a hX hπ hrc hreg
      obtain ⟨hρc, hρe⟩ := Subshift.isMorphism_iff.mp hρ_morf
      obtain ⟨ρ', hρ'_morf, hρ'_lbl⟩ := hmin (FutureCoverEdge (Y : Set (ℤ → A))) K.edgeShift
        K.edgeShift_isOfFiniteType (futureCoverLabelMap Y) (isFactorMap_futureCoverLabelMap Y)
        (isRightClosing_futureCoverLabelMap Y)
        (by rw [Subshift.isRegularCode_iff, ← hreg_eq]; exact dense_regularRays_futureCoverGraph Y)
      obtain ⟨hρ'c, _⟩ := Subshift.isMorphism_iff.mp hρ'_morf
      have hmaps_fwd := lemma_18_11_25b hρ_morf hρ_lbl
      have hmaps_bwd := lemma_18_11_25b hρ'_morf hρ'_lbl
      have hleft : ∀ x : X, ρ' (ρ x) = x := fun x ↦
        congrFun (Continuous.ext_on (Subshift.isRegularCode_iff.mp hreg)
          (hρ'c.comp hρc) continuous_id fun y hy ↦ hinj (hmaps_bwd (hmaps_fwd hy)) hy <| by
            change π (ρ' (ρ y)) = π y; rw [hρ'_lbl, hρ_lbl]) x
      have hright : ∀ z : K.edgeShift, ρ (ρ' z) = z := fun z ↦
        congrFun (Continuous.ext_on (dense_regularRays_futureCoverGraph Y)
          (hρc.comp hρ'c) continuous_id fun w hw ↦
            lemma_02_09_25bx (futureCoverGraph_isRightResolving _) (lemma_02_10_24fx Y).2
              (hreg_eq ▸ hmaps_fwd (hmaps_bwd (hreg_eq ▸ hw))) hw <| Subtype.ext <| by
                rw [coe_futureCoverLabelMap_eq_labelMap, coe_futureCoverLabelMap_eq_labelMap]
                exact congrArg Subtype.val ((hρ_lbl (ρ' w)).trans (hρ'_lbl w))) z
      exact ⟨SubshiftEquiv.ofEquiv ⟨ρ, ρ', hleft, hright⟩ hρc hρ'c hρe, hρ_lbl⟩
    · have _ : IsEmpty X := not_nonempty_iff.mp hne
      have _ : IsEmpty Y :=
        ⟨fun y ↦ let ⟨x, _⟩ := (Subshift.isFactorMap_iff.mp hπ).2 y; isEmptyElim x⟩
      have _ : IsEmpty (FutureCoverVertex (Y : Set (ℤ → A))) :=
        ⟨fun v ↦ let ⟨y, hy, _⟩ := v.2; isEmptyElim (⟨y, hy⟩ : Y)⟩
      have _ : IsEmpty (FutureCoverEdge (Y : Set (ℤ → A))) := ⟨fun e ↦ isEmptyElim e.src⟩
      have _ : IsEmpty K.edgeShift := ⟨fun z ↦ isEmptyElim (z.1 0)⟩
      exact ⟨SubshiftEquiv.ofEquiv (Equiv.equivOfIsEmpty X K.edgeShift)
        (continuous_iff_continuousAt.mpr isEmptyElim)
        (continuous_iff_continuousAt.mpr isEmptyElim) (fun _ ↦ isEmptyElim), isEmptyElim⟩

end RegularCodesAndFutureCover

end Papers.arxiv_2512_01368
