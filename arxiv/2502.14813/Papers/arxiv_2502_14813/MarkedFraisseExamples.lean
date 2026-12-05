module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.HyperbolicGraphs
public import Papers.arxiv_2502_14813.MetricAmalgamation

/-!
# Examples of Marked Fraïssé Classes: Classical Fraïssé Classes, Rado Graph, and Hrushovski Limits

Formalizes the Hrushovski-limit discussion (`hyperbolicUrysohn.tex:221-228`) and parts (1) and (2)
of `\label{examples marked}` (`hyperbolicUrysohn.tex:263-269`) of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`);
part (3) ($T_\infty$ subtrees) is formalized in `InfiniteTreeSubtrees.lean`:

1. **Classical Fraïssé classes and finite simple graphs (`\label{examples marked}` (1))**:
   - Any essentially countable class of finite metric spaces with a nonempty member satisfying
     `HasMetricHP`, `HasMetricJEP`, and `HasMetricAP` yields a marked Fraïssé class
     `markedClassOfMetricClass` by distinguishing all nonempty subsets, whose marked Fraïssé limit
     is universal and homogeneous (`isMetricUniversal_and_homogeneous_of_markedFraisseLimit`).
   - Encoding simple graphs metrically via `{0, 1, 2}`-distances (`adjMetricSpace`), the class of
     all finite nonempty simple graphs with nonempty induced subgraphs distinguished is a marked
     Fraïssé class whose limit recovers the countable universal-homogeneous Rado random graph
     (`radoGraph`, `exists_universal_homogeneous_radoGraph`).
2. **Hrushovski classes and limits (`hyperbolicUrysohn.tex:221-228`, `\label{examples marked}`
   (2))**:
   - Defines `IsMetricHrushovskiClass` with strong embeddings `IsStrongEmb` and well-founded strict
     strong-embedding order `StrictStrongEmbRel`, proves `isMarkedFraisse_hrushovskiMarkedClass`,
     establishes Hrushovski universality, the ambient strong-subspace characterization, and
     $\le$-homogeneity of its limit (`hrushovskiLimit_universal_and_homogeneous`), and instantiates
     `IsMetricHrushovskiClass` on finite nonempty rational-distance $\delta$-hyperbolic spaces
     (`isMetricHrushovskiClass_finiteRatDistDeltaHyperbolic`).

## Main declarations

- `IsMetricEssentiallyCountable`, `markedClassOfMetricClass`,
  `isMarkedFraisse_markedClassOfMetricClass`,
  `isMetricUniversal_and_homogeneous_of_markedFraisseLimit`
- `adjMetricSpace`, `finiteSimpleGraphMetricClass`, `isMarkedFraisse_finiteSimpleGraphMarkedClass`,
  `radoLimitSpace`, `radoGraph`, `exists_universal_homogeneous_radoGraph`
- `IsStrongEmb`, `StrictStrongEmbRel`, `IsMetricHrushovskiClass`, `hrushovskiMarkedClass`,
  `isMarkedFraisse_hrushovskiMarkedClass`, `hrushovskiLimit_universal_and_homogeneous`,
  `isMetricHrushovskiClass_finiteRatDistDeltaHyperbolic`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  Hrushovski-limit preliminaries (`L221-228`) and `\label{examples marked}` (1)–(2) (`L263-269`).

## Formalization Notes

None.
-/

public section

open CategoryTheory Function Set
open scoped Papers.arxiv_2502_14813
open Metric (IsDeltaHyperbolic isDeltaHyperbolic_of_diam_le)

namespace Papers.arxiv_2502_14813

universe u

/-! ### Classical Metric Fraïssé Classes and Finite Simple Graphs -/

section ClassicalFraisseAndGraphs

/-- A class `C` of bundled metric spaces is *essentially countable* if a countable subclass `C₀ ⊆ C`
meets every isometry type in `C`. -/
@[expose] def IsMetricEssentiallyCountable (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∃ C₀ ⊆ C, C₀.Countable ∧ ∀ X ∈ C, ∃ Y ∈ C₀, Nonempty (X ≃ᵢ Y)

lemma isMetricEssentiallyCountable_def (C : Set (Bundled.{u} MetricSpace)) :
    IsMetricEssentiallyCountable C =
      (∃ C₀ ⊆ C, C₀.Countable ∧ ∀ X ∈ C, ∃ Y ∈ C₀, Nonempty (X ≃ᵢ Y)) := rfl

@[simp, grind =]
lemma isMetricEssentiallyCountable_iff {C : Set (Bundled.{u} MetricSpace)} :
    IsMetricEssentiallyCountable C ↔
      ∃ C₀ ⊆ C, C₀.Countable ∧ ∀ X ∈ C, ∃ Y ∈ C₀, Nonempty (X ≃ᵢ Y) := Iff.rfl

/-- Equip a finite metric space `X` with all nonempty subsets as distinguished subsets. -/
@[expose] def nonemptySubsetsMarkedSpace (X : Type u) [MetricSpace X] [Finite X] :
    MarkedMetricSpace.{u} where
  carrier := X; metricSpace := inferInstance; distinguished := {S : Set X | S.Nonempty}
  countable_distinguished := Set.to_countable _; inter_mem _ _ _ _ hne := hne

@[simp, grind =]
lemma mem_nonemptySubsetsMarkedSpace_distinguished {X : Type u} [MetricSpace X] [Finite X]
    {S : Set X} : S ∈ (nonemptySubsetsMarkedSpace X).distinguished ↔ S.Nonempty := Iff.rfl

/-- The marked metric class associated to `C`, consisting of all nonempty spaces in `C` equipped
with all nonempty subsets as distinguished subsets (`\label{examples marked}` (1)). -/
@[expose] def markedClassOfMetricClass (C : Set (Bundled.{u} MetricSpace)) :
    Set MarkedMetricSpace.{u} :=
  {M : MarkedMetricSpace.{u} |
    Nonempty M ∧ Bundled.of (c := MetricSpace) M ∈ C ∧ M.distinguished = {S : Set M | S.Nonempty}}

@[simp, grind =]
lemma mem_markedClassOfMetricClass_iff {C : Set (Bundled.{u} MetricSpace)}
    {M : MarkedMetricSpace.{u}} :
    M ∈ markedClassOfMetricClass C ↔
      Nonempty M ∧ Bundled.of (c := MetricSpace) M ∈ C ∧
        M.distinguished = {S : Set M | S.Nonempty} := Iff.rfl

private def nonemptySubsetsIso {M N : MarkedMetricSpace.{u}}
    (hM : M.distinguished = {S : Set M | S.Nonempty})
    (hN : N.distinguished = {T : Set N | T.Nonempty}) (e : M ≃ᵢ N) : MarkedMetricIso M N where
  toIsometryEquiv := e
  map_distinguished_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; exact Set.image_nonempty

private def nonemptySubsetsEmb {M N : MarkedMetricSpace.{u}} [Nonempty M]
    (hM : M.distinguished = {S : Set M | S.Nonempty})
    (hN : N.distinguished = {T : Set N | T.Nonempty}) (f : M → N) (hf : Isometry f) :
    MarkedMetricEmb M N where
  toFun := f; isometry' := hf
  range_mem := by rw [hN, Set.mem_ofPred_eq]; exact Set.range_nonempty f
  image_mem_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; exact Set.image_nonempty

/-- **Classical Fraïssé classes as marked Fraïssé classes (`\label{examples marked}` (1))**: if `C`
is an essentially countable class of finite metric spaces containing a nonempty space and satisfying
`HasMetricHP`, `HasMetricJEP`, and `HasMetricAP`, then `markedClassOfMetricClass C` is a marked
Fraïssé class. -/
theorem isMarkedFraisse_markedClassOfMetricClass {C : Set (Bundled.{u} MetricSpace)}
    (hne : ∃ X ∈ C, Nonempty X) (hEC : IsMetricEssentiallyCountable C)
    (hfin : ∀ X ∈ C, Finite X) (hHP : HasMetricHP C) (hJEP : HasMetricJEP C)
    (hAP : HasMetricAP C) :
    IsMarkedFraisse (markedClassOfMetricClass C) := by
  refine IsMarkedFraisse.of_finite ?_ ?_ ?_ (fun M hM ↦ hfin _ hM.2.1) ?_ ?_ ?_
  · obtain ⟨X, hXC, hXne⟩ := hne; have _ : Finite X := hfin X hXC
    exact ⟨nonemptySubsetsMarkedSpace X, hXne, hXC, rfl⟩
  · rintro M ⟨hMne, -, hdist⟩
    rw [hdist, Set.mem_ofPred_eq]; exact @Set.univ_nonempty M hMne
  · obtain ⟨C₀, hC₀sub, hC₀cnt, hC₀iso⟩ := hEC
    let S₀ := {X : Bundled.{u} MetricSpace // X ∈ C₀ ∧ Nonempty X}
    have _ : Countable C₀ := Set.countable_coe_iff.mpr hC₀cnt
    have _ : Countable S₀ :=
      Function.Injective.countable (f := fun x : S₀ ↦ (⟨x.1, x.2.1⟩ : C₀))
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C₀ → _) h)
    let rep : S₀ → MarkedMetricSpace.{u} := fun x ↦
      let _ : Finite x.1 := hfin x.1 (hC₀sub x.2.1); nonemptySubsetsMarkedSpace x.1
    refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨x.2.2, hC₀sub x.2.1, rfl⟩
    · rintro M ⟨hMne, hMC, hdist⟩
      obtain ⟨Y, hYC₀, ⟨e⟩⟩ := hC₀iso (Bundled.of (c := MetricSpace) M) hMC
      let y : S₀ := ⟨Y, hYC₀, hMne.map e⟩
      exact ⟨rep y, ⟨y, rfl⟩, ⟨nonemptySubsetsIso hdist rfl e⟩⟩
  · rintro M ⟨-, hMC, hdist⟩ S hS
    have hSne : S.Nonempty := by rwa [hdist, Set.mem_ofPred_eq] at hS
    have hsub : (M.restrict S hS).distinguished = {T : Set (M.restrict S hS) | T.Nonempty} := by
      ext T
      let T' : Set S := T
      change ((↑) : S → M) '' T' ∈ M.distinguished ↔ T'.Nonempty
      rw [hdist, Set.mem_ofPred_eq, Set.image_nonempty]
    exact ⟨M.restrict S hS, ⟨hSne.to_subtype, hHP.subtype hMC S, hsub⟩, ⟨MarkedMetricIso.refl _⟩⟩
  · rintro A ⟨hAne, hAC, hdistA⟩ B ⟨hBne, hBC, hdistB⟩
    obtain ⟨D, k₁, k₂, hDC, hk₁, hk₂⟩ := hJEP hAC hBC; have _ : Finite D := hfin D hDC
    let D' := nonemptySubsetsMarkedSpace D
    exact ⟨D', ⟨hAne.map k₁, hDC, rfl⟩, ⟨@nonemptySubsetsEmb A D' hAne hdistA rfl k₁ hk₁⟩,
      ⟨@nonemptySubsetsEmb B D' hBne hdistB rfl k₂ hk₂⟩⟩
  · rintro A ⟨_, hAC, -⟩ B₁ ⟨hB₁ne, hB₁C, hdist₁⟩ B₂ ⟨hB₂ne, hB₂C, hdist₂⟩ i₁ i₂
    obtain ⟨D, k₁, k₂, hDC, hk₁, hk₂, hcomm⟩ := hAP hAC hB₁C hB₂C i₁.isometry i₂.isometry
    have _ : Finite D := hfin D hDC; let D' := nonemptySubsetsMarkedSpace D
    exact ⟨D', ⟨hB₁ne.map k₁, hDC, rfl⟩,
      @nonemptySubsetsEmb B₁ D' hB₁ne hdist₁ rfl k₁ hk₁,
      @nonemptySubsetsEmb B₂ D' hB₂ne hdist₂ rfl k₂ hk₂,
      MarkedMetricEmb.ext fun a ↦ congrFun hcomm a⟩

/-- Every marked Fraïssé limit `L` of `markedClassOfMetricClass C` is countable, has the finite
nonempty subsets as its distinguished subsets, and satisfies `IsMetricUniversal L C` and
`IsMetricHomogeneous L C`. -/
theorem isMetricUniversal_and_homogeneous_of_markedFraisseLimit
    {C : Set (Bundled.{u} MetricSpace)} (hfin : ∀ X ∈ C, Finite X)
    {L : MarkedMetricSpace.{u}} (hL : IsMarkedFraisseLimit (markedClassOfMetricClass C) L) :
    Countable L ∧ (∀ S : Set L, S ∈ L.distinguished ↔ S.Finite ∧ S.Nonempty) ∧
      IsMetricUniversal L C ∧ IsMetricHomogeneous L C := by
  have hchar : ∀ S : Set L, S ∈ L.distinguished ↔ S.Finite ∧ S.Nonempty := fun S ↦ by
    obtain ⟨chain, hcm, hmono, hunion, -⟩ := hL.cofinal
    constructor
    · intro hS; obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age S hS
      have _ : Finite A := hfin _ hA.2.1; have _ : Nonempty A := hA.1
      exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv A φ.toIsometryEquiv.toEquiv.symm),
        Set.nonempty_coe_sort.mp (Nonempty.map φ.symm ‹Nonempty A›)⟩
    · rintro ⟨hSfin, hSne⟩
      classical
      have _ : Fintype S := hSfin.fintype
      choose idx hidx using fun x : S ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
      let n := Finset.univ.sup idx
      have hSn : S ⊆ chain n := fun x hx ↦
        hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)
      obtain ⟨B, hB, ⟨φB⟩⟩ := hL.age (chain n) (hcm n)
      have hpre_ne : (((↑) : chain n → L) ⁻¹' S).Nonempty := let ⟨x, hx⟩ := hSne; ⟨⟨x, hSn hx⟩, hx⟩
      have himg_mem : φB '' (((↑) : chain n → L) ⁻¹' S) ∈ B.distinguished := by
        rw [hB.2.2, Set.mem_ofPred_eq]; exact hpre_ne.image φB
      have hpre_mem := (φB.image_mem_distinguished_iff _).mp himg_mem
      have himg_eq : ((↑) : chain n → L) '' (((↑) : chain n → L) ⁻¹' S) = S :=
        Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hSn)
      change S ∈ L.distinguished
      rwa [← himg_eq]
  refine ⟨hL.countable_of_finite fun _ hM ↦ hfin _ hM.2.1, hchar, ?_, ?_⟩
  · intro A hAC
    by_cases hAne : Nonempty A
    · have _ : Finite A := hfin A hAC
      obtain ⟨e⟩ := hL.universal (nonemptySubsetsMarkedSpace A) ⟨hAne, hAC, rfl⟩
      exact ⟨e, e.isometry⟩
    · have _ : IsEmpty A := not_nonempty_iff.mp hAne
      exact ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
  · intro S T hSC hTC e
    by_cases hSne : S.Nonempty
    · have hSfin : S.Finite := Set.finite_coe_iff.mp (hfin _ hSC)
      have hTfin : T.Finite := Set.finite_coe_iff.mp (hfin _ hTC)
      have hTne : T.Nonempty := Set.nonempty_coe_sort.mp (hSne.to_subtype.map e)
      have hSm := (hchar S).mpr ⟨hSfin, hSne⟩; have hTm := (hchar T).mpr ⟨hTfin, hTne⟩
      have hsub : ∀ (R : Set L) (hR : R ∈ L.distinguished),
          (L.restrict R hR).distinguished = {U : Set (L.restrict R hR) | U.Nonempty} :=
        fun R hR ↦ by
          have ⟨hRfin, _⟩ := (hchar R).mp hR
          ext U
          let U' : Set R := U
          change ((↑) : R → L) '' U' ∈ L.distinguished ↔ U'.Nonempty
          rw [hchar, Set.image_nonempty]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRfin.subset (Subtype.coe_image_subset R U'), h⟩⟩
      obtain ⟨Φ, hΦ⟩ := hL.homogeneous S T hSm hTm (nonemptySubsetsIso (hsub S hSm) (hsub T hTm) e)
      exact ⟨Φ.toIsometryEquiv, hΦ⟩
    · exact ⟨IsometryEquiv.refl L, fun x ↦ False.elim (hSne ⟨x.1, x.2⟩)⟩

private noncomputable def adjDist {V : Type*} (G : SimpleGraph V) (u v : V) : ℝ := by
  classical
  exact if u = v then 0 else if G.Adj u v then 1 else 2

private lemma adjDist_self {V : Type*} (G : SimpleGraph V) (u : V) : adjDist G u u = 0 := by
  classical simp [adjDist]

private lemma adjDist_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    adjDist G u v = adjDist G v u := by
  classical
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [adjDist, ite_eq_right huv, ite_eq_right (Ne.symm huv), G.adj_comm]

private lemma adjDist_one_le_of_ne {V : Type*} (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    1 ≤ adjDist G u v := by
  classical
  simp only [adjDist, ite_eq_right h]
  by_cases ha : G.Adj u v <;> simp [ha]

private lemma adjDist_le_two {V : Type*} (G : SimpleGraph V) (u v : V) : adjDist G u v ≤ 2 := by
  classical
  by_cases huv : u = v
  · subst huv; rw [adjDist_self]; norm_num
  · simp only [adjDist, ite_eq_right huv]
    by_cases ha : G.Adj u v <;> simp [ha]

/-- Metric encoding of an arbitrary `SimpleGraph V` with `dist u v = 0` for `u = v`, `1` when
`G.Adj u v`, and `2` otherwise, so `unitGraph` recovers `G` and induced subgraph embeddings
coincide with metric isometries. -/
@[instance_reducible]
noncomputable def adjMetricSpace {V : Type*} (G : SimpleGraph V) : MetricSpace V :=
  let _ : TopologicalSpace V := ⊥; let _ : DiscreteTopology V := ⟨rfl⟩
  MetricSpace.ofDistTopology (adjDist G) (adjDist_self G) (adjDist_comm G)
    (fun u v w ↦ by
      by_cases huw : u = w
      · subst huw; rw [adjDist_self]
        by_cases huv : u = v
        · subst huv; rw [adjDist_self]; norm_num
        · linarith [adjDist_one_le_of_ne G huv, adjDist_one_le_of_ne G (Ne.symm huv)]
      · by_cases huv : u = v
        · subst huv; rw [adjDist_self, zero_add]
        · by_cases hvw : v = w
          · subst hvw; rw [adjDist_self, add_zero]
          · linarith [adjDist_one_le_of_ne G huv, adjDist_one_le_of_ne G hvw, adjDist_le_two G u w])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        by_cases hxy : y = x
        · exact hxy ▸ hx
        · exfalso; linarith [adjDist_one_le_of_ne G (Ne.symm hxy)]⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun u v h ↦ by by_contra huv; linarith [adjDist_one_le_of_ne G huv])

lemma adjMetricSpace_dist_eq_one_iff {V : Type*} (G : SimpleGraph V) {u v : V} :
    @dist V (adjMetricSpace G).toPseudoMetricSpace.toDist u v = 1 ↔ G.Adj u v := by
  classical
  change (if u = v then (0 : ℝ) else if G.Adj u v then 1 else 2) = 1 ↔ G.Adj u v
  by_cases huv : u = v
  · subst huv; simp
  · simp only [ite_eq_right huv]
    by_cases h : G.Adj u v <;> simp [h]

lemma adjMetricSpace_dist_one_or_two {V : Type*} (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    @dist V (adjMetricSpace G).toPseudoMetricSpace.toDist u v = 1 ∨
      @dist V (adjMetricSpace G).toPseudoMetricSpace.toDist u v = 2 := by
  classical
  change (if u = v then (0 : ℝ) else if G.Adj u v then 1 else 2) = 1 ∨
    (if u = v then (0 : ℝ) else if G.Adj u v then 1 else 2) = 2
  simp only [ite_eq_right h]
  by_cases hadj : G.Adj u v <;> simp [hadj]

/-- `unitGraph` on `(V, adjMetricSpace G)` recovers `G`. -/
@[simp] theorem unitGraph_adjMetricSpace {V : Type*} (G : SimpleGraph V) :
    @unitGraph V (adjMetricSpace G) = G := by ext u v; exact adjMetricSpace_dist_eq_one_iff G

/-- The class of finite `{0, 1, 2}`-valued bundled metric spaces, canonically representing all
finite simple graphs (`SimpleGraph V` on finite `V`). -/
@[expose] def finiteSimpleGraphMetricClass : Set (Bundled.{0} MetricSpace) :=
  {X : Bundled.{0} MetricSpace | Finite X ∧ ∀ x y : X, x ≠ y → dist x y = 1 ∨ dist x y = 2}

@[simp, grind =]
lemma mem_finiteSimpleGraphMetricClass_iff {X : Bundled.{0} MetricSpace} :
    X ∈ finiteSimpleGraphMetricClass ↔
      Finite X ∧ ∀ x y : X, x ≠ y → dist x y = 1 ∨ dist x y = 2 := Iff.rfl

private lemma isometry_of_one_or_two {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : ∀ x₁ x₂ : X, x₁ ≠ x₂ → dist x₁ x₂ = 1 ∨ dist x₁ x₂ = 2)
    (hY : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → dist y₁ y₂ = 1 ∨ dist y₁ y₂ = 2)
    (f : X → Y) (hfinj : Injective f)
    (hadj : ∀ x₁ x₂ : X, (unitGraph Y).Adj (f x₁) (f x₂) ↔ (unitGraph X).Adj x₁ x₂) :
    Isometry f := Isometry.of_dist_eq fun x₁ x₂ ↦ by
  by_cases h : x₁ = x₂
  · subst h; rw [dist_self, dist_self]
  · have hf : f x₁ ≠ f x₂ := hfinj.ne h
    have hiff : dist (f x₁) (f x₂) = 1 ↔ dist x₁ x₂ = 1 := by
      simpa only [unitGraph_adj] using hadj x₁ x₂
    rcases hX x₁ x₂ h with h1 | h2
    · rw [h1, hiff.mpr h1]
    · rcases hY (f x₁) (f x₂) hf with hf1 | hf2
      · exfalso; linarith [hiff.mp hf1]
      · rw [hf2, h2]

private def simpleGraphBool {n : ℕ} (adj : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj i j = true ∨ adj j i = true)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `finiteSimpleGraphMetricClass` is essentially countable and satisfies `HasMetricHP`,
`HasMetricJEP`, and `HasMetricAP`. -/
theorem fraisseProps_finiteSimpleGraphMetricClass :
    (∃ X ∈ finiteSimpleGraphMetricClass, Nonempty X) ∧
      IsMetricEssentiallyCountable finiteSimpleGraphMetricClass ∧
      HasMetricHP finiteSimpleGraphMetricClass ∧
      HasMetricJEP finiteSimpleGraphMetricClass ∧
      HasMetricAP finiteSimpleGraphMetricClass := by
  classical
  refine ⟨⟨@Bundled.of MetricSpace PUnit (adjMetricSpace ⊥),
      ⟨inferInstanceAs (Finite PUnit),
        fun x y h ↦ False.elim (h (@Subsingleton.elim PUnit _ x y))⟩,
      ⟨PUnit.unit⟩⟩, ?_, ?_, ?_, ?_⟩
  · let rep : (Σ n : ℕ, (Fin n → Fin n → Bool)) → Bundled.{0} MetricSpace :=
      fun p ↦ @Bundled.of MetricSpace (Fin p.1) (adjMetricSpace (simpleGraphBool p.2))
    refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨inferInstanceAs (Finite (Fin p.1)),
        fun x y h ↦ adjMetricSpace_dist_one_or_two (simpleGraphBool p.2) h⟩
    · rintro X ⟨hfin, h12⟩
      have _ : Finite X := hfin; have _ : Fintype X := Fintype.ofFinite X
      let n := Fintype.card X; let e : X ≃ Fin n := Fintype.equivFin X
      let adj : Fin n → Fin n → Bool := fun i j ↦ decide ((unitGraph X).Adj (e.symm i) (e.symm j))
      let p : Σ k : ℕ, (Fin k → Fin k → Bool) := ⟨n, adj⟩
      let _ : MetricSpace (Fin n) := adjMetricSpace (simpleGraphBool adj)
      have hisom : Isometry (e : X → Fin n) :=
        isometry_of_one_or_two h12 (fun _ _ h ↦ adjMetricSpace_dist_one_or_two _ h) e e.injective
          fun x y ↦ by
            rw [unitGraph_adjMetricSpace]
            simp only [simpleGraphBool, adj, e.symm_apply_apply, decide_eq_true_eq]
            exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm,
              fun h ↦ ⟨e.injective.ne h.ne, Or.inl h⟩⟩
      exact ⟨rep p, ⟨p, rfl⟩, ⟨{ toEquiv := e, isometry_toFun := hisom }⟩⟩
  · rintro A B ⟨hfinB, h12B⟩ ⟨f, hf⟩; have _ : Finite B := hfinB
    exact ⟨Finite.of_injective f hf.injective, fun x y hxy ↦ by
      rw [← hf.dist_eq x y]; exact h12B (f x) (f y) (hf.injective.ne hxy)⟩
  · intro B₁ B₂ ⟨hfin₁, h12₁⟩ ⟨hfin₂, h12₂⟩
    have _ : Finite B₁ := hfin₁; have _ : Finite B₂ := hfin₂
    let G : SimpleGraph (B₁ ⊕ B₂) := SimpleGraph.fromRel fun p q ↦ match p, q with
      | .inl x, .inl y => (unitGraph B₁).Adj x y | .inr x, .inr y => (unitGraph B₂).Adj x y
      | _, _ => False
    let _ : MetricSpace (B₁ ⊕ B₂) := adjMetricSpace G
    let D : Bundled.{0} MetricSpace := Bundled.of (c := MetricSpace) (B₁ ⊕ B₂)
    refine ⟨D, Sum.inl, Sum.inr, ⟨inferInstanceAs (Finite (B₁ ⊕ B₂)),
        fun p q hpq ↦ adjMetricSpace_dist_one_or_two G hpq⟩,
      isometry_of_one_or_two h12₁ (fun _ _ h ↦ adjMetricSpace_dist_one_or_two G h)
        Sum.inl Sum.inl_injective (fun x y ↦ by
          rw [unitGraph_adjMetricSpace]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm,
            fun h ↦ ⟨Sum.inl_injective.ne h.ne, Or.inl h⟩⟩),
      isometry_of_one_or_two h12₂ (fun _ _ h ↦ adjMetricSpace_dist_one_or_two G h)
        Sum.inr Sum.inr_injective (fun x y ↦ by
          rw [unitGraph_adjMetricSpace]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm,
            fun h ↦ ⟨Sum.inr_injective.ne h.ne, Or.inl h⟩⟩)⟩
  · intro A B₁ B₂ _ ⟨hfin₁, h12₁⟩ ⟨hfin₂, h12₂⟩ i₁ i₂ hi₁ hi₂
    have _ : Finite B₁ := hfin₁; have _ : Finite B₂ := hfin₂
    let C := B₁ ⊕ {y : B₂ // y ∉ Set.range i₂}
    let k₂ : B₂ → C := fun y ↦
      if hy : y ∈ Set.range i₂ then .inl (i₁ hy.choose) else .inr ⟨y, hy⟩
    have hk₂_inj : Injective k₂ := fun y₁ y₂ h ↦ by
      dsimp only [k₂] at h
      by_cases h₁ : y₁ ∈ Set.range i₂ <;> by_cases h₂ : y₂ ∈ Set.range i₂
      · simp only [h₁, h₂, ↓reduceDIte] at h
        rw [← h₁.choose_spec, ← h₂.choose_spec, hi₁.injective (Sum.inl.inj h)]
      · simp [h₁, h₂] at h
      · simp [h₁, h₂] at h
      · simp only [h₁, h₂, ↓reduceDIte] at h; exact congrArg Subtype.val (Sum.inr.inj h)
    let G : SimpleGraph C := SimpleGraph.fromRel fun p q ↦
      (∃ x₁ x₂ : B₁, p = .inl x₁ ∧ q = .inl x₂ ∧ (unitGraph B₁).Adj x₁ x₂) ∨
      (∃ y₁ y₂ : B₂, p = k₂ y₁ ∧ q = k₂ y₂ ∧ (unitGraph B₂).Adj y₁ y₂)
    have hG_inl : ∀ x₁ x₂ : B₁, G.Adj (.inl x₁) (.inl x₂) ↔ (unitGraph B₁).Adj x₁ x₂ := by
      intro x₁ x₂
      have hsub : ∀ y₁ y₂ : B₂, k₂ y₁ = .inl x₁ → k₂ y₂ = .inl x₂ →
          (unitGraph B₂).Adj y₁ y₂ → (unitGraph B₁).Adj x₁ x₂ := by
        intro y₁ y₂ hy₁ hy₂ hadj; dsimp only [k₂] at hy₁ hy₂
        by_cases hm₁ : y₁ ∈ Set.range i₂ <;> simp only [hm₁, ↓reduceDIte, reduceCtorEq] at hy₁
        by_cases hm₂ : y₂ ∈ Set.range i₂ <;> simp only [hm₂, ↓reduceDIte, reduceCtorEq] at hy₂
        obtain rfl := Sum.inl.inj hy₁; obtain rfl := Sum.inl.inj hy₂
        rw [unitGraph_adj] at hadj ⊢
        rw [hi₁.dist_eq, ← hi₂.dist_eq, hm₁.choose_spec, hm₂.choose_spec]; exact hadj
      refine ⟨fun ⟨_, h⟩ ↦ h.elim
          (fun h ↦ h.elim (fun ⟨_, _, hu, hv, ha⟩ ↦ by cases hu; cases hv; exact ha)
            fun ⟨y₁, y₂, hy₁, hy₂, ha⟩ ↦ hsub y₁ y₂ hy₁.symm hy₂.symm ha)
          (fun h ↦ h.elim (fun ⟨_, _, hu, hv, ha⟩ ↦ by cases hu; cases hv; exact ha.symm)
            fun ⟨y₁, y₂, hy₁, hy₂, ha⟩ ↦ hsub y₂ y₁ hy₂.symm hy₁.symm ha.symm),
        fun hadj ↦ ⟨Sum.inl_injective.ne hadj.ne, Or.inl (Or.inl ⟨x₁, x₂, rfl, rfl, hadj⟩)⟩⟩
    have hG_k₂ : ∀ y₁ y₂ : B₂, G.Adj (k₂ y₁) (k₂ y₂) ↔ (unitGraph B₂).Adj y₁ y₂ := by
      intro y₁ y₂
      have hsub : ∀ x₁ x₂ : B₁, k₂ y₁ = .inl x₁ → k₂ y₂ = .inl x₂ →
          (unitGraph B₁).Adj x₁ x₂ → (unitGraph B₂).Adj y₁ y₂ := by
        intro x₁ x₂ hy₁ hy₂ hadj; dsimp only [k₂] at hy₁ hy₂
        by_cases hm₁ : y₁ ∈ Set.range i₂ <;> simp only [hm₁, ↓reduceDIte, reduceCtorEq] at hy₁
        by_cases hm₂ : y₂ ∈ Set.range i₂ <;> simp only [hm₂, ↓reduceDIte, reduceCtorEq] at hy₂
        obtain rfl := Sum.inl.inj hy₁; obtain rfl := Sum.inl.inj hy₂
        rw [unitGraph_adj] at hadj ⊢
        rw [← hm₁.choose_spec, ← hm₂.choose_spec, hi₂.dist_eq, ← hi₁.dist_eq]; exact hadj
      refine ⟨fun ⟨_, h⟩ ↦ h.elim
        (fun h ↦ h.elim (fun ⟨u, v, hu, hv, ha⟩ ↦ hsub u v hu hv ha)
          fun ⟨_, _, hz₁, hz₂, ha⟩ ↦ by rw [hk₂_inj hz₁, hk₂_inj hz₂]; exact ha)
        (fun h ↦ h.elim (fun ⟨u, v, hu, hv, ha⟩ ↦ hsub v u hv hu ha.symm)
          fun ⟨_, _, hz₁, hz₂, ha⟩ ↦ by rw [hk₂_inj hz₁, hk₂_inj hz₂]; exact ha.symm),
        fun hadj ↦ ⟨hk₂_inj.ne hadj.ne, Or.inl (Or.inr ⟨y₁, y₂, rfl, rfl, hadj⟩)⟩⟩
    let _ : MetricSpace C := adjMetricSpace G
    let D : Bundled.{0} MetricSpace := Bundled.of (c := MetricSpace) C
    refine ⟨D, Sum.inl, k₂, ⟨inferInstanceAs (Finite C),
        fun p q hpq ↦ adjMetricSpace_dist_one_or_two G hpq⟩,
      isometry_of_one_or_two h12₁ (fun _ _ h ↦ adjMetricSpace_dist_one_or_two G h)
        Sum.inl Sum.inl_injective (fun x y ↦ by rw [unitGraph_adjMetricSpace]; exact hG_inl x y),
      isometry_of_one_or_two h12₂ (fun _ _ h ↦ adjMetricSpace_dist_one_or_two G h)
        k₂ hk₂_inj (fun x y ↦ by rw [unitGraph_adjMetricSpace]; exact hG_k₂ x y),
      funext fun a ↦ ?_⟩
    have ha : i₂ a ∈ Set.range i₂ := ⟨a, rfl⟩
    change Sum.inl (i₁ a) = k₂ (i₂ a)
    simp only [k₂, ha, ↓reduceDIte]
    exact congrArg Sum.inl (congrArg i₁ (hi₂.injective ha.choose_spec).symm)

/-- **Finite simple graphs as a marked Fraïssé class (`\label{examples marked}` (1))**: the class
of finite nonempty `{0, 1, 2}`-metric spaces with all nonempty subsets distinguished is a marked
Fraïssé class. -/
theorem isMarkedFraisse_finiteSimpleGraphMarkedClass :
    IsMarkedFraisse (markedClassOfMetricClass finiteSimpleGraphMetricClass) := by
  obtain ⟨hne, hEC, hHP, hJEP, hAP⟩ := fraisseProps_finiteSimpleGraphMetricClass
  exact isMarkedFraisse_markedClassOfMetricClass hne hEC (fun _ h ↦ h.1) hHP hJEP hAP

/-- The marked Fraïssé limit of `markedClassOfMetricClass finiteSimpleGraphMetricClass`. -/
noncomputable def radoLimitSpace : MarkedMetricSpace.{0} :=
  isMarkedFraisse_finiteSimpleGraphMarkedClass.exists_limit.choose

/-- The countable universal-homogeneous Rado random graph recovered as `unitGraph radoLimitSpace`.
-/
@[expose] noncomputable def radoGraph : SimpleGraph radoLimitSpace := unitGraph radoLimitSpace

/-- `radoGraph` is countable, embeds every finite simple graph as an induced subgraph, and extends
every graph isomorphism between finite induced subgraphs to an automorphism of `radoGraph`. -/
theorem exists_universal_homogeneous_radoGraph :
    Countable radoLimitSpace ∧
      (∀ {V : Type} [Finite V] (G : SimpleGraph V), Nonempty (G ↪g radoGraph)) ∧
      (∀ (S T : Set radoLimitSpace), S.Finite → T.Finite →
        ∀ ψ : radoGraph.induce S ≃g radoGraph.induce T,
        ∃ φ : radoGraph ≃g radoGraph, ∀ s : S, φ s.1 = (ψ s).1) := by
  have hL : IsMarkedFraisseLimit (markedClassOfMetricClass finiteSimpleGraphMetricClass)
      radoLimitSpace := isMarkedFraisse_finiteSimpleGraphMarkedClass.exists_limit.choose_spec
  obtain ⟨hcnt, _, huniv, hhom⟩ :=
    isMetricUniversal_and_homogeneous_of_markedFraisseLimit
      (C := finiteSimpleGraphMetricClass) (fun _ h ↦ h.1) hL
  have h12L : ∀ x y : radoLimitSpace, x ≠ y → dist x y = 1 ∨ dist x y = 2 := by
    obtain ⟨chain, hcm, hmono, hunion, -⟩ := hL.cofinal
    intro x y hxy
    obtain ⟨nx, hnx⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨ny, hny⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain (max nx ny)) (hcm (max nx ny))
    let x' : radoLimitSpace.restrict (chain (max nx ny)) (hcm (max nx ny)) :=
      ⟨x, hmono (le_max_left _ _) hnx⟩
    let y' : radoLimitSpace.restrict (chain (max nx ny)) (hcm (max nx ny)) :=
      ⟨y, hmono (le_max_right _ _) hny⟩
    have hd := hA.2.1.2 (φ x') (φ y') (φ.injective.ne (Subtype.coe_ne_coe.mp hxy))
    rwa [φ.dist_eq x' y'] at hd
  refine ⟨hcnt, ?_, ?_⟩
  · intro V hfinV G
    obtain ⟨f, hf⟩ := huniv (A := @Bundled.of MetricSpace V (adjMetricSpace G))
      ⟨hfinV, fun u v huv ↦ adjMetricSpace_dist_one_or_two G huv⟩
    refine ⟨{ toFun := f, inj' := hf.injective, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    change dist (f u) (f v) = 1 ↔ G.Adj u v
    rw [hf.dist_eq u v]
    exact adjMetricSpace_dist_eq_one_iff G
  · intro S T hSfin hTfin ψ
    have hSC : Bundled.of (c := MetricSpace) ↥S ∈ finiteSimpleGraphMetricClass :=
      ⟨hSfin.to_subtype, fun u v huv ↦ h12L u.1 v.1 (Subtype.coe_ne_coe.mpr huv)⟩
    have hTC : Bundled.of (c := MetricSpace) ↥T ∈ finiteSimpleGraphMetricClass :=
      ⟨hTfin.to_subtype, fun u v huv ↦ h12L u.1 v.1 (Subtype.coe_ne_coe.mpr huv)⟩
    have hψ_isom : Isometry ψ :=
      isometry_of_one_or_two
        (fun u v huv ↦ h12L u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
        (fun u v huv ↦ h12L u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
        ψ ψ.injective fun u v ↦ ψ.map_rel_iff
    obtain ⟨α, hα⟩ := hhom hSC hTC { toEquiv := ψ.toEquiv, isometry_toFun := hψ_isom }
    refine ⟨{ toEquiv := α.toEquiv, map_rel_iff' := ?_ }, hα⟩
    intro x y
    change dist (α x) (α y) = 1 ↔ dist x y = 1
    rw [α.dist_eq]

end ClassicalFraisseAndGraphs

/-! ### Metric Hrushovski Classes and Hrushovski Limits -/

section HrushovskiClasses

/-- An isometric map `f : X → Y` between bundled metric spaces is a *strong embedding* with respect
to `StrongSub` if `Set.range f` is a strong subspace of `Y`. -/
def IsStrongEmb (StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop)
    {X Y : Bundled.{u} MetricSpace} (f : X → Y) : Prop :=
  Isometry f ∧ StrongSub Y (Set.range f)

@[simp, grind =]
lemma isStrongEmb_iff {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    {X Y : Bundled.{u} MetricSpace} {f : X → Y} :
    IsStrongEmb StrongSub f ↔ Isometry f ∧ StrongSub Y (Set.range f) := Iff.rfl

/-- Strict strong-embedding relation `A < B` on a class `C` of bundled metric spaces: there exists
a non-surjective strong embedding `A → B`. -/
def StrictStrongEmbRel (C : Set (Bundled.{u} MetricSpace))
    (StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop)
    (A B : {X : Bundled.{u} MetricSpace // X ∈ C}) : Prop :=
  ∃ f : A.1 → B.1, IsStrongEmb StrongSub f ∧ Set.range f ≠ Set.univ

/-- Strict strong embeddings between finite metric spaces are automatically well-founded by
cardinality (`Nat.card`). -/
theorem wellFounded_strictStrongEmbRel_of_finite {C : Set (Bundled.{u} MetricSpace)}
    (StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop) (hfin : ∀ X ∈ C, Finite X) :
    WellFounded (StrictStrongEmbRel C StrongSub) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun X : {X // X ∈ C} ↦ Nat.card X.1)
    (fun {A B} hAB ↦ ?_) (InvImage.wf _ Nat.lt_wfRel.wf)
  rcases hAB with ⟨f, ⟨hf, -⟩, hne⟩
  have _ : Finite A.1 := hfin A.1 A.2; have _ : Finite B.1 := hfin B.1 B.2
  have _ : Fintype A.1 := Fintype.ofFinite A.1; have _ : Fintype B.1 := Fintype.ofFinite B.1
  change Nat.card A.1 < Nat.card B.1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine lt_of_le_of_ne (Fintype.card_le_of_injective f hf.injective) fun hcard ↦ hne ?_
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, hcard⟩).2.range_eq

/-- A *metric Hrushovski class* (`hyperbolicUrysohn.tex:221-226`) on bundled finite nonempty metric
spaces: an essentially countable class `C` equipped with an isometry-invariant reflexive transitive
strong-subspace predicate `StrongSub` closed under restriction and nonempty binary intersections,
whose strict strong embeddings are well-founded and whose strong embeddings satisfy `(HP)`,
`(JEP)`, and `(AP)`. -/
structure IsMetricHrushovskiClass (C : Set (Bundled.{u} MetricSpace))
    (StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop) : Prop where
  /-- The class is nonempty. -/
  nonempty : C.Nonempty
  /-- The class has countably many metric isomorphism types. -/
  essentiallyCountable : IsMetricEssentiallyCountable C
  /-- Every space in `C` is finite. -/
  finite : ∀ X ∈ C, Finite X
  /-- Every space in `C` is nonempty. -/
  carrier_nonempty : ∀ X ∈ C, Nonempty X
  /-- `StrongSub` is invariant under metric isomorphisms. -/
  isometry_invariant : ∀ ⦃X Y : Bundled.{u} MetricSpace⦄ (e : X ≃ᵢ Y) (S : Set X),
    StrongSub Y (e '' S) ↔ StrongSub X S
  /-- Reflexivity: `Set.univ` is strongly embedded in every `X ∈ C`. -/
  strongSub_univ : ∀ X ∈ C, StrongSub X Set.univ
  /-- Transitivity of strong subspaces. -/
  strongSub_trans : ∀ ⦃X : Bundled.{u} MetricSpace⦄, X ∈ C →
    ∀ ⦃T : Set X⦄, StrongSub X T →
    ∀ ⦃U : Set T⦄, StrongSub (Bundled.of (c := MetricSpace) ↥T) U →
      StrongSub X (((↑) : T → X) '' U)
  /-- Restriction of strong subspaces to intermediate strong subspaces. -/
  strongSub_of_subset : ∀ ⦃X : Bundled.{u} MetricSpace⦄, X ∈ C →
    ∀ ⦃S T : Set X⦄, S ⊆ T → StrongSub X S → StrongSub X T →
      StrongSub (Bundled.of (c := MetricSpace) ↥T) (((↑) : T → X) ⁻¹' S)
  /-- Closure of strong subspaces under nonempty binary intersections. -/
  strongSub_inter : ∀ ⦃X : Bundled.{u} MetricSpace⦄, X ∈ C →
    ∀ ⦃A B : Set X⦄, StrongSub X A → StrongSub X B → (A ∩ B).Nonempty → StrongSub X (A ∩ B)
  /-- Well-foundedness of strict strong embeddings on `C`. -/
  wellFounded : WellFounded (StrictStrongEmbRel C StrongSub)
  /-- Hereditary property `(HP)` for strong subspaces. -/
  hp : ∀ ⦃X : Bundled.{u} MetricSpace⦄, X ∈ C →
    ∀ ⦃S : Set X⦄, StrongSub X S → Bundled.of (c := MetricSpace) ↥S ∈ C
  /-- Joint embedding property `(JEP)` for strong embeddings. -/
  jep : ∀ ⦃B₁ B₂ : Bundled.{u} MetricSpace⦄, B₁ ∈ C → B₂ ∈ C →
    ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
      D ∈ C ∧ IsStrongEmb StrongSub k₁ ∧ IsStrongEmb StrongSub k₂
  /-- Amalgamation property `(AP)` for strong embeddings. -/
  ap : ∀ ⦃A B₁ B₂ : Bundled.{u} MetricSpace⦄, A ∈ C → B₁ ∈ C → B₂ ∈ C →
    ∀ ⦃i₁ : A → B₁⦄ ⦃i₂ : A → B₂⦄, IsStrongEmb StrongSub i₁ → IsStrongEmb StrongSub i₂ →
      ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
        D ∈ C ∧ IsStrongEmb StrongSub k₁ ∧ IsStrongEmb StrongSub k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂

/-- The marked metric class induced by `(C, StrongSub)`, distinguishing `{S | StrongSub X S}` on
each member `X ∈ C` (`\label{examples marked}` (2)). -/
@[expose] def hrushovskiMarkedClass (C : Set (Bundled.{u} MetricSpace))
    (StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop) : Set MarkedMetricSpace.{u} :=
  {M : MarkedMetricSpace.{u} |
    Bundled.of (c := MetricSpace) M ∈ C ∧
      M.distinguished = {S : Set M | StrongSub (Bundled.of (c := MetricSpace) M) S}}

@[simp, grind =]
lemma mem_hrushovskiMarkedClass_iff {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop} {M : MarkedMetricSpace.{u}} :
    M ∈ hrushovskiMarkedClass C StrongSub ↔
      Bundled.of (c := MetricSpace) M ∈ C ∧
        M.distinguished = {S : Set M | StrongSub (Bundled.of (c := MetricSpace) M) S} := Iff.rfl

private def mkHrushovskiMarkedSpace {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    (hH : IsMetricHrushovskiClass C StrongSub) (X : Bundled.{u} MetricSpace) (hX : X ∈ C) :
    MarkedMetricSpace.{u} :=
  let _ : Finite X := hH.finite X hX
  { carrier := X, metricSpace := inferInstance, distinguished := {S : Set X | StrongSub X S},
    countable_distinguished := Set.to_countable _,
    inter_mem := fun _ _ hA hB hne ↦ hH.strongSub_inter hX hA hB hne }

private def hrushovskiMarkedIso {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    (hH : IsMetricHrushovskiClass C StrongSub) {M N : MarkedMetricSpace.{u}}
    (hM : M.distinguished = {S : Set M | StrongSub (Bundled.of (c := MetricSpace) M) S})
    (hN : N.distinguished = {T : Set N | StrongSub (Bundled.of (c := MetricSpace) N) T})
    (e : M ≃ᵢ N) : MarkedMetricIso M N where
  toIsometryEquiv := e
  map_distinguished_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact hH.isometry_invariant (X := Bundled.of (c := MetricSpace) M)
      (Y := Bundled.of (c := MetricSpace) N) e S

private def hrushovskiMarkedEmb {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    (hH : IsMetricHrushovskiClass C StrongSub) {M N : MarkedMetricSpace.{u}}
    (hNC : Bundled.of (c := MetricSpace) N ∈ C)
    (hM : M.distinguished = {S : Set M | StrongSub (Bundled.of (c := MetricSpace) M) S})
    (hN : N.distinguished = {T : Set N | StrongSub (Bundled.of (c := MetricSpace) N) T})
    (f : M → N) (hf : IsStrongEmb (X := Bundled.of (c := MetricSpace) M)
      (Y := Bundled.of (c := MetricSpace) N) StrongSub f) : MarkedMetricEmb M N where
  toFun := f; isometry' := hf.1; range_mem := by rw [hN, Set.mem_ofPred_eq]; exact hf.2
  image_mem_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    let e : M ≃ᵢ Set.range f := hf.1.isometryEquivOnRange
    have himg : ((↑) : Set.range f → N) '' (e '' S) = f '' S := by
      ext z; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
        by rintro ⟨x, hx, rfl⟩; exact ⟨⟨f x, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
    have hpre : ((↑) : Set.range f → N) ⁻¹' (f '' S) = e '' S := by
      rw [← himg, Set.preimage_image_eq _ Subtype.val_injective]
    constructor
    · intro hfS
      have hsub : StrongSub (Bundled.of (c := MetricSpace) ↥(Set.range f)) (e '' S) :=
        hpre ▸ hH.strongSub_of_subset hNC (Set.image_subset_range f S) hfS hf.2
      exact (hH.isometry_invariant (X := Bundled.of (c := MetricSpace) M)
        (Y := Bundled.of (c := MetricSpace) ↥(Set.range f)) e S).mp hsub
    · intro hS
      have heS := (hH.isometry_invariant (X := Bundled.of (c := MetricSpace) M)
        (Y := Bundled.of (c := MetricSpace) ↥(Set.range f)) e S).mpr hS
      rw [← himg]; exact hH.strongSub_trans hNC hf.2 heS

/-- **Hrushovski classes as marked Fraïssé classes (`\label{examples marked}` (2))**: every metric
Hrushovski class `(C, StrongSub)` induces a marked Fraïssé class `hrushovskiMarkedClass C StrongSub`
by taking all strong subspaces as distinguished subsets. -/
theorem isMarkedFraisse_hrushovskiMarkedClass {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    (hH : IsMetricHrushovskiClass C StrongSub) :
    IsMarkedFraisse (hrushovskiMarkedClass C StrongSub) := by
  refine IsMarkedFraisse.of_finite ?_ ?_ ?_ (fun M hM ↦ hH.finite _ hM.1) ?_ ?_ ?_
  · obtain ⟨X, hXC⟩ := hH.nonempty; exact ⟨mkHrushovskiMarkedSpace hH X hXC, hXC, rfl⟩
  · rintro M ⟨hMC, hdist⟩; rw [hdist, Set.mem_ofPred_eq]; exact hH.strongSub_univ _ hMC
  · obtain ⟨C₀, hC₀sub, hC₀cnt, hC₀iso⟩ := hH.essentiallyCountable
    have _ : Countable C₀ := Set.countable_coe_iff.mpr hC₀cnt
    let rep : C₀ → MarkedMetricSpace.{u} := fun x ↦ mkHrushovskiMarkedSpace hH x.1 (hC₀sub x.2)
    refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨hC₀sub x.2, rfl⟩
    · rintro M ⟨hMC, hdist⟩
      obtain ⟨Y, hYC₀, ⟨e⟩⟩ := hC₀iso (Bundled.of (c := MetricSpace) M) hMC
      exact ⟨rep ⟨Y, hYC₀⟩, ⟨⟨Y, hYC₀⟩, rfl⟩, ⟨hrushovskiMarkedIso hH hdist rfl e⟩⟩
  · rintro M ⟨hMC, hdist⟩ S hS
    have hS_str : StrongSub (Bundled.of (c := MetricSpace) M) S := by
      rwa [hdist, Set.mem_ofPred_eq] at hS
    have hsub : (M.restrict S hS).distinguished =
        {T : Set (M.restrict S hS) |
          StrongSub (Bundled.of (c := MetricSpace) (M.restrict S hS)) T} := by
      ext T
      change ((↑) : S → M) '' T ∈ M.distinguished ↔ StrongSub (Bundled.of (c := MetricSpace) ↥S) T
      rw [hdist, Set.mem_ofPred_eq]
      have hpre : ((↑) : S → M) ⁻¹' (((↑) : S → M) '' T) = T :=
        Set.preimage_image_eq T Subtype.val_injective
      exact ⟨fun h ↦ hpre ▸ hH.strongSub_of_subset hMC (Subtype.coe_image_subset S T) h hS_str,
        fun h ↦ hH.strongSub_trans hMC hS_str h⟩
    exact ⟨M.restrict S hS, ⟨hH.hp hMC hS_str, hsub⟩, ⟨MarkedMetricIso.refl _⟩⟩
  · rintro A ⟨hAC, hdistA⟩ B ⟨hBC, hdistB⟩
    obtain ⟨D, k₁, k₂, hDC, hk₁, hk₂⟩ := hH.jep hAC hBC
    let D' := mkHrushovskiMarkedSpace hH D hDC
    exact ⟨D', ⟨hDC, rfl⟩, ⟨hrushovskiMarkedEmb hH hDC hdistA rfl k₁ hk₁⟩,
      ⟨hrushovskiMarkedEmb hH hDC hdistB rfl k₂ hk₂⟩⟩
  · rintro A ⟨hAC, -⟩ B₁ ⟨hB₁C, hdist₁⟩ B₂ ⟨hB₂C, hdist₂⟩ i₁ i₂
    have hi₁ : IsStrongEmb (X := Bundled.of (c := MetricSpace) A)
        (Y := Bundled.of (c := MetricSpace) B₁) StrongSub i₁ :=
      ⟨i₁.isometry, by simpa only [hdist₁, Set.mem_ofPred_eq] using i₁.range_mem_distinguished⟩
    have hi₂ : IsStrongEmb (X := Bundled.of (c := MetricSpace) A)
        (Y := Bundled.of (c := MetricSpace) B₂) StrongSub i₂ :=
      ⟨i₂.isometry, by simpa only [hdist₂, Set.mem_ofPred_eq] using i₂.range_mem_distinguished⟩
    obtain ⟨D, k₁, k₂, hDC, hk₁, hk₂, hcomm⟩ := hH.ap hAC hB₁C hB₂C hi₁ hi₂
    let D' := mkHrushovskiMarkedSpace hH D hDC
    exact ⟨D', ⟨hDC, rfl⟩, hrushovskiMarkedEmb hH hDC hdist₁ rfl k₁ hk₁,
      hrushovskiMarkedEmb hH hDC hdist₂ rfl k₂ hk₂,
      MarkedMetricEmb.ext fun a ↦ congrFun hcomm a⟩

/-- **Hrushovski limit universality, strong-subspace characterization, and $\le$-homogeneity**
(`hyperbolicUrysohn.tex:227-228`): in any marked Fraïssé limit `L` of
`hrushovskiMarkedClass C StrongSub`, `L` is countable, `S ∈ L.distinguished` iff `S` is finite and
strongly embedded in every distinguished `T ⊇ S`, every `A ∈ C` strongly embeds into `L`, and every
metric isometry `↥S ≃ᵢ ↥T` between strongly embedded subspaces extends to `MarkedMetricIso L L`. -/
theorem hrushovskiLimit_universal_and_homogeneous {C : Set (Bundled.{u} MetricSpace)}
    {StrongSub : ∀ X : Bundled.{u} MetricSpace, Set X → Prop}
    (hH : IsMetricHrushovskiClass C StrongSub) {L : MarkedMetricSpace.{u}}
    (hL : IsMarkedFraisseLimit (hrushovskiMarkedClass C StrongSub) L) :
    Countable L ∧
      (∀ S : Set L, S ∈ L.distinguished ↔
        S.Finite ∧ ∀ T ∈ L.distinguished, S ⊆ T →
          StrongSub (Bundled.of (c := MetricSpace) ↥T) (((↑) : T → L) ⁻¹' S)) ∧
      (∀ A ∈ C, ∃ f : A → L, Isometry f ∧ Set.range f ∈ L.distinguished) ∧
      (∀ (S T : Set L), S ∈ L.distinguished → T ∈ L.distinguished →
        ∀ e : ↥S ≃ᵢ ↥T, ∃ Φ : MarkedMetricIso L L, ∀ s : S, Φ s.1 = (e s).1) := by
  classical
  have hrestr : ∀ (T : Set L) (hT : T ∈ L.distinguished),
      (L.restrict T hT).distinguished =
        {U : Set (L.restrict T hT) |
          StrongSub (Bundled.of (c := MetricSpace) (L.restrict T hT)) U} := by
    intro T hT; obtain ⟨B, ⟨_, hdistB⟩, ⟨φ⟩⟩ := hL.age T hT
    ext U
    change U ∈ (L.restrict T hT).distinguished ↔ StrongSub (Bundled.of (c := MetricSpace) ↥T) U
    rw [← φ.image_mem_distinguished_iff U, hdistB, Set.mem_ofPred_eq]
    exact hH.isometry_invariant (X := Bundled.of (c := MetricSpace) ↥T)
      (Y := Bundled.of (c := MetricSpace) B) φ.toIsometryEquiv U
  obtain ⟨chain, hcm, hmono, hunion, -⟩ := hL.cofinal
  refine ⟨hL.countable_of_finite fun _ hM ↦ hH.finite _ hM.1, ?_, ?_, ?_⟩
  · intro S; constructor
    · intro hS; obtain ⟨A, hA, ⟨φA⟩⟩ := hL.age S hS; have _ : Finite A := hH.finite _ hA.1
      refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv A φA.toIsometryEquiv.toEquiv.symm),
        fun T hT hST ↦ ?_⟩
      have hpre := L.preimage_mem_restrict_distinguished hT hS hST
      rw [hrestr T hT] at hpre; exact hpre
    · rintro ⟨hSfin, hSall⟩; have _ : Fintype S := hSfin.fintype
      choose idx hidx using fun x : S ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
      let n := Finset.univ.sup idx
      have hSn : S ⊆ chain n := fun x hx ↦
        hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)
      have hpre_mem : ((↑) : chain n → L) ⁻¹' S ∈
          (L.restrict (chain n) (hcm n)).distinguished := by
        rw [hrestr (chain n) (hcm n)]; exact hSall (chain n) (hcm n) hSn
      have himg_eq : ((↑) : chain n → L) '' (((↑) : chain n → L) ⁻¹' S) = S :=
        Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hSn)
      exact himg_eq ▸ (MarkedMetricSpace.mem_restrict_distinguished_iff _ (hcm n)).mp hpre_mem
  · intro A hAC
    obtain ⟨f⟩ := hL.universal (mkHrushovskiMarkedSpace hH A hAC) ⟨hAC, rfl⟩
    exact ⟨f, f.isometry, f.range_mem_distinguished⟩
  · intro S T hS hT e
    exact hL.homogeneous S T hS hT (hrushovskiMarkedIso hH (hrestr S hS) (hrestr T hT) e)

/-- Instantiation (`hyperbolicUrysohn.tex:485`): for every $\delta \ge 0$, finite nonempty
rational-distance Gromov $\delta$-hyperbolic metric spaces with $\delta$-closed subspaces form a
metric Hrushovski class. -/
theorem isMetricHrushovskiClass_finiteRatDistDeltaHyperbolic {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMetricHrushovskiClass
      {X : Bundled.{0} MetricSpace |
        Finite X ∧ Nonempty X ∧ HasRatDist X ∧ IsDeltaHyperbolic X δ}
      (fun _ S ↦ IsDeltaClosed δ S) := by
  classical
  let C : Set (Bundled.{0} MetricSpace) :=
    {X | Finite X ∧ Nonempty X ∧ HasRatDist X ∧ IsDeltaHyperbolic X δ}
  have hfin : ∀ X ∈ C, Finite X := fun _ h ↦ h.1
  refine
    { nonempty := ⟨Bundled.of (c := MetricSpace) PUnit,
        inferInstanceAs (Finite PUnit), ⟨PUnit.unit⟩,
        (fun x y : PUnit ↦ ⟨0, by rw [Subsingleton.elim x y, dist_self, Rat.cast_zero]⟩),
        @isDeltaHyperbolic_of_diam_le PUnit _ δ hδ fun x y ↦ by
          rw [Subsingleton.elim x y, dist_self]; exact hδ⟩
      essentiallyCountable := by
        let raw := Σ n : ℕ, (Fin n → Fin n → ℚ)
        let mkM : (n : ℕ) → (d : Fin n → Fin n → ℚ) → (∀ i, d i i = 0) →
            (∀ i j, d i j = d j i) → (∀ i j k, d i k ≤ d i j + d j k) →
            (∀ i j, d i j = 0 → i = j) → MetricSpace (Fin n) := fun _ d h0 hc ht heq ↦
          { dist := fun i j ↦ (d i j : ℝ), dist_self := fun i ↦ by simp [h0 i],
            dist_comm := fun i j ↦ by simp [hc i j],
            dist_triangle := fun i j k ↦ by exact_mod_cast ht i j k,
            eq_of_dist_eq_zero := fun {i j} h ↦ heq i j (by exact_mod_cast h) }
        let Valid := {p : raw // Nonempty (Fin p.1) ∧
          ∃ (h0 : ∀ i, p.2 i i = 0) (hc : ∀ i j, p.2 i j = p.2 j i)
            (ht : ∀ i j k, p.2 i k ≤ p.2 i j + p.2 j k) (heq : ∀ i j, p.2 i j = 0 → i = j),
            @IsDeltaHyperbolic (Fin p.1) (mkM p.1 p.2 h0 hc ht heq).toPseudoMetricSpace δ}
        have _ : Countable raw := inferInstance; have _ : Countable Valid := Subtype.countable
        let rep : Valid → Bundled.{0} MetricSpace := fun v ↦
          @Bundled.of MetricSpace (Fin v.1.1)
            (mkM v.1.1 v.1.2 v.2.2.choose v.2.2.choose_spec.choose
              v.2.2.choose_spec.choose_spec.choose
              v.2.2.choose_spec.choose_spec.choose_spec.choose)
        refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
        · rintro _ ⟨v, rfl⟩
          exact ⟨inferInstanceAs (Finite (Fin v.1.1)), v.2.1,
            fun i j ↦ ⟨v.1.2 i j, rfl⟩, v.2.2.choose_spec.choose_spec.choose_spec.choose_spec⟩
        · rintro X ⟨hfinX, hneX, hratX, hhypX⟩
          have _ : Finite X := hfinX; have _ : Fintype X := Fintype.ofFinite X
          let n := Fintype.card X; let e : X ≃ Fin n := Fintype.equivFin X
          let d : Fin n → Fin n → ℚ := fun i j ↦ (hratX (e.symm i) (e.symm j)).choose
          have hd : ∀ i j, (d i j : ℝ) = dist (e.symm i) (e.symm j) := fun i j ↦
            (hratX (e.symm i) (e.symm j)).choose_spec.symm
          have h0 : ∀ i, d i i = 0 := fun i ↦ by exact_mod_cast (hd i i).trans (dist_self _)
          have hc : ∀ i j, d i j = d j i := fun i j ↦ by
            exact_mod_cast (hd i j).trans ((dist_comm _ _).trans (hd j i).symm)
          have ht : ∀ i j k, d i k ≤ d i j + d j k := fun i j k ↦ by
            have := dist_triangle (e.symm i) (e.symm j) (e.symm k)
            rw [← hd i k, ← hd i j, ← hd j k] at this; exact_mod_cast this
          have heq : ∀ i j, d i j = 0 → i = j := fun i j hij ↦ e.symm.injective
            (eq_of_dist_eq_zero (by rw [← hd i j, hij, Rat.cast_zero]))
          let _ : MetricSpace (Fin n) := mkM n d h0 hc ht heq
          have hiso : X ≃ᵢ Fin n :=
            { toEquiv := e, isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
                change (d (e x) (e y) : ℝ) = dist x y
                rw [hd, e.symm_apply_apply, e.symm_apply_apply] }
          let v : Valid := ⟨⟨n, d⟩, ⟨e hneX.some⟩, h0, hc, ht, heq,
            hiso.symm.isometry.isDeltaHyperbolic hhypX⟩
          exact ⟨rep v, ⟨v, rfl⟩,
            ⟨{ toEquiv := e, isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
                change (v.1.2 (e x) (e y) : ℝ) = dist x y
                rw [hd, e.symm_apply_apply, e.symm_apply_apply] }⟩⟩
      finite := hfin
      carrier_nonempty := fun _ h ↦ h.2.1
      isometry_invariant := fun _ _ e _ ↦ isDeltaClosed_image_isometryEquiv_iff e
      strongSub_univ := fun X hX ↦ by have _ : Nonempty X := hX.2.1; exact isDeltaClosed_univ δ
      strongSub_trans := fun X _ T hT U hU ↦ by
        have hpre : ((↑) : T → X) ⁻¹' (((↑) : T → X) '' U) = U :=
          Set.preimage_image_eq U Subtype.val_injective
        exact (hpre.symm ▸ hU).trans (Subtype.coe_image_subset T U) hT
      strongSub_of_subset := fun _ _ _ _ hST hS _ ↦ hS.of_subset hST
      strongSub_inter := fun _ _ _ _ hA hB hne ↦ hA.inter hB hne
      wellFounded := wellFounded_strictStrongEmbRel_of_finite _ hfin
      hp := fun X hX S hS ↦ by
        have _ : Finite X := hX.1
        exact ⟨inferInstanceAs (Finite S), hS.nonempty.to_subtype, hX.2.2.1.subtype S,
          hX.2.2.2.subtype S⟩
      jep := fun B₁ B₂ hB₁ hB₂ ↦ by
        have _ : Finite B₁ := hB₁.1; have _ : Finite B₂ := hB₂.1
        have ha₀ := isDeltaClosed_singleton hδ hB₁.2.1.some
        have hb₀ := isDeltaClosed_singleton hδ hB₂.2.1.some
        let e : ({hB₁.2.1.some} : Set B₁) ≃ᵢ ({hB₂.2.1.some} : Set B₂) :=
          { toFun := fun _ ↦ ⟨hB₂.2.1.some, rfl⟩, invFun := fun _ ↦ ⟨hB₁.2.1.some, rfl⟩,
            left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm,
            right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm,
            isometry_toFun := Isometry.of_dist_eq fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
              cases Set.mem_singleton_iff.mp hx; cases Set.mem_singleton_iff.mp hy; simp }
        let Am := CanonicalAmalgam ha₀.isGated hb₀.isGated e
        exact ⟨Bundled.of (c := MetricSpace) Am,
          CanonicalAmalgam.inl, CanonicalAmalgam.inr ha₀.isGated hb₀.isGated e,
          ⟨inferInstanceAs (Finite Am), inferInstanceAs (Nonempty Am),
            exists_rat_dist_canonicalAmalgam hB₁.2.2.1 hB₂.2.2.1,
            isDeltaHyperbolic_canonicalAmalgam hB₁.2.2.2 hB₂.2.2.2 ha₀ hb₀⟩,
          ⟨CanonicalAmalgam.isometry_inl ha₀.isGated hb₀.isGated e,
            CanonicalAmalgam.isDeltaClosed_range_inl ha₀.isGated hb₀.isGated e hb₀⟩,
          ⟨CanonicalAmalgam.isometry_inr ha₀.isGated hb₀.isGated e,
            CanonicalAmalgam.isDeltaClosed_range_inr ha₀.isGated hb₀.isGated e ha₀⟩⟩
      ap := fun A B₁ B₂ _ hB₁ hB₂ i₁ i₂ ⟨hi₁, hA₁⟩ ⟨hi₂, hA₂⟩ ↦ by
        have _ : Finite B₁ := hB₁.1; have _ : Finite B₂ := hB₂.1
        let e : Set.range i₁ ≃ᵢ Set.range i₂ :=
          hi₁.isometryEquivOnRange.symm.trans hi₂.isometryEquivOnRange
        let Am := CanonicalAmalgam hA₁.isGated hA₂.isGated e
        refine ⟨Bundled.of (c := MetricSpace) Am,
          CanonicalAmalgam.inl, CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e,
          ⟨inferInstanceAs (Finite Am), inferInstanceAs (Nonempty Am),
            exists_rat_dist_canonicalAmalgam hB₁.2.2.1 hB₂.2.2.1,
            isDeltaHyperbolic_canonicalAmalgam hB₁.2.2.2 hB₂.2.2.2 hA₁ hA₂⟩,
          ⟨CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated e,
            CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated e hA₂⟩,
          ⟨CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated e,
            CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated e hA₁⟩,
          funext fun a ↦ ?_⟩
        have ha : (e ⟨i₁ a, ⟨a, rfl⟩⟩).1 = i₂ a := by
          change (hi₂.isometryEquivOnRange (hi₁.isometryEquivOnRange.symm
            (hi₁.isometryEquivOnRange a))).1 = i₂ a
          rw [hi₁.isometryEquivOnRange.symm_apply_apply]; rfl
        change CanonicalAmalgam.inl (i₁ a) = CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ a)
        rw [← ha]; exact CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩ }

end HrushovskiClasses

end Papers.arxiv_2502_14813
