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

public import Papers.arxiv_2502_14813.UniversalHyperbolic

/-!
# Marked Closure and Canonical Amalgam Stationary Independence

Formalizes Corollary 3.16 and Definition 5.1 of
Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`):
- `markedClosure`: intersection of distinguished supersets, least
  distinguished superset characterization, idempotence, and marked-isomorphism covariance.
- `markedClosureAmalgam` and `MarkedStationaryIndep`: canonical amalgam over
  $\mathrm{cl}(B)$ and metric cross-distance + distinguished-subset characterization
  `markedStationaryIndep_iff_dist_eq` on any marked metric space whose distinguished subsets are
  $\delta$-closed.
- Specialization `stationaryIndepAmalgam`, `StationaryIndep`, and `stationaryIndep_iff_dist_eq` on
  `markedHyperbolicLimit hC₀`.

## Main declarations

- `exists_mem_distinguished_superset_of_finite`, `markedClosure`, `markedClosure_def`,
  `mem_markedClosure_iff`, `subset_markedClosure`, `markedClosure_subset`, `markedClosure_mono`,
  `nonempty_markedClosure`, `markedClosure_mem_distinguished`,
  `markedClosure_mem_distinguished_of_finite`, `markedClosure_of_mem_distinguished`,
  `markedClosure_idem_of_mem`, `eq_markedClosure_of_least`, `markedClosure_image_iso`,
  `markedClosure_image_aut`, `markedClosure_union_left`, `markedClosure_union_right`
- `restrictInclEmb`, `restrictCongrEq`, `restrictMapIso`, `restrictAutIso`,
  `glue_distinguished_of_iso_surj`
- `markedClosureAmalgam`, `MarkedStationaryIndep`, `markedStationaryIndep_iff_dist_eq`
- `limit_props`, `limit_props_finite`, `markedClosure_mem_distinguished_limit`,
  `isDeltaClosed_markedClosure`, `finite_markedClosure`, `stationaryIndepAmalgam`,
  `stationaryIndepInl`, `stationaryIndepInr`, `stationaryIndepGlue`, `StationaryIndep`,
  `stationaryIndep_def`, `stationaryIndep_iff`, `stationaryIndep_iff_dist_eq`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{cor: marked closure}`, `\label{def:SIR}`.

## Formalization Notes

- `\label{cor: marked closure}` (`hyperbolicUrysohn.tex:601-604`) requires every space in `C₀` (or
  every distinguished subset of `M`) to be finite; counterexamples for infinite marked classes
  such as `realRationalIntervalMarkedSpace` are proved in `StationaryIndepBasic.lean` and
  documented in `README.md#formalization-notes`.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Marked Closure -/

section MarkedClosure

variable {M : MarkedMetricSpace.{u}}

private lemma exists_mem_chain_of_finite_marked {chain : ℕ → Set M}
    (hmono : Monotone chain) (hunion : (⋃ n, chain n) = Set.univ)
    {A : Set M} (hA : A.Finite) : ∃ n : ℕ, A ⊆ chain n := by
  classical
  have _ : Fintype A := hA.fintype
  choose idx hidx using fun x : A ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
  exact ⟨Finset.univ.sup idx, fun x hx ↦
    hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩

/-- Any finite subset of a marked Fraïssé limit is contained in a distinguished subset. -/
theorem exists_mem_distinguished_superset_of_finite {C : Set MarkedMetricSpace.{u}}
    (hL : IsMarkedFraisseLimit C M) {A : Set M} (hA : A.Finite) :
    ∃ B ∈ M.distinguished, A ⊆ B := by
  obtain ⟨chain, hmem, hmono, huniv, -⟩ := hL.cofinal
  obtain ⟨n, hn⟩ := exists_mem_chain_of_finite_marked hmono huniv hA
  exact ⟨chain n, hmem n, hn⟩

/-- **Marked closure**: the intersection of all distinguished
subsets of `M` containing `A`:
$$
  \mathrm{cl}(A) = \bigcap \{B \in \mathcal{D}_M \mid A \subseteq B\}.
$$
When every distinguished subset of `M` is finite and `A` is nonempty and contained in some
distinguished subset (in particular, nonempty and finite in a marked Fraïssé limit),
`markedClosure M A` is the unique smallest distinguished ($\delta$-closed) subset containing `A`.
-/
@[expose] def markedClosure (M : MarkedMetricSpace.{u}) (A : Set M) : Set M :=
  ⋂₀ {B : Set M | B ∈ M.distinguished ∧ A ⊆ B}

lemma markedClosure_def (M : MarkedMetricSpace.{u}) (A : Set M) :
    markedClosure M A = ⋂₀ {B : Set M | B ∈ M.distinguished ∧ A ⊆ B} := rfl

@[simp, grind =]
lemma mem_markedClosure_iff {A : Set M} {x : M} :
    x ∈ markedClosure M A ↔ ∀ B ∈ M.distinguished, A ⊆ B → x ∈ B := by
  simp only [markedClosure_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

lemma subset_markedClosure (A : Set M) : A ⊆ markedClosure M A :=
  fun _ hx ↦ mem_markedClosure_iff.mpr fun _ _ hAB ↦ hAB hx

lemma markedClosure_subset {A B : Set M} (hB : B ∈ M.distinguished) (hAB : A ⊆ B) :
    markedClosure M A ⊆ B :=
  fun _ hx ↦ mem_markedClosure_iff.mp hx B hB hAB

lemma markedClosure_mono {A₁ A₂ : Set M} (h : A₁ ⊆ A₂) :
    markedClosure M A₁ ⊆ markedClosure M A₂ :=
  fun _ hx ↦ mem_markedClosure_iff.mpr fun B hB hA₂B ↦
    mem_markedClosure_iff.mp hx B hB (h.trans hA₂B)

lemma nonempty_markedClosure {A : Set M} (hA : A.Nonempty) : (markedClosure M A).Nonempty :=
  hA.mono (subset_markedClosure A)

/-- If every distinguished subset of `M` is finite, `A` is nonempty, and `A` is contained in some
distinguished subset, then `markedClosure M A ∈ M.distinguished`. -/
theorem markedClosure_mem_distinguished
    (hfin : ∀ S ∈ M.distinguished, S.Finite) {A : Set M} (hAne : A.Nonempty)
    (hsup : ∃ B ∈ M.distinguished, A ⊆ B) :
    markedClosure M A ∈ M.distinguished := by
  obtain ⟨B₀, hB₀, hAB₀⟩ := hsup
  exact sInter_mem_of_finite_distinguished hfin ⟨B₀, hB₀, hAB₀⟩
    (fun _ h ↦ h.1) (hAne.mono (subset_markedClosure A))

/-- Finite-subset specialization in any marked Fraïssé limit with finite distinguished subsets:
every nonempty finite subset `A` has `markedClosure M A ∈ M.distinguished`. -/
theorem markedClosure_mem_distinguished_of_finite {C : Set MarkedMetricSpace.{u}}
    (hL : IsMarkedFraisseLimit C M) (hfin : ∀ S ∈ M.distinguished, S.Finite)
    {A : Set M} (hAfin : A.Finite) (hAne : A.Nonempty) :
    markedClosure M A ∈ M.distinguished :=
  markedClosure_mem_distinguished hfin hAne (exists_mem_distinguished_superset_of_finite hL hAfin)

/-- Joint distinguished membership of `cl B`, `cl (A ∪ B)`, `cl (B ∪ C)`, and `cl (A ∪ B ∪ C)` for
finite `A, B, C` with `B` nonempty. -/
lemma markedClosure_quad_mem_distinguished
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {A B C : Set M} (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) (hCfin : C.Finite) :
    markedClosure M B ∈ M.distinguished ∧
    markedClosure M (A ∪ B) ∈ M.distinguished ∧
    markedClosure M (B ∪ C) ∈ M.distinguished ∧
    markedClosure M (A ∪ B ∪ C) ∈ M.distinguished :=
  ⟨hmem hBfin hBne,
   hmem (hAfin.union hBfin) (hBne.mono Set.subset_union_right),
   hmem (hBfin.union hCfin) (hBne.mono Set.subset_union_left),
   hmem ((hAfin.union hBfin).union hCfin)
     (hBne.mono (Set.subset_union_right.trans Set.subset_union_left))⟩

/-- Every distinguished subset is fixed by `markedClosure`. -/
@[simp]
lemma markedClosure_of_mem_distinguished {B : Set M} (hB : B ∈ M.distinguished) :
    markedClosure M B = B :=
  Subset.antisymm (markedClosure_subset hB Subset.rfl) (subset_markedClosure B)

/-- Idempotence of `markedClosure` when `markedClosure M A ∈ M.distinguished`. -/
lemma markedClosure_idem_of_mem {A : Set M} (hcl : markedClosure M A ∈ M.distinguished) :
    markedClosure M (markedClosure M A) = markedClosure M A :=
  markedClosure_of_mem_distinguished hcl

/-- Uniqueness characterization of `markedClosure M A` as the least distinguished superset of `A`.
-/
theorem eq_markedClosure_of_least {A K : Set M} (hK : K ∈ M.distinguished) (hAK : A ⊆ K)
    (hleast : ∀ B ∈ M.distinguished, A ⊆ B → K ⊆ B) :
    K = markedClosure M A :=
  Subset.antisymm (fun _ hx ↦ mem_markedClosure_iff.mpr fun B hB hAB ↦ hleast B hB hAB hx)
    (markedClosure_subset hK hAK)

/-- Covariance of `markedClosure` under marked metric isomorphisms. -/
theorem markedClosure_image_iso {N : MarkedMetricSpace.{u}} (φ : MarkedMetricIso M N) (A : Set M) :
    markedClosure N (φ '' A) = φ '' markedClosure M A := by
  ext y
  rw [mem_markedClosure_iff]
  constructor
  · intro hy
    refine ⟨φ.symm y, mem_markedClosure_iff.mpr fun B hB hAB ↦ ?_, φ.apply_symm_apply y⟩
    have himg : φ '' B ∈ N.distinguished := (φ.image_mem_distinguished_iff B).mpr hB
    obtain ⟨x, hxB, hxy⟩ := hy (φ '' B) himg (Set.image_mono hAB)
    rw [← hxy, φ.symm_apply_apply]
    exact hxB
  · rintro ⟨x, hx, rfl⟩ B hB hAB
    have hpre : φ ⁻¹' B ∈ M.distinguished := (φ.preimage_mem_distinguished_iff B).mpr hB
    exact mem_markedClosure_iff.mp hx (φ ⁻¹' B) hpre (Set.image_subset_iff.mp hAB)

/-- Invariance of `markedClosure` under marked automorphisms. -/
theorem markedClosure_image_aut (φ : MarkedMetricIso M M) (A : Set M) :
    markedClosure M (φ '' A) = φ '' markedClosure M A :=
  markedClosure_image_iso φ A

lemma markedClosure_union_left {A B : Set M} (hcl : markedClosure M (A ∪ B) ∈ M.distinguished) :
    markedClosure M (markedClosure M A ∪ B) = markedClosure M (A ∪ B) :=
  Subset.antisymm
    (markedClosure_subset hcl
      (Set.union_subset (markedClosure_mono Set.subset_union_left)
        (Set.subset_union_right.trans (subset_markedClosure (A ∪ B)))))
    (markedClosure_mono (Set.union_subset_union_left B (subset_markedClosure A)))

lemma markedClosure_union_right {A B : Set M} (hcl : markedClosure M (A ∪ B) ∈ M.distinguished) :
    markedClosure M (A ∪ markedClosure M B) = markedClosure M (A ∪ B) :=
  Subset.antisymm
    (markedClosure_subset hcl
      (Set.union_subset (Set.subset_union_left.trans (subset_markedClosure (A ∪ B)))
        (markedClosure_mono Set.subset_union_right)))
    (markedClosure_mono (Set.union_subset_union_right A (subset_markedClosure B)))

end MarkedClosure

/-! ### Restriction Helpers and General Canonical Amalgam Stationary Independence -/

section MarkedClosureAmalgam

/-- Canonical marked embedding from a distinguished restriction `M.restrict S hS` into a larger
distinguished restriction `M.restrict T hT` (`S ⊆ T`). -/
@[expose] def restrictInclEmb (M : MarkedMetricSpace.{u}) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hST : S ⊆ T) :
    MarkedMetricEmb (M.restrict S hS) (M.restrict T hT) where
  toFun x := ⟨x.1, hST x.2⟩
  isometry' := Isometry.of_dist_eq fun _ _ ↦ rfl
  range_mem := by
    change ((↑) : T → M) '' Set.range (fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) ∈ M.distinguished
    have hImg : ((↑) : T → M) '' Set.range (fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) = S := by
      ext z; constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2
      · intro hz; exact ⟨⟨z, hST hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    rwa [hImg]
  image_mem_iff U := by
    change ((↑) : T → M) '' ((fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) '' U) ∈ M.distinguished ↔
      ((↑) : S → M) '' U ∈ M.distinguished
    have hImg : ((↑) : T → M) '' ((fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) '' U) =
        ((↑) : S → M) '' U := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hST x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
    rw [hImg]

@[simp]
lemma restrictInclEmb_apply (M : MarkedMetricSpace.{u}) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hST : S ⊆ T)
    (x : M.restrict S hS) :
    (restrictInclEmb M hS hT hST x).1 = x.1 := rfl

lemma restrict_all_deltaClosed {X : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ A ∈ X.distinguished, IsDeltaClosed δ A)
    (S : Set X) (hS : S ∈ X.distinguished) :
    ∀ T ∈ (X.restrict S hS).distinguished, IsDeltaClosed δ T := fun T hT ↦ by
  have hPre : ((↑) : S → X) ⁻¹' (((↑) : S → X) '' T) = T :=
    Set.preimage_image_eq T Subtype.val_injective
  exact hPre ▸ (hdc _ hT).of_subset (Subtype.coe_image_subset S T)

lemma range_restrictInclEmb_deltaClosed_of {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ A ∈ M.distinguished, IsDeltaClosed δ A) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hST : S ⊆ T) :
    IsDeltaClosed δ (Set.range (restrictInclEmb M hS hT hST)) :=
  (restrict_all_deltaClosed hdc _ hT) _ (restrictInclEmb M hS hT hST).range_mem_distinguished

/-- Marked isomorphism between `M.restrict S₁ hS₁` and `M.restrict S₂ hS₂` when `S₁ = S₂`. -/
@[expose] def restrictCongrEq (M : MarkedMetricSpace.{u}) {S₁ S₂ : Set M}
    (hS₁ : S₁ ∈ M.distinguished) (hS₂ : S₂ ∈ M.distinguished) (hEq : S₁ = S₂) :
    MarkedMetricIso (M.restrict S₁ hS₁) (M.restrict S₂ hS₂) where
  toIsometryEquiv :=
    { toFun := fun x ↦ ⟨x.1, hEq ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hEq.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  map_distinguished_iff U := by
    subst hEq
    change ((↑) : S₁ → M) '' ((fun x : S₁ ↦ (⟨x.1, x.2⟩ : S₁)) '' U) ∈ M.distinguished ↔
      ((↑) : S₁ → M) '' U ∈ M.distinguished
    have hImg : (fun x : S₁ ↦ (⟨x.1, x.2⟩ : S₁)) '' U = U := by
      ext z; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [hImg]

@[simp]
lemma restrictCongrEq_apply (M : MarkedMetricSpace.{u}) {S₁ S₂ : Set M}
    (hS₁ : S₁ ∈ M.distinguished) (hS₂ : S₂ ∈ M.distinguished) (hEq : S₁ = S₂)
    (x : M.restrict S₁ hS₁) :
    (restrictCongrEq M hS₁ hS₂ hEq x).1 = x.1 := rfl

/-- Marked isomorphism `M.restrict S hS ≃ N.restrict (e '' S) _` induced by a marked isomorphism
`e : M ≃ N`. -/
@[expose] def restrictMapIso {M N : MarkedMetricSpace.{u}}
    (e : MarkedMetricIso M N) {S : Set M} (hS : S ∈ M.distinguished) :
    MarkedMetricIso (M.restrict S hS)
      (N.restrict (e '' S) ((e.image_mem_distinguished_iff S).mpr hS)) where
  toIsometryEquiv :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ e.dist_eq x.1 y.1 }
  map_distinguished_iff U := by
    let f : M.restrict S hS →
        N.restrict (e '' S) ((e.image_mem_distinguished_iff S).mpr hS) :=
      fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
    change ((↑) : e '' S → N) '' (f '' U) ∈ N.distinguished ↔
      ((↑) : S → M) '' U ∈ M.distinguished
    have hEq : ((↑) : e '' S → N) '' (f '' U) = e '' (((↑) : S → M) '' U) := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hEq, e.image_mem_distinguished_iff]

@[simp]
lemma restrictMapIso_apply {M N : MarkedMetricSpace.{u}}
    (e : MarkedMetricIso M N) {S : Set M} (hS : S ∈ M.distinguished) (x : M.restrict S hS) :
    (restrictMapIso e hS x).1 = e x.1 := rfl

/-- Marked isomorphism `M.restrict S hS ≃ M.restrict (σ '' S) _` induced by a marked automorphism
`σ : M ≃ M`. -/
@[expose] def restrictAutIso (M : MarkedMetricSpace.{u}) (σ : MarkedMetricIso M M)
    {S : Set M} (hS : S ∈ M.distinguished) :
    MarkedMetricIso (M.restrict S hS)
      (M.restrict (σ '' S) ((σ.image_mem_distinguished_iff S).mpr hS)) :=
  restrictMapIso σ hS

@[simp]
lemma restrictAutIso_apply (M : MarkedMetricSpace.{u}) (σ : MarkedMetricIso M M)
    {S : Set M} (hS : S ∈ M.distinguished) (x : M.restrict S hS) :
    (restrictAutIso M σ hS x).1 = σ x.1 := rfl

lemma glue_distinguished_of_iso_surj {M : MarkedMetricSpace.{u}}
    {S : Set M} (hS : S ∈ M.distinguished) {D : MarkedMetricSpace.{u}}
    (e : MarkedMetricEmb (M.restrict S hS) D) (hSurj : Surjective e)
    (g : D → M) (hg : ∀ x : M.restrict S hS, g (e x) = x.1) (T : Set D) :
    T ∈ D.distinguished ↔ g '' T ∈ M.distinguished := by
  let φ : MarkedMetricIso (M.restrict S hS) D :=
    { toIsometryEquiv :=
        { toEquiv := Equiv.ofBijective e ⟨e.injective, hSurj⟩
          isometry_toFun := e.isometry }
      map_distinguished_iff := e.image_mem_distinguished_iff }
  have hφ_apply : ∀ x, φ x = e x := fun _ ↦ rfl
  have hImg : g '' T = (fun x : M.restrict S hS ↦ (x.1 : M)) '' (φ.symm '' T) := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := hSurj w
      have hφ : φ.symm (e x) = x := by rw [← hφ_apply x, φ.symm_apply_apply]
      exact ⟨x, ⟨e x, hw, hφ⟩, (hg x).symm⟩
    · rintro ⟨x, ⟨w, hw, hwx⟩, rfl⟩
      have he : e x = w := by rw [← hφ_apply x, ← hwx, φ.apply_symm_apply]
      exact ⟨w, hw, by rw [← he, hg x]⟩
  change T ∈ D.distinguished ↔ g '' T ∈ M.distinguished
  rw [hImg]
  exact (φ.symm.image_mem_distinguished_iff T).symm.trans
    (MarkedMetricSpace.mem_restrict_distinguished_iff M hS).symm

/-- **Canonical amalgam over $\mathrm{cl}(B)$**: for subsets `A, B, C` in a marked metric space `M`
whose distinguished subsets are $\delta$-closed and whose closures `cl B`, `cl (A ∪ B)`,
`cl (B ∪ C)` are distinguished, constructs `cl (A ∪ B) ⊗_{cl B} cl (B ∪ C)`. -/
@[expose] noncomputable def markedClosureAmalgam {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished) :
    MarkedMetricSpace.{u} :=
  canonicalAmalgamMarked
    (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right))
    (restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left))
    (range_restrictInclEmb_deltaClosed_of hdc hB hAB (markedClosure_mono Set.subset_union_right))
    (range_restrictInclEmb_deltaClosed_of hdc hB hBC (markedClosure_mono Set.subset_union_left))

/-- Left marked embedding of `cl (A ∪ B)` into `markedClosureAmalgam hdc hB hAB hBC`. -/
@[expose] noncomputable def markedClosureAmalgamInl {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished) :
    MarkedMetricEmb (M.restrict (markedClosure M (A ∪ B)) hAB)
      (markedClosureAmalgam hdc hB hAB hBC) :=
  canonicalAmalgamMarkedInl
    (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right))
    (restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left))
    (range_restrictInclEmb_deltaClosed_of hdc hB hAB (markedClosure_mono Set.subset_union_right))
    (range_restrictInclEmb_deltaClosed_of hdc hB hBC (markedClosure_mono Set.subset_union_left))
    (M.univ_mem_restrict _ hAB)
    (restrict_all_deltaClosed hdc _ hAB)

/-- Right marked embedding of `cl (B ∪ C)` into `markedClosureAmalgam hdc hB hAB hBC`. -/
@[expose] noncomputable def markedClosureAmalgamInr {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished) :
    MarkedMetricEmb (M.restrict (markedClosure M (B ∪ C)) hBC)
      (markedClosureAmalgam hdc hB hAB hBC) :=
  canonicalAmalgamMarkedInr
    (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right))
    (restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left))
    (range_restrictInclEmb_deltaClosed_of hdc hB hAB (markedClosure_mono Set.subset_union_right))
    (range_restrictInclEmb_deltaClosed_of hdc hB hBC (markedClosure_mono Set.subset_union_left))
    (M.univ_mem_restrict _ hBC)
    (restrict_all_deltaClosed hdc _ hBC)

lemma markedClosureAmalgamInl_comp_eq_inr_comp {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (b : M.restrict (markedClosure M B) hB) :
    markedClosureAmalgamInl hdc hB hAB hBC
        (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right) b) =
      markedClosureAmalgamInr hdc hB hAB hBC
        (restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left) b) :=
  DFunLike.congr_fun
    (canonicalAmalgamMarked_inl_comp_eq_inr_comp
      (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right))
      (restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left))
      (range_restrictInclEmb_deltaClosed_of hdc hB hAB (markedClosure_mono Set.subset_union_right))
      (range_restrictInclEmb_deltaClosed_of hdc hB hBC (markedClosure_mono Set.subset_union_left))
      (M.univ_mem_restrict _ hAB) (restrict_all_deltaClosed hdc _ hAB)
      (M.univ_mem_restrict _ hBC) (restrict_all_deltaClosed hdc _ hBC)) b

lemma markedClosureAmalgam_union_eq_univ {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (z : markedClosureAmalgam hdc hB hAB hBC) :
    (∃ x, markedClosureAmalgamInl hdc hB hAB hBC x = z) ∨
      (∃ y, markedClosureAmalgamInr hdc hB hAB hBC y = z) := by
  let i₁ := restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right)
  let i₂ := restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBC
    (markedClosure_mono Set.subset_union_left)
  have hcov := CanonicalAmalgam.range_inl_union_range_inr hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  have hz : (z : CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) ∈
      Set.range (CanonicalAmalgam.inl : M.restrict (markedClosure M (A ∪ B)) hAB → _) ∪
        Set.range (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) :=
    hcov.symm ▸ Set.mem_univ z
  rcases hz with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨y, hy⟩

private lemma gate_restrictInclEmb_eq {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hST : S ⊆ T)
    (hS_dc : IsDeltaClosed δ S) (x : M.restrict T hT) :
    (Metric.gate (Set.range (restrictInclEmb M hS hT hST))
      (range_restrictInclEmb_deltaClosed_of hdc hS hT hST).isGated x).1 =
      Metric.gate S hS_dc.isGated x.1 := by
  have hRange : Set.range (restrictInclEmb M hS hT hST) = ((↑) : T → M) ⁻¹' S := by
    ext ⟨u, hu⟩
    refine ⟨?_, fun huS ↦ ⟨⟨u, huS⟩, rfl⟩⟩
    rintro ⟨b, hbu⟩
    have hbu' : b.1 = u := congrArg Subtype.val hbu
    exact hbu' ▸ b.2
  refine (Metric.gate_eq_of_isGate hS_dc.isGated ?_).symm
  exact (Metric.isGate_subtype_iff hST).mp
    (hRange ▸ Metric.isGate_gate _ (range_restrictInclEmb_deltaClosed_of hdc hS hT hST).isGated x)

lemma crossDist_markedClosureAmalgam_eq {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (hB_dc : IsDeltaClosed δ (markedClosure M B))
    (x : M.restrict (markedClosure M (A ∪ B)) hAB)
    (y : M.restrict (markedClosure M (B ∪ C)) hBC) :
    dist (markedClosureAmalgamInl hdc hB hAB hBC x) (markedClosureAmalgamInr hdc hB hAB hBC y) =
      dist x.1 (Metric.gate (markedClosure M B) hB_dc.isGated x.1) +
      dist (Metric.gate (markedClosure M B) hB_dc.isGated x.1)
           (Metric.gate (markedClosure M B) hB_dc.isGated y.1) +
      dist (Metric.gate (markedClosure M B) hB_dc.isGated y.1) y.1 := by
  let i₁ := restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right)
  let i₂ := restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBC
    (markedClosure_mono Set.subset_union_left)
  change dist (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated
      hA₂.isGated (canonicalAmalgamBridge i₁ i₂))
    (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y) = _
  rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_def]
  have hg₁ := gate_restrictInclEmb_eq hdc hB hAB (markedClosure_mono Set.subset_union_right) hB_dc x
  have hg₂ := gate_restrictInclEmb_eq hdc hB hBC (markedClosure_mono Set.subset_union_left) hB_dc y
  obtain ⟨b, hb⟩ := Metric.gate_mem (Set.range i₁) hA₁.isGated x
  have hb_eq : (canonicalAmalgamBridge i₁ i₂
      ⟨Metric.gate (Set.range i₁) hA₁.isGated x,
        Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩).1.1 =
      Metric.gate (markedClosure M B) hB_dc.isGated x.1 := by
    have hsub : (⟨Metric.gate (Set.range i₁) hA₁.isGated x,
          Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩ : Set.range i₁) =
        ⟨i₁ b, ⟨b, rfl⟩⟩ := Subtype.ext hb.symm
    rw [hsub, canonicalAmalgamBridge_apply_mem]
    have hb1 : b.1 = (i₁ b).1 := rfl
    have hb2 : b.1 = (i₂ b).1 := rfl
    rw [← hb2, hb1, hb, hg₁]
  have hd1 : dist x (Metric.gate (Set.range i₁) hA₁.isGated x) =
      dist x.1 (Metric.gate (markedClosure M B) hB_dc.isGated x.1) := by
    change dist x.1 (Metric.gate (Set.range i₁) hA₁.isGated x).1 = _; rw [hg₁]
  have hd2 : dist (canonicalAmalgamBridge i₁ i₂
      ⟨Metric.gate (Set.range i₁) hA₁.isGated x,
        Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩).1
      (Metric.gate (Set.range i₂) hA₂.isGated y) =
      dist (Metric.gate (markedClosure M B) hB_dc.isGated x.1)
           (Metric.gate (markedClosure M B) hB_dc.isGated y.1) := by
    change dist (canonicalAmalgamBridge i₁ i₂ _).1.1 (Metric.gate (Set.range i₂) _ y).1 = _
    rw [hb_eq, hg₂]
  have hd3 : dist (Metric.gate (Set.range i₂) hA₂.isGated y) y =
      dist (Metric.gate (markedClosure M B) hB_dc.isGated y.1) y.1 := by
    change dist (Metric.gate (Set.range i₂) hA₂.isGated y).1 y.1 = _; rw [hg₂]
  rw [hd1, hd2, hd3]

/-- Canonical map from `markedClosureAmalgam hdc hB hAB hBC` into `M` extending the subtype
inclusions of `cl (A ∪ B)` and `cl (B ∪ C)`. -/
@[expose] noncomputable def markedClosureAmalgamGlue {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (w : markedClosureAmalgam hdc hB hAB hBC) : M :=
  match w with
  | .inl x => x.1
  | .inrRest y => y.1.1

@[simp, grind =]
lemma markedClosureAmalgamGlue_inl {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (x : M.restrict (markedClosure M (A ∪ B)) hAB) :
    markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInl hdc hB hAB hBC x) = x.1 :=
  rfl

@[simp, grind =]
lemma markedClosureAmalgamGlue_inr {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (y : M.restrict (markedClosure M (B ∪ C)) hBC) :
    markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInr hdc hB hAB hBC y) = y.1 := by
  let i₂ := restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left)
  by_cases hy : y ∈ Set.range i₂
  · rcases hy with ⟨b, rfl⟩
    rw [← markedClosureAmalgamInl_comp_eq_inr_comp hdc hB hAB hBC b,
      markedClosureAmalgamGlue_inl]; rfl
  · have hInr : markedClosureAmalgamInr hdc hB hAB hBC y =
        (CanonicalAmalgam.inrRest ⟨y, hy⟩ : markedClosureAmalgam hdc hB hAB hBC) :=
      CanonicalAmalgam.inr_of_notMem _ _ _ hy
    rw [hInr]; rfl

lemma markedClosureAmalgamGlue_range {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) {A B C : Set M}
    (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished) :
    Set.range (markedClosureAmalgamGlue hdc hB hAB hBC) =
      markedClosure M (A ∪ B) ∪ markedClosure M (B ∪ C) := by
  ext z; constructor
  · rintro ⟨w, rfl⟩
    rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl (by rw [markedClosureAmalgamGlue_inl]; exact x.2)
    · exact Or.inr (by rw [markedClosureAmalgamGlue_inr]; exact y.2)
  · rintro (hz | hz)
    · exact ⟨markedClosureAmalgamInl hdc hB hAB hBC ⟨z, hz⟩,
        markedClosureAmalgamGlue_inl hdc hB hAB hBC ⟨z, hz⟩⟩
    · exact ⟨markedClosureAmalgamInr hdc hB hAB hBC ⟨z, hz⟩,
        markedClosureAmalgamGlue_inr hdc hB hAB hBC ⟨z, hz⟩⟩

/-- **Canonical amalgam stationary independence** on any marked metric space `M`
whose distinguished subsets are $\delta$-closed: finite subsets `A, C` are stationary independent
over a nonempty finite subset `B` if `cl (A ∪ B) ⊗_{cl B} cl (B ∪ C)` is marked-isomorphic to
`cl (A ∪ B ∪ C)` via a map extending the inclusions of `cl (A ∪ B)` and `cl (B ∪ C)`. -/
@[expose] def MarkedStationaryIndep {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) (A B C : Set M) : Prop :=
  A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
  ∃ (hB : markedClosure M B ∈ M.distinguished)
    (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
    (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
    (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
    (φ : MarkedMetricIso (markedClosureAmalgam hdc hB hAB hBC)
      (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)),
    (∀ x : M.restrict (markedClosure M (A ∪ B)) hAB,
      (φ (markedClosureAmalgamInl hdc hB hAB hBC x)).1 = x.1) ∧
    (∀ y : M.restrict (markedClosure M (B ∪ C)) hBC,
      (φ (markedClosureAmalgamInr hdc hB hAB hBC y)).1 = y.1)

lemma markedStationaryIndep_def {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S) (A B C : Set M) :
    MarkedStationaryIndep hdc A B C =
      (A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      ∃ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
        (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
        (φ : MarkedMetricIso (markedClosureAmalgam hdc hB hAB hBC)
          (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)),
        (∀ x : M.restrict (markedClosure M (A ∪ B)) hAB,
          (φ (markedClosureAmalgamInl hdc hB hAB hBC x)).1 = x.1) ∧
        (∀ y : M.restrict (markedClosure M (B ∪ C)) hBC,
          (φ (markedClosureAmalgamInr hdc hB hAB hBC y)).1 = y.1)) := rfl

lemma markedStationaryIndep_iff {M : MarkedMetricSpace.{u}} {δ : ℝ}
    {hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S} {A B C : Set M} :
    MarkedStationaryIndep hdc A B C ↔
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      ∃ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBC : markedClosure M (B ∪ C) ∈ M.distinguished)
        (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
        (φ : MarkedMetricIso (markedClosureAmalgam hdc hB hAB hBC)
          (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)),
        (∀ x : M.restrict (markedClosure M (A ∪ B)) hAB,
          (φ (markedClosureAmalgamInl hdc hB hAB hBC x)).1 = x.1) ∧
        (∀ y : M.restrict (markedClosure M (B ∪ C)) hBC,
          (φ (markedClosureAmalgamInr hdc hB hAB hBC y)).1 = y.1) := Iff.rfl

/-- **Metric distance characterization of `MarkedStationaryIndep`**. -/
theorem markedStationaryIndep_iff_dist_eq {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {A B C : Set M} :
    MarkedStationaryIndep hdc A B C ↔
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      markedClosure M (A ∪ B ∪ C) = markedClosure M (A ∪ B) ∪ markedClosure M (B ∪ C) ∧
      ∀ (hB_dc : IsDeltaClosed δ (markedClosure M B)),
      (∀ x ∈ markedClosure M (A ∪ B), ∀ y ∈ markedClosure M (B ∪ C),
        dist x y =
          dist x (Metric.gate (markedClosure M B) hB_dc.isGated x) +
          dist (Metric.gate (markedClosure M B) hB_dc.isGated x)
               (Metric.gate (markedClosure M B) hB_dc.isGated y) +
          dist (Metric.gate (markedClosure M B) hB_dc.isGated y) y) ∧
      ∀ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBC : markedClosure M (B ∪ C) ∈ M.distinguished),
        ∀ S : Set (markedClosureAmalgam hdc hB hAB hBC),
          (S ∈ (markedClosureAmalgam hdc hB hAB hBC).distinguished) ↔
          (markedClosureAmalgamGlue hdc hB hAB hBC '' S ∈ M.distinguished) := by
  constructor
  · rintro ⟨hAfin, hBfin, hBne, hCfin, hB, hAB, hBC, hABC, φ, hφL, hφR⟩
    have hφ_val : ∀ z : markedClosureAmalgam hdc hB hAB hBC,
        (φ z).1 = markedClosureAmalgamGlue hdc hB hAB hBC z := fun z ↦ by
      rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [hφL x, markedClosureAmalgamGlue_inl]
      · rw [hφR y, markedClosureAmalgamGlue_inr]
    refine ⟨hAfin, hBfin, hBne, hCfin, ?_, fun hB_dc ↦ ⟨?_, ?_⟩⟩
    · refine Set.Subset.antisymm ?_
        (Set.union_subset (markedClosure_mono Set.subset_union_left)
          (markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right)))
      intro z hz
      obtain ⟨w, hw⟩ := φ.surjective ⟨z, hz⟩
      have hzw : (φ w).1 = z := congrArg Subtype.val hw
      rw [← hzw, hφ_val w]
      exact (markedClosureAmalgamGlue_range hdc hB hAB hBC).subset ⟨w, rfl⟩
    · intro x hx y hy
      let x' : M.restrict (markedClosure M (A ∪ B)) hAB := ⟨x, hx⟩
      let y' : M.restrict (markedClosure M (B ∪ C)) hBC := ⟨y, hy⟩
      have hdist := φ.dist_eq (markedClosureAmalgamInl hdc hB hAB hBC x')
        (markedClosureAmalgamInr hdc hB hAB hBC y')
      have hxy_eq : dist (markedClosureAmalgamInl hdc hB hAB hBC x')
          (markedClosureAmalgamInr hdc hB hAB hBC y') = dist x y := by
        calc dist _ _ = dist (φ _) (φ _) := hdist.symm
          _ = dist (φ (markedClosureAmalgamInl hdc hB hAB hBC x')).1
                (φ (markedClosureAmalgamInr hdc hB hAB hBC y')).1 := rfl
          _ = dist x y := by rw [hφL x', hφR y']
      rw [← hxy_eq]
      exact crossDist_markedClosureAmalgam_eq hdc hB hAB hBC hB_dc x' y'
    · intro _ _ _ S
      have himg : ((↑) : markedClosure M (A ∪ B ∪ C) → M) '' (φ '' S) =
          markedClosureAmalgamGlue hdc hB hAB hBC '' S := by
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (hφ_val w).symm⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨φ w, ⟨w, hw, rfl⟩, hφ_val w⟩
      have hiff := φ.image_mem_distinguished_iff S
      change ((↑) : markedClosure M (A ∪ B ∪ C) → M) '' (φ '' S) ∈ M.distinguished ↔ _ at hiff
      rw [himg] at hiff
      exact hiff.symm
  · rintro ⟨hAfin, hBfin, hBne, hCfin, hUnion, hProp⟩
    obtain ⟨hB, hAB, hBC, hABC⟩ :=
      markedClosure_quad_mem_distinguished hmem hAfin hBfin hBne hCfin
    have hB_dc := hdc _ hB
    obtain ⟨hDist, hMark⟩ := hProp hB_dc
    let g := markedClosureAmalgamGlue hdc hB hAB hBC
    have hg_mem : ∀ w, g w ∈ markedClosure M (A ∪ B ∪ C) := fun w ↦ by
      rw [hUnion, ← markedClosureAmalgamGlue_range hdc hB hAB hBC]
      exact ⟨w, rfl⟩
    let toFun : markedClosureAmalgam hdc hB hAB hBC →
        M.restrict (markedClosure M (A ∪ B ∪ C)) hABC :=
      fun w ↦ ⟨g w, hg_mem w⟩
    have htoFun_inl : ∀ x : M.restrict (markedClosure M (A ∪ B)) hAB,
        toFun (markedClosureAmalgamInl hdc hB hAB hBC x) = ⟨x.1, hUnion ▸ Or.inl x.2⟩ :=
      fun x ↦ Subtype.ext (markedClosureAmalgamGlue_inl hdc hB hAB hBC x)
    have htoFun_inr : ∀ y : M.restrict (markedClosure M (B ∪ C)) hBC,
        toFun (markedClosureAmalgamInr hdc hB hAB hBC y) = ⟨y.1, hUnion ▸ Or.inr y.2⟩ :=
      fun y ↦ Subtype.ext (markedClosureAmalgamGlue_inr hdc hB hAB hBC y)
    have hisom : Isometry toFun := Isometry.of_dist_eq fun p q ↦ by
      rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC p with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
      rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC q with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [htoFun_inl, htoFun_inl]
        exact (markedClosureAmalgamInl hdc hB hAB hBC).dist_eq x₁ x₂ |>.symm
      · rw [htoFun_inl, htoFun_inr]
        exact (hDist x₁.1 x₁.2 y₂.1 y₂.2).trans
          (crossDist_markedClosureAmalgam_eq hdc hB hAB hBC hB_dc x₁ y₂).symm
      · rw [htoFun_inl, htoFun_inr]
        change dist y₁.1 x₂.1 =
          dist (markedClosureAmalgamInr hdc hB hAB hBC y₁)
            (markedClosureAmalgamInl hdc hB hAB hBC x₂)
        rw [dist_comm y₁.1 x₂.1, hDist x₂.1 x₂.2 y₁.1 y₁.2,
          dist_comm (markedClosureAmalgamInr hdc hB hAB hBC y₁)]
        exact (crossDist_markedClosureAmalgam_eq hdc hB hAB hBC hB_dc x₂ y₁).symm
      · rw [htoFun_inr, htoFun_inr]
        exact (markedClosureAmalgamInr hdc hB hAB hBC).dist_eq y₁ y₂ |>.symm
    have hsurj : Surjective toFun := fun ⟨z, hz⟩ ↦ by
      have hz' : z ∈ Set.range g := by rw [markedClosureAmalgamGlue_range, ← hUnion]; exact hz
      obtain ⟨w, rfl⟩ := hz'; exact ⟨w, rfl⟩
    let φ : MarkedMetricIso (markedClosureAmalgam hdc hB hAB hBC)
        (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC) :=
      { toIsometryEquiv :=
          { toEquiv := Equiv.ofBijective toFun ⟨hisom.injective, hsurj⟩
            isometry_toFun := hisom }
        map_distinguished_iff S := by
          change ((↑) : markedClosure M (A ∪ B ∪ C) → M) '' (toFun '' S) ∈ M.distinguished ↔ _
          have hImg : ((↑) : markedClosure M (A ∪ B ∪ C) → M) '' (toFun '' S) = g '' S := by
            ext z; simp only [Set.mem_image]; constructor
            · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
            · rintro ⟨w, hw, rfl⟩; exact ⟨⟨g w, hg_mem w⟩, ⟨w, hw, rfl⟩, rfl⟩
          rw [hImg, ← hMark hB hAB hBC S] }
    exact ⟨hAfin, hBfin, hBne, hCfin, hB, hAB, hBC, hABC, φ,
      fun x ↦ congrArg Subtype.val (htoFun_inl x),
      fun y ↦ congrArg Subtype.val (htoFun_inr y)⟩

end MarkedClosureAmalgam

/-! ### Specialization to `markedHyperbolicLimit hC₀` -/

section MarkedLimitInfra

variable {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀)

lemma limit_props :
    IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) (markedHyperbolicLimit hC₀) ∧
    Metric.IsDeltaHyperbolic (markedHyperbolicLimit hC₀) δ ∧
    (∀ S ∈ (markedHyperbolicLimit hC₀).distinguished, IsDeltaClosed δ S) :=
  let info := exists_markedHyperbolicLimit_of_markedDeltaClass hC₀
  ⟨info.1, info.2.1, info.2.2.1⟩

lemma limit_props_finite (hfin : ∀ M ∈ C₀, Finite M) :
    ∀ S ∈ (markedHyperbolicLimit hC₀).distinguished, S.Finite :=
  finite_distinguished_markedHyperbolicLimit hC₀ hfin

/-- Distinguished closure of a nonempty finite subset of `markedHyperbolicLimit hC₀`. -/
lemma markedClosure_mem_distinguished_limit (hfin : ∀ M ∈ C₀, Finite M)
    {A : Set (markedHyperbolicLimit hC₀)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    markedClosure (markedHyperbolicLimit hC₀) A ∈ (markedHyperbolicLimit hC₀).distinguished :=
  markedClosure_mem_distinguished_of_finite (limit_props hC₀).1 (limit_props_finite hC₀ hfin)
    hAfin hAne

/-- In `markedHyperbolicLimit hC₀`, every nonempty finite subset `A` has $\delta$-closed
`markedClosure`. -/
lemma isDeltaClosed_markedClosure (hfin : ∀ M ∈ C₀, Finite M)
    {A : Set (markedHyperbolicLimit hC₀)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    IsDeltaClosed δ (markedClosure (markedHyperbolicLimit hC₀) A) :=
  (limit_props hC₀).2.2 _ (markedClosure_mem_distinguished_limit hC₀ hfin hAfin hAne)

/-- In `markedHyperbolicLimit hC₀`, `markedClosure` of a nonempty finite set is finite. -/
lemma finite_markedClosure (hfin : ∀ M ∈ C₀, Finite M)
    {A : Set (markedHyperbolicLimit hC₀)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    (markedClosure (markedHyperbolicLimit hC₀) A).Finite :=
  limit_props_finite hC₀ hfin _ (markedClosure_mem_distinguished_limit hC₀ hfin hAfin hAne)

lemma range_restrictInclEmb_deltaClosed
    {S T : Set (markedHyperbolicLimit hC₀)}
    (hS : S ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hT : T ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hST : S ⊆ T) :
    IsDeltaClosed δ (Set.range (restrictInclEmb (markedHyperbolicLimit hC₀) hS hT hST)) :=
  range_restrictInclEmb_deltaClosed_of (limit_props hC₀).2.2 hS hT hST

/-- **Canonical amalgam over $\mathrm{cl}(B)$** in `markedHyperbolicLimit hC₀`. -/
@[expose] noncomputable def stationaryIndepAmalgam
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished) :
    MarkedMetricSpace.{u} :=
  markedClosureAmalgam (limit_props hC₀).2.2 hB hAB hBC

lemma stationaryIndepAmalgam_mem_markedDeltaClosureClass
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished) :
    stationaryIndepAmalgam hC₀ hB hAB hBC ∈ markedDeltaClosureClass δ C₀ := by
  have hL := (limit_props hC₀).1
  obtain ⟨MB, hMB, ⟨φB⟩⟩ := hL.age (markedClosure (markedHyperbolicLimit hC₀) B) hB
  obtain ⟨M₁, hM₁, ⟨φ₁⟩⟩ := hL.age (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB
  obtain ⟨M₂, hM₂, ⟨φ₂⟩⟩ := hL.age (markedClosure (markedHyperbolicLimit hC₀) (B ∪ C)) hBC
  exact canonicalAmalgamMarked_mem_markedDeltaClosureClass hC₀
    (mem_markedDeltaClosureClass_of_iso hMB φB.symm)
    (mem_markedDeltaClosureClass_of_iso hM₁ φ₁.symm)
    (mem_markedDeltaClosureClass_of_iso hM₂ φ₂.symm)
    _ _
    (range_restrictInclEmb_deltaClosed hC₀ hB hAB (markedClosure_mono Set.subset_union_right))
    (range_restrictInclEmb_deltaClosed hC₀ hB hBC (markedClosure_mono Set.subset_union_left))

/-- Left marked embedding of `cl (A ∪ B)` into `stationaryIndepAmalgam hC₀ hB hAB hBC`. -/
@[expose] noncomputable def stationaryIndepInl
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished) :
    MarkedMetricEmb
      ((markedHyperbolicLimit hC₀).restrict
        (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB)
      (stationaryIndepAmalgam hC₀ hB hAB hBC) :=
  markedClosureAmalgamInl (limit_props hC₀).2.2 hB hAB hBC

/-- Right marked embedding of `cl (B ∪ C)` into `stationaryIndepAmalgam hC₀ hB hAB hBC`. -/
@[expose] noncomputable def stationaryIndepInr
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished) :
    MarkedMetricEmb
      ((markedHyperbolicLimit hC₀).restrict
        (markedClosure (markedHyperbolicLimit hC₀) (B ∪ C)) hBC)
      (stationaryIndepAmalgam hC₀ hB hAB hBC) :=
  markedClosureAmalgamInr (limit_props hC₀).2.2 hB hAB hBC

lemma stationaryIndepInl_comp_eq_inr_comp
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (b : (markedHyperbolicLimit hC₀).restrict (markedClosure (markedHyperbolicLimit hC₀) B) hB) :
    stationaryIndepInl hC₀ hB hAB hBC
        (restrictInclEmb (markedHyperbolicLimit hC₀) hB hAB
          (markedClosure_mono Set.subset_union_right) b) =
      stationaryIndepInr hC₀ hB hAB hBC
        (restrictInclEmb (markedHyperbolicLimit hC₀) hB hBC
          (markedClosure_mono Set.subset_union_left) b) :=
  markedClosureAmalgamInl_comp_eq_inr_comp (limit_props hC₀).2.2 hB hAB hBC b

lemma stationaryIndepAmalgam_union_eq_univ
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (z : stationaryIndepAmalgam hC₀ hB hAB hBC) :
    (∃ x, stationaryIndepInl hC₀ hB hAB hBC x = z) ∨
      (∃ y, stationaryIndepInr hC₀ hB hAB hBC y = z) :=
  markedClosureAmalgam_union_eq_univ (limit_props hC₀).2.2 hB hAB hBC z

/-- Canonical map from `stationaryIndepAmalgam hC₀ hB hAB hBC` into `markedHyperbolicLimit hC₀`. -/
@[expose] noncomputable def stationaryIndepGlue
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (w : stationaryIndepAmalgam hC₀ hB hAB hBC) : markedHyperbolicLimit hC₀ :=
  markedClosureAmalgamGlue (limit_props hC₀).2.2 hB hAB hBC w

lemma stationaryIndepGlue_inl
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (x : (markedHyperbolicLimit hC₀).restrict
      (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB) :
    stationaryIndepGlue hC₀ hB hAB hBC (stationaryIndepInl hC₀ hB hAB hBC x) = x.1 := rfl

lemma stationaryIndepGlue_inr
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (y : (markedHyperbolicLimit hC₀).restrict
      (markedClosure (markedHyperbolicLimit hC₀) (B ∪ C)) hBC) :
    stationaryIndepGlue hC₀ hB hAB hBC (stationaryIndepInr hC₀ hB hAB hBC y) = y.1 :=
  markedClosureAmalgamGlue_inr (limit_props hC₀).2.2 hB hAB hBC y

lemma stationaryIndepGlue_range
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈ (markedHyperbolicLimit hC₀).distinguished)
    (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished)
    (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
      (markedHyperbolicLimit hC₀).distinguished) :
    Set.range (stationaryIndepGlue hC₀ hB hAB hBC) =
      markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∪
        markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) :=
  markedClosureAmalgamGlue_range (limit_props hC₀).2.2 hB hAB hBC

/-- **Canonical amalgam stationary independence** on
`markedHyperbolicLimit hC₀`. -/
@[expose] def StationaryIndep (A B C : Set (markedHyperbolicLimit hC₀)) : Prop :=
  MarkedStationaryIndep (limit_props hC₀).2.2 A B C

lemma stationaryIndep_def (A B C : Set (markedHyperbolicLimit hC₀)) :
    StationaryIndep hC₀ A B C =
      (A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      ∃ (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hABC : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (φ : MarkedMetricIso
          (stationaryIndepAmalgam hC₀ hB hAB hBC)
          ((markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C)) hABC)),
        (∀ x : (markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB,
          (φ (stationaryIndepInl hC₀ hB hAB hBC x)).1 = x.1) ∧
        (∀ y : (markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (B ∪ C)) hBC,
          (φ (stationaryIndepInr hC₀ hB hAB hBC y)).1 = y.1)) := rfl

lemma stationaryIndep_iff {A B C : Set (markedHyperbolicLimit hC₀)} :
    StationaryIndep hC₀ A B C ↔
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      ∃ (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hABC : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (φ : MarkedMetricIso
          (stationaryIndepAmalgam hC₀ hB hAB hBC)
          ((markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C)) hABC)),
        (∀ x : (markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB,
          (φ (stationaryIndepInl hC₀ hB hAB hBC x)).1 = x.1) ∧
        (∀ y : (markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) (B ∪ C)) hBC,
          (φ (stationaryIndepInr hC₀ hB hAB hBC y)).1 = y.1) := Iff.rfl

/-- **Metric distance characterization of `StationaryIndep`** on
`markedHyperbolicLimit hC₀`. -/
theorem stationaryIndep_iff_dist_eq (hfin : ∀ M ∈ C₀, Finite M)
    {A B C : Set (markedHyperbolicLimit hC₀)} :
    StationaryIndep hC₀ A B C ↔
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C) =
        markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∪
          markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∧
      ∀ (hB_dc : IsDeltaClosed δ (markedClosure (markedHyperbolicLimit hC₀) B)),
      (∀ x ∈ markedClosure (markedHyperbolicLimit hC₀) (A ∪ B),
       ∀ y ∈ markedClosure (markedHyperbolicLimit hC₀) (B ∪ C),
        dist x y =
          dist x (Metric.gate (markedClosure (markedHyperbolicLimit hC₀) B) hB_dc.isGated x) +
          dist (Metric.gate (markedClosure (markedHyperbolicLimit hC₀) B) hB_dc.isGated x)
               (Metric.gate (markedClosure (markedHyperbolicLimit hC₀) B) hB_dc.isGated y) +
          dist (Metric.gate (markedClosure (markedHyperbolicLimit hC₀) B) hB_dc.isGated y) y) ∧
      ∀ (hB : markedClosure (markedHyperbolicLimit hC₀) B ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
          (markedHyperbolicLimit hC₀).distinguished)
        (hBC : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C) ∈
          (markedHyperbolicLimit hC₀).distinguished),
        ∀ S : Set (stationaryIndepAmalgam hC₀ hB hAB hBC),
          (S ∈ (stationaryIndepAmalgam hC₀ hB hAB hBC).distinguished) ↔
          (stationaryIndepGlue hC₀ hB hAB hBC '' S ∈
            (markedHyperbolicLimit hC₀).distinguished) :=
  markedStationaryIndep_iff_dist_eq (limit_props hC₀).2.2
    (markedClosure_mem_distinguished_limit hC₀ hfin)

end MarkedLimitInfra

/-- `finiteRatDistDeltaHyperbolicMarkedClass δ` as an `IsMarkedDeltaClass` for every `δ ≥ 0`. -/
lemma isMarkedDeltaClass_finiteRatDist {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMarkedDeltaClass δ (finiteRatDistDeltaHyperbolicMarkedClass.{0} δ) := by
  have hSub : Subsingleton (mkFiniteDeltaClosedMarkedSpace.{0} PUnit δ) :=
    inferInstanceAs (Subsingleton PUnit)
  exact IsMarkedDeltaClass.of_finite hδ
    ⟨mkFiniteDeltaClosedMarkedSpace.{0} PUnit δ,
      inferInstanceAs (Finite PUnit), ⟨PUnit.unit⟩,
      Metric.isDeltaHyperbolic_of_diam_le hδ fun x y ↦ by
        rw [Subsingleton.elim x y, dist_self]; exact hδ,
      fun x y ↦ ⟨0, by rw [Subsingleton.elim x y, dist_self, Rat.cast_zero]⟩, rfl⟩
    ((isMarkedFraisse_finiteRatDistDeltaHyperbolicMarkedClass.{0} hδ).essentiallyCountable)
    (fun _ hM ↦ hM.1)
    (fun _ hM ↦ hM.2.2.1)
    (fun _ ⟨_, _, _, _, hdist⟩ ↦ by rw [hdist]; exact isDeltaClosed_univ δ)
    (fun _ ⟨_, _, _, _, hdist⟩ S hS ↦ by rwa [hdist] at hS)
    (fun M ⟨_, hne, _, _, hdist⟩ ↦ by
      have _ : Nonempty M := hne
      exact ⟨Classical.arbitrary M, by rw [hdist]; exact isDeltaClosed_singleton hδ _⟩)

end Papers.arxiv_2502_14813
