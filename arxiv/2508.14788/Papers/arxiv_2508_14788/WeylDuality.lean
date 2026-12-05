module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14788.CosetReps
public import Papers.arxiv_2508_14788.DualGarnir
public import Papers.arxiv_2508_14788.MultilinearSpaces
public import Papers.arxiv_2508_14788.SchurEndofunctor
public import Papers.arxiv_2508_14788.Tableaux

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Duality Between the Weyl Endofunctor and Copolytabloids

Identification of the Weyl endofunctor `Δ^μ V = (∇^μ V^*)^*` with the space of copolytabloids
`copolytab^μ(V) ⊆ ⋀^{μ'} V` via the composite `ψ ∘ e^*`, together with an explicit witness that
the semistandard copolytabloid basis is not dual to the semistandard polytabloid basis, under
standard Lean axioms.

## Main declarations

* `polytabloidDualInj`, `polytabloidDualInj_injective`: the injective `G`-intertwining map
  `e^* : Δ^μ V → (⋀^{μ'} V^*)^*` dual to the surjection `e : ⋀^{μ'} V^* ↠ ∇^μ V^*`.
* `weylToExtPower`, `weylToExtPower_injective`: the composite `G`-intertwining embedding
  `ψ ∘ e^* : Δ^μ V → ⋀^{μ'} V` for finitely generated free `R`-modules `V`.
* `rowTabloidDualRestrict`, `span_rowTabloidDualRestrict_eq_top`: restriction of dual
  row-tabloid functionals `[t^*]^*` to `polytab^μ(V^*)`, and proof via unitriangularity that
  they span `Δ^μ V` over any commutative ring `R`.
* `polytabloidDualInj_rowTabloidDual_colTabloid`,
  `weylToExtPower_rowTabloidDual_eq_copolytabloid`: explicit evaluation showing
  `(ψ ∘ e^*)([t^*]^*) = ɘ(t)` for every row-semistandard tableau `t`.
* `range_weylToExtPower_toLinearMap`, `range_weylToExtPower_eq_copolytabSubrep`,
  `weylEndofunctorEquivCopolytab`: the canonical `G`-representation isomorphism
  `Δ^μ V ≃ copolytab^μ(V)`.
* `copolytabloid_not_dual_to_polytabloidBasis`,
  `weylToExtPower_polytabloidDualBasis_ne_copolytabloid`: witness on shape `(2, 2, 1)` over any
  nontrivial commutative ring `R` showing that `ψ ∘ e^*` does not send dual polytabloid basis
  elements `e(s^*)^*` to copolytabloids `ɘ(s)` and that the two semistandard bases are not dual.

## Source correspondence

Formalizes Section 6 of `arXiv:2508.14788`: Theorem 6.1 (`thm:copolytab_dual_to_Schur`:
`polytabloidDualInj`, `weylToExtPower`, `span_rowTabloidDualRestrict_eq_top`,
`polytabloidDualInj_rowTabloidDual_colTabloid`, `weylToExtPower_rowTabloidDual_eq_copolytabloid`,
`weylEndofunctorEquivCopolytab`) and Remark 6.2 (`copolytabloid_not_dual_to_polytabloidBasis`,
`weylToExtPower_polytabloidDualBasis_ne_copolytabloid`). The proof is self-contained and does not
depend on Section 5.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram

private theorem finsupp_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

/-! ### Dual map `e^*` and composite embedding `ψ ∘ e^*` -/

section WeylEmbedding

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The `G`-intertwining map `e^* : Δ^μ V → (⋀^{μ'} V^*)^*` dual to the surjective polytabloid
map `e : ⋀^{μ'} V^* ↠ ∇^μ V^*`. -/
noncomputable def polytabloidDualInj (ρ : Representation R G V) (μ : YoungDiagram) :
    (weylEndofunctor ρ μ).IntertwiningMap (extPowerRep ρ.dual μ).dual where
  toLinearMap := (polytabloidSurj ρ.dual μ).toLinearMap.dualMap
  isIntertwining' g := LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
    change ((weylEndofunctor ρ μ g φ) (polytabloidSurj ρ.dual μ x)) =
      φ (polytabloidSurj ρ.dual μ (extPowerRep ρ.dual μ g⁻¹ x))
    rw [weylEndofunctor_apply, schurEndofunctor_def]
    exact congrArg φ
      (Representation.IntertwiningMap.isIntertwining
        (ρ := extPowerRep ρ.dual μ) (σ := (polytabSubrep ρ.dual μ).toRepresentation)
        (polytabloidSurj ρ.dual μ) g⁻¹ x).symm

/-- Underlying linear map of `polytabloidDualInj`. -/
@[simp] theorem polytabloidDualInj_toLinearMap (ρ : Representation R G V) (μ : YoungDiagram) :
    (polytabloidDualInj ρ μ).toLinearMap = (polytabloidSurj ρ.dual μ).toLinearMap.dualMap := by
  rfl

/-- Evaluation of `polytabloidDualInj`. -/
@[simp] theorem polytabloidDualInj_apply (ρ : Representation R G V) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule)
    (x : ExtPowerSpace R μ (Module.Dual R V)) :
    polytabloidDualInj ρ μ φ x = φ (polytabloidSurj ρ.dual μ x) := by
  rfl

/-- The dual map `e^* : Δ^μ V → (⋀^{μ'} V^*)^*` is injective since `e` is surjective. -/
theorem polytabloidDualInj_injective (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Injective (polytabloidDualInj ρ μ) := by
  intro φ₁ φ₂ h
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := polytabloidSurj_surjective ρ.dual μ y
  simpa only [polytabloidDualInj_apply] using DFunLike.congr_fun h x

/-- The `G`-intertwining embedding `ψ ∘ e^* : Δ^μ V → ⋀^{μ'} V` for a finitely generated free
`R`-module `V`. -/
noncomputable def weylToExtPower [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    (weylEndofunctor ρ μ).IntertwiningMap (extPowerRep ρ μ) :=
  (extPowerDualEquiv ρ μ).toIntertwiningMap.comp (polytabloidDualInj ρ μ)

/-- Definitional factorization of `weylToExtPower`. -/
theorem weylToExtPower_def [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    weylToExtPower ρ μ =
      (extPowerDualEquiv ρ μ).toIntertwiningMap.comp (polytabloidDualInj ρ μ) := by
  rfl

/-- Evaluation of `weylToExtPower`. -/
@[simp] theorem weylToExtPower_apply [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule) :
    weylToExtPower ρ μ φ = extPowerDualEquiv ρ μ (polytabloidDualInj ρ μ φ) := by
  rfl

/-- Characterization of `weylToExtPower ρ μ φ = x` via `extPowerDualPairing`. -/
theorem weylToExtPower_apply_eq_iff [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule) (x : ExtPowerSpace R μ V) :
    weylToExtPower ρ μ φ = x ↔ extPowerDualPairing R μ V x = polytabloidDualInj ρ μ φ := by
  rw [weylToExtPower_apply, extPowerDualEquiv_apply_eq_iff]

/-- The map `ψ ∘ e^* : Δ^μ V → ⋀^{μ'} V` is injective. -/
theorem weylToExtPower_injective [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Injective (weylToExtPower ρ μ) :=
  (extPowerDualEquiv ρ μ).toLinearEquiv.injective.comp (polytabloidDualInj_injective ρ μ)

end WeylEmbedding

/-! ### Restricted dual row-tabloid functionals and spanning -/

section RowTabloidDuals

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- Restriction of the dual row-tabloid basis functional `[t^*]^* ∈ (Sym^μ V^*)^*` to the
polytabloid submodule `polytab^μ(V^*)`. -/
noncomputable def rowTabloidDualRestrict [Finite ι] [LinearOrder ι] (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : RSSYT μ ι) :
    Module.Dual R (polytabSubmodule R μ (Module.Dual R V)) :=
  ((rowTabloidBasis b.dualBasis μ).dualBasis t).comp
    (polytabSubmodule R μ (Module.Dual R V)).subtype

/-- Evaluation of `rowTabloidDualRestrict` extracts the `t`-coordinate in `rowTabloidBasis`. -/
@[simp] theorem rowTabloidDualRestrict_apply [Finite ι] [LinearOrder ι] (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : RSSYT μ ι) (x : polytabSubmodule R μ (Module.Dual R V)) :
    rowTabloidDualRestrict b t x = (rowTabloidBasis b.dualBasis μ).repr x.1 t := by
  change (rowTabloidBasis b.dualBasis μ).dualBasis t x.1 = _
  exact Module.Basis.dualBasis_apply (rowTabloidBasis b.dualBasis μ) t x.1

/-- On the semistandard polytabloid of the same tableau `s`, `rowTabloidDualRestrict` evaluates
to `1`. -/
theorem rowTabloidDualRestrict_polytabloidBasis_self [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) {μ : YoungDiagram} (s : SSYT μ ι) :
    rowTabloidDualRestrict b ⟨s.1, (isSemistandard_iff.mp s.2).1⟩
      (polytabloidBasis b.dualBasis μ s) = 1 := by
  rw [rowTabloidDualRestrict_apply, coe_polytabloidBasis_apply]
  have hsort : rowSort s.1 = ⟨s.1, (isSemistandard_iff.mp s.2).1⟩ :=
    Subtype.ext (rowSort_eq_of_isRowSemistandard (isSemistandard_iff.mp s.2).1)
  rw [← hsort]
  exact rowTabloidBasis_repr_polytabloid_self b.dualBasis ⟨s.1, (isSemistandard_iff.mp s.2).2⟩

/-- On a semistandard polytabloid `e(s^*)` with `t <_r s`, the restricted dual functional
`[t^*]^*` vanishes. -/
theorem rowTabloidDualRestrict_polytabloidBasis_of_rowLt [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) {μ : YoungDiagram} {t : RSSYT μ ι} {s : SSYT μ ι}
    (hts : RowLt t.1 s.1) :
    rowTabloidDualRestrict b t (polytabloidBasis b.dualBasis μ s) = 0 := by
  rw [rowTabloidDualRestrict_apply, coe_polytabloidBasis_apply]
  exact rowTabloidBasis_repr_polytabloid_of_rowLt b.dualBasis
    ⟨s.1, (isSemistandard_iff.mp s.2).2⟩ hts

/-- Every linear functional on `polytab^μ(V^*)` is an `R`-linear combination of the restricted
dual row-tabloid functionals `[t^*]^*` for `t ∈ RSSYT(μ, ι)`. -/
theorem span_rowTabloidDualRestrict_eq_top [Finite ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    Submodule.span R (Set.range (rowTabloidDualRestrict b (μ := μ))) = ⊤ := by
  classical
  let _ : Fintype (SSYT μ ι) := Fintype.ofFinite (SSYT μ ι)
  let eB := polytabloidBasis b.dualBasis μ
  let S := Submodule.span R (Set.range (rowTabloidDualRestrict b (μ := μ)))
  have hmem : ∀ t : SSYT μ ι, eB.dualBasis t ∈ S := fun t ↦
    WellFounded.induction (InvImage.wf Subtype.val (rowLt_wf (μ := μ) (ι := ι))) t
      (C := fun t : SSYT μ ι ↦ eB.dualBasis t ∈ S) fun t ih ↦ by
      let t_rss : RSSYT μ ι := ⟨t.1, (isSemistandard_iff.mp t.2).1⟩
      let φ : Module.Dual R (polytabSubmodule R μ (Module.Dual R V)) :=
        rowTabloidDualRestrict b t_rss
      have hφ_eq : φ = ∑ s : SSYT μ ι, φ (eB s) • eB.dualBasis s := by
        refine eB.ext fun s₀ ↦ ?_
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Module.Basis.dualBasis_apply_self]
        rw [Finset.sum_eq_single s₀]
        · simp
        · intro s _ hne
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ s₀) hnot
      have hφ_split : φ = eB.dualBasis t +
          ∑ s ∈ Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1),
            φ (eB s) • eB.dualBasis s := by
        have hdiag : φ (eB t) • eB.dualBasis t = eB.dualBasis t := by
          rw [show φ (eB t) = 1 from rowTabloidDualRestrict_polytabloidBasis_self b t, one_smul]
        let f : SSYT μ ι → Module.Dual R (polytabSubmodule R μ (Module.Dual R V)) :=
          fun s ↦ φ (eB s) • eB.dualBasis s
        have hsub : Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1) ⊆
            Finset.univ.erase t := fun s hs ↦ by
          rw [Finset.mem_filter] at hs
          exact Finset.mem_erase.mpr
            ⟨fun hst ↦ rowLt_irrefl t.1 (hst ▸ hs.2), Finset.mem_univ s⟩
        have htail : ∑ s ∈ Finset.univ.erase t, f s =
            ∑ s ∈ Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1), f s := by
          refine (Finset.sum_subset hsub fun s hs hnot ↦ ?_).symm
          rw [Finset.mem_erase] at hs
          rw [Finset.mem_filter] at hnot
          have hnotlt : ¬ RowLt s.1 t.1 := fun h ↦ hnot ⟨Finset.mem_univ s, h⟩
          have htlt : RowLt t.1 s.1 := by
            rcases rowLt_trichotomy s.1 t.1 with h1 | h2 | h3
            · exact absurd h1 hnotlt
            · exact absurd (Subtype.ext (eq_of_rowEquiv_of_isRowSemistandard
                (isSemistandard_iff.mp s.2).1 (isSemistandard_iff.mp t.2).1 h2)) hs.1
            · exact h3
          change φ (eB s) • eB.dualBasis s = 0
          rw [show φ (eB s) = 0 from rowTabloidDualRestrict_polytabloidBasis_of_rowLt b htlt,
            zero_smul]
        calc
          φ = ∑ s : SSYT μ ι, f s := hφ_eq
          _ = f t + ∑ s ∈ Finset.univ.erase t, f s :=
              (Finset.add_sum_erase _ f (Finset.mem_univ t)).symm
          _ = eB.dualBasis t +
                ∑ s ∈ Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1), f s := by
              rw [show f t = eB.dualBasis t from hdiag, htail]
      have hsum_mem : ∑ s ∈ Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1),
          φ (eB s) • eB.dualBasis s ∈ S := by
        refine Submodule.sum_mem S fun s hs ↦ ?_
        rw [Finset.mem_filter] at hs
        exact Submodule.smul_mem S _ (ih s hs.2)
      have hφ_mem : φ ∈ S := Submodule.subset_span ⟨t_rss, rfl⟩
      have hsub : φ - ∑ s ∈ Finset.univ.filter (fun s : SSYT μ ι ↦ RowLt s.1 t.1),
          φ (eB s) • eB.dualBasis s = eB.dualBasis t :=
        sub_eq_of_eq_add hφ_split
      rw [← hsub]
      exact Submodule.sub_mem S hφ_mem hsum_mem
  rw [eq_top_iff, ← eB.dualBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, rfl⟩
  exact hmem t

end RowTabloidDuals

/-! ### Basis calculation `ψ(e^*([t^*]^*)) = ɘ(t)` -/

section BasisCalculation

variable {R : Type} [CommRing R] {G V ι : Type*} [Group G] [AddCommGroup V] [Module R V]

private theorem rowSort_eq_iff_rowEquiv [LinearOrder ι] {μ : YoungDiagram}
    {w : Tableau μ ι} {t : RSSYT μ ι} :
    rowSort w = t ↔ RowEquiv t.1 w := by
  constructor
  · rintro rfl
    exact rowEquiv_symm (rowEquiv_rowSort w)
  · intro h
    exact Subtype.ext (eq_of_rowEquiv_of_isRowSemistandard (rowSort w).2 t.2
      (rowEquiv_trans (rowEquiv_symm (rowEquiv_rowSort w)) (rowEquiv_symm h)))

private theorem sum_rightTransversal_placeAct_eq_ite [LinearOrder ι] {μ : YoungDiagram}
    (t : RSSYT μ ι) {T : Finset (Perm (Cell μ))}
    (hT : IsRightTransversalIn (rstab t.1) (RPP μ) (T : Set _)) (w : Tableau μ ι) :
    (∑ τ ∈ T, if placeAct t.1 τ = w then (1 : R) else 0) =
      if rowSort w = t then (1 : R) else 0 := by
  classical
  by_cases hrow : rowSort w = t
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrow h)]
    have heq : RowEquiv t.1 w := rowSort_eq_iff_rowEquiv.mp hrow
    obtain ⟨ρ, hρ_rpp, hρ_act⟩ := rowEquiv_iff_exists_RPP.mp heq
    obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_rstab⟩, _⟩ := hT.existsUnique hρ_rpp
    have hτ₀_act : placeAct t.1 τ₀ = w := by
      have hstab : placeAct t.1 (ρ * τ₀⁻¹) = t.1 :=
        mem_stabTableau.mp (rstab_le_stabTableau t.1 hτ₀_rstab)
      rw [← hρ_act, show ρ = (ρ * τ₀⁻¹) * τ₀ by group, ← placeAct_mul, hstab]
    rw [Finset.sum_eq_single τ₀]
    · simp [hτ₀_act]
    · intro τ hτ hne
      rw [ite_eq_right_iff]
      intro hact
      exfalso
      apply hne
      have hmul : τ * τ₀⁻¹ ∈ rstab t.1 := by
        refine mem_rstab_iff.mpr ⟨mem_stabTableau.mpr ?_,
          (RPP μ).mul_mem (hT.subset hτ) ((RPP μ).inv_mem (hT.subset hτ₀_mem))⟩
        rw [← placeAct_mul, hact, ← hτ₀_act, placeAct_mul, mul_inv_cancel, placeAct_one]
      exact hT.eq_of_mul_inv_mem hτ hτ₀_mem hmul
    · intro hnot
      exact absurd hτ₀_mem hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrow)]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [ite_eq_right_iff]
    intro hact
    exfalso
    apply hrow
    exact rowSort_eq_iff_rowEquiv.mpr (rowEquiv_iff_exists_RPP.mpr ⟨τ, hT.subset hτ, hact⟩)

private theorem hasDistinctCols_placeAct_of_csyt [LinearOrder ι] {μ : YoungDiagram}
    (u : CSYT μ ι) (σ : CPP μ) : HasDistinctCols (placeAct u.1 σ.1) := by
  rw [hasDistinctCols_iff]
  intro b₁ b₂ hcol heq
  have hcol' : (σ.1 b₁).1.2 = (σ.1 b₂).1.2 := by
    rw [mem_CPP.mp σ.2 b₁, mem_CPP.mp σ.2 b₂, hcol]
  have heq' : u.1 (σ.1 b₁) = u.1 (σ.1 b₂) := by
    simpa only [placeAct_apply] using heq
  have hσeq : σ.1 b₁ = σ.1 b₂ :=
    (hasDistinctCols_iff.mp u.2.hasDistinctCols) (σ.1 b₁) (σ.1 b₂) hcol' heq'
  exact σ.1.injective hσeq

private theorem sum_cpp_sign_placeAct_eq [LinearOrder ι] {μ : YoungDiagram}
    (u : CSYT μ ι) (w : Tableau μ ι) :
    (∑ σ : CPP μ, (Perm.sign (σ : Perm (Cell μ)) : ℤ) •
        if w = placeAct u.1 σ.1 then (1 : R) else 0) =
      @dite _ (HasDistinctCols w) (Classical.propDecidable _)
        (fun hd ↦ if colSort w hd = u then (Perm.sign (colSortPerm w hd).1 : ℤ) • (1 : R) else 0)
        (fun _ ↦ 0) := by
  classical
  by_cases hd : HasDistinctCols w
  · rw [dite_eq_left hd]
    by_cases hcu : colSort w hd = u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcu h)]
      let σ₀ : CPP μ := (colSortPerm w hd)⁻¹
      have hσ₀_act : w = placeAct u.1 σ₀.1 := by
        have hcs : u.1 = placeAct w (colSortPerm w hd).1 := by
          rw [← hcu, colSort_eq_placeAct_colSortPerm]
        rw [hcs, placeAct_mul, show σ₀.1 = (colSortPerm w hd).1⁻¹ from rfl,
          mul_inv_cancel, placeAct_one]
      rw [Finset.sum_eq_single σ₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ₀_act h),
          show σ₀.1 = (colSortPerm w hd).1⁻¹ from rfl, Perm.sign_inv]
      · intro σ _ hne
        rw [ite_eq_right_iff.mpr, smul_zero]
        intro hact
        exfalso
        apply hne
        have hact' : placeAct w σ.1⁻¹ = u.1 := by
          rw [hact, placeAct_mul, mul_inv_cancel, placeAct_one]
        have hinv : σ.1⁻¹ = (colSortPerm w hd).1 :=
          colSortPerm_unique w hd ((CPP μ).inv_mem σ.2) (hact'.symm ▸ u.2)
        apply Subtype.ext
        calc
          σ.1 = (σ.1⁻¹)⁻¹ := (inv_inv σ.1).symm
          _ = (colSortPerm w hd).1⁻¹ := congrArg Inv.inv hinv
          _ = σ₀.1 := rfl
      · intro hnot
        exact absurd (Finset.mem_univ σ₀) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcu)]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [ite_eq_right_iff.mpr, smul_zero]
      intro hact
      exfalso
      apply hcu
      have hce : ColEquiv w u.1 :=
        colEquiv_iff_exists_CPP.mpr ⟨σ.1⁻¹, (CPP μ).inv_mem σ.2, by
          rw [hact, placeAct_mul, mul_inv_cancel, placeAct_one]⟩
      exact Subtype.ext (eq_of_colEquiv_of_isColStandard (colSort w hd).2 u.2
        (colEquiv_trans (colEquiv_symm (colEquiv_colSort w hd)) hce))
  · rw [dite_eq_right hd]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [ite_eq_right_iff.mpr, smul_zero]
    intro hact
    exact False.elim (hd (hact ▸ hasDistinctCols_placeAct_of_csyt u σ))

/-- Explicit evaluation of `e^*([t^*]^*)` on a dual column tabloid `|u^*|`, expressed as a sum
over a right transversal `T` of `rstab(t)` in `RPP(μ)`. -/
theorem polytabloidDualInj_rowTabloidDual_colTabloid [Finite ι] [LinearOrder ι]
    (ρ : Representation R G V) (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : RSSYT μ ι) (u : CSYT μ ι) {T : Finset (Perm (Cell μ))}
    (hT : IsRightTransversalIn (rstab t.1) (RPP μ) (T : Set _)) :
    polytabloidDualInj ρ μ (rowTabloidDualRestrict b t) (colTabloid b.dualBasis u.1) =
      ∑ τ ∈ T, @dite _ (HasDistinctCols (placeAct t.1 τ)) (Classical.propDecidable _)
        (fun hd ↦ if colSort (placeAct t.1 τ) hd = u then
          (Perm.sign (colSortPerm (placeAct t.1 τ) hd).1 : ℤ) • (1 : R) else 0)
        (fun _ ↦ 0) := by
  classical
  have happly : polytabloidDualInj ρ μ (rowTabloidDualRestrict b t)
      (colTabloid b.dualBasis u.1) =
      (rowTabloidBasis b.dualBasis μ).repr (polytabloid b.dualBasis u.1) t := by
    have h1 : polytabloidDualInj ρ μ (rowTabloidDualRestrict b t) (colTabloid b.dualBasis u.1) =
        rowTabloidDualRestrict b t (polytabloidSurj ρ.dual μ (colTabloid b.dualBasis u.1)) :=
      polytabloidDualInj_apply ρ μ _ _
    rw [h1]
    have h2 : (polytabloidSurj ρ.dual μ (colTabloid b.dualBasis u.1) :
          (polytabSubrep ρ.dual μ).toSubmodule) =
        ⟨polytabloid b.dualBasis u.1, polytabloid_mem_polytabSubmodule b.dualBasis u.1⟩ :=
      Subtype.ext (polytabloidSurj_colTabloid ρ.dual b.dualBasis u.1)
    change rowTabloidDualRestrict b t (polytabloidSurj ρ.dual μ (colTabloid b.dualBasis u.1)) = _
    rw [h2]
    exact rowTabloidDualRestrict_apply b t _
  rw [happly, polytabloid_def, map_sum, finsupp_sum_apply]
  have hterm : ∀ σ : CPP μ,
      ((rowTabloidBasis b.dualBasis μ).repr
          ((Perm.sign (σ : Perm (Cell μ)) : ℤ) • rowTabloid b.dualBasis (placeAct u.1 σ.1))) t =
        ∑ τ ∈ T, (Perm.sign (σ : Perm (Cell μ)) : ℤ) •
          if placeAct t.1 τ = placeAct u.1 σ.1 then (1 : R) else 0 := fun σ ↦ by
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, rowTabloid_eq_rowTabloidBasis_rowSort,
      Module.Basis.repr_self, Finsupp.single_apply,
      ← sum_rightTransversal_placeAct_eq_ite t hT (placeAct u.1 σ.1), Finset.smul_sum]
  calc
    ∑ σ : CPP μ,
        ((rowTabloidBasis b.dualBasis μ).repr
          ((Perm.sign (σ : Perm (Cell μ)) : ℤ) • rowTabloid b.dualBasis (placeAct u.1 σ.1))) t
      = ∑ σ : CPP μ, ∑ τ ∈ T, (Perm.sign (σ : Perm (Cell μ)) : ℤ) •
          if placeAct t.1 τ = placeAct u.1 σ.1 then (1 : R) else 0 :=
        Finset.sum_congr rfl fun σ _ ↦ hterm σ
    _ = ∑ τ ∈ T, ∑ σ : CPP μ, (Perm.sign (σ : Perm (Cell μ)) : ℤ) •
          if placeAct t.1 τ = placeAct u.1 σ.1 then (1 : R) else 0 :=
        Finset.sum_comm
    _ = ∑ τ ∈ T, @dite _ (HasDistinctCols (placeAct t.1 τ)) (Classical.propDecidable _)
          (fun hd ↦ if colSort (placeAct t.1 τ) hd = u then
            (Perm.sign (colSortPerm (placeAct t.1 τ) hd).1 : ℤ) • (1 : R) else 0)
          (fun _ ↦ 0) :=
        Finset.sum_congr rfl fun τ _ ↦ sum_cpp_sign_placeAct_eq u (placeAct t.1 τ)

/-- The composite embedding `ψ ∘ e^*` sends every restricted dual row-tabloid functional `[t^*]^*`
to the copolytabloid `ɘ(t)`. -/
theorem weylToExtPower_rowTabloidDual_eq_copolytabloid [Finite ι] [LinearOrder ι]
    [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V) (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : RSSYT μ ι) :
    weylToExtPower ρ μ (rowTabloidDualRestrict b t) = copolytabloid b t.1 := by
  classical
  have heq_iff :
      weylToExtPower ρ μ (rowTabloidDualRestrict b t) = copolytabloid b t.1 ↔
        extPowerDualPairing R μ V (copolytabloid b t.1) =
          polytabloidDualInj ρ μ (rowTabloidDualRestrict b t) :=
    weylToExtPower_apply_eq_iff ρ μ (rowTabloidDualRestrict b t) (copolytabloid b t.1)
  rw [heq_iff]
  refine (colTabloidBasis b.dualBasis μ).ext fun u ↦ ?_
  rw [colTabloidBasis_apply]
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (rstab t.1) (RPP μ)
  rw [copolytabloid_eq_sum_rightTransversal b t.1 hT, map_sum, LinearMap.sum_apply,
    polytabloidDualInj_rowTabloidDual_colTabloid ρ b t u hT]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hd : HasDistinctCols (placeAct t.1 τ)
  · rw [dite_eq_left hd, colTabloid_eq_sign_smul_colSort b (placeAct t.1 τ) hd, map_zsmul]
    change (Perm.sign (colSortPerm (placeAct t.1 τ) hd).1 : ℤ) •
        extPowerDualPairing R μ V (colTabloid b (colSort (placeAct t.1 τ) hd).1)
          (colTabloid b.dualBasis u.1) = _
    rw [extPowerDualPairing_colTabloid_colTabloid (R := R) (V := V) (μ := μ) (ι := ι) b
      (colSort (placeAct t.1 τ) hd) u]
    split_ifs <;> simp
  · rw [dite_eq_right hd, colTabloid_eq_zero_of_not_hasDistinctCols b (placeAct t.1 τ) hd,
      map_zero, LinearMap.zero_apply]

end BasisCalculation

/-! ### Isomorphism `Δ^μ V ≃ copolytab^μ(V)` -/

section WeylCopolytabEquiv

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- Every copolytabloid belongs to the subrepresentation `copolytabSubrep ρ μ`. -/
theorem copolytabloid_mem_copolytabSubrep {ι : Type*} (ρ : Representation R G V)
    (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    copolytabloid b t ∈ copolytabSubrep ρ μ :=
  (mem_copolytabSubrep ρ μ).mpr
    (mem_copolytabSubmodule.mpr ⟨rsym b t, (copolytabloid_def b t).symm⟩)

/-- The image of `weylToExtPower ρ μ` as an `R`-submodule of `ExtPowerSpace R μ V` is
`copolytabSubmodule R μ V`. -/
theorem range_weylToExtPower_toLinearMap [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    LinearMap.range (weylToExtPower ρ μ).toLinearMap = copolytabSubmodule R μ V := by
  let ι := Module.Free.ChooseBasisIndex R V
  let b : Module.Basis ι R V := Module.Free.chooseBasis R V
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let g : RSSYT μ ι → Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule :=
    rowTabloidDualRestrict b
  have hspan : Submodule.span R (Set.range g) = ⊤ := by
    change Submodule.span R (Set.range (rowTabloidDualRestrict b (μ := μ))) = ⊤
    exact span_rowTabloidDualRestrict_eq_top b μ
  have hrange_eq :
      Set.range (fun t : RSSYT μ ι ↦ copolytabloid b t.1) =
        Set.range (copolytabloid b (μ := μ)) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨rowSort w, copolytabloid_eq_of_rowEquiv b (rowEquiv_symm (rowEquiv_rowSort w))⟩
  have himage :
      (weylToExtPower ρ μ).toLinearMap '' Set.range g =
        Set.range (fun t : RSSYT μ ι ↦ copolytabloid b t.1) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun t ↦ ?_)
    exact weylToExtPower_rowTabloidDual_eq_copolytabloid ρ b t
  calc
    LinearMap.range (weylToExtPower ρ μ).toLinearMap
      = Submodule.map (weylToExtPower ρ μ).toLinearMap ⊤ := LinearMap.range_eq_map _
    _ = Submodule.map (weylToExtPower ρ μ).toLinearMap (Submodule.span R (Set.range g)) := by
        rw [hspan]
    _ = Submodule.span R ((weylToExtPower ρ μ).toLinearMap '' Set.range g) :=
        Submodule.map_span _ _
    _ = Submodule.span R (Set.range (fun t : RSSYT μ ι ↦ copolytabloid b t.1)) := by
        rw [himage]
    _ = Submodule.span R (Set.range (copolytabloid b (μ := μ))) := by rw [hrange_eq]
    _ = copolytabSubmodule R μ V := (copolytabSubmodule_eq_span_copolytabloid b μ).symm

/-- The image of `weylToExtPower ρ μ` as a `G`-subrepresentation is `copolytabSubrep ρ μ`. -/
theorem range_weylToExtPower_eq_copolytabSubrep [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    (weylToExtPower ρ μ).range = copolytabSubrep ρ μ :=
  Subrepresentation.ext (by
    rw [Representation.IntertwiningMap.range_toSubmodule, toSubmodule_copolytabSubrep,
      range_weylToExtPower_toLinearMap])

/-- Every value of `weylToExtPower ρ μ` lies in `copolytabSubrep ρ μ`. -/
theorem weylToExtPower_mem_copolytabSubrep [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule) :
    weylToExtPower ρ μ φ ∈ copolytabSubrep ρ μ := by
  rw [mem_copolytabSubrep, ← range_weylToExtPower_toLinearMap ρ μ]
  exact ⟨φ, rfl⟩

/-- The canonical isomorphism of `G`-representations `Δ^μ V ≃ copolytab^μ(V)` induced by
`ψ ∘ e^*` for a finitely generated free `R`-module `V`. -/
noncomputable def weylEndofunctorEquivCopolytab [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    (weylEndofunctor ρ μ).Equiv (copolytabSubrep ρ μ).toRepresentation :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective
      ((weylToExtPower ρ μ).toLinearMap.codRestrict (copolytabSubrep ρ μ).toSubmodule
        (weylToExtPower_mem_copolytabSubrep ρ μ))
      ⟨fun _ _ h ↦ weylToExtPower_injective ρ μ (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by
          have hy' : y ∈ LinearMap.range (weylToExtPower ρ μ).toLinearMap := by
            rw [range_weylToExtPower_toLinearMap]
            exact (mem_copolytabSubrep ρ μ).mp hy
          obtain ⟨φ, hφ⟩ := hy'
          exact ⟨φ, Subtype.ext hφ⟩⟩)
    (fun g ↦ LinearMap.ext fun φ ↦ Subtype.ext <| by
      change weylToExtPower ρ μ (weylEndofunctor ρ μ g φ) =
        extPowerRep ρ μ g (weylToExtPower ρ μ φ)
      exact (weylToExtPower ρ μ).isIntertwining (ρ := weylEndofunctor ρ μ)
        (σ := extPowerRep ρ μ) g φ)

/-- Coercion of `weylEndofunctorEquivCopolytab ρ μ φ` to `ExtPowerSpace R μ V` equals
`weylToExtPower ρ μ φ`. -/
@[simp] theorem coe_weylEndofunctorEquivCopolytab_apply [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule) :
    ((weylEndofunctorEquivCopolytab ρ μ φ : (copolytabSubrep ρ μ).toSubmodule) :
      ExtPowerSpace R μ V) = weylToExtPower ρ μ φ := by
  rfl

/-- Under `weylEndofunctorEquivCopolytab`, every restricted dual row-tabloid functional
`[t^*]^*` maps to the copolytabloid `ɘ(t)`. -/
theorem weylEndofunctorEquivCopolytab_rowTabloidDual {ι : Type*} [Finite ι] [LinearOrder ι]
    [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V) (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : RSSYT μ ι) :
    ((weylEndofunctorEquivCopolytab ρ μ (rowTabloidDualRestrict b t) :
      (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) = copolytabloid b t.1 := by
  change weylToExtPower ρ μ (rowTabloidDualRestrict b t) = copolytabloid b t.1
  exact weylToExtPower_rowTabloidDual_eq_copolytabloid ρ b t

/-- The inverse of `weylEndofunctorEquivCopolytab` sends the copolytabloid `ɘ(t)` of a
row-semistandard tableau `t` back to `[t^*]^*`. -/
theorem weylEndofunctorEquivCopolytab_symm_copolytabloid {ι : Type*} [Finite ι] [LinearOrder ι]
    [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V) (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : RSSYT μ ι) :
    (weylEndofunctorEquivCopolytab ρ μ).symm
      ⟨copolytabloid b t.1, copolytabloid_mem_copolytabSubrep ρ b t.1⟩ =
      rowTabloidDualRestrict b t := by
  apply (weylEndofunctorEquivCopolytab ρ μ).toLinearEquiv.injective
  apply Subtype.ext
  have hL :
      ((weylEndofunctorEquivCopolytab ρ μ
        ((weylEndofunctorEquivCopolytab ρ μ).symm
          ⟨copolytabloid b t.1, copolytabloid_mem_copolytabSubrep ρ b t.1⟩) :
        (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) = copolytabloid b t.1 := by
    rw [(weylEndofunctorEquivCopolytab ρ μ).apply_symm_apply]
  have hR :
      ((weylEndofunctorEquivCopolytab ρ μ (rowTabloidDualRestrict b t) :
        (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) = copolytabloid b t.1 :=
    weylEndofunctorEquivCopolytab_rowTabloidDual ρ b t
  exact hL.trans hR.symm

end WeylCopolytabEquiv

/-! ### Non-duality of the polytabloid and copolytabloid bases -/

section NonDualityWitness

private def nonDualShape : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 2, 1] (by decide)

private def nonDualTab₁ : Tableau nonDualShape (Fin 4) := fun c ↦
  match c.1 with
  | (0, 0) => 0
  | (0, 1) => 1
  | (1, 0) => 2
  | (1, 1) => 2
  | _ => 3

private def nonDualTab₂ : Tableau nonDualShape (Fin 4) := fun c ↦
  match c.1 with
  | (0, 0) => 0
  | (0, 1) => 2
  | (1, 0) => 1
  | (1, 1) => 3
  | _ => 2

private def nd00 : Cell nonDualShape :=
  ⟨(0, 0), by simp [nonDualShape, YoungDiagram.mem_ofRowLens]⟩

private def nd01 : Cell nonDualShape :=
  ⟨(0, 1), by simp [nonDualShape, YoungDiagram.mem_ofRowLens]⟩

private def nd10 : Cell nonDualShape :=
  ⟨(1, 0), by simp [nonDualShape, YoungDiagram.mem_ofRowLens]⟩

private def nd11 : Cell nonDualShape :=
  ⟨(1, 1), by simp [nonDualShape, YoungDiagram.mem_ofRowLens]⟩

private def nd20 : Cell nonDualShape :=
  ⟨(2, 0), by simp [nonDualShape, YoungDiagram.mem_ofRowLens]⟩

private theorem nonDual_cell_cases (c : Cell nonDualShape) :
    c = nd00 ∨ c = nd01 ∨ c = nd10 ∨ c = nd11 ∨ c = nd20 := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  obtain ⟨hi, hj⟩ := (YoungDiagram.mem_ofRowLens (w := [2, 2, 1])).mp hc
  rcases i with _ | _ | _ | i
  · rcases j with _ | _ | j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp at hj
  · rcases j with _ | _ | j
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · simp at hj
  · rcases j with _ | j
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · simp at hj
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hi
    omega

private theorem nonDualTab₁_semistandard : IsSemistandard nonDualTab₁ := by
  rw [isSemistandard_iff, isRowSemistandard_iff, isColStandard_iff]
  constructor
  · intro c₁ c₂ hi hj
    rcases nonDual_cell_cases c₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases nonDual_cell_cases c₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [nonDualTab₁, nd00, nd01, nd10, nd11, nd20]
  · intro c₁ c₂ hj hi
    rcases nonDual_cell_cases c₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases nonDual_cell_cases c₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [nonDualTab₁, nd00, nd01, nd10, nd11, nd20]

private theorem nonDualTab₂_semistandard : IsSemistandard nonDualTab₂ := by
  rw [isSemistandard_iff, isRowSemistandard_iff, isColStandard_iff]
  constructor
  · intro c₁ c₂ hi hj
    rcases nonDual_cell_cases c₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases nonDual_cell_cases c₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [nonDualTab₂, nd00, nd01, nd10, nd11, nd20]
  · intro c₁ c₂ hj hi
    rcases nonDual_cell_cases c₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases nonDual_cell_cases c₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [nonDualTab₂, nd00, nd01, nd10, nd11, nd20]

private def nonDualS₁ : SSYT nonDualShape (Fin 4) := ⟨nonDualTab₁, nonDualTab₁_semistandard⟩
private def nonDualS₂ : SSYT nonDualShape (Fin 4) := ⟨nonDualTab₂, nonDualTab₂_semistandard⟩

private def nonDualPermFun : Perm (Cell nonDualShape) :=
  Equiv.swap nd10 nd20 * Equiv.swap nd01 nd11

private theorem nonDualPermFun_00 : nonDualPermFun nd00 = nd00 := by decide
private theorem nonDualPermFun_01 : nonDualPermFun nd01 = nd11 := by decide
private theorem nonDualPermFun_10 : nonDualPermFun nd10 = nd20 := by decide
private theorem nonDualPermFun_11 : nonDualPermFun nd11 = nd01 := by decide
private theorem nonDualPermFun_20 : nonDualPermFun nd20 = nd10 := by decide

private def nonDualPerm : CPP nonDualShape :=
  ⟨nonDualPermFun, by
    rw [mem_CPP]
    intro c
    rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl
    · rw [nonDualPermFun_00]
    · rw [nonDualPermFun_01]; decide
    · rw [nonDualPermFun_10]; decide
    · rw [nonDualPermFun_11]; decide
    · rw [nonDualPermFun_20]; decide⟩

private theorem nonDualPerm_sign : Perm.sign (nonDualPerm : Perm (Cell nonDualShape)) = 1 := by
  change Perm.sign (Equiv.swap nd10 nd20 * Equiv.swap nd01 nd11) = 1
  rw [map_mul, Perm.sign_swap (by decide : nd10 ≠ nd20),
    Perm.sign_swap (by decide : nd01 ≠ nd11)]
  decide

private theorem nonDual_rowBoxes_0 : rowBoxes nonDualShape 0 = {nd00, nd01} := by
  ext c
  rw [mem_rowBoxes]
  rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, nd00, nd01, nd10, nd11, nd20] <;> decide

private theorem nonDual_rowBoxes_1 : rowBoxes nonDualShape 1 = {nd10, nd11} := by
  ext c
  rw [mem_rowBoxes]
  rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, nd00, nd01, nd10, nd11, nd20] <;> decide

private theorem nonDual_rowBoxes_2 : rowBoxes nonDualShape 2 = {nd20} := by
  ext c
  rw [mem_rowBoxes]
  rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_singleton, nd00, nd01, nd10, nd11, nd20] <;> decide

private theorem nonDual_rowBoxes_gt (i : ℕ) (hi : 2 < i) : rowBoxes nonDualShape i = ∅ := by
  ext c
  rw [mem_rowBoxes]
  rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl <;>
    simp [nd00, nd01, nd10, nd11, nd20] <;> omega

private theorem nonDual_rowSort_placeAct_iff (σ : CPP nonDualShape) :
    rowSort (placeAct nonDualS₁.1 σ.1) = ⟨nonDualS₂.1, (isSemistandard_iff.mp nonDualS₂.2).1⟩ ↔
      σ = nonDualPerm := by
  rw [rowSort_eq_iff_rowEquiv]
  constructor
  · intro hrow
    rw [rowEquiv_iff] at hrow
    have h2 : nonDualTab₁ (σ.1 nd20) = 2 := by
      have hm := hrow 2
      simp only [rowMultiset_def, nonDual_rowBoxes_2, Finset.singleton_val,
        Multiset.map_singleton, placeAct_apply, nonDualS₁, nonDualS₂, nonDualTab₂, nd20] at hm
      exact (Multiset.singleton_inj.mp hm).symm
    have hσ20 : σ.1 nd20 = nd10 := by
      have hcol := mem_CPP.mp σ.2 nd20
      rcases nonDual_cell_cases (σ.1 nd20) with h | h | h | h | h
      · rw [h] at h2; simp [nonDualTab₁, nd00] at h2
      · rw [h] at hcol; simp [nd01, nd20] at hcol
      · exact h
      · rw [h] at hcol; simp [nd11, nd20] at hcol
      · rw [h] at h2; simp [nonDualTab₁, nd20] at h2
    have h0_mem : nonDualTab₁ (σ.1 nd00) ∈ ({0, 2} : Multiset (Fin 4)) ∧
        nonDualTab₁ (σ.1 nd01) ∈ ({0, 2} : Multiset (Fin 4)) := by
      have hm := hrow 0
      rw [rowMultiset_def, rowMultiset_def, nonDual_rowBoxes_0,
        Finset.insert_val_of_notMem (by decide : nd00 ∉ ({nd01} : Finset _)),
        Finset.singleton_val] at hm
      have hm' : ({0, 2} : Multiset (Fin 4)) =
          {nonDualTab₁ (σ.1 nd00), nonDualTab₁ (σ.1 nd01)} := by
        simpa [placeAct_apply, nonDualS₁, nonDualS₂, nonDualTab₂, nd00, nd01] using hm
      constructor
      · have : nonDualTab₁ (σ.1 nd00) ∈
            ({nonDualTab₁ (σ.1 nd00), nonDualTab₁ (σ.1 nd01)} : Multiset (Fin 4)) := by simp
        rwa [← hm'] at this
      · have : nonDualTab₁ (σ.1 nd01) ∈
            ({nonDualTab₁ (σ.1 nd00), nonDualTab₁ (σ.1 nd01)} : Multiset (Fin 4)) := by simp
        rwa [← hm'] at this
    have hσ00 : σ.1 nd00 = nd00 := by
      have hcol := mem_CPP.mp σ.2 nd00
      rcases nonDual_cell_cases (σ.1 nd00) with h | h | h | h | h
      · exact h
      · rw [h] at hcol; simp [nd01, nd00] at hcol
      · exfalso
        have : nd00 = nd20 := σ.1.injective (h.trans hσ20.symm)
        exact (by decide : nd00 ≠ nd20) this
      · rw [h] at hcol; simp [nd11, nd00] at hcol
      · exfalso
        have hmem := h0_mem.1
        rw [h] at hmem
        simp [nonDualTab₁, nd20] at hmem
    have hσ01 : σ.1 nd01 = nd11 := by
      have hcol := mem_CPP.mp σ.2 nd01
      rcases nonDual_cell_cases (σ.1 nd01) with h | h | h | h | h
      · rw [h] at hcol; simp [nd00, nd01] at hcol
      · exfalso
        have hmem := h0_mem.2
        rw [h] at hmem
        simp [nonDualTab₁, nd01] at hmem
      · rw [h] at hcol; simp [nd10, nd01] at hcol
      · exact h
      · rw [h] at hcol; simp [nd20, nd01] at hcol
    have hσ10 : σ.1 nd10 = nd20 := by
      have hcol := mem_CPP.mp σ.2 nd10
      rcases nonDual_cell_cases (σ.1 nd10) with h | h | h | h | h
      · exfalso; exact (by decide : nd10 ≠ nd00) (σ.1.injective (h.trans hσ00.symm))
      · rw [h] at hcol; simp [nd01, nd10] at hcol
      · exfalso; exact (by decide : nd10 ≠ nd20) (σ.1.injective (h.trans hσ20.symm))
      · rw [h] at hcol; simp [nd11, nd10] at hcol
      · exact h
    have hσ11 : σ.1 nd11 = nd01 := by
      have hcol := mem_CPP.mp σ.2 nd11
      rcases nonDual_cell_cases (σ.1 nd11) with h | h | h | h | h
      · rw [h] at hcol; simp [nd00, nd11] at hcol
      · exact h
      · rw [h] at hcol; simp [nd10, nd11] at hcol
      · exfalso; exact (by decide : nd11 ≠ nd01) (σ.1.injective (h.trans hσ01.symm))
      · rw [h] at hcol; simp [nd20, nd11] at hcol
    apply Subtype.ext
    ext c
    · rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl
      · exact congrArg (fun x ↦ x.1.1) (hσ00.trans nonDualPermFun_00.symm)
      · exact congrArg (fun x ↦ x.1.1) (hσ01.trans nonDualPermFun_01.symm)
      · exact congrArg (fun x ↦ x.1.1) (hσ10.trans nonDualPermFun_10.symm)
      · exact congrArg (fun x ↦ x.1.1) (hσ11.trans nonDualPermFun_11.symm)
      · exact congrArg (fun x ↦ x.1.1) (hσ20.trans nonDualPermFun_20.symm)
    · rcases nonDual_cell_cases c with rfl | rfl | rfl | rfl | rfl
      · exact congrArg (fun x ↦ x.1.2) (hσ00.trans nonDualPermFun_00.symm)
      · exact congrArg (fun x ↦ x.1.2) (hσ01.trans nonDualPermFun_01.symm)
      · exact congrArg (fun x ↦ x.1.2) (hσ10.trans nonDualPermFun_10.symm)
      · exact congrArg (fun x ↦ x.1.2) (hσ11.trans nonDualPermFun_11.symm)
      · exact congrArg (fun x ↦ x.1.2) (hσ20.trans nonDualPermFun_20.symm)
  · rintro rfl
    rw [rowEquiv_iff]
    intro i
    rcases i with _ | _ | _ | i
    · rw [rowMultiset_def, rowMultiset_def, nonDual_rowBoxes_0,
        Finset.insert_val_of_notMem (by decide : nd00 ∉ ({nd01} : Finset _)),
        Finset.singleton_val]
      simp only [Multiset.map_cons, Multiset.map_singleton, placeAct_apply, nonDualS₁, nonDualS₂]
      change {nonDualTab₂ nd00, nonDualTab₂ nd01} =
          ({nonDualTab₁ (nonDualPermFun nd00), nonDualTab₁ (nonDualPermFun nd01)} :
            Multiset (Fin 4))
      rw [nonDualPermFun_00, nonDualPermFun_01]
      decide
    · rw [rowMultiset_def, rowMultiset_def, nonDual_rowBoxes_1,
        Finset.insert_val_of_notMem (by decide : nd10 ∉ ({nd11} : Finset _)),
        Finset.singleton_val]
      simp only [Multiset.map_cons, Multiset.map_singleton, placeAct_apply, nonDualS₁, nonDualS₂]
      change {nonDualTab₂ nd10, nonDualTab₂ nd11} =
          ({nonDualTab₁ (nonDualPermFun nd10), nonDualTab₁ (nonDualPermFun nd11)} :
            Multiset (Fin 4))
      rw [nonDualPermFun_10, nonDualPermFun_11]
      simp only [nonDualTab₁, nonDualTab₂, nd01, nd10, nd11, nd20]
      exact Multiset.pair_comm 1 3
    · rw [rowMultiset_def, rowMultiset_def, nonDual_rowBoxes_2, Finset.singleton_val]
      simp only [Multiset.map_singleton, placeAct_apply, nonDualS₁, nonDualS₂]
      change ({nonDualTab₂ nd20} : Multiset (Fin 4)) = {nonDualTab₁ (nonDualPermFun nd20)}
      rw [nonDualPermFun_20]
      decide
    · simp [rowMultiset_def, nonDual_rowBoxes_gt (i + 3) (by omega)]

private theorem nonDual_rowTabloidDual_apply_polytabloid {R : Type} [CommRing R] :
    rowTabloidDualRestrict (Pi.basisFun R (Fin 4))
        ⟨nonDualS₂.1, (isSemistandard_iff.mp nonDualS₂.2).1⟩
        (polytabloidBasis (Pi.basisFun R (Fin 4)).dualBasis nonDualShape nonDualS₁) = 1 := by
  classical
  let b := Pi.basisFun R (Fin 4)
  rw [rowTabloidDualRestrict_apply, coe_polytabloidBasis_apply, polytabloid_def, map_sum,
    finsupp_sum_apply]
  rw [Finset.sum_eq_single nonDualPerm]
  · rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, rowTabloid_eq_rowTabloidBasis_rowSort,
      Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd ((nonDual_rowSort_placeAct_iff nonDualPerm).mpr rfl) h),
      nonDualPerm_sign]
    simp
  · intro σ _ hne
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, rowTabloid_eq_rowTabloidBasis_rowSort,
      Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd ((nonDual_rowSort_placeAct_iff σ).mp h) hne),
      smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ nonDualPerm) hnot

/-- Over any nontrivial commutative ring `R`, the semistandard copolytabloid basis is not dual
to the semistandard polytabloid basis under the canonical isomorphism `Δ^μ V ≃ copolytab^μ(V)`:
on shape `(2, 2, 1)` in rank `4`, there exist distinct semistandard tableaux `s₁ ≠ s₂` whose
pairing evaluates to `1 ≠ 0`. -/
theorem copolytabloid_not_dual_to_polytabloidBasis {R : Type} [CommRing R] [Nontrivial R]
    {G : Type*} [Group G] (ρ : Representation R G (Fin 4 → R)) :
    ∃ (μ : YoungDiagram) (s₁ s₂ : SSYT μ (Fin 4)),
      s₁ ≠ s₂ ∧
        ((weylEndofunctorEquivCopolytab ρ μ).symm
          ⟨copolytabloid (Pi.basisFun R (Fin 4)) s₂.1,
            copolytabloid_mem_copolytabSubrep ρ (Pi.basisFun R (Fin 4)) s₂.1⟩)
          (polytabloidBasis (Pi.basisFun R (Fin 4)).dualBasis μ s₁) = 1 ∧
        ((weylEndofunctorEquivCopolytab ρ μ).symm
          ⟨copolytabloid (Pi.basisFun R (Fin 4)) s₂.1,
            copolytabloid_mem_copolytabSubrep ρ (Pi.basisFun R (Fin 4)) s₂.1⟩)
          (polytabloidBasis (Pi.basisFun R (Fin 4)).dualBasis μ s₁) ≠ 0 := by
  refine ⟨nonDualShape, nonDualS₁, nonDualS₂, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrArg Subtype.val h) nd01
    simp [nonDualS₁, nonDualS₂, nonDualTab₁, nonDualTab₂, nd01] at h01
  · let t₂ : RSSYT nonDualShape (Fin 4) := ⟨nonDualS₂.1, (isSemistandard_iff.mp nonDualS₂.2).1⟩
    rw [show ((weylEndofunctorEquivCopolytab ρ nonDualShape).symm
        ⟨copolytabloid (Pi.basisFun R (Fin 4)) nonDualS₂.1,
          copolytabloid_mem_copolytabSubrep ρ (Pi.basisFun R (Fin 4)) nonDualS₂.1⟩) =
        rowTabloidDualRestrict (Pi.basisFun R (Fin 4)) t₂ from
      weylEndofunctorEquivCopolytab_symm_copolytabloid ρ (Pi.basisFun R (Fin 4)) t₂]
    exact nonDual_rowTabloidDual_apply_polytabloid
  · let t₂ : RSSYT nonDualShape (Fin 4) := ⟨nonDualS₂.1, (isSemistandard_iff.mp nonDualS₂.2).1⟩
    have h1 : ((weylEndofunctorEquivCopolytab ρ nonDualShape).symm
        ⟨copolytabloid (Pi.basisFun R (Fin 4)) nonDualS₂.1,
          copolytabloid_mem_copolytabSubrep ρ (Pi.basisFun R (Fin 4)) nonDualS₂.1⟩)
        (polytabloidBasis (Pi.basisFun R (Fin 4)).dualBasis nonDualShape nonDualS₁) = 1 := by
      rw [show ((weylEndofunctorEquivCopolytab ρ nonDualShape).symm
          ⟨copolytabloid (Pi.basisFun R (Fin 4)) nonDualS₂.1,
            copolytabloid_mem_copolytabSubrep ρ (Pi.basisFun R (Fin 4)) nonDualS₂.1⟩) =
          rowTabloidDualRestrict (Pi.basisFun R (Fin 4)) t₂ from
        weylEndofunctorEquivCopolytab_symm_copolytabloid ρ (Pi.basisFun R (Fin 4)) t₂]
      exact nonDual_rowTabloidDual_apply_polytabloid
    exact h1.symm ▸ one_ne_zero

/-- Over any nontrivial commutative ring `R`, the embedding `ψ ∘ e^*` does not in general map
the dual polytabloid basis element `e(s^*)^*` to the copolytabloid `ɘ(s)`. -/
theorem weylToExtPower_polytabloidDualBasis_ne_copolytabloid {R : Type} [CommRing R]
    [Nontrivial R] {G : Type*} [Group G] (ρ : Representation R G (Fin 4 → R)) :
    ∃ (μ : YoungDiagram) (s : SSYT μ (Fin 4)),
      weylToExtPower ρ μ
        ((polytabloidBasis (Pi.basisFun R (Fin 4)).dualBasis μ).dualBasis s) ≠
        copolytabloid (Pi.basisFun R (Fin 4)) s.1 := by
  obtain ⟨μ, s₁, s₂, hne, hpair, _⟩ := copolytabloid_not_dual_to_polytabloidBasis ρ
  refine ⟨μ, s₂, fun heq ↦ ?_⟩
  let b := Pi.basisFun R (Fin 4)
  let φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule :=
    (polytabloidBasis b.dualBasis μ).dualBasis s₂
  have heq_sub : weylEndofunctorEquivCopolytab ρ μ φ =
      ⟨copolytabloid b s₂.1, copolytabloid_mem_copolytabSubrep ρ b s₂.1⟩ :=
    Subtype.ext heq
  have hsymm : (weylEndofunctorEquivCopolytab ρ μ).symm
      ⟨copolytabloid b s₂.1, copolytabloid_mem_copolytabSubrep ρ b s₂.1⟩ = φ := by
    rw [← heq_sub]
    exact (weylEndofunctorEquivCopolytab ρ μ).symm_apply_apply φ
  rw [hsymm] at hpair
  change ((polytabloidBasis b.dualBasis μ).dualBasis s₂)
      (polytabloidBasis b.dualBasis μ s₁) = 1 at hpair
  rw [Module.Basis.dualBasis_apply_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hpair
  exact zero_ne_one hpair

end NonDualityWitness

end Papers.arxiv_2508_14788
