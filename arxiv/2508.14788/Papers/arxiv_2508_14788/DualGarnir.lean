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
public import Papers.arxiv_2508_14788.MultilinearSpaces
public import Papers.arxiv_2508_14788.Tableaux

import Mathlib.GroupTheory.Index

/-!
# Copolytabloids, Dual Garnir Relations, and Dual Snake Relations

Copolytabloids, the `G`-subrepresentation `copolytab^μ(V)`, the unitriangular expansion and
`R`-linear independence of semistandard copolytabloids, dual Garnir relations and their
double-coset description, and dual snake relations, under standard Lean axioms.

## Main declarations

* `copolytabloid`, `copolytabloid_eq_sum_rightTransversal`, `copolytabloid_eq_of_rowEquiv`,
  `copolytabloid_placeAct_of_mem_RPP`, `copolytabSubmodule`,
  `copolytabSubmodule_eq_span_copolytabloid`, `copolytabSubrep`, `wedgeSurj`: copolytabloids,
  the submodule and `G`-subrepresentation `copolytab^μ(V)`, and the surjection from `Sym_μ V`.
* `copolytabloid_nonzero_with_repeated_col`: witness on `(2, 1)` that a tableau with repeated
  entries in a column need not have zero copolytabloid.
* `copolytabloid_unitriangular`, `colTabloidBasis_repr_copolytabloid_self`,
  `colTabloidBasis_repr_copolytabloid_eq_zero_of_not_colLt`, `linearIndependent_copolytabloid_ssyt`:
  unitriangularity of copolytabloids in the column tabloid basis and `R`-linear independence of
  semistandard copolytabloids.
* `permOrbit`, `dualGarnirCoeff`, `dualGarnirCoeff_eq_of_rowEquiv_mem_permOrbit`,
  `IsRowEquivRepSet`, `dualGarnirRel`, `dualGarnirRel_eq_sum_of_isRowEquivRepSet`,
  `dualGarnirSubmodule`, `dualGarnirRel_mem_dualGarnirSubmodule`: dual Garnir relations and
  independence of equivalence class representatives.
* `dualGarnirRel_eq_sum_doubleCoset`: double-coset expression for dual Garnir relations.
* `snakeA`, `snakeB`, `dualSnakeRel`, `dualSnakeRel_mem_dualGarnirSubmodule`, `dualSnakeSubmodule`,
  `dualSnakeSubmodule_le_dualGarnirSubmodule`: dual snake relations as a special case.

## Source correspondence

Formalizes Section 4 of `arXiv:2508.14788`: Definition 4.1 (`copolytabloid`, `copolytabSubmodule`,
`copolytabSubrep`), the observations of Section 4.1 (`copolytabloid_eq_of_rowEquiv`,
`copolytabloid_nonzero_with_repeated_col`), Proposition 4.3 (`copolytabloid_unitriangular`,
`linearIndependent_copolytabloid_ssyt`), Definition 4.4 (`dualGarnirRel`, `dualGarnirSubmodule`),
the representative-independence observation (`dualGarnirCoeff_eq_of_rowEquiv_mem_permOrbit`),
Proposition 4.5 (`dualGarnirRel_eq_sum_doubleCoset`), and Definition 4.8 (`dualSnakeRel`,
`dualSnakeSubmodule`). Example 4.6 and Remark 4.7 live in `DualGarnirExamples.lean`.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram

private theorem finsupp_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem exists_minimal_colLt {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]
    (F : Finset (SSYT μ ι)) (hF : F.Nonempty) :
    ∃ s₀ ∈ F, ∀ s ∈ F, ¬ ColLt s.1 s₀.1 := by
  classical
  induction F using Finset.induction with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert a S _ ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hminS⟩ := ih hS
      by_cases ha_lt : ColLt a.1 m.1
      · refine ⟨a, Finset.mem_insert_self a S, fun s hs ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact colLt_irrefl s.1
        · exact fun h ↦ hminS s hsS (colLt_trans h ha_lt)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun s hs ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact ha_lt
        · exact hminS s hsS
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨a, Finset.mem_singleton_self a, fun s hs ↦ by
        rw [Finset.mem_singleton.mp hs]; exact colLt_irrefl a.1⟩

private theorem fiber_equiv_left_inv {α β : Type*} {p q : α → β → Prop}
    (f : ∀ x, {a // p a x} ≃ {a // q a x}) {x y : β} (hxy : y = x)
    (a : {a // p a x}) (h : q (f x a).1 y) :
    ((f y).symm ⟨(f x a).1, h⟩).1 = a.1 := by
  subst hxy; exact congrArg Subtype.val ((f y).symm_apply_apply a)

private theorem fiber_equiv_right_inv {α β : Type*} {p q : α → β → Prop}
    (f : ∀ x, {a // p a x} ≃ {a // q a x}) {x y : β} (hxy : y = x)
    (b : {a // q a x}) (h : p ((f x).symm b).1 y) :
    (f y ⟨((f x).symm b).1, h⟩).1 = b.1 := by
  subst hxy; exact congrArg Subtype.val ((f y).apply_symm_apply b)

/-! ### Copolytabloids and `copolytab^μ(V)` -/

section Copolytabloids

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- The copolytabloid `ɘ(t) = ∧(rsym(t))` in `ExtPowerSpace R μ V` associated with a tableau `t`. -/
noncomputable def copolytabloid (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    ExtPowerSpace R μ V :=
  wedgeMap R μ V (rsym b t)

/-- Definitional equation for `copolytabloid`. -/
theorem copolytabloid_def (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    copolytabloid b t = wedgeMap R μ V (rsym b t) := by rfl

/-- `copolytabloid b t` expands as the sum of column tabloids over any finite right transversal
of `rstab t` in `RPP μ`. -/
theorem copolytabloid_eq_sum_rightTransversal (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {T : Finset (Perm (Cell μ))}
    (hT : IsRightTransversalIn (rstab t) (RPP μ) (T : Set _)) :
    copolytabloid b t = ∑ τ ∈ T, colTabloid b (placeAct t τ) := by
  rw [copolytabloid_def, wedgeMap_apply, coe_rsym, rsymTensor_eq_sum_rightTransversal b t hT,
    map_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ (colTabloid_def b (placeAct t τ)).symm

/-- Row-equivalent tableaux yield the same copolytabloid. -/
theorem copolytabloid_eq_of_rowEquiv (b : Module.Basis ι R V) {μ : YoungDiagram}
    {t u : Tableau μ ι} (h : RowEquiv t u) : copolytabloid b t = copolytabloid b u := by
  rw [copolytabloid_def, copolytabloid_def, rsym_eq_of_rowEquiv b h]

/-- Copolytabloids are invariant under row-preserving place permutations. -/
theorem copolytabloid_placeAct_of_mem_RPP (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ) :
    copolytabloid b (placeAct t σ) = copolytabloid b t := by
  rw [copolytabloid_def, copolytabloid_def, rsym_placeAct_of_mem_RPP b t hσ]

end Copolytabloids

/-- The basis-independent submodule `copolytab^μ(V) = im(∧) ⊆ ExtPowerSpace R μ V`. -/
noncomputable def copolytabSubmodule (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (ExtPowerSpace R μ V) :=
  LinearMap.range (wedgeMap R μ V)

/-- Definitional equation for `copolytabSubmodule`. -/
theorem copolytabSubmodule_def (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*)
    [AddCommGroup V] [Module R V] :
    copolytabSubmodule R μ V = LinearMap.range (wedgeMap R μ V) := by rfl

section CopolytabSubmoduleAPI

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- Membership criterion for `copolytabSubmodule`. -/
@[simp] theorem mem_copolytabSubmodule {μ : YoungDiagram} {y : ExtPowerSpace R μ V} :
    y ∈ copolytabSubmodule R μ V ↔ ∃ x : LowerSymPowerSpace R μ V, wedgeMap R μ V x = y := by
  rfl

/-- `copolytabSubmodule R μ V` is the `R`-span of all copolytabloids for any ordered basis `b`. -/
theorem copolytabSubmodule_eq_span_copolytabloid [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    copolytabSubmodule R μ V = Submodule.span R (Set.range (copolytabloid b (μ := μ))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span R (Set.range fun t : RSSYT μ ι ↦ rsym b t.1) := by
      have hsp := (rsymBasis b μ).span_eq
      have : Set.range (rsymBasis b μ) = Set.range (fun t : RSSYT μ ι ↦ rsym b t.1) := by
        ext z; simp [rsymBasis_apply]
      rw [this] at hsp; rw [hsp]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂) (fun r _ _ h ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ r h) hx
    rintro _ ⟨t, rfl⟩
    exact Submodule.subset_span ⟨t.1, (copolytabloid_def b t.1).symm⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨rsym b t, (copolytabloid_def b t).symm⟩

/-- `copolytab^μ(V)` as a `G`-subrepresentation of `extPowerRep ρ μ`. -/
@[expose] noncomputable def copolytabSubrep {G : Type*} [Group G]
    (ρ : Representation R G V) (μ : YoungDiagram) : Subrepresentation (extPowerRep ρ μ) :=
  (wedgeMapIntertwining ρ μ).range

/-- Underlying submodule of `copolytabSubrep`. -/
@[simp] theorem toSubmodule_copolytabSubrep {G : Type*} [Group G]
    (ρ : Representation R G V) (μ : YoungDiagram) :
    (copolytabSubrep ρ μ).toSubmodule = copolytabSubmodule R μ V := by
  rw [copolytabSubrep, Representation.IntertwiningMap.range_toSubmodule,
    wedgeMapIntertwining_toLinearMap, copolytabSubmodule_def]
  rfl

/-- Membership criterion for `copolytabSubrep`. -/
@[simp] theorem mem_copolytabSubrep {G : Type*} [Group G]
    (ρ : Representation R G V) (μ : YoungDiagram) {y : ExtPowerSpace R μ V} :
    y ∈ copolytabSubrep ρ μ ↔ y ∈ copolytabSubmodule R μ V := by
  change y ∈ (copolytabSubrep ρ μ).toSubmodule ↔ _
  rw [toSubmodule_copolytabSubrep]

/-- The canonical surjective `G`-intertwining map `Sym_μ V → copolytab^μ(V)`. -/
noncomputable def wedgeSurj {G : Type*} [Group G] (ρ : Representation R G V) (μ : YoungDiagram) :
    (lowerSymPowerSubrep ρ μ).toRepresentation.IntertwiningMap
      (copolytabSubrep ρ μ).toRepresentation where
  toLinearMap := (wedgeMapIntertwining ρ μ).toLinearMap.rangeRestrict
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change (wedgeMapIntertwining ρ μ).toLinearMap
        ((lowerSymPowerSubrep ρ μ).toRepresentation g x) =
      extPowerRep ρ μ g ((wedgeMapIntertwining ρ μ).toLinearMap x)
    exact LinearMap.congr_fun ((wedgeMapIntertwining ρ μ).isIntertwining' g) x

/-- Coercion of `wedgeSurj ρ μ x` to `ExtPowerSpace R μ V`. -/
@[simp] theorem coe_wedgeSurj {G : Type*} [Group G] (ρ : Representation R G V) (μ : YoungDiagram)
    (x : LowerSymPowerSpace R μ V) :
    ((wedgeSurj ρ μ x : (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) =
      wedgeMap R μ V x := by
  change (wedgeMapIntertwining ρ μ).toLinearMap x = wedgeMap R μ V x
  rw [wedgeMapIntertwining_toLinearMap]
  rfl

/-- `wedgeSurj ρ μ` is surjective. -/
theorem wedgeSurj_surjective {G : Type*} [Group G] (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Surjective (wedgeSurj ρ μ) := fun ⟨y, x, hx⟩ ↦
  ⟨x, Subtype.ext (by change (wedgeMapIntertwining ρ μ).toLinearMap x = y; exact hx)⟩

/-- Coercion of `wedgeSurj ρ μ (rsym b t)` equals `copolytabloid b t`. -/
theorem wedgeSurj_rsym {G : Type*} [Group G] (ρ : Representation R G V)
    (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    ((wedgeSurj ρ μ (rsym b t) : (copolytabSubrep ρ μ).toSubmodule) : ExtPowerSpace R μ V) =
      copolytabloid b t := by
  rw [coe_wedgeSurj, copolytabloid_def]

/-- The kernel of `wedgeSurj ρ μ` has underlying submodule `LinearMap.ker (wedgeMap R μ V)`. -/
theorem ker_wedgeSurj {G : Type*} [Group G] (ρ : Representation R G V) (μ : YoungDiagram) :
    (wedgeSurj ρ μ).ker.toSubmodule = LinearMap.ker (wedgeMap R μ V) := by
  ext x
  change wedgeSurj ρ μ x = 0 ↔ wedgeMap R μ V x = 0
  rw [← Subtype.coe_inj, coe_wedgeSurj (x := x), Submodule.coe_zero]

end CopolytabSubmoduleAPI

section RepeatedColumnWitness

/-- On `μ = (2, 1)` over any nontrivial commutative ring `R`, the tableau `t = [[0, 1], [0]]`
has a repeated entry `0` in column `0`, yet its copolytabloid is nonzero (it equals the column
tabloid of `[[1, 0], [0]]`, i.e., minus the column tabloid of the semistandard tableau
`[[0, 0], [1]]`). -/
theorem copolytabloid_nonzero_with_repeated_col (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (μ : YoungDiagram) (t : Tableau μ (Fin 2)) (c₁ c₂ : Cell μ),
      c₁ ≠ c₂ ∧ c₁.1.2 = c₂.1.2 ∧ t c₁ = t c₂ ∧
        copolytabloid (Pi.basisFun R (Fin 2)) t ≠ 0 := by
  classical
  let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
  let c00 : Cell μ := ⟨(0, 0), by simp [μ, YoungDiagram.mem_ofRowLens]⟩
  let c01 : Cell μ := ⟨(0, 1), by simp [μ, YoungDiagram.mem_ofRowLens]⟩
  let c10 : Cell μ := ⟨(1, 0), by simp [μ, YoungDiagram.mem_ofRowLens]⟩
  have hcell_cases : ∀ c : Cell μ, c = c00 ∨ c = c01 ∨ c = c10 := fun ⟨⟨i, j⟩, hc⟩ ↦ by
    obtain ⟨hi, hj⟩ := (YoungDiagram.mem_ofRowLens (w := [2, 1])).mp hc
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp at hj
    · rcases j with _ | j
      · exact Or.inr (Or.inr rfl)
      · simp at hj
    · simp at hi
  let t : Tableau μ (Fin 2) := fun c ↦ if c = c01 then 1 else 0
  have hne01 : c00 ≠ c01 := fun h ↦ absurd (congrArg (fun c : Cell μ ↦ c.1) h) (by decide)
  have hne02 : c00 ≠ c10 := fun h ↦ absurd (congrArg (fun c : Cell μ ↦ c.1) h) (by decide)
  have hne12 : c01 ≠ c10 := fun h ↦ absurd (congrArg (fun c : Cell μ ↦ c.1) h) (by decide)
  refine ⟨μ, t, c00, c10, hne02, rfl, by simp [t, hne01, hne12.symm], ?_⟩
  let σ : Perm (Cell μ) := Equiv.swap c00 c01
  have hσ_rpp : σ ∈ RPP μ := mem_RPP.mpr fun c ↦ by
    rcases hcell_cases c with rfl | rfl | rfl
    · simp [σ, c00, c01]
    · simp [σ, c00, c01]
    · rw [Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]
  have hRPP_cases : ∀ τ ∈ RPP μ, τ = 1 ∨ τ = σ := fun τ hτ ↦ by
    have hτ' : ∀ c : Cell μ, (τ c).1.1 = c.1.1 := mem_RPP.mp hτ
    have hτ10 : τ c10 = c10 := by
      rcases hcell_cases (τ c10) with h | h | h
      · have h1 := hτ' c10; rw [h] at h1; exact absurd h1 (by decide)
      · have h1 := hτ' c10; rw [h] at h1; exact absurd h1 (by decide)
      · exact h
    rcases hcell_cases (τ c00) with h0 | h0 | h0
    · left; refine Equiv.ext fun c ↦ ?_
      rcases hcell_cases c with rfl | rfl | rfl
      · exact h0
      · rcases hcell_cases (τ c01) with h1 | h1 | h1
        · exact absurd (τ.injective (h1.trans h0.symm)) hne01.symm
        · exact h1
        · exact absurd (τ.injective (h1.trans hτ10.symm)) hne12
      · exact hτ10
    · right; refine Equiv.ext fun c ↦ ?_
      rcases hcell_cases c with rfl | rfl | rfl
      · simp [σ, h0]
      · rcases hcell_cases (τ c01) with h1 | h1 | h1
        · simp [σ, h1]
        · exact absurd (τ.injective (h1.trans h0.symm)) hne01.symm
        · exact absurd (τ.injective (h1.trans hτ10.symm)) hne12
      · rw [hτ10, Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]
    · exact absurd (τ.injective (h0.trans hτ10.symm)) hne02
  have hrstab_bot : rstab t = ⊥ := by
    ext τ; rw [Subgroup.mem_bot]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact (rstab t).one_mem⟩
    rcases hRPP_cases τ (rstab_le_RPP t h) with rfl | rfl
    · rfl
    · exfalso; have h0 := congrFun (mem_rstab.mp h).1 c00
      simp [placeAct_apply, σ, t, hne01] at h0
  let T : Finset (Perm (Cell μ)) := {1, σ}
  have hT : IsRightTransversalIn (rstab t) (RPP μ) (T : Set _) := by
    rw [isRightTransversalIn_def, hrstab_bot]
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hτ
      rcases hτ with rfl | rfl
      · exact (RPP μ).one_mem
      · exact hσ_rpp
    · refine ⟨τ, ⟨?_, by simp⟩, fun τ' ⟨_, hcos⟩ ↦ ?_⟩
      · simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact hRPP_cases τ hτ
      · rw [Subgroup.mem_bot] at hcos; exact (eq_of_mul_inv_eq_one hcos).symm
  have h1_ne_σ : (1 : Perm (Cell μ)) ≠ σ := fun h ↦ by
    have := congrArg (fun p : Perm (Cell μ) ↦ p c00) h
    simp [σ, hne01] at this
  have hcp : copolytabloid (Pi.basisFun R (Fin 2)) t =
      colTabloid (Pi.basisFun R (Fin 2)) (placeAct t σ) := by
    rw [copolytabloid_eq_sum_rightTransversal _ t hT, Finset.sum_pair h1_ne_σ, placeAct_one,
      colTabloid_eq_zero_of_col_eq _ t hne02 rfl (by simp [t, hne01, hne12.symm]), zero_add]
  let u : Tableau μ (Fin 2) := placeAct t σ
  have hu_dist : HasDistinctCols u := by
    rw [hasDistinctCols_iff]; intro a b hcol hab
    have hσ10 : σ c10 = c10 := Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm
    rcases hcell_cases a with rfl | rfl | rfl <;> rcases hcell_cases b with rfl | rfl | rfl
    · rfl
    · exact absurd hcol (by decide)
    · exfalso; simp [u, placeAct_apply, hσ10, σ, t, hne12.symm] at hab
    · exact absurd hcol (by decide)
    · rfl
    · exact absurd hcol (by decide)
    · exfalso; simp [u, placeAct_apply, hσ10, σ, t, hne12.symm] at hab
    · exact absurd hcol (by decide)
    · rfl
  rw [hcp, colTabloid_eq_sign_smul_colSort _ u hu_dist]
  intro hzero
  have h1 := congrArg (fun x ↦ (colTabloidBasis (Pi.basisFun R (Fin 2)) μ).repr x
    (colSort u hu_dist)) hzero
  rw [← colTabloidBasis_apply, map_zsmul, Module.Basis.repr_self, map_zero, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.zero_apply, ← Int.cast_smul_eq_zsmul R, smul_eq_mul,
    mul_one] at h1
  rcases Int.units_eq_one_or (Perm.sign (colSortPerm u hu_dist).1) with hs | hs <;> simp [hs] at h1

end RepeatedColumnWitness

/-! ### Unitriangularity and linear independence of semistandard copolytabloids -/

section Unitriangular

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V] [LinearOrder ι]

/-- Unitriangular expansion of a row semistandard copolytabloid in column tabloids. -/
theorem copolytabloid_unitriangular (b : Module.Basis ι R V) {μ : YoungDiagram}
    {t : Tableau μ ι} (ht : IsRowSemistandard t) :
    ∃ m : CSYT μ ι →₀ ℤ,
      (∀ u ∈ m.support, ColLt t u.1) ∧
      copolytabloid b t = colTabloid b t + m.sum fun u c ↦ (c : R) • colTabloid b u.1 := by
  classical
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset (rstab t) (RPP μ)
  obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_cos⟩, hτ₀_uniq⟩ := hT.existsUnique (RPP μ).one_mem
  have hτ₀_stab : τ₀ ∈ rstab t := by simpa using hτ₀_cos
  have hτ₀_fin : τ₀ ∈ T := Finset.mem_coe.mp hτ₀_mem
  let f : Perm (Cell μ) → CSYT μ ι →₀ ℤ := fun τ ↦
    if h : HasDistinctCols (placeAct t τ) then
      Finsupp.single (colSort (placeAct t τ) h) (Perm.sign (colSortPerm (placeAct t τ) h).1 : ℤ)
    else 0
  let m : CSYT μ ι →₀ ℤ := ∑ τ ∈ T.erase τ₀, f τ
  refine ⟨m, ?_, ?_⟩
  · intro u hu
    have hex : ∃ τ ∈ T.erase τ₀, f τ u ≠ 0 := by
      by_contra hall; push Not at hall
      have hm0 : m u = 0 := by
        change (∑ τ ∈ T.erase τ₀, f τ) u = 0
        rw [finsupp_sum_apply]
        exact Finset.sum_eq_zero fun τ hτ ↦ hall τ hτ
      exact Finsupp.mem_support_iff.mp hu hm0
    obtain ⟨τ, hτ_erase, hfu⟩ := hex
    have hτ_ne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ_erase).1
    have hτ_T : τ ∈ T := (Finset.mem_erase.mp hτ_erase).2
    have hτ_RPP : τ ∈ RPP μ := hT.subset (Finset.mem_coe.mpr hτ_T)
    have hτ_not_stab : τ ∉ rstab t := fun hmem ↦
      hτ_ne (hτ₀_uniq τ ⟨Finset.mem_coe.mpr hτ_T, by simpa using hmem⟩)
    by_cases hd : HasDistinctCols (placeAct t τ)
    · simp only [f, hd, ↓reduceDIte, Finsupp.single_apply] at hfu
      have hueq : colSort (placeAct t τ) hd = u := by
        by_contra hne; exact hfu (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)
      rw [← hueq]
      exact (colLt_congr (colEquiv_refl t) (colEquiv_colSort (placeAct t τ) hd)).mp
        (colLt_placeAct_of_not_mem_rstab ht hτ_RPP hτ_not_stab)
    · simp [f, hd] at hfu
  · rw [copolytabloid_eq_sum_rightTransversal b t hT, ← Finset.add_sum_erase _ _ hτ₀_fin,
      (mem_rstab.mp hτ₀_stab).1]
    congr 1
    let φ : (CSYT μ ι →₀ ℤ) →+ ExtPowerSpace R μ V :=
      Finsupp.liftAddHom fun u : CSYT μ ι ↦
        { toFun := fun c : ℤ ↦ (c : R) • colTabloid b u.1
          map_zero' := by simp
          map_add' := fun c₁ c₂ ↦ by rw [Int.cast_add, add_smul] }
    have hφ_apply : ∀ g : CSYT μ ι →₀ ℤ, φ g = g.sum fun u c ↦ (c : R) • colTabloid b u.1 :=
      fun _ ↦ rfl
    rw [← hφ_apply, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hd : HasDistinctCols (placeAct t τ)
    · simp only [f, hd, ↓reduceDIte, φ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Int.cast_smul_eq_zsmul]
      exact colTabloid_eq_sign_smul_colSort b (placeAct t τ) hd
    · simp only [f, hd, ↓reduceDIte, map_zero]
      exact colTabloid_eq_zero_of_not_hasDistinctCols b (placeAct t τ) hd

/-- In `colTabloidBasis b μ`, the `s`-coordinate of `copolytabloid b s.1` for `s : SSYT μ ι`
is `1`. -/
theorem colTabloidBasis_repr_copolytabloid_self (b : Module.Basis ι R V) {μ : YoungDiagram}
    (s : SSYT μ ι) :
    (colTabloidBasis b μ).repr (copolytabloid b s.1) ⟨s.1, (isSemistandard_iff.mp s.2).2⟩ = 1 := by
  obtain ⟨m, hlt, hexp⟩ := copolytabloid_unitriangular b (isSemistandard_iff.mp s.2).1
  have hs_col : IsColStandard s.1 := (isSemistandard_iff.mp s.2).2
  rw [hexp, ← colTabloidBasis_apply b μ ⟨s.1, hs_col⟩, map_add, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.sum, map_sum, finsupp_sum_apply]
  have hsum : ∑ u ∈ m.support,
      (colTabloidBasis b μ).repr ((m u : R) • colTabloid b u.1) ⟨s.1, hs_col⟩ = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [← colTabloidBasis_apply b μ u, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    have hne : u ≠ ⟨s.1, hs_col⟩ := fun heq ↦ by
      have h := hlt u hu; rw [heq] at h; exact colLt_irrefl s.1 h
    simp [hne]
  rw [hsum, add_zero]

/-- In `colTabloidBasis b μ`, any coordinate `u` with `u ≠ s` and `¬ ColLt s u` of
`copolytabloid b s.1` vanishes. -/
theorem colTabloidBasis_repr_copolytabloid_eq_zero_of_not_colLt (b : Module.Basis ι R V)
    {μ : YoungDiagram} (s : SSYT μ ι) (u : CSYT μ ι) (hu : u.1 ≠ s.1) (h : ¬ ColLt s.1 u.1) :
    (colTabloidBasis b μ).repr (copolytabloid b s.1) u = 0 := by
  obtain ⟨m, hlt, hexp⟩ := copolytabloid_unitriangular b (isSemistandard_iff.mp s.2).1
  have hs_col : IsColStandard s.1 := (isSemistandard_iff.mp s.2).2
  rw [hexp, ← colTabloidBasis_apply b μ ⟨s.1, hs_col⟩, map_add, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.single_apply, Finsupp.sum, map_sum, finsupp_sum_apply]
  have hne : (⟨s.1, hs_col⟩ : CSYT μ ι) ≠ u := fun heq ↦ hu (congrArg Subtype.val heq).symm
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, zero_add]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [← colTabloidBasis_apply b μ v, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  have hvu : v ≠ u := fun heq ↦ h (heq ▸ hlt v hv)
  simp [hvu]

/-- The semistandard copolytabloids `{ ɘ(s) | s ∈ SSYT(μ) }` are `R`-linearly independent. -/
theorem linearIndependent_copolytabloid_ssyt (b : Module.Basis ι R V) (μ : YoungDiagram) :
    LinearIndependent R (fun s : SSYT μ ι ↦ copolytabloid b s.1) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  have hne_supp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨s₀, hs₀_supp, hs₀_min⟩ := exists_minimal_colLt c.support hne_supp
  have hs₀_col : IsColStandard s₀.1 := (isSemistandard_iff.mp s₀.2).2
  have hcoord : (colTabloidBasis b μ).repr
      (Finsupp.linearCombination R (fun s : SSYT μ ι ↦ copolytabloid b s.1) c)
      ⟨s₀.1, hs₀_col⟩ = 0 := by rw [hc, map_zero, Finsupp.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, finsupp_sum_apply] at hcoord
  have hterm : ∀ s ∈ c.support,
      (colTabloidBasis b μ).repr (c s • copolytabloid b s.1) ⟨s₀.1, hs₀_col⟩ =
        if s = s₀ then c s else 0 := fun s hs ↦ by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hss₀ : s = s₀
    · subst hss₀
      simp only [↓reduceIte, colTabloidBasis_repr_copolytabloid_self, mul_one]
    · simp only [hss₀, ↓reduceIte,
        colTabloidBasis_repr_copolytabloid_eq_zero_of_not_colLt b s ⟨s₀.1, hs₀_col⟩
          (fun heq ↦ hss₀ (Subtype.ext heq.symm)) (hs₀_min s hs), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support s₀] at hcoord
  simp only [hs₀_supp, ↓reduceIte] at hcoord
  exact Finsupp.mem_support_iff.mp hs₀_supp hcoord

end Unitriangular

/-! ### Dual Garnir relations and double-coset interpretation -/

section DualGarnir

/-- The orbit set `𝒯 = { t · τ | τ ∈ S_{A ∪ B} }` of tableaux obtained by permuting boxes in
`A ∪ B`. -/
noncomputable def permOrbit {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) : Finset (Tableau μ ι) := by
  classical
  exact ((supportPermSubgroup (A ∪ B) : Set (Perm (Cell μ))).toFinset).image fun τ ↦ placeAct t τ

/-- Membership criterion for `permOrbit`. -/
@[simp] theorem mem_permOrbit {μ : YoungDiagram} {ι : Type*} {t u : Tableau μ ι}
    {A B : Finset (Cell μ)} :
    u ∈ permOrbit t A B ↔ ∃ τ ∈ supportPermSubgroup (A ∪ B), placeAct t τ = u := by
  classical
  simp only [permOrbit, Finset.mem_image, Set.mem_toFinset, SetLike.mem_coe]

/-- The dual Garnir index coefficient
`|rstab(u) : rstab(u) ∩ (S_{A ∪ B} × S_{[μ] \ (A ∪ B)})|` weighting each row symmetrisation. -/
noncomputable def dualGarnirCoeff {μ : YoungDiagram} {ι : Type*} (u : Tableau μ ι)
    (A B : Finset (Cell μ)) : ℕ :=
  (rstab u ⊓ prodSupportSubgroup (A ∪ B) (A ∪ B)ᶜ).relIndex (rstab u)

/-- Definitional equation for `dualGarnirCoeff`. -/
theorem dualGarnirCoeff_def {μ : YoungDiagram} {ι : Type*} (u : Tableau μ ι)
    (A B : Finset (Cell μ)) :
    dualGarnirCoeff u A B =
      (rstab u ⊓ prodSupportSubgroup (A ∪ B) (A ∪ B)ᶜ).relIndex (rstab u) := by rfl

private theorem prodSupportSubgroup_le_RPP {μ : YoungDiagram} {i i' : ℕ} (hi : i ≠ i')
    {A B : Finset (Cell μ)} (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i') :
    prodSupportSubgroup A B ≤ RPP μ := by
  rw [← rowPermsIn_union_eq_prodSupport hi hA hB, rowPermsIn_def]
  exact inf_le_left

private theorem rowEquiv_in_permOrbit_iff_exists_prodSupport {μ : YoungDiagram} {ι : Type*}
    {t u u' : Tableau μ ι} {i i' : ℕ} (hi : i ≠ i') {A B : Finset (Cell μ)}
    (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hu : u ∈ permOrbit t A B) (hu' : u' ∈ permOrbit t A B) :
    RowEquiv u u' ↔ ∃ σ ∈ prodSupportSubgroup A B, placeAct u σ = u' := by
  obtain ⟨τ, hτ, rfl⟩ := mem_permOrbit.mp hu
  obtain ⟨τ', hτ', rfl⟩ := mem_permOrbit.mp hu'
  refine ⟨fun hrow ↦ ?_, fun ⟨σ, hσ, hact⟩ ↦
    rowEquiv_iff_exists_RPP.mpr ⟨σ, prodSupportSubgroup_le_RPP hi hA hB hσ, hact⟩⟩
  have hcomp : ∀ b : Cell μ, b ∉ A ∪ B → placeAct t τ' b = placeAct t τ b := fun b hb ↦ by
    rw [placeAct_apply, placeAct_apply, mem_supportPermSubgroup.mp hτ' b hb,
      mem_supportPermSubgroup.mp hτ b hb]
  have hrow_in : ∀ k : ℕ,
      ((rowBoxes μ k ∩ (A ∪ B)).val.map (placeAct t τ)) =
        ((rowBoxes μ k ∩ (A ∪ B)).val.map (placeAct t τ')) := fun k ↦ by
    have hdisj : Disjoint (rowBoxes μ k ∩ (A ∪ B)) (rowBoxes μ k \ (A ∪ B)) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
    have hunion : (rowBoxes μ k ∩ (A ∪ B)) ∪ (rowBoxes μ k \ (A ∪ B)) = rowBoxes μ k := by
      ext b; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hsplit : ∀ w : Tableau μ ι,
        rowMultiset w k =
          ((rowBoxes μ k ∩ (A ∪ B)).val.map w) + ((rowBoxes μ k \ (A ∪ B)).val.map w) := fun w ↦ by
      rw [rowMultiset_def, ← Multiset.map_add, ← Finset.disjUnion_val _ _ hdisj,
        Finset.disjUnion_eq_union, hunion]
    have h1 := rowEquiv_iff.mp hrow k
    rw [hsplit, hsplit] at h1
    have hout : ((rowBoxes μ k \ (A ∪ B)).val.map (placeAct t τ)) =
        ((rowBoxes μ k \ (A ∪ B)).val.map (placeAct t τ')) := by
      refine Multiset.map_congr rfl fun b hb ↦ (hcomp b (Finset.mem_sdiff.mp hb).2).symm
    rw [hout] at h1
    exact add_right_cancel h1
  have hmult_A : A.val.map (placeAct t τ) = A.val.map (placeAct t τ') := by
    have hAB_row : rowBoxes μ i ∩ (A ∪ B) = A := by
      ext b; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, h⟩ ↦ h.elim id fun hbB ↦
          absurd ((mem_rowBoxes.mp hb).symm.trans (mem_rowBoxes.mp (hB hbB))) hi,
        fun hbA ↦ ⟨hA hbA, Or.inl hbA⟩⟩
    simpa only [hAB_row] using hrow_in i
  have hmult_B : B.val.map (placeAct t τ) = B.val.map (placeAct t τ') := by
    have hAB_row : rowBoxes μ i' ∩ (A ∪ B) = B := by
      ext b; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, h⟩ ↦ h.elim (fun hbA ↦
          absurd ((mem_rowBoxes.mp (hA hbA)).symm.trans (mem_rowBoxes.mp hb)) hi) id,
        fun hbB ↦ ⟨hB hbB, Or.inr hbB⟩⟩
    simpa only [hAB_row] using hrow_in i'
  have exists_perm_of_map_eq : ∀ (S : Finset (Cell μ)),
      S.val.map (placeAct t τ) = S.val.map (placeAct t τ') →
      ∃ ρ ∈ supportPermSubgroup S, ∀ b ∈ S, placeAct t τ (ρ b) = placeAct t τ' b := fun S hS ↦ by
    classical
    have hcard : ∀ x : ι,
        (S.filter fun b ↦ placeAct t τ b = x).card =
          (S.filter fun b ↦ placeAct t τ' b = x).card := fun x ↦ by
      have hc : ∀ w : Tableau μ ι,
          (S.filter fun b ↦ w b = x).card = Multiset.count x (S.val.map w) := fun w ↦ by
        rw [← Finset.card_val, Finset.filter_val, Multiset.count_map]
        congr 1; ext b; simp [eq_comm]
      rw [hc, hc, hS]
    let f : ∀ x : ι, { b // b ∈ S ∧ placeAct t τ' b = x } ≃
        { b // b ∈ S ∧ placeAct t τ b = x } := fun x ↦
      (Fintype.card_eq.mp (by
        have h1 : Fintype.card { b // b ∈ S ∧ placeAct t τ' b = x } =
            (S.filter fun b ↦ placeAct t τ' b = x).card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun b ↦ by simp)
        have h2 : Fintype.card { b // b ∈ S ∧ placeAct t τ b = x } =
            (S.filter fun b ↦ placeAct t τ b = x).card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun b ↦ by simp)
        rw [h1, h2, hcard x])).some
    let e : S ≃ S :=
      { toFun := fun b ↦ ⟨(f (placeAct t τ' b.1) ⟨b.1, b.2, rfl⟩).1,
          (f (placeAct t τ' b.1) ⟨b.1, b.2, rfl⟩).2.1⟩
        invFun := fun b ↦ ⟨((f (placeAct t τ b.1)).symm ⟨b.1, b.2, rfl⟩).1,
          ((f (placeAct t τ b.1)).symm ⟨b.1, b.2, rfl⟩).2.1⟩
        left_inv := fun b ↦ Subtype.ext <|
          fiber_equiv_left_inv f (f (placeAct t τ' b.1) ⟨b.1, b.2, rfl⟩).2.2 ⟨b.1, b.2, rfl⟩ _
        right_inv := fun b ↦ Subtype.ext <|
          fiber_equiv_right_inv f ((f (placeAct t τ b.1)).symm ⟨b.1, b.2, rfl⟩).2.2
            ⟨b.1, b.2, rfl⟩ _ }
    refine ⟨Equiv.Perm.ofSubtype e, ?_, fun b hb ↦ ?_⟩
    · rw [mem_supportPermSubgroup]; intro b hb
      exact Equiv.Perm.ofSubtype_apply_of_not_mem e hb
    · rw [Equiv.Perm.ofSubtype_apply_of_mem e hb]
      exact (f (placeAct t τ' b) ⟨b, hb, rfl⟩).2.2
  obtain ⟨ρA, hρA_mem, hρA⟩ := exists_perm_of_map_eq A hmult_A
  obtain ⟨ρB, hρB_mem, hρB⟩ := exists_perm_of_map_eq B hmult_B
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun b hbA hbB ↦
      hi ((mem_rowBoxes.mp (hA hbA)).symm.trans (mem_rowBoxes.mp (hB hbB)))
  refine ⟨ρA * ρB, (mem_prodSupportSubgroup_iff_exists hAB).mpr ⟨ρA, hρA_mem, ρB, hρB_mem, rfl⟩,
    funext fun b ↦ ?_⟩
  rw [placeAct_apply, Perm.coe_mul, Function.comp_apply]
  by_cases hbA : b ∈ A
  · rw [mem_supportPermSubgroup.mp hρB_mem b (Finset.disjoint_left.mp hAB hbA)]; exact hρA b hbA
  · by_cases hbB : b ∈ B
    · rw [mem_supportPermSubgroup.mp hρA_mem (ρB b)
        (Finset.disjoint_right.mp hAB (supportPermSubgroup_apply_mem hρB_mem hbB))]
      exact hρB b hbB
    · rw [mem_supportPermSubgroup.mp hρB_mem b hbB, mem_supportPermSubgroup.mp hρA_mem b hbA]
      exact (hcomp b (by simp [hbA, hbB])).symm

/-- Dual Garnir index coefficients are equal on row-equivalent tableaux within the orbit
`permOrbit t A B`. -/
theorem dualGarnirCoeff_eq_of_rowEquiv_mem_permOrbit {μ : YoungDiagram} {ι : Type*}
    {t u u' : Tableau μ ι} {i i' : ℕ} (hi : i < i') {A B : Finset (Cell μ)}
    (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hu : u ∈ permOrbit t A B) (hu' : u' ∈ permOrbit t A B) (hrow : RowEquiv u u') :
    dualGarnirCoeff u A B = dualGarnirCoeff u' A B := by
  obtain ⟨σ, hσ_prod, rfl⟩ :=
    (rowEquiv_in_permOrbit_iff_exists_prodSupport (ne_of_lt hi) hA hB hu hu').mp hrow
  have hσ_rpp : σ ∈ RPP μ := prodSupportSubgroup_le_RPP (ne_of_lt hi) hA hB hσ_prod
  have hσ_AB : σ ∈ prodSupportSubgroup (A ∪ B) (A ∪ B)ᶜ := by
    rw [prodSupportSubgroup_def]
    exact (le_sup_left : supportPermSubgroup (A ∪ B) ≤ _) (prodSupportSubgroup_le_union A B hσ_prod)
  let φ : Perm (Cell μ) →* Perm (Cell μ) := (MulAut.conj σ⁻¹).toMonoidHom
  have hφ_inj : Function.Injective φ := (MulAut.conj σ⁻¹).injective
  have hmap_rstab : (rstab u).map φ = rstab (placeAct u σ) := by
    ext τ
    rw [Subgroup.mem_map, mem_rstab_iff, mem_stabTableau_placeAct]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ' := mem_rstab_iff.mp hρ
      refine ⟨by simpa [φ, mul_assoc] using hρ'.1, ?_⟩
      exact (RPP μ).mul_mem ((RPP μ).mul_mem ((RPP μ).inv_mem hσ_rpp) hρ'.2) hσ_rpp
    · refine ⟨σ * τ * σ⁻¹, mem_rstab_iff.mpr ⟨h1,
        (RPP μ).mul_mem ((RPP μ).mul_mem hσ_rpp h2) ((RPP μ).inv_mem hσ_rpp)⟩,
        by simp [φ, mul_assoc]⟩
  have hmap_prod : (prodSupportSubgroup (A ∪ B) (A ∪ B)ᶜ).map φ =
      prodSupportSubgroup (A ∪ B) (A ∪ B)ᶜ := by
    ext τ
    rw [Subgroup.mem_map]
    refine ⟨?_, fun hτ ↦ ⟨σ * τ * σ⁻¹,
      (prodSupportSubgroup _ _).mul_mem ((prodSupportSubgroup _ _).mul_mem hσ_AB hτ)
        ((prodSupportSubgroup _ _).inv_mem hσ_AB), by simp [φ, mul_assoc]⟩⟩
    rintro ⟨ρ, hρ, rfl⟩
    exact (prodSupportSubgroup _ _).mul_mem
      ((prodSupportSubgroup _ _).mul_mem ((prodSupportSubgroup _ _).inv_mem hσ_AB) hρ) hσ_AB
  rw [dualGarnirCoeff_def, dualGarnirCoeff_def,
    ← Subgroup.relIndex_map_map_of_injective _ _ hφ_inj, Subgroup.map_inf _ _ φ hφ_inj,
    hmap_rstab, hmap_prod]

/-- Predicate asserting that `U` is a complete set of `RowEquiv`-representatives for
`permOrbit t A B`. -/
def IsRowEquivRepSet {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) (U : Finset (Tableau μ ι)) : Prop :=
  U ⊆ permOrbit t A B ∧ ∀ u ∈ permOrbit t A B, ∃! v ∈ U, RowEquiv u v

/-- Definitional unfolding of `IsRowEquivRepSet`. -/
theorem isRowEquivRepSet_def {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) (U : Finset (Tableau μ ι)) :
    IsRowEquivRepSet t A B U ↔
      U ⊆ permOrbit t A B ∧ ∀ u ∈ permOrbit t A B, ∃! v ∈ U, RowEquiv u v := Iff.rfl

/-- Every orbit `permOrbit t A B` admits a finite set of `RowEquiv`-representatives. -/
theorem exists_isRowEquivRepSet {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) : ∃ U : Finset (Tableau μ ι), IsRowEquivRepSet t A B U := by
  classical
  let s : Setoid (Tableau μ ι) :=
    ⟨RowEquiv, ⟨rowEquiv_refl, fun h ↦ rowEquiv_symm h, fun h₁ h₂ ↦ rowEquiv_trans h₁ h₂⟩⟩
  let q : Tableau μ ι → Quotient s := Quotient.mk s
  let Q : Finset (Quotient s) := (permOrbit t A B).image q
  have hex : ∀ c ∈ Q, ∃ u ∈ permOrbit t A B, q u = c := fun c hc ↦ Finset.mem_image.mp hc
  let pick : Quotient s → Tableau μ ι := fun c ↦
    if hc : c ∈ Q then (hex c hc).choose else t
  have hpick_mem : ∀ c (hc : c ∈ Q), pick c ∈ permOrbit t A B := fun c hc ↦ by
    simp only [pick, hc, ↓reduceDIte]; exact (hex c hc).choose_spec.1
  have hpick_q : ∀ c (hc : c ∈ Q), q (pick c) = c := fun c hc ↦ by
    simp only [pick, hc, ↓reduceDIte]; exact (hex c hc).choose_spec.2
  refine ⟨Q.image pick, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    exact hpick_mem c hc
  · intro u hu
    have hqu : q u ∈ Q := Finset.mem_image_of_mem q hu
    refine ⟨pick (q u), ⟨Finset.mem_image_of_mem pick hqu,
      Quotient.exact (hpick_q (q u) hqu).symm⟩, fun v ⟨hv_img, hrow⟩ ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv_img
    have hce : c = q u := (hpick_q c hc).symm.trans (Quotient.sound (rowEquiv_symm hrow))
    rw [hce]

/-- The dual Garnir relation `R^⊥_{(t, A, B)} ∈ LowerSymPowerSpace R μ V`. -/
noncomputable def dualGarnirRel {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) : LowerSymPowerSpace R μ V :=
  ∑ u ∈ (exists_isRowEquivRepSet t A B).choose, (dualGarnirCoeff u A B : R) • rsym b u

/-- Definitional equation for `dualGarnirRel`. -/
theorem dualGarnirRel_def {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) :
    dualGarnirRel b t A B =
      ∑ u ∈ (exists_isRowEquivRepSet t A B).choose, (dualGarnirCoeff u A B : R) • rsym b u := by
  rfl

/-- Independence of the dual Garnir relation from the choice of `RowEquiv`-representatives in
`permOrbit t A B`. -/
theorem dualGarnirRel_eq_sum_of_isRowEquivRepSet {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i i' : ℕ} {A B : Finset (Cell μ)}
    (hi : i < i') (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    {U : Finset (Tableau μ ι)} (hU : IsRowEquivRepSet t A B U) :
    dualGarnirRel b t A B = ∑ u ∈ U, (dualGarnirCoeff u A B : R) • rsym b u := by
  classical
  let U₀ := (exists_isRowEquivRepSet t A B).choose
  have hU₀ : IsRowEquivRepSet t A B U₀ := (exists_isRowEquivRepSet t A B).choose_spec
  let fwd : Tableau μ ι → Tableau μ ι :=
    fun u ↦ if hu : u ∈ permOrbit t A B then (hU.2 u hu).choose else u
  let bwd : Tableau μ ι → Tableau μ ι :=
    fun v ↦ if hv : v ∈ permOrbit t A B then (hU₀.2 v hv).choose else v
  have hfwd_eq : ∀ {u}, (hu : u ∈ permOrbit t A B) → fwd u = (hU.2 u hu).choose :=
    fun hu ↦ by simp only [fwd, hu, ↓reduceDIte]
  have hbwd_eq : ∀ {v}, (hv : v ∈ permOrbit t A B) → bwd v = (hU₀.2 v hv).choose :=
    fun hv ↦ by simp only [bwd, hv, ↓reduceDIte]
  rw [dualGarnirRel_def]
  refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [hfwd_eq (hU₀.1 hu)]
    exact (hU.2 u (hU₀.1 hu)).choose_spec.1.1
  · intro v hv
    rw [hbwd_eq (hU.1 hv)]
    exact (hU₀.2 v (hU.1 hv)).choose_spec.1.1
  · intro u hu
    have hu_orb : u ∈ permOrbit t A B := hU₀.1 hu
    have hv_spec : fwd u ∈ U ∧ RowEquiv u (fwd u) := hfwd_eq hu_orb ▸ (hU.2 u hu_orb).choose_spec.1
    have hv_orb : fwd u ∈ permOrbit t A B := hU.1 hv_spec.1
    rw [hbwd_eq hv_orb]
    exact (hU₀.2 (fwd u) hv_orb).unique (hU₀.2 (fwd u) hv_orb).choose_spec.1
      ⟨hu, rowEquiv_symm hv_spec.2⟩
  · intro v hv
    have hv_orb : v ∈ permOrbit t A B := hU.1 hv
    have hu_spec : bwd v ∈ U₀ ∧ RowEquiv v (bwd v) :=
      hbwd_eq hv_orb ▸ (hU₀.2 v hv_orb).choose_spec.1
    have hu_orb : bwd v ∈ permOrbit t A B := hU₀.1 hu_spec.1
    rw [hfwd_eq hu_orb]
    exact (hU.2 (bwd v) hu_orb).unique (hU.2 (bwd v) hu_orb).choose_spec.1
      ⟨hv, rowEquiv_symm hu_spec.2⟩
  · intro u hu
    have hu_orb : u ∈ permOrbit t A B := hU₀.1 hu
    have hv_spec : fwd u ∈ U ∧ RowEquiv u (fwd u) := hfwd_eq hu_orb ▸ (hU.2 u hu_orb).choose_spec.1
    rw [dualGarnirCoeff_eq_of_rowEquiv_mem_permOrbit hi hA hB hu_orb (hU.1 hv_spec.1) hv_spec.2,
      rsym_eq_of_rowEquiv b hv_spec.2]

/-- The `R`-submodule of `LowerSymPowerSpace R μ V` spanned by all dual Garnir relations. -/
noncomputable def dualGarnirSubmodule {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    Submodule R (LowerSymPowerSpace R μ V) :=
  Submodule.span R { x | ∃ (t : Tableau μ ι) (i i' : ℕ) (A B : Finset (Cell μ)),
    i < i' ∧ i' < μ.colLen 0 ∧ A ⊆ rowBoxes μ i ∧ B ⊆ rowBoxes μ i' ∧
    μ.rowLen i < A.card + B.card ∧ x = dualGarnirRel b t A B }

/-- Definitional equation for `dualGarnirSubmodule`. -/
theorem dualGarnirSubmodule_def {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualGarnirSubmodule b μ =
      Submodule.span R { x | ∃ (t : Tableau μ ι) (i i' : ℕ) (A B : Finset (Cell μ)),
        i < i' ∧ i' < μ.colLen 0 ∧ A ⊆ rowBoxes μ i ∧ B ⊆ rowBoxes μ i' ∧
        μ.rowLen i < A.card + B.card ∧ x = dualGarnirRel b t A B } := by rfl

/-- Every dual Garnir relation with valid parameters lies in `dualGarnirSubmodule b μ`. -/
theorem dualGarnirRel_mem_dualGarnirSubmodule {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i i' : ℕ} (hii' : i < i') (hi' : i' < μ.colLen 0)
    {A B : Finset (Cell μ)} (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hcard : μ.rowLen i < A.card + B.card) :
    dualGarnirRel b t A B ∈ dualGarnirSubmodule b μ :=
  Submodule.subset_span ⟨t, i, i', A, B, hii', hi', hA, hB, hcard, rfl⟩

/-- Double-coset expression for a dual Garnir relation. -/
theorem dualGarnirRel_eq_sum_doubleCoset {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    {i i' : ℕ} {A B : Finset (Cell μ)}
    (hi : i < i') (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    {S : Finset (Perm (Cell μ))}
    (hS : IsDoubleTransversalIn
      (stabTableau t ⊓ supportPermSubgroup (A ∪ B))
      (prodSupportSubgroup A B)
      (supportPermSubgroup (A ∪ B)) (S : Set _)) :
    dualGarnirRel b t A B =
      ∑ τ ∈ S, (dualGarnirCoeff (placeAct t τ) A B : R) • rsym b (placeAct t τ) := by
  classical
  have hprod_le : prodSupportSubgroup A B ≤ supportPermSubgroup (A ∪ B) :=
    prodSupportSubgroup_le_union A B
  let U : Finset (Tableau μ ι) := S.image (fun τ ↦ placeAct t τ)
  have hinj : Set.InjOn (fun τ ↦ placeAct t τ) (S : Set _) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hact
    dsimp only at hact
    have hτ₁_supp : τ₁ ∈ supportPermSubgroup (A ∪ B) := hS.subset hτ₁
    have hτ₂_supp : τ₂ ∈ supportPermSubgroup (A ∪ B) := hS.subset hτ₂
    have hstab : τ₁ * τ₂⁻¹ ∈ stabTableau t ⊓ supportPermSubgroup (A ∪ B) := by
      refine Subgroup.mem_inf.mpr ⟨mem_stabTableau.mpr ?_,
        (supportPermSubgroup _).mul_mem hτ₁_supp ((supportPermSubgroup _).inv_mem hτ₂_supp)⟩
      rw [← placeAct_mul, hact, placeAct_mul, mul_inv_cancel, placeAct_one]
    have h1 : τ₁ ∈ (S : Set _) ∧
        ∃ a ∈ stabTableau t ⊓ supportPermSubgroup (A ∪ B),
        ∃ c ∈ prodSupportSubgroup A B, τ₁ = a * τ₁ * c :=
      ⟨hτ₁, 1, (stabTableau t ⊓ supportPermSubgroup (A ∪ B)).one_mem,
        1, (prodSupportSubgroup A B).one_mem, by simp⟩
    have h2 : τ₂ ∈ (S : Set _) ∧
        ∃ a ∈ stabTableau t ⊓ supportPermSubgroup (A ∪ B),
        ∃ c ∈ prodSupportSubgroup A B, τ₁ = a * τ₂ * c :=
      ⟨hτ₂, τ₁ * τ₂⁻¹, hstab, 1, (prodSupportSubgroup A B).one_mem, by simp [mul_assoc]⟩
    exact (hS.existsUnique hτ₁_supp).unique h1 h2
  have hU : IsRowEquivRepSet t A B U := by
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu
      exact mem_permOrbit.mpr ⟨τ, hS.subset (Finset.mem_coe.mpr hτ), rfl⟩
    · intro u hu
      obtain ⟨ρ, hρ, rfl⟩ := mem_permOrbit.mp hu
      obtain ⟨τ, ⟨hτ_S, a, ha, c, hc, hρ_eq⟩, huniq⟩ := hS.existsUnique hρ
      have hact_eq : placeAct t ρ = placeAct (placeAct t τ) c := by
        rw [hρ_eq, ← placeAct_mul, ← placeAct_mul, mem_stabTableau.mp (Subgroup.mem_inf.mp ha).1]
      refine ⟨placeAct t τ, ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hτ_S),
        rowEquiv_symm (rowEquiv_iff_exists_RPP.mpr
          ⟨c, prodSupportSubgroup_le_RPP (ne_of_lt hi) hA hB hc, hact_eq.symm⟩)⟩, ?_⟩
      rintro v ⟨hv_U, hrow⟩
      obtain ⟨τ', hτ'_S, rfl⟩ := Finset.mem_image.mp hv_U
      have hv_orb : placeAct t τ' ∈ permOrbit t A B :=
        mem_permOrbit.mpr ⟨τ', hS.subset (Finset.mem_coe.mpr hτ'_S), rfl⟩
      obtain ⟨σ, hσ_prod, hσ_eq⟩ :=
        (rowEquiv_in_permOrbit_iff_exists_prodSupport (ne_of_lt hi) hA hB hu hv_orb).mp hrow
      have hτ'_supp : τ' ∈ supportPermSubgroup (A ∪ B) := hS.subset (Finset.mem_coe.mpr hτ'_S)
      have ha' : ρ * σ * τ'⁻¹ ∈ stabTableau t ⊓ supportPermSubgroup (A ∪ B) := by
        refine Subgroup.mem_inf.mpr ⟨mem_stabTableau.mpr ?_,
          (supportPermSubgroup _).mul_mem
            ((supportPermSubgroup _).mul_mem hρ (hprod_le hσ_prod))
            ((supportPermSubgroup _).inv_mem hτ'_supp)⟩
        rw [← placeAct_mul, ← placeAct_mul, hσ_eq, placeAct_mul, mul_inv_cancel, placeAct_one]
      have hτ'_eq : τ' = τ := huniq τ' ⟨Finset.mem_coe.mpr hτ'_S, ρ * σ * τ'⁻¹, ha', σ⁻¹,
        (prodSupportSubgroup A B).inv_mem hσ_prod, by simp [mul_assoc]⟩
      rw [hτ'_eq]
  rw [dualGarnirRel_eq_sum_of_isRowEquivRepSet b t hi hA hB hU, Finset.sum_image hinj]

end DualGarnir

/-! ### Dual snake relations -/

section DualSnake

/-- The upper-row box set `A = {(i, r) ∈ μ | j ≤ r}` for a dual snake relation. -/
def snakeA (μ : YoungDiagram) (i j : ℕ) : Finset (Cell μ) :=
  (rowBoxes μ i).filter fun b ↦ j ≤ b.1.2

/-- The lower-row box set `B = {(i + 1, r) ∈ μ | r ≤ j'}` for a dual snake relation. -/
def snakeB (μ : YoungDiagram) (i j' : ℕ) : Finset (Cell μ) :=
  (rowBoxes μ (i + 1)).filter fun b ↦ b.1.2 ≤ j'

/-- Membership criterion for `snakeA`. -/
@[simp] theorem mem_snakeA {μ : YoungDiagram} {i j : ℕ} {b : Cell μ} :
    b ∈ snakeA μ i j ↔ b.1.1 = i ∧ j ≤ b.1.2 := by
  simp [snakeA]

/-- Membership criterion for `snakeB`. -/
@[simp] theorem mem_snakeB {μ : YoungDiagram} {i j' : ℕ} {b : Cell μ} :
    b ∈ snakeB μ i j' ↔ b.1.1 = i + 1 ∧ b.1.2 ≤ j' := by
  simp [snakeB]

/-- `snakeA μ i j` is a subset of `rowBoxes μ i`. -/
theorem snakeA_subset_rowBoxes (μ : YoungDiagram) (i j : ℕ) : snakeA μ i j ⊆ rowBoxes μ i :=
  Finset.filter_subset _ _

/-- `snakeB μ i j'` is a subset of `rowBoxes μ (i + 1)`. -/
theorem snakeB_subset_rowBoxes (μ : YoungDiagram) (i j' : ℕ) :
    snakeB μ i j' ⊆ rowBoxes μ (i + 1) :=
  Finset.filter_subset _ _

/-- Cardinality of `snakeA μ i j`. -/
theorem snakeA_card (μ : YoungDiagram) (i j : ℕ) : (snakeA μ i j).card = μ.rowLen i - j := by
  have hbij : (snakeA μ i j).card = (Finset.Ico j (μ.rowLen i)).card := by
    refine Finset.card_bij (fun b _ ↦ b.1.2) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun r hr ↦ ?_)
    · obtain ⟨hrow, hle⟩ := mem_snakeA.mp hb
      exact Finset.mem_Ico.mpr ⟨hle, μ.mem_iff_lt_rowLen.mp (hrow ▸ b.2)⟩
    · exact Subtype.ext (Prod.ext ((mem_snakeA.mp hb₁).1.trans (mem_snakeA.mp hb₂).1.symm) h)
    · obtain ⟨hle, hlt⟩ := Finset.mem_Ico.mp hr
      exact ⟨⟨(i, r), μ.mem_iff_lt_rowLen.mpr hlt⟩, mem_snakeA.mpr ⟨rfl, hle⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Cardinality of `snakeB μ i j'` when `j' < μ.rowLen (i + 1)`. -/
theorem snakeB_card (μ : YoungDiagram) {i j' : ℕ} (hj' : j' < μ.rowLen (i + 1)) :
    (snakeB μ i j').card = j' + 1 := by
  have hbij : (snakeB μ i j').card = (Finset.range (j' + 1)).card := by
    refine Finset.card_bij (fun b _ ↦ b.1.2) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun r hr ↦ ?_)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_snakeB.mp hb).2)
    · exact Subtype.ext (Prod.ext ((mem_snakeB.mp hb₁).1.trans (mem_snakeB.mp hb₂).1.symm) h)
    · have hr' : r ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ⟨⟨(i + 1, r), μ.mem_iff_lt_rowLen.mpr (lt_of_le_of_lt hr' hj')⟩,
        mem_snakeB.mpr ⟨rfl, hr'⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- For `j ≤ j'` and `j' < μ.rowLen (i + 1)`, the snake box sets satisfy
`μ.rowLen i < |snakeA μ i j| + |snakeB μ i j'|`. -/
theorem snake_card_gt_rowLen (μ : YoungDiagram) {i j j' : ℕ}
    (hjj' : j ≤ j') (hj' : j' < μ.rowLen (i + 1)) :
    μ.rowLen i < (snakeA μ i j).card + (snakeB μ i j').card := by
  rw [snakeA_card, snakeB_card μ hj']
  have hle : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  omega

/-- The dual snake relation labelled by `(t, i, (j, j'))`. -/
noncomputable def dualSnakeRel {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (i j j' : ℕ) : LowerSymPowerSpace R μ V :=
  dualGarnirRel b t (snakeA μ i j) (snakeB μ i j')

/-- Definitional equation for `dualSnakeRel`. -/
theorem dualSnakeRel_def {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (i j j' : ℕ) :
    dualSnakeRel b t i j j' = dualGarnirRel b t (snakeA μ i j) (snakeB μ i j') := by rfl

/-- Every valid dual snake relation lies in `dualGarnirSubmodule b μ`. -/
theorem dualSnakeRel_mem_dualGarnirSubmodule {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i j j' : ℕ} (hi : i + 1 < μ.colLen 0)
    (hjj' : j ≤ j') (hj' : j' < μ.rowLen (i + 1)) :
    dualSnakeRel b t i j j' ∈ dualGarnirSubmodule b μ :=
  dualGarnirRel_mem_dualGarnirSubmodule b t (Nat.lt_succ_self i) hi
    (snakeA_subset_rowBoxes μ i j) (snakeB_subset_rowBoxes μ i j')
    (snake_card_gt_rowLen μ hjj' hj')

/-- The `R`-submodule of `LowerSymPowerSpace R μ V` spanned by all dual snake relations. -/
noncomputable def dualSnakeSubmodule {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    Submodule R (LowerSymPowerSpace R μ V) :=
  Submodule.span R { x | ∃ (t : Tableau μ ι) (i j j' : ℕ),
    i + 1 < μ.colLen 0 ∧ j ≤ j' ∧ j' < μ.rowLen (i + 1) ∧ x = dualSnakeRel b t i j j' }

/-- Definitional equation for `dualSnakeSubmodule`. -/
theorem dualSnakeSubmodule_def {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ =
      Submodule.span R { x | ∃ (t : Tableau μ ι) (i j j' : ℕ),
        i + 1 < μ.colLen 0 ∧ j ≤ j' ∧ j' < μ.rowLen (i + 1) ∧ x = dualSnakeRel b t i j j' } := by
  rfl

/-- Every dual snake relation is a dual Garnir relation, so
`dualSnakeSubmodule ≤ dualGarnirSubmodule`. -/
theorem dualSnakeSubmodule_le_dualGarnirSubmodule {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ ≤ dualGarnirSubmodule b μ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, i, j, j', hi, hjj', hj', rfl⟩
  exact dualSnakeRel_mem_dualGarnirSubmodule b t hi hjj' hj'

end DualSnake

end Papers.arxiv_2508_14788
