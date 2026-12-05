module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Cao, "Modules determined by their
   Newton polytopes", arXiv:2501.07310, https://arxiv.org/abs/2501.07310, DOI:
   https://doi.org/10.1016/j.jpaa.2026.108310. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07310.Defs
public import Papers.arxiv_2501_07310.Examples
public import Papers.arxiv_2501_07310.ErrataAlgebra
public import Papers.arxiv_2501_07310.ErrataCounterexample
public import PaperLib.RepresentationTheory.TauTilting.Stability

/-!
# Modules Determined by Their Newton Polytopes — Main Theorems

This module formalizes the main theorems of Peigen Cao, *"Modules determined by their Newton
polytopes"* (`arXiv:2501.07310`, Section 1 and Section 3), inside
`namespace Papers.arxiv_2501_07310`, for finitely generated right modules `ModuleCat.{u} Aᵐᵒᵖ`
over a finite-dimensional basic $K$-algebra $A$ over an arbitrary field $K$:

* **Theorem 1.6 / Theorem 3.2 (i)** (`weightedSemistableTorsionClass_iff_of_newtonPolytope_eq`,
  `semistableTorsionClass_iff_of_newtonPolytope_eq`, `facClass_iff_of_newtonPolytope_eq`):
  if $U, V \in \mathrm{mod}\, A$ have the same Newton polytope $\mathcal{N}(U) = \mathcal{N}(V)$,
  then $U$ and $V$ belong to the same weighted and unweighted semistable torsion classes
  $\overline{\mathcal{T}}_{\delta, w}$ and $\overline{\mathcal{T}}_\delta$, and to
  $\mathrm{Fac}\, M$ for every $\tau$-tilting pair $(M, P)$ over an arbitrary field $K$.
* **Theorem 1.6 / Theorem 3.2 (ii)** (`torsionClosure_eq_of_newtonPolytope_eq`):
  if $U$ and $V$ are left finite with $\mathcal{N}(U) = \mathcal{N}(V)$, then
  $\langle U \rangle_{\mathrm{tors}} = \langle V \rangle_{\mathrm{tors}}$.
* **Theorem 1.6 / Theorem 3.2 (iii)**
  (`nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq`):
  if $U$ and $V$ are left finite bricks with $\mathcal{N}(U) = \mathcal{N}(V)$, then $U \cong V$.
* **Theorem 1.6 / Theorem 3.2 (iv)**
  (`nonempty_iso_of_indec_isTauRigid_of_newtonPolytope_eq`):
  if $U$ and $V$ are indecomposable $\tau$-rigid modules with $\mathcal{N}(U) = \mathcal{N}(V)$,
  then $U \cong V$.
* **Theorem 1.6 / Theorem 3.2 (v)** (`isTauRigid_biprod_of_newtonPolytope_eq`):
  if $U$ and $V$ are $\tau$-rigid modules with $\mathcal{N}(U) = \mathcal{N}(V)$, then
  $U \oplus V$ is $\tau$-rigid.
* **Corollary 1.7 / Corollary 3.3**
  (`nonempty_iso_of_isTauTiltingFinite_of_isBrick_of_newtonPolytope_eq`):
  if $A$ is $\tau$-tilting finite, then bricks in $\mathrm{mod}\, A$ are uniquely determined up to
  isomorphism by their Newton polytopes.
* **Intended-domain witness** (`preprojA2_joint_intended_domain_witness`): joint non-vacuity on
  the preprojective algebra $\Pi_{\mathbb{Q}}(A_2)$.

All theorems below hold for any finite-dimensional $K$-algebra $A$ (and in particular for any
finite-dimensional basic $K$-algebra $A$, as stated in the paper).

## Main declarations

* `Papers.arxiv_2501_07310.weightedSemistableTorsionClass_iff_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.semistableTorsionClass_iff_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.facClass_iff_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.torsionClosure_eq_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.nonempty_iso_of_indec_isTauRigid_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.isTauRigid_biprod_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.newtonPolytope_determination_main`
* `Papers.arxiv_2501_07310.nonempty_iso_of_isTauTiltingFinite_of_isBrick_of_newtonPolytope_eq`
* `Papers.arxiv_2501_07310.preprojA2_joint_intended_domain_witness`

## Source correspondence

* `main.tex`:
  - Theorem 1.6 / Theorem 3.2:
    `weightedSemistableTorsionClass_iff_of_newtonPolytope_eq`,
    `semistableTorsionClass_iff_of_newtonPolytope_eq`,
    `facClass_iff_of_newtonPolytope_eq`,
    `torsionClosure_eq_of_newtonPolytope_eq`,
    `nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq`,
    `nonempty_iso_of_indec_isTauRigid_of_newtonPolytope_eq`,
    `isTauRigid_biprod_of_newtonPolytope_eq`,
    `newtonPolytope_determination_main`.
  - Corollary 1.7 / Corollary 3.3:
    `nonempty_iso_of_isTauTiltingFinite_of_isBrick_of_newtonPolytope_eq`.

## Formalization Notes

* Lemma 3.1 (ii) (`\label{lem:delta}`(ii)) and the deduction of the `Fac M` clause in
  Theorem 3.2 (i) state $\mathrm{Fac}\, M = \overline{\mathcal{T}}_{\delta_{(M,P)}}$ over an
  arbitrary field $K$ without simple endomorphism weights $d_i = \dim_K \mathrm{End}_A(S_i)$; see
  `README.md#formalization-notes` and `Papers/arxiv_2501_07310/ErrataCounterexample.lean`.
  `facClass_iff_of_newtonPolytope_eq` below proves the `Fac M` conclusion of Theorem 3.2 (i)
  unconditionally over an arbitrary field $K$ using Asai's weighted semistability identity.
-/

@[expose] public section

namespace Papers.arxiv_2501_07310

open CategoryTheory CategoryTheory.Limits ModuleCat PaperLib.ModuleCat TauCeti
open scoped ModuleCat ZeroObject

universe u

section MainTheorems

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A]

omit [FiniteDimensional K A] in
private lemma newtonPolytope_eq_of_exhaustive {n m : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    (S' : Fin m → ModuleCat.{u} Aᵐᵒᵖ) (hS'simp : ∀ j, IsSimpleModule Aᵐᵒᵖ (S' j))
    {U V : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    newtonPolytope S' U = newtonPolytope S' V := by
  classical
  choose g hg using fun j ↦ hSexh (S' j) (hS'simp j)
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ v (g j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_dim : ∀ (X : ModuleCat.{u} Aᵐᵒᵖ) [IsNoetherian Aᵐᵒᵖ X] [IsArtinian Aᵐᵒᵖ X],
      L (dimVectorReal Sfam X) = dimVectorReal S' X := fun X _ _ ↦ by
    ext j
    change dimVectorReal Sfam X (g j) = dimVectorReal S' X j
    rw [dimVectorReal_apply, dimVectorReal_apply, dimVector_apply, dimVector_apply]
    exact congrArg Nat.cast
      (TauCeti.jordanHolderMultiplicity_congr (hg j).some.symm.toLinearEquiv)
  have hL_img : ∀ W : ModuleCat.{u} Aᵐᵒᵖ,
      L '' quotientDimVectors Sfam W = quotientDimVectors S' W := fun W ↦ by
    ext v
    simp only [Set.mem_image, mem_quotientDimVectors_iff]
    constructor
    · rintro ⟨w, ⟨X, p, hp, hXn, hXa, rfl⟩, rfl⟩
      exact ⟨X, p, hp, hXn, hXa, hL_dim X⟩
    · rintro ⟨X, p, hp, hXn, hXa, rfl⟩
      exact ⟨dimVectorReal Sfam X, ⟨X, p, hp, hXn, hXa, rfl⟩, hL_dim X⟩
  have hL_poly : ∀ W : ModuleCat.{u} Aᵐᵒᵖ, L '' newtonPolytope Sfam W = newtonPolytope S' W :=
    fun W ↦ by
      rw [newtonPolytope_def, newtonPolytope_def, LinearMap.image_convexHull, hL_img W]
  rw [← hL_poly U, ← hL_poly V, hN]

/-! ### 1. Theorem 3.2 (i): Semistable Torsion Classes and `Fac M` Membership -/

omit [FiniteDimensional K A] in
/-- **Theorem 3.2 (i) — Weighted Semistable Form** (`\label{thm:main}`(i)):
if `U, V : ModuleCat.{u} Aᵐᵒᵖ` have the same Newton polytope relative to `Sfam`, then
`U ∈ weightedSemistableTorsionClass K Sfam δ w` if and only if
`V ∈ weightedSemistableTorsionClass K Sfam δ w`. -/
theorem weightedSemistableTorsionClass_iff_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ) (δ w : Fin n → ℝ)
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    weightedSemistableTorsionClass K Sfam δ w U ↔
      weightedSemistableTorsionClass K Sfam δ w V := by
  rw [weightedSemistableTorsionClass_iff, weightedSemistableTorsionClass_iff]
  have htr := forall_weighted_pairing_nonneg_iff_of_newtonPolytope_eq δ w Sfam hN
  refine ⟨fun ⟨_, hU⟩ ↦ ⟨inferInstance, fun Y q _ _ ↦ ?_⟩,
    fun ⟨_, hV⟩ ↦ ⟨inferInstance, fun X p _ _ ↦ ?_⟩⟩
  · let : IsNoetherian Aᵐᵒᵖ Y := isNoetherian_of_tower K inferInstance
    let : IsArtinian Aᵐᵒᵖ Y := isArtinian_of_tower K inferInstance
    exact (htr.mp fun X p _ _ _ ↦ by
      have : FiniteDimensional K X :=
        LinearMap.finiteDimensional_of_surjective (p.hom.restrictScalars K)
          (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective p).mp inferInstance))
      exact hU X p) Y q
  · let : IsNoetherian Aᵐᵒᵖ X := isNoetherian_of_tower K inferInstance
    let : IsArtinian Aᵐᵒᵖ X := isArtinian_of_tower K inferInstance
    exact (htr.mpr fun Y q _ _ _ ↦ by
      have : FiniteDimensional K Y :=
        LinearMap.finiteDimensional_of_surjective (q.hom.restrictScalars K)
          (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective q).mp inferInstance))
      exact hV Y q) X p

omit [FiniteDimensional K A] in
/-- **Theorem 3.2 (i) — Unweighted Semistable Form** (`\label{thm:main}`(i)):
if `U, V : ModuleCat.{u} Aᵐᵒᵖ` have the same Newton polytope relative to `Sfam`, then
`U ∈ semistableTorsionClass K Sfam δ` if and only if `V ∈ semistableTorsionClass K Sfam δ`. -/
theorem semistableTorsionClass_iff_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ) (δ : Fin n → ℝ)
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    semistableTorsionClass K Sfam δ U ↔ semistableTorsionClass K Sfam δ V :=
  weightedSemistableTorsionClass_iff_of_newtonPolytope_eq Sfam δ (fun _ ↦ 1) hN

/-- **Theorem 3.2 (i) — `Fac M` Membership over an Arbitrary Field** (`\label{thm:main}`(i)):
for any $\tau$-tilting pair `(M, P)` in `mod A` over an arbitrary field `K`, if `U` and `V`
have the same Newton polytope relative to an exhaustive family of simple modules `Sfam`, then
`U ∈ Fac M` if and only if `V ∈ Fac M`. -/
theorem facClass_iff_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {M P : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K M] [FiniteDimensional K P]
    (hMP : let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
      IsTauTiltingPair K M P)
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    facClass K M U ↔ facClass K M V := by
  classical
  let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
  obtain ⟨M₀, hM₀fin, hM₀basic, hM₀add, hM₀fac, hM₀num⟩ := exists_basic_version (k := K) M
  obtain ⟨P₀, hP₀fin, hP₀basic, hP₀add, _, hP₀num⟩ := exists_basic_version (k := K) P
  have : FiniteDimensional K M₀ := hM₀fin
  have : FiniteDimensional K P₀ := hP₀fin
  let : Module.Finite Aᵐᵒᵖ M₀ := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M₀
  let : IsArtinian Aᵐᵒᵖ M₀ := isArtinian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ P₀ := isArtinian_of_tower K inferInstance
  have hM₀_tau : IsTauRigid K M₀ := (isTauRigid_iff_of_additiveClosure_eq hM₀add).mpr hMP.1.2.1
  have hP₀_proj : Projective P₀ := by
    obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hP₀add ▸ TauCeti.additiveClosure_self P₀)
    have : Projective P := hMP.1.1
    have : Projective (biproduct fun _ : Fin d ↦ P) := ⟨fun {E Z} u e _ ↦ by
      have hcomp : ∀ i : Fin d, ∃ v : P ⟶ E,
          v ≫ e = biproduct.ι (fun _ : Fin d ↦ P) i ≫ u := fun i ↦
        ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
      choose v hv using hcomp
      exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun i ↦ by
        rw [← Category.assoc, biproduct.ι_desc, hv i]⟩⟩
    exact Retract.projective r
  have hP₀_M₀ : Subsingleton (P₀ ⟶ M₀) := by
    obtain ⟨dP, ⟨rP⟩⟩ := TauCeti.additiveClosure_iff.mp (hP₀add ▸ TauCeti.additiveClosure_self P₀)
    obtain ⟨dM, ⟨rM⟩⟩ := TauCeti.additiveClosure_iff.mp (hM₀add ▸ TauCeti.additiveClosure_self M₀)
    refine ⟨fun a b ↦ ?_⟩
    have hz : ∀ φ : P₀ ⟶ M₀, φ = 0 := fun φ ↦ by
      have hmid : rP.r ≫ φ ≫ rM.i = 0 := by
        apply biproduct.hom_ext'; intro _; apply biproduct.hom_ext; intro _
        simpa [Category.assoc] using hMP.1.2.2.elim _ 0
      calc φ = (rP.i ≫ rP.r) ≫ φ ≫ (rM.i ≫ rM.r) := by
            rw [rP.retract, rM.retract, Category.id_comp, Category.comp_id]
        _ = rP.i ≫ (rP.r ≫ φ ≫ rM.i) ≫ rM.r := by simp only [Category.assoc]
        _ = 0 := by rw [hmid, zero_comp, comp_zero]
    rw [hz a, hz b]
  have hM₀P₀ : IsBasicTauTiltingPair K M₀ P₀ :=
    ⟨⟨⟨hP₀_proj, hM₀_tau, hP₀_M₀⟩, by rw [hM₀num, hP₀num, hMP.2]⟩,
      hM₀basic inferInstance, hP₀basic inferInstance⟩
  obtain ⟨m, Pfam, S', πfam, hPfin, _, _, hPneq, hPexh, _, hS'simp, _, _, hπcov, _⟩ :=
    exists_exhaustive_indecProj_simple_family (k := K) (Λ := Aᵐᵒᵖ)
  have hN' : newtonPolytope S' U = newtonPolytope S' V :=
    newtonPolytope_eq_of_exhaustive Sfam hSexh S' hS'simp hN
  have hAsai := facClass_eq_weightedSemistableTorsionClass Pfam S' πfam hPfin hPneq hPexh
    hS'simp hπcov hM₀P₀
  dsimp only at hAsai
  rw [← hM₀fac, hAsai]
  exact weightedSemistableTorsionClass_iff_of_newtonPolytope_eq S' _ _ hN'

/-! ### 2. Theorem 3.2 (ii)–(v): Torsion Closures, Bricks, and $\tau$-Rigid Modules -/

/-- **Theorem 3.2 (ii)** (`\label{thm:main}`(ii)):
if `U` and `V` are left finite modules in `mod A` with the same Newton polytope, then
`⟨U⟩_tors = ⟨V⟩_tors`. -/
theorem torsionClosure_eq_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU_lf : IsLeftFiniteModule K U) (hV_lf : IsLeftFiniteModule K V)
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    torsionClosure K U = torsionClosure K V := by
  have hle : ∀ {X Y : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K X] [FiniteDimensional K Y],
      IsLeftFiniteModule K X → newtonPolytope Sfam X = newtonPolytope Sfam Y →
      torsionClosure K Y ≤ torsionClosure K X := by
    intro X Y _ _ hX_lf hNXY
    obtain ⟨M, P, hMfin, hPfin', hMP, hFacM⟩ :=
      exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass hX_lf
    have : FiniteDimensional K M := hMfin
    have : FiniteDimensional K P := hPfin'
    have hXM : facClass K M X := hFacM.symm ▸ torsionClosure_self K X
    have hYM : facClass K M Y :=
      (facClass_iff_of_newtonPolytope_eq Sfam hSexh hMP.1 hNXY).mp hXM
    exact (torsionClosure_le_iff K (isFinDimTorsionClass_torsionClosure K X) Y).mpr
      (hFacM ▸ hYM)
  exact le_antisymm (hle hV_lf hN.symm) (hle hU_lf hN)

/-- **Theorem 3.2 (iii)** (`\label{thm:main}`(iii)):
if `U` and `V` are left finite bricks in `mod A` with the same Newton polytope, then `U ≅ V`. -/
theorem nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU_lf : IsLeftFiniteModule K U) (hU_br : IsBrick U)
    (hV_lf : IsLeftFiniteModule K V) (hV_br : IsBrick V)
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    Nonempty (U ≅ V) :=
  nonempty_iso_of_isBrick_of_torsionClosure_eq (k := K) hU_br hV_br
    (torsionClosure_eq_of_newtonPolytope_eq Sfam hSexh hU_lf hV_lf hN)

/-- **Theorem 3.2 (iv)** (`\label{thm:main}`(iv)):
if `U` and `V` are indecomposable $\tau$-rigid modules in `mod A` with the same Newton polytope,
then `U ≅ V`. -/
theorem nonempty_iso_of_indec_isTauRigid_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU_ind : Indecomposable U)
    (hU_tau : let : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ U
      IsTauRigid K U)
    (hV_ind : Indecomposable V)
    (hV_tau : let : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ V
      IsTauRigid K V)
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    Nonempty (U ≅ V) := by
  have htc := torsionClosure_eq_of_newtonPolytope_eq Sfam hSexh
    (IsLeftFiniteModule.of_isTauRigid K hU_tau) (IsLeftFiniteModule.of_isTauRigid K hV_tau) hN
  have hfac : facClass K U = facClass K V :=
    (torsionClosure_eq_facClass_of_isTauRigid K U hU_tau).symm.trans
      (htc.trans (torsionClosure_eq_facClass_of_isTauRigid K V hV_tau))
  exact nonempty_iso_of_indec_isTauRigid_of_facClass_eq (k := K) hU_ind hV_ind hU_tau hV_tau hfac

/-- **Theorem 3.2 (v)** (`\label{thm:main}`(v)):
if `U` and `V` are $\tau$-rigid modules in `mod A` with the same Newton polytope, then `U ⊞ V` is
$\tau$-rigid. -/
theorem isTauRigid_biprod_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU_tau : let : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ U
      IsTauRigid K U)
    (hV_tau : let : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ V
      IsTauRigid K V)
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    let : FiniteDimensional K (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ) :=
      (finDimProp_iff K Aᵐᵒᵖ _).mp ((finDimProp K Aᵐᵒᵖ).prop_biprod
        ((finDimProp_iff K Aᵐᵒᵖ U).mpr inferInstance)
        ((finDimProp_iff K Aᵐᵒᵖ V).mpr inferInstance))
    let : Module.Finite Aᵐᵒᵖ (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ) :=
      Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ)
    IsTauRigid K (U ⊞ V) := by
  dsimp only
  have htc := torsionClosure_eq_of_newtonPolytope_eq Sfam hSexh
    (IsLeftFiniteModule.of_isTauRigid K hU_tau) (IsLeftFiniteModule.of_isTauRigid K hV_tau) hN
  have hfac_eq : facClass K U = facClass K V :=
    (torsionClosure_eq_facClass_of_isTauRigid K U hU_tau).symm.trans
      (htc.trans (torsionClosure_eq_facClass_of_isTauRigid K V hV_tau))
  obtain ⟨M, P, hMfin, hPfin', hMP, hFacM⟩ :=
    exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass (k := K)
      ⟨isFinDimTorsionClass_fac_of_isTauRigid (k := K) U hU_tau, ⟨U, inferInstance, rfl⟩⟩
  have : FiniteDimensional K M := hMfin
  have : FiniteDimensional K P := hPfin'
  have : FiniteDimensional K (0 : ModuleCat.{u} Aᵐᵒᵖ) :=
    (finDimProp_iff K Aᵐᵒᵖ _).mp (finDimProp K Aᵐᵒᵖ).prop_zero
  let : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ U
  let : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ V
  let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
  let : IsNoetherian Aᵐᵒᵖ U := isNoetherian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ U := isArtinian_of_tower K inferInstance
  let : IsNoetherian Aᵐᵒᵖ V := isNoetherian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ V := isArtinian_of_tower K inferInstance
  let : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  let : IsNoetherian Aᵐᵒᵖ P := isNoetherian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ P := isArtinian_of_tower K inferInstance
  let : IsArtinian Aᵐᵒᵖ (0 : ModuleCat.{u} Aᵐᵒᵖ) := isArtinian_of_tower K inferInstance
  have hmem_add : ∀ {X : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K X],
      (let : Module.Finite Aᵐᵒᵖ X := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ X
       IsTauRigid K X) →
      facClass K M = facClass K X → TauCeti.additiveClosure M X := by
    intro X _ hX_tau hMX
    let : Module.Finite Aᵐᵒᵖ X := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ X
    let : IsNoetherian Aᵐᵒᵖ X := isNoetherian_of_tower K inferInstance
    let : IsArtinian Aᵐᵒᵖ X := isArtinian_of_tower K inferInstance
    obtain ⟨X₀, hX₀_fin, hX₀_basic, hX₀_add, _⟩ := exists_basic_version (k := K) X
    have : FiniteDimensional K X₀ := hX₀_fin
    let : Module.Finite Aᵐᵒᵖ X₀ := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ X₀
    let : IsArtinian Aᵐᵒᵖ X₀ := isArtinian_of_tower K inferInstance
    have hX₀_tau : IsTauRigid K X₀ :=
      (isTauRigid_iff_of_additiveClosure_eq hX₀_add).mpr hX_tau
    have hX₀0 : IsBasicTauRigidPair K X₀ (0 : ModuleCat.{u} Aᵐᵒᵖ) :=
      ⟨⟨inferInstance, hX₀_tau, ⟨fun a b ↦ Subsingleton.elim _ _⟩⟩, hX₀_basic inferInstance,
        isBasic_zero⟩
    have hle1 : facClass K X₀ ≤ facClass K M :=
      (facClass_eq_of_additiveClosure_eq K hX₀_add).trans hMX.symm ▸ le_rfl
    have hle2 : facClass K M ≤
        leftArOrthogonal K X₀ ⊓ rightProjOrthogonal K (0 : ModuleCat.{u} Aᵐᵒᵖ) := by
      rw [hMX, ← facClass_eq_of_additiveClosure_eq K hX₀_add]
      intro Y hY
      have hYfin : FiniteDimensional K Y := (finDimProp_iff K Aᵐᵒᵖ Y).mp hY.2
      have hYle : facClass K Y ≤ facClass K X₀ :=
        (facClass_le_torsionClosure K Y).trans
          ((torsionClosure_le_iff K (isFinDimTorsionClass_fac_of_isTauRigid (k := K) X₀ hX₀_tau)
            Y).mpr hY)
      exact ⟨⟨hYfin, (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := K) X₀ Y).mpr
          fun Z hZ ↦ (IsTauRigid.isExtProjectiveIn_facClass hX₀_tau).2 Z (hYle Z hZ)⟩,
        ⟨hYfin, ⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩
    have hds := (facClass_le_and_le_orth_iff_isDirectSummandPair hX₀0 hMP).mp ⟨hle1, hle2⟩
    have hX₀_in : TauCeti.additiveClosure M X₀ :=
      ((isDirectSummandPair_iff_additiveClosure (k := K) (hX₀_basic inferInstance)
        isBasic_zero).mp hds).1
    have hX_in_X₀ : TauCeti.additiveClosure X₀ X :=
      hX₀_add.symm ▸ TauCeti.additiveClosure_self X
    exact (TauCeti.additiveClosure_le_iff.mpr hX₀_in) X hX_in_X₀
  have hU_add : TauCeti.additiveClosure M U := hmem_add hU_tau hFacM.symm
  have hV_add : TauCeti.additiveClosure M V := hmem_add hV_tau (hFacM.symm.trans hfac_eq)
  have hUV_add : TauCeti.additiveClosure M (U ⊞ V) :=
    (TauCeti.additiveClosure M).prop_of_iso (biprod.isoProd U V).symm
      ((TauCeti.additiveClosure M).prop_prod U V hU_add hV_add)
  obtain ⟨r, ⟨ret⟩⟩ := TauCeti.additiveClosure_iff.mp hUV_add
  have hM_split : ∀ Y : ModuleCat.{u} Aᵐᵒᵖ, facClass K M Y → IsExtOneSplit M Y :=
    (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := K) M M).mp hMP.1.1.2.1
  have hUV_split : ∀ Y : ModuleCat.{u} Aᵐᵒᵖ, facClass K (U ⊞ V) Y → IsExtOneSplit (U ⊞ V) Y := by
    intro Y hY
    have hYM : facClass K M Y := facClass_le_of_additiveClosure K hUV_add Y hY
    exact isExtOneSplit_of_retract ret.i ret.r ret.retract
      (isExtOneSplit_biproduct (fun _ : Fin r ↦ M) Y fun _ ↦ hM_split Y hYM)
  have : FiniteDimensional K (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ) :=
    (finDimProp_iff K Aᵐᵒᵖ _).mp ((finDimProp K Aᵐᵒᵖ).prop_biprod
      ((finDimProp_iff K Aᵐᵒᵖ U).mpr inferInstance) ((finDimProp_iff K Aᵐᵒᵖ V).mpr inferInstance))
  rw [isTauRigid_iff]
  exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := K) (U ⊞ V) (U ⊞ V)).mpr hUV_split

/-- **Theorem 1.6 / Theorem 3.2 (Main Determination Theorem)**:
for any finite-dimensional basic `K`-algebra `A`, any exhaustive family `Sfam` of simple modules in
`mod A`, and any two modules `U, V : ModuleCat.{u} Aᵐᵒᵖ` with equal Newton polytopes
`newtonPolytope Sfam U = newtonPolytope Sfam V`:
(i) `U` and `V` lie in the same weighted and unweighted semistable torsion classes and in
`Fac M` for every $\tau$-tilting pair `(M, P)`;
(ii) if `U` and `V` are left finite, then `torsionClosure K U = torsionClosure K V`;
(iii) if `U` and `V` are left finite bricks, then `Nonempty (U ≅ V)`;
(iv) if `U` and `V` are indecomposable $\tau$-rigid modules, then `Nonempty (U ≅ V)`;
(v) if `U` and `V` are $\tau$-rigid modules, then `IsTauRigid K (U ⊞ V)`. -/
theorem newtonPolytope_determination_main {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    (∀ (δ w : Fin n → ℝ),
      weightedSemistableTorsionClass K Sfam δ w U ↔
        weightedSemistableTorsionClass K Sfam δ w V) ∧
    (∀ (δ : Fin n → ℝ),
      semistableTorsionClass K Sfam δ U ↔ semistableTorsionClass K Sfam δ V) ∧
    (∀ (M P : ModuleCat.{u} Aᵐᵒᵖ) [FiniteDimensional K M] [FiniteDimensional K P],
      (let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
       IsTauTiltingPair K M P) →
      (facClass K M U ↔ facClass K M V)) ∧
    (IsLeftFiniteModule K U → IsLeftFiniteModule K V →
      torsionClosure K U = torsionClosure K V) ∧
    (IsLeftFiniteModule K U → IsBrick U → IsLeftFiniteModule K V → IsBrick V →
      Nonempty (U ≅ V)) ∧
    (Indecomposable U →
      (let : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ U
       IsTauRigid K U) →
      Indecomposable V →
      (let : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ V
       IsTauRigid K V) →
      Nonempty (U ≅ V)) ∧
    ((let : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ U
      IsTauRigid K U) →
     (let : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ V
      IsTauRigid K V) →
     let : FiniteDimensional K (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ) :=
       (finDimProp_iff K Aᵐᵒᵖ _).mp ((finDimProp K Aᵐᵒᵖ).prop_biprod
         ((finDimProp_iff K Aᵐᵒᵖ U).mpr inferInstance)
         ((finDimProp_iff K Aᵐᵒᵖ V).mpr inferInstance))
     let : Module.Finite Aᵐᵒᵖ (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ) :=
       Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ (U ⊞ V : ModuleCat.{u} Aᵐᵒᵖ)
     IsTauRigid K (U ⊞ V)) :=
  ⟨fun δ w ↦ weightedSemistableTorsionClass_iff_of_newtonPolytope_eq Sfam δ w hN,
   fun δ ↦ semistableTorsionClass_iff_of_newtonPolytope_eq Sfam δ hN,
   fun _ _ _ _ hMP ↦ facClass_iff_of_newtonPolytope_eq Sfam hSexh hMP hN,
   fun hU hV ↦ torsionClosure_eq_of_newtonPolytope_eq Sfam hSexh hU hV hN,
   fun hUlf hUbr hVlf hVbr ↦
     nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq Sfam hSexh
       hUlf hUbr hVlf hVbr hN,
   fun hUind hUtau hVind hVtau ↦
     nonempty_iso_of_indec_isTauRigid_of_newtonPolytope_eq Sfam hSexh
       hUind hUtau hVind hVtau hN,
   fun hUtau hVtau ↦ isTauRigid_biprod_of_newtonPolytope_eq Sfam hSexh hUtau hVtau hN⟩

/-! ### 3. Corollary 1.7 / Corollary 3.3: Bricks over $\tau$-Tilting Finite Algebras -/

/-- **Corollary 1.7 / Corollary 3.3**:
let `A` be a finite-dimensional basic `K`-algebra such that `Aᵐᵒᵖ` is $\tau$-tilting finite. Then
any two bricks `U, V : ModuleCat.{u} Aᵐᵒᵖ` with the same Newton polytope relative to an exhaustive
family of simple modules `Sfam` are isomorphic. -/
theorem nonempty_iso_of_isTauTiltingFinite_of_isBrick_of_newtonPolytope_eq {n : ℕ}
    (Sfam : Fin n → ModuleCat.{u} Aᵐᵒᵖ)
    (hSexh : ∀ S : ModuleCat.{u} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ S → ∃ i, Nonempty (S ≅ Sfam i))
    (htauFin : IsTauTiltingFinite K Aᵐᵒᵖ)
    {U V : ModuleCat.{u} Aᵐᵒᵖ} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU_br : IsBrick U) (hV_br : IsBrick V)
    (hN : newtonPolytope Sfam U = newtonPolytope Sfam V) :
    Nonempty (U ≅ V) :=
  nonempty_iso_of_isLeftFinite_of_isBrick_of_newtonPolytope_eq Sfam hSexh
    (htauFin.forall_isLeftFiniteModule U) hU_br
    (htauFin.forall_isLeftFiniteModule V) hV_br hN

end MainTheorems

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- **Joint intended-domain non-vacuity witness** on the preprojective algebra
$\Pi_{\mathbb{Q}}(A_2)$: all standing and local hypotheses of Theorem 3.2 are jointly satisfied by
non-trivial objects (`IsBasic`, exhaustive projective and simple families, projective covers, and
the two indecomposable projective $\tau$-rigid left-finite bricks $P_1, P_2$), which share the
dimension vector `(1, 1)` yet have distinct Newton polytopes. -/
theorem preprojA2_joint_intended_domain_witness :
    let A := TauCeti.preprojectiveAlgebra ℚ TauCeti.preprojectiveA2Quiver
    FiniteDimensional ℚ A ∧ TauCeti.IsBasic A ∧ TauCeti.IsBasic Aᵐᵒᵖ ∧
      (∀ i, FiniteDimensional ℚ (preprojA2Proj ℚ i)) ∧
      (∀ i, Projective (preprojA2Proj ℚ i)) ∧
      (∀ i, Indecomposable (preprojA2Proj ℚ i)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty (preprojA2Proj ℚ i ≅ preprojA2Proj ℚ j)) ∧
      (∀ i, IsSimpleModule Aᵐᵒᵖ (preprojA2SimpleFamily ℚ i)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty (preprojA2SimpleFamily ℚ i ≅ preprojA2SimpleFamily ℚ j)) ∧
      (∀ T : ModuleCat.{0} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ T →
        ∃ i, Nonempty (T ≅ preprojA2SimpleFamily ℚ i)) ∧
      (∀ i, TauCeti.IsProjectiveCover (preprojA2ProjCover ℚ i).hom) ∧
      IsBrick (preprojA2ProjOne ℚ) ∧ IsBrick (preprojA2ProjTwo ℚ) ∧
      (let : Module.Finite Aᵐᵒᵖ (preprojA2ProjOne ℚ) :=
        Module.Finite.of_restrictScalars_finite ℚ Aᵐᵒᵖ _
       IsTauRigid ℚ (preprojA2ProjOne ℚ)) ∧
      (let : Module.Finite Aᵐᵒᵖ (preprojA2ProjTwo ℚ) :=
        Module.Finite.of_restrictScalars_finite ℚ Aᵐᵒᵖ _
       IsTauRigid ℚ (preprojA2ProjTwo ℚ)) ∧
      IsLeftFiniteModule ℚ (preprojA2ProjOne ℚ) ∧
      IsLeftFiniteModule ℚ (preprojA2ProjTwo ℚ) ∧
      dimVector (preprojA2SimpleFamily ℚ) (preprojA2ProjOne ℚ) =
        dimVector (preprojA2SimpleFamily ℚ) (preprojA2ProjTwo ℚ) ∧
      newtonPolytope (preprojA2SimpleFamily ℚ) (preprojA2ProjOne ℚ) ≠
        newtonPolytope (preprojA2SimpleFamily ℚ) (preprojA2ProjTwo ℚ) :=
  ⟨inferInstance, isBasic_preprojectiveAlgebra_A2 ℚ, isBasic_op_preprojectiveAlgebra_A2 ℚ,
   fun _ ↦ inferInstance, fun _ ↦ inferInstance, indecomposable_preprojA2Proj ℚ,
   fun _ _ hij ⟨e⟩ ↦ (preprojA2Proj_not_iso ℚ hij).false e,
   fun _ ↦ inferInstance,
   fun _ _ hij ⟨e⟩ ↦ (preprojA2Simple_not_iso ℚ hij).false e,
   fun T _ ↦ preprojA2SimpleFamily_exhaustive ℚ T,
   isProjectiveCover_preprojA2ProjCover ℚ,
   isBrick_preprojA2ProjOne ℚ, isBrick_preprojA2ProjTwo ℚ,
   isTauRigid_preprojA2ProjOne ℚ, isTauRigid_preprojA2ProjTwo ℚ,
   isLeftFiniteModule_preprojA2ProjOne ℚ, isLeftFiniteModule_preprojA2ProjTwo ℚ,
   dimVector_preprojA2ProjOne_eq_two ℚ,
   newtonPolytope_preprojA2ProjOne_ne_two ℚ⟩

end Witnesses

end Papers.arxiv_2501_07310
