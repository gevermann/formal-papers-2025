module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Matrix
   Representations of Derivations for Low-Dimensional Mock-Lie Algebras", arXiv:2504.15064,
   https://arxiv.org/abs/2504.15064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2504_15064.Models

open scoped NonUnitalAlgEquiv

/-!
# Classification of Four-Dimensional Mock-Lie Algebras

Establishes the isomorphism classification of `4`-dimensional Mock-Lie algebras over any
algebraically closed field `F` of characteristic not `2` or `3` (and in particular over `ℂ`),
matching the six `4`-dimensional entries of Table 1 in `arXiv:2504.15064` (`AbelianMockLie F 4`,
`AlgA12AddA01Sq F`, `AlgA13AddA01 F`, `AlgA12AddA12 F`, `AlgA14 F`, and `AlgA24 F`) together with
the five-model classification for non-abelian `4`-dimensional Mock-Lie algebras used in Section 3.

## Main declarations

- `Papers.arxiv_2504_15064.classification_dim4`: every `4`-dimensional Mock-Lie algebra over an
  algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` is isomorphic to one of the
  six `4`-dimensional Table 1 models.
- `Papers.arxiv_2504_15064.classification_dim4_nonabelian`: every non-abelian `4`-dimensional
  Mock-Lie algebra over `F` is isomorphic to `AlgA12AddA01Sq F`, `AlgA13AddA01 F`,
  `AlgA12AddA12 F`, `AlgA14 F`, or `AlgA24 F`.
- `Papers.arxiv_2504_15064.classification_dim4_complex`,
  `Papers.arxiv_2504_15064.classification_dim4_nonabelian_complex`: specializations over `ℂ`.

## Source correspondence

- `main.tex`: Table 1 (`main.tex:243-265`) and Section 3 Theorem on
  `4`-dimensional Mock-Lie algebras (`main.tex:395-453`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section SpanAndBasisHelpers

private noncomputable def basisOfSpan4 {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (hdim : Module.finrank F L = 4) (v : Fin 4 → L)
    (hspan : ⊤ ≤ Submodule.span F (Set.range v)) : Module.Basis (Fin 4) F L := by
  let φ : (Fin 4 → F) →ₗ[F] L := Fintype.linearCombination F v
  have hrange : LinearMap.range φ = ⊤ := by
    rw [Fintype.range_linearCombination, eq_top_iff]; exact hspan
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp <| by
    have hrk := φ.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hdim, Module.finrank_pi] at hrk
    simpa using hrk
  have hli : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun g hg ↦
    congrFun (hinj (by simpa [φ, Fintype.linearCombination_apply] using hg))
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])

@[simp] private lemma basisOfSpan4_apply {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (hdim : Module.finrank F L = 4) (v : Fin 4 → L)
    (hspan : ⊤ ≤ Submodule.span F (Set.range v)) (i : Fin 4) :
    basisOfSpan4 hdim v hspan i = v i := by simp [basisOfSpan4]

private noncomputable def equivBilinAlgOfSpan4 {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (hdim : Module.finrank F L = 4)
    (mul : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F))
    (v : Fin 4 → L) (hspan : ⊤ ≤ Submodule.span F (Set.range v))
    (hmul : ∀ i j : Fin 4,
      v i * v j = ∑ k : Fin 4, mul (Pi.single i 1) (Pi.single j 1) k • v k) :
    L ≃ₙₐ[F] LinearMap.BilinAlg mul := by
  let b := basisOfSpan4 hdim v hspan
  refine equivBilinAlgOfBasis mul b fun i j k ↦ ?_
  have hbij : b i * b j = ∑ t : Fin 4, mul (Pi.single i 1) (Pi.single j 1) t • b t := by
    simpa [b] using hmul i j
  change b.coord k (b i * b j) = _
  rw [hbij, map_sum, Finset.sum_eq_single k]
  · simp
  · intro t _ htk; simp [htk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma submodule_le_span_of_top_le_span {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {P : Submodule F L} {s : Set P} {T : Set L}
    (hs : (⊤ : Submodule F P) ≤ Submodule.span F s)
    (hT : ∀ x ∈ s, (x : L) ∈ Submodule.span F T) : P ≤ Submodule.span F T := fun y hy ↦ by
  have hmap : y ∈ (Submodule.span F s).map P.subtype :=
    Submodule.mem_map_of_mem (hs (Submodule.mem_top : (⟨y, hy⟩ : P) ∈ ⊤))
  rw [LinearMap.map_span] at hmap
  exact Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hT x hx) hmap

private lemma top_le_span_singleton_of_finrank_eq_one {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] (hM : Module.finrank F M = 1) {x : M} (hx : x ≠ 0) :
    (⊤ : Submodule F M) ≤ Submodule.span F ({x} : Set M) :=
  (Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hx).trans hM.symm)).ge

private lemma exists_compl_one_of_finrank_eq_two {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] (hM : Module.finrank F M = 2) {x : M} (hx : x ≠ 0) :
    ∃ y : M, (⊤ : Submodule F M) ≤ Submodule.span F ({x, y} : Set M) := by
  let S : Submodule F M := Submodule.span F {x}
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  have hS1 : Module.finrank F S = 1 := finrank_span_singleton hx
  have hW1 : Module.finrank F W = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hSW; omega
  let bW := Module.finBasisOfFinrankEq F W hW1
  refine ⟨(bW 0 : M), hSW.sup_eq_top ▸ sup_le
    (Submodule.span_mono (by intro z hz; simp at hz; simp [hz])) ?_⟩
  exact submodule_le_span_of_top_le_span
    (top_le_span_singleton_of_finrank_eq_one hW1 (bW.ne_zero 0))
    (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
        exact Submodule.subset_span (by simp))

private lemma exists_compl_two_of_finrank_eq_three {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] (hM : Module.finrank F M = 3) {x : M} (hx : x ≠ 0) :
    ∃ y z : M, (⊤ : Submodule F M) ≤ Submodule.span F ({x, y, z} : Set M) := by
  let S : Submodule F M := Submodule.span F {x}
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  have hS1 : Module.finrank F S = 1 := finrank_span_singleton hx
  have hW2 : Module.finrank F W = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hSW; omega
  let bW := Module.finBasisOfFinrankEq F W hW2
  refine ⟨(bW 0 : M), (bW 1 : M), hSW.sup_eq_top ▸ sup_le
    (Submodule.span_mono (by intro w hw; simp at hw; simp [hw])) fun w hw ↦ ?_⟩
  have hrepr := bW.sum_repr ⟨w, hw⟩; rw [Fin.sum_univ_two] at hrepr
  have hval : bW.repr ⟨w, hw⟩ 0 • (bW 0 : M) + bW.repr ⟨w, hw⟩ 1 • (bW 1 : M) = w :=
    congrArg Subtype.val hrepr
  rw [← hval]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end SpanAndBasisHelpers

section SymmBilinOrthonormal

private lemma exists_unit_and_orthCompl {F V : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (h2 : (2 : F) ≠ 0)
    (B : V →ₗ[F] V →ₗ[F] F) (hB_symm : ∀ x y : V, B x y = B y x)
    {U : Submodule F V} {k : ℕ} (hfin : Module.finrank F U = k + 1)
    (hnd : ∀ x ∈ U, (∀ y ∈ U, B x y = 0) → x = 0) :
    ∃ (u : V) (U' : Submodule F V),
      u ∈ U ∧ B u u = 1 ∧ U' ≤ U ∧ (∀ y ∈ U', B u y = 0) ∧
      Module.finrank F U' = k ∧ U ≤ Submodule.span F ({u} : Set V) ⊔ U' ∧
      (∀ x ∈ U', (∀ y ∈ U', B x y = 0) → x = 0) := by
  have hex_aniso : ∃ w ∈ U, B w w ≠ 0 := by
    let bU := Module.finBasisOfFinrankEq F U hfin
    let x₀ : V := (bU 0 : V)
    have hx₀_mem : x₀ ∈ U := (bU 0).2
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ bU.ne_zero 0 (Subtype.ext h)
    by_cases hxx : B x₀ x₀ ≠ 0
    · exact ⟨x₀, hx₀_mem, hxx⟩
    · push Not at hxx
      have hex_y : ∃ y ∈ U, B x₀ y ≠ 0 := by
        by_contra! hall; exact hx₀_ne (hnd x₀ hx₀_mem hall)
      obtain ⟨y₀, hy₀_mem, hxy⟩ := hex_y
      by_cases hyy : B y₀ y₀ ≠ 0
      · exact ⟨y₀, hy₀_mem, hyy⟩
      · push Not at hyy
        refine ⟨x₀ + y₀, U.add_mem hx₀_mem hy₀_mem, ?_⟩
        have hexp : B (x₀ + y₀) (x₀ + y₀) = 2 * B x₀ y₀ := by
          simp only [map_add, LinearMap.add_apply, hxx, hyy, hB_symm y₀ x₀]; ring
        rw [hexp]; exact mul_ne_zero h2 hxy
  obtain ⟨w, hw_mem, hBww⟩ := hex_aniso
  obtain ⟨c, hc⟩ := IsAlgClosed.isSquare (B w w)⁻¹
  let u : V := c • w
  have hu_mem : u ∈ U := U.smul_mem c hw_mem
  have hBuu : B u u = 1 := by
    simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc c * (c * B w w) = (c * c) * B w w := by ring
      _ = (B w w)⁻¹ * B w w := by rw [← hc]
      _ = 1 := inv_mul_cancel₀ hBww
  have hu_ne : (⟨u, hu_mem⟩ : U) ≠ 0 := by
    intro h0; have hu0 : u = 0 := congrArg Subtype.val h0; simp [hu0] at hBuu
  let U' : Submodule F V := U ⊓ LinearMap.ker (B u)
  let SU : Submodule F U := Submodule.span F {(⟨u, hu_mem⟩ : U)}
  let U'sub : Submodule F U := U'.comap U.subtype
  have hComplU : IsCompl SU U'sub := by
    refine ⟨Submodule.disjoint_def.mpr fun z hzS hzU' ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
    · rw [Submodule.mem_span_singleton] at hzS
      obtain ⟨r, rfl⟩ := hzS
      have hker : B u (r • u) = 0 := LinearMap.mem_ker.mp hzU'.2
      rw [map_smul, smul_eq_mul, hBuu, mul_one] at hker
      simp [hker]
    · let r := B u y.1
      have hdiff : (⟨y.1 - r • u, U.sub_mem y.2 (U.smul_mem r hu_mem)⟩ : U) ∈ U'sub :=
        ⟨U.sub_mem y.2 (U.smul_mem r hu_mem), LinearMap.mem_ker.mpr (by simp [r, hBuu])⟩
      have hsum : y = r • (⟨u, hu_mem⟩ : U) +
          ⟨y.1 - r • u, U.sub_mem y.2 (U.smul_mem r hu_mem)⟩ := by ext; simp
      rw [hsum]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hdiff
  have hfin_SU : Module.finrank F SU = 1 := finrank_span_singleton hu_ne
  have hfin_U'sub : Module.finrank F U'sub = k := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hComplU; omega
  have hmap_U' : U'sub.map U.subtype = U' := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, U'sub]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx.1⟩, hx, rfl⟩⟩
  have hfin_U' : Module.finrank F U' = k := by
    rw [← hmap_U',
      ← (Submodule.equivMapOfInjective U.subtype Subtype.val_injective U'sub).finrank_eq,
      hfin_U'sub]
  have hU_le : U ≤ Submodule.span F ({u} : Set V) ⊔ U' := fun y hy ↦ by
    let r := B u y
    have hy' : y - r • u ∈ U' :=
      ⟨U.sub_mem hy (U.smul_mem r hu_mem), LinearMap.mem_ker.mpr (by simp [r, hBuu])⟩
    have hdec : y = r • u + (y - r • u) := by abel
    rw [hdec]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hy'
  have hnd' : ∀ x ∈ U', (∀ y ∈ U', B x y = 0) → x = 0 := fun x hx hall ↦ by
    have hxu : B x u = 0 := by rw [hB_symm]; exact LinearMap.mem_ker.mp hx.2
    refine hnd x hx.1 fun y hy ↦ ?_
    let r := B u y
    have hy' : y - r • u ∈ U' :=
      ⟨U.sub_mem hy (U.smul_mem r hu_mem), LinearMap.mem_ker.mpr (by simp [r, hBuu])⟩
    have h0 := hall (y - r • u) hy'
    rwa [map_sub, map_smul, smul_eq_mul, hxu, mul_zero, sub_zero] at h0
  exact ⟨u, U', hu_mem, hBuu, inf_le_left, fun y hy ↦ LinearMap.mem_ker.mp hy.2,
    hfin_U', hU_le, hnd'⟩

end SymmBilinOrthonormal

section DimFourClassification

section TwoStepComplement

variable {F L : Type*} [Field F] [NonUnitalNonAssocRing L] [Module F L]
  [IsScalarTower F L L] [SMulCommClass F L L]

private lemma mulSubmodule_le_annihilator_of_twoStep
    (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L) :
    NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ ≤
      NonAssocAlg.annihilatorSubmodule F L := by
  rw [NonAssocAlg.mulSubmodule_le_iff]
  intro x _ y _
  rw [NonAssocAlg.mem_annihilatorSubmodule_iff]
  exact fun z ↦ ⟨(hnilp x y z).1, (hnilp z x y).2⟩

private lemma exists_ann_compl_decomp {V : Submodule F L}
    (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V) (x : L) :
    ∃ a ∈ NonAssocAlg.annihilatorSubmodule F L, ∃ v ∈ V, x = a + v := by
  obtain ⟨a, ha, v, hv, rfl⟩ :=
    Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : x ∈ _ ⊔ V)
  exact ⟨a, ha, v, hv, rfl⟩

private lemma eq_zero_of_mem_compl_of_mul_eq_zero {V : Submodule F L}
    (hcomm : ∀ x y : L, x * y = y * x)
    (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V)
    {v : L} (hv : v ∈ V) (hmul : ∀ w ∈ V, v * w = 0) : v = 0 := by
  have hv_ann : v ∈ NonAssocAlg.annihilatorSubmodule F L := by
    rw [NonAssocAlg.mem_annihilatorSubmodule_iff]
    intro y
    obtain ⟨a, ha, w, hw, rfl⟩ := exists_ann_compl_decomp hCompl y
    have h1 : v * (a + w) = 0 := by rw [mul_add, (ha v).2, hmul w hw, add_zero]
    exact ⟨h1, by rw [hcomm (a + w) v]; exact h1⟩
  exact Submodule.disjoint_def.mp hCompl.disjoint v hv_ann hv

private lemma finrank_compl_ne_zero_of_mulSubmodule_pos [Module.Finite F L]
    {V : Submodule F L} (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V)
    (hpos : 0 < Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤)) :
    Module.finrank F V ≠ 0 := by
  intro hV0
  have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hV0
  have hAnn_top : NonAssocAlg.annihilatorSubmodule F L = ⊤ := by
    simpa [hVbot] using hCompl.sup_eq_top
  have hL2_bot : NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ = ⊥ := by
    rw [NonAssocAlg.mulSubmodule_eq_bot_iff]
    intro x _ y _
    have hx : x ∈ NonAssocAlg.annihilatorSubmodule F L := hAnn_top ▸ Submodule.mem_top
    exact (hx y).1
  rw [hL2_bot, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

end TwoStepComplement

section CaseMulDimOne

private lemma classify_mulSubmodule_dim_one {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F L = 4)
    (hcomm : ∀ x y : L, x * y = y * x)
    (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L)
    (hs1 : Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤) = 1) :
    Nonempty (L ≃ₙₐ[F] AlgA12AddA01Sq F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA13AddA01 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA24 F) := by
  set L2 := NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤
  set Ann := NonAssocAlg.annihilatorSubmodule F L
  have hL2_le_Ann : L2 ≤ Ann := mulSubmodule_le_annihilator_of_twoStep hnilp
  obtain ⟨V, hCompl⟩ := Submodule.exists_isCompl Ann
  have hr_ge : 1 ≤ Module.finrank F Ann := hs1 ▸ Submodule.finrank_mono hL2_le_Ann
  have hr_add : Module.finrank F Ann + Module.finrank F V = 4 :=
    (Submodule.finrank_add_eq_of_isCompl hCompl).trans hdim
  have hV_ne_zero : Module.finrank F V ≠ 0 :=
    finrank_compl_ne_zero_of_mulSubmodule_pos hCompl (hs1.symm ▸ zero_lt_one)
  let bL2 := Module.finBasisOfFinrankEq F L2 hs1
  let e₂ : L := (bL2 0 : L)
  have he₂_ne : e₂ ≠ 0 := fun h ↦ bL2.ne_zero 0 (Subtype.ext h)
  have he₂_ann : e₂ ∈ Ann := hL2_le_Ann (bL2 0).2
  have he₂_ne_ann : (⟨e₂, he₂_ann⟩ : Ann) ≠ 0 := fun h ↦ he₂_ne (congrArg Subtype.val h)
  let mulV : V →ₗ[F] V →ₗ[F] L2 :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨u.1 * v.1, NonAssocAlg.mul_mem_mulSubmodule trivial trivial⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (mul_add u.1 v₁.1 v₂.1)
          map_smul' := fun r v ↦ Subtype.ext (mul_smul_comm r u.1 v.1) }
      map_add' := fun u₁ u₂ ↦ by ext v; exact add_mul u₁.1 u₂.1 v.1
      map_smul' := fun r u ↦ by ext v; exact smul_mul_assoc r u.1 v.1 }
  let B : V →ₗ[F] V →ₗ[F] F :=
    { toFun := fun u ↦ (bL2.coord 0).comp (mulV u)
      map_add' := fun u₁ u₂ ↦ by rw [mulV.map_add, LinearMap.comp_add]
      map_smul' := fun r u ↦ by rw [mulV.map_smul, LinearMap.comp_smul]; rfl }
  have hB_mul : ∀ u v : V, u.1 * v.1 = B u v • e₂ := fun u v ↦ by
    have hrepr := bL2.sum_repr (mulV u v); rw [Fin.sum_univ_one] at hrepr
    exact (congrArg Subtype.val hrepr).symm
  have hB_symm : ∀ u v : V, B u v = B v u := fun u v ↦
    congrArg (bL2.coord 0) (Subtype.ext (hcomm u.1 v.1) : mulV u v = mulV v u)
  have hB_nd_top : ∀ x ∈ (⊤ : Submodule F V), (∀ y ∈ (⊤ : Submodule F V), B x y = 0) → x = 0 := by
    intro x _ hall; ext
    refine eq_zero_of_mem_compl_of_mul_eq_zero hcomm hCompl x.2 fun w hw ↦ ?_
    change x.1 * (⟨w, hw⟩ : V).1 = 0
    rw [hB_mul x ⟨w, hw⟩, hall ⟨w, hw⟩ Submodule.mem_top, zero_smul]
  have hr_cases : Module.finrank F Ann = 3 ∨ Module.finrank F Ann = 2 ∨
      Module.finrank F Ann = 1 := by omega
  rcases hr_cases with hr3 | hr2 | hr1
  · -- Subcase r = 3, dim V = 1 -> AlgA12AddA01Sq
    have hV1 : Module.finrank F (⊤ : Submodule F V) = 0 + 1 := by rw [finrank_top]; omega
    obtain ⟨u₁, U₁, _, hBu11, _, _, hfinU1, htop_le1, _⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm hV1 hB_nd_top
    rw [Submodule.finrank_eq_zero.mp hfinU1, sup_bot_eq] at htop_le1
    obtain ⟨a₃, a₄, hAnn_top⟩ := exists_compl_two_of_finrank_eq_three hr3 he₂_ne_ann
    let v : Fin 4 → L := ![u₁.1, e₂, a₃.1, a₄.1]
    have hV_le : V ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span htop_le1 (by
        intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
        exact Submodule.subset_span ⟨0, rfl⟩)
    have hAnn_le : Ann ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span hAnn_top (by
        rintro z (rfl | rfl | rfl); exacts [Submodule.subset_span ⟨1, rfl⟩,
          Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩])
    have hspan : ⊤ ≤ Submodule.span F (Set.range v) := hCompl.sup_eq_top ▸ sup_le hAnn_le hV_le
    have hu1_sq : u₁.1 * u₁.1 = e₂ := by rw [hB_mul, hBu11, one_smul]
    refine Or.inl ⟨equivBilinAlgOfSpan4 hdim (a12AddA01SqMul F) v hspan fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [v, Fin.sum_univ_four, hu1_sq, (he₂_ann _).1, (he₂_ann _).2,
        (a₃.2 _).1, (a₃.2 _).2, (a₄.2 _).1, (a₄.2 _).2]
  · -- Subcase r = 2, dim V = 2 -> AlgA13AddA01
    have hV2 : Module.finrank F (⊤ : Submodule F V) = 1 + 1 := by rw [finrank_top]; omega
    obtain ⟨u₁, U₁, _, hBu11, _, hBu1_orth, hfinU1, htop_le1, hnd1⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm hV2 hB_nd_top
    obtain ⟨u₂, U₂, hu₂_U1, hBu22, _, _, hfinU2, hU1_le, _⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm (hfinU1.trans (zero_add 1).symm) hnd1
    rw [Submodule.finrank_eq_zero.mp hfinU2, sup_bot_eq] at hU1_le
    have hV_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u₁, u₂} : Set V) :=
      htop_le1.trans (sup_le (Submodule.span_mono (by intro z hz; simp at hz; simp [hz]))
        (hU1_le.trans (Submodule.span_mono (by intro z hz; simp at hz; simp [hz]))))
    obtain ⟨a₄, hAnn_top⟩ := exists_compl_one_of_finrank_eq_two hr2 he₂_ne_ann
    let v : Fin 4 → L := ![u₁.1, e₂, u₂.1, a₄.1]
    have hV_le : V ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span hV_top (by
        rintro z (rfl | rfl)
        exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨2, rfl⟩])
    have hAnn_le : Ann ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span hAnn_top (by
        rintro z (rfl | rfl)
        exacts [Submodule.subset_span ⟨1, rfl⟩, Submodule.subset_span ⟨3, rfl⟩])
    have hspan : ⊤ ≤ Submodule.span F (Set.range v) := hCompl.sup_eq_top ▸ sup_le hAnn_le hV_le
    have hu1_sq : u₁.1 * u₁.1 = e₂ := by rw [hB_mul, hBu11, one_smul]
    have hu2_sq : u₂.1 * u₂.1 = e₂ := by rw [hB_mul, hBu22, one_smul]
    have hu12 : u₁.1 * u₂.1 = 0 := by rw [hB_mul, hBu1_orth u₂ hu₂_U1, zero_smul]
    have hu21 : u₂.1 * u₁.1 = 0 := by rw [hcomm, hu12]
    refine Or.inr (Or.inl ⟨equivBilinAlgOfSpan4 hdim (a13AddA01Mul F) v hspan fun i j ↦ ?_⟩)
    fin_cases i <;> fin_cases j <;>
      simp [v, Fin.sum_univ_four, hu1_sq, hu2_sq, hu12, hu21,
        (he₂_ann _).1, (he₂_ann _).2, (a₄.2 _).1, (a₄.2 _).2]
  · -- Subcase r = 1, dim V = 3 -> AlgA24
    have hV3 : Module.finrank F (⊤ : Submodule F V) = 2 + 1 := by rw [finrank_top]; omega
    obtain ⟨u₁, U₁, _, hBu11, _, hBu1_orth, hfinU1, htop_le1, hnd1⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm hV3 hB_nd_top
    obtain ⟨u₂, U₂, hu₂_U1, hBu22, hU2_le_U1, hBu2_orth, hfinU2, hU1_le, hnd2⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm hfinU1 hnd1
    obtain ⟨u₃, U₃, hu₃_U2, hBu33, _, _, hfinU3, hU2_le, _⟩ :=
      exists_unit_and_orthCompl h2 B hB_symm (hfinU2.trans (zero_add 1).symm) hnd2
    rw [Submodule.finrank_eq_zero.mp hfinU3, sup_bot_eq] at hU2_le
    have hV_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u₁, u₂, u₃} : Set V) :=
      htop_le1.trans (sup_le
        (Submodule.span_mono (by intro z hz; simp at hz; simp [hz]))
        (hU1_le.trans (sup_le
          (Submodule.span_mono (by intro z hz; simp at hz; simp [hz]))
          (hU2_le.trans (Submodule.span_mono (by intro z hz; simp at hz; simp [hz]))))))
    have hAnn_top : (⊤ : Submodule F Ann) ≤ Submodule.span F ({(⟨e₂, he₂_ann⟩ : Ann)} : Set Ann) :=
      top_le_span_singleton_of_finrank_eq_one hr1 he₂_ne_ann
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.isSquare (-1 : F)
    have hξ_sq : ξ * ξ = -1 := hξ.symm
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hξ_sq; exact one_ne_zero (neg_eq_zero.mp hξ_sq.symm)
    let e₁ : L := u₁.1
    let e₃ : L := (2 : F)⁻¹ • (u₂.1 + ξ • u₃.1)
    let e₄ : L := u₂.1 - ξ • u₃.1
    let v : Fin 4 → L := ![e₁, e₂, e₃, e₄]
    have he1_in : e₁ ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
    have he2_in : e₂ ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
    have he3_in : e₃ ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨2, rfl⟩
    have he4_in : e₄ ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨3, rfl⟩
    have hu2_in : u₂.1 ∈ Submodule.span F (Set.range v) := by
      have hadd : (u₂.1 + ξ • u₃.1) + (u₂.1 - ξ • u₃.1) = (2 : F) • u₂.1 := by
        rw [two_smul]; abel
      have hlin : u₂.1 = e₃ + (2 : F)⁻¹ • e₄ := by
        rw [show e₃ + (2 : F)⁻¹ • e₄ = (2 : F)⁻¹ • ((u₂.1 + ξ • u₃.1) + (u₂.1 - ξ • u₃.1)) from
          (smul_add _ _ _).symm, hadd, inv_smul_smul₀ h2]
      rw [hlin]
      exact Submodule.add_mem _ he3_in (Submodule.smul_mem _ _ he4_in)
    have hu3_in : u₃.1 ∈ Submodule.span F (Set.range v) := by
      have hsub : u₃.1 = ξ⁻¹ • (u₂.1 - e₄) := by simp [e₄, inv_smul_smul₀ hξ_ne]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu2_in he4_in)
    have hV_le : V ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span hV_top (by
        rintro z (rfl | rfl | rfl); exacts [he1_in, hu2_in, hu3_in])
    have hAnn_le : Ann ≤ Submodule.span F (Set.range v) :=
      submodule_le_span_of_top_le_span hAnn_top (by
        intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact he2_in)
    have hspan : ⊤ ≤ Submodule.span F (Set.range v) := hCompl.sup_eq_top ▸ sup_le hAnn_le hV_le
    have hu11 : u₁.1 * u₁.1 = e₂ := by rw [hB_mul, hBu11, one_smul]
    have hu22 : u₂.1 * u₂.1 = e₂ := by rw [hB_mul, hBu22, one_smul]
    have hu33 : u₃.1 * u₃.1 = e₂ := by rw [hB_mul, hBu33, one_smul]
    have hu12 : u₁.1 * u₂.1 = 0 := by rw [hB_mul, hBu1_orth u₂ hu₂_U1, zero_smul]
    have hu13 : u₁.1 * u₃.1 = 0 := by rw [hB_mul, hBu1_orth u₃ (hU2_le_U1 hu₃_U2), zero_smul]
    have hu23 : u₂.1 * u₃.1 = 0 := by rw [hB_mul, hBu2_orth u₃ hu₃_U2, zero_smul]
    have hu32 : u₃.1 * u₂.1 = 0 := by rw [hcomm, hu23]
    have hpair : ∀ a b : F, (u₂.1 + a • u₃.1) * (u₂.1 + b • u₃.1) = (1 + a * b) • e₂ := by
      intro a b
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, hu22, hu33, hu23, hu32, smul_zero, smul_zero, add_zero, zero_add,
        smul_smul, add_smul, one_smul]
    have he4_eq : e₄ = u₂.1 + (-ξ) • u₃.1 := by simp [e₄, sub_eq_add_neg]
    have he13 : e₁ * e₃ = 0 := by simp [e₁, e₃, mul_add, mul_smul_comm, hu12, hu13]
    have he14 : e₁ * e₄ = 0 := by simp [e₁, e₄, mul_sub, mul_smul_comm, hu12, hu13]
    have he31 : e₃ * e₁ = 0 := by rw [hcomm, he13]
    have he41 : e₄ * e₁ = 0 := by rw [hcomm, he14]
    have he33 : e₃ * e₃ = 0 := by
      have hc : 1 + ξ * ξ = 0 := by linear_combination hξ_sq
      rw [show e₃ = (2 : F)⁻¹ • (u₂.1 + ξ • u₃.1) from rfl, smul_mul_assoc, mul_smul_comm,
        hpair ξ ξ, hc, zero_smul, smul_zero, smul_zero]
    have he44 : e₄ * e₄ = 0 := by
      have hc : 1 + (-ξ) * (-ξ) = 0 := by linear_combination hξ_sq
      rw [he4_eq, hpair (-ξ) (-ξ), hc, zero_smul]
    have he34 : e₃ * e₄ = e₂ := by
      have hc : 1 + ξ * (-ξ) = 2 := by linear_combination -hξ_sq
      rw [show e₃ = (2 : F)⁻¹ • (u₂.1 + ξ • u₃.1) from rfl, he4_eq, smul_mul_assoc,
        hpair ξ (-ξ), hc, inv_smul_smul₀ h2]
    have he43 : e₄ * e₃ = e₂ := by rw [hcomm, he34]
    refine Or.inr (Or.inr ⟨equivBilinAlgOfSpan4 hdim (a24Mul F) v hspan fun i j ↦ ?_⟩)
    fin_cases i <;> fin_cases j <;>
      simp [v, e₁, Fin.sum_univ_four, hu11, he13, he31, he14, he41, he33, he44, he34, he43,
        (he₂_ann _).1, (he₂_ann _).2]

end CaseMulDimOne

section CaseMulDimGeTwo

private lemma mulSubmodule_le_span_pair_products {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (hcomm : ∀ x y : L, x * y = y * x)
    {V : Submodule F L} (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V)
    {u v : V} (hV_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u, v} : Set V)) :
    NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ ≤
      Submodule.span F ({u.1 * u.1, u.1 * v.1, v.1 * v.1} : Set L) := by
  let T : Set L := {u.1 * u.1, u.1 * v.1, v.1 * v.1}
  have hV_le : V ≤ Submodule.span F ({u.1, v.1} : Set L) :=
    submodule_le_span_of_top_le_span hV_top (by
      rintro z (rfl | rfl) <;> exact Submodule.subset_span (by simp))
  have hmul_mem : ∀ x ∈ Submodule.span F ({u.1, v.1} : Set L),
      ∀ y ∈ Submodule.span F ({u.1, v.1} : Set L), x * y ∈ Submodule.span F T := by
    intro x hx
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ y ∈ Submodule.span F ({u.1, v.1} : Set L), w * y ∈ Submodule.span F T)
      ?_ (fun y _ ↦ by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun w₁ w₂ _ _ ih₁ ih₂ y hy ↦ by
        rw [add_mul]; exact Submodule.add_mem _ (ih₁ y hy) (ih₂ y hy))
      (fun r w _ ih y hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (ih y hy)) hx
    rintro _ (rfl | rfl) y hy
    · refine Submodule.span_induction (p := fun z _ ↦ u.1 * z ∈ Submodule.span F T)
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r z _ hz ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hz) hy
      rintro _ (rfl | rfl) <;> exact Submodule.subset_span (by simp [T])
    · refine Submodule.span_induction (p := fun z _ ↦ v.1 * z ∈ Submodule.span F T)
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r z _ hz ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hz) hy
      rintro _ (rfl | rfl)
      · rw [hcomm v.1 u.1]; exact Submodule.subset_span (by simp [T])
      · exact Submodule.subset_span (by simp [T])
  rw [NonAssocAlg.mulSubmodule_le_iff]; intro x _ y _
  obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := exists_ann_compl_decomp hCompl x
  obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := exists_ann_compl_decomp hCompl y
  have hxy : (a₁ + w₁) * (a₂ + w₂) = w₁ * w₂ := by
    simp only [add_mul, mul_add, (ha₁ a₂).1, (ha₁ w₂).1, (ha₂ w₁).2, add_zero, zero_add]
  rw [hxy]; exact hmul_mem w₁ (hV_le hw₁) w₂ (hV_le hw₂)

private lemma equivAlgA14_of_isotropic_pair {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (hdim : Module.finrank F L = 4) (hcomm : ∀ x y : L, x * y = y * x)
    {V : Submodule F L} (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V)
    (hL2_eq_Ann : NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ =
      NonAssocAlg.annihilatorSubmodule F L)
    {u w : V} (hV_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u, w} : Set V))
    (hww : w.1 * w.1 = 0) : Nonempty (L ≃ₙₐ[F] AlgA14 F) := by
  let vec : Fin 4 → L := ![u.1, u.1 * u.1, w.1, u.1 * w.1]
  have hV_le : V ≤ Submodule.span F (Set.range vec) :=
    submodule_le_span_of_top_le_span hV_top (by
      rintro z (rfl | rfl); exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨2, rfl⟩])
  have hAnn_le : NonAssocAlg.annihilatorSubmodule F L ≤ Submodule.span F (Set.range vec) := by
    rw [← hL2_eq_Ann]
    refine (mulSubmodule_le_span_pair_products hcomm hCompl hV_top).trans (Submodule.span_le.mpr ?_)
    rintro z (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · rw [hww]; exact Submodule.zero_mem _
  have hspan : ⊤ ≤ Submodule.span F (Set.range vec) := hCompl.sup_eq_top ▸ sup_le hAnn_le hV_le
  have he2 : u.1 * u.1 ∈ NonAssocAlg.annihilatorSubmodule F L :=
    hL2_eq_Ann ▸ NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  have he4 : u.1 * w.1 ∈ NonAssocAlg.annihilatorSubmodule F L :=
    hL2_eq_Ann ▸ NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  have hwu : w.1 * u.1 = u.1 * w.1 := hcomm w.1 u.1
  refine ⟨equivBilinAlgOfSpan4 hdim (a14Mul F) vec hspan fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [vec, Fin.sum_univ_four, hww, hwu, (he2 _).1, (he2 _).2, (he4 _).1, (he4 _).2]

private lemma equivAlgA12AddA12_of_orth_pair {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (hdim : Module.finrank F L = 4) (hcomm : ∀ x y : L, x * y = y * x)
    {V : Submodule F L} (hCompl : IsCompl (NonAssocAlg.annihilatorSubmodule F L) V)
    (hL2_eq_Ann : NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ =
      NonAssocAlg.annihilatorSubmodule F L)
    {u v : V} (hV_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u, v} : Set V))
    (huv : u.1 * v.1 = 0) : Nonempty (L ≃ₙₐ[F] AlgA12AddA12 F) := by
  let vec : Fin 4 → L := ![u.1, u.1 * u.1, v.1, v.1 * v.1]
  have hV_le : V ≤ Submodule.span F (Set.range vec) :=
    submodule_le_span_of_top_le_span hV_top (by
      rintro z (rfl | rfl); exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨2, rfl⟩])
  have hAnn_le : NonAssocAlg.annihilatorSubmodule F L ≤ Submodule.span F (Set.range vec) := by
    rw [← hL2_eq_Ann]
    refine (mulSubmodule_le_span_pair_products hcomm hCompl hV_top).trans (Submodule.span_le.mpr ?_)
    rintro z (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [huv]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨3, rfl⟩
  have hspan : ⊤ ≤ Submodule.span F (Set.range vec) := hCompl.sup_eq_top ▸ sup_le hAnn_le hV_le
  have he2 : u.1 * u.1 ∈ NonAssocAlg.annihilatorSubmodule F L :=
    hL2_eq_Ann ▸ NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  have he4 : v.1 * v.1 ∈ NonAssocAlg.annihilatorSubmodule F L :=
    hL2_eq_Ann ▸ NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  have hvu : v.1 * u.1 = 0 := by rw [hcomm, huv]
  refine ⟨equivBilinAlgOfSpan4 hdim (a12AddA12Mul F) vec hspan fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [vec, Fin.sum_univ_four, huv, hvu, (he2 _).1, (he2 _).2, (he4 _).1, (he4 _).2]

private lemma classify_mulSubmodule_dim_ge_two {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F L = 4)
    (hcomm : ∀ x y : L, x * y = y * x)
    (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L)
    (hs2_ge : 2 ≤ Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤)) :
    Nonempty (L ≃ₙₐ[F] AlgA12AddA12 F) ∨ Nonempty (L ≃ₙₐ[F] AlgA14 F) := by
  set L2 := NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤
  set Ann := NonAssocAlg.annihilatorSubmodule F L
  have hL2_le_Ann : L2 ≤ Ann := mulSubmodule_le_annihilator_of_twoStep hnilp
  obtain ⟨V, hCompl⟩ := Submodule.exists_isCompl Ann
  have hr_ge : 2 ≤ Module.finrank F Ann := hs2_ge.trans (Submodule.finrank_mono hL2_le_Ann)
  have hr_add : Module.finrank F Ann + Module.finrank F V = 4 :=
    (Submodule.finrank_add_eq_of_isCompl hCompl).trans hdim
  have hV_ne_zero : Module.finrank F V ≠ 0 :=
    finrank_compl_ne_zero_of_mulSubmodule_pos hCompl (Nat.zero_lt_of_lt hs2_ge)
  have hV_ge_two : 2 ≤ Module.finrank F V := by
    by_contra! hV_lt
    have hV1 : Module.finrank F V = 1 := by omega
    let bV := Module.finBasisOfFinrankEq F V hV1
    let v : L := (bV 0 : L)
    have hL2_le_one : L2 ≤ Submodule.span F ({v * v} : Set L) := by
      rw [NonAssocAlg.mulSubmodule_le_iff]; intro x _ y _
      obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := exists_ann_compl_decomp hCompl x
      obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := exists_ann_compl_decomp hCompl y
      let c₁ : F := bV.repr ⟨w₁, hw₁⟩ 0
      let c₂ : F := bV.repr ⟨w₂, hw₂⟩ 0
      have hw₁_eq : w₁ = c₁ • v := by
        have hr := bV.sum_repr ⟨w₁, hw₁⟩; rw [Fin.sum_univ_one] at hr
        exact (congrArg Subtype.val hr).symm
      have hw₂_eq : w₂ = c₂ • v := by
        have hr := bV.sum_repr ⟨w₂, hw₂⟩; rw [Fin.sum_univ_one] at hr
        exact (congrArg Subtype.val hr).symm
      have hxy : (a₁ + w₁) * (a₂ + w₂) = (c₁ * c₂) • (v * v) := by
        simp only [add_mul, mul_add, (ha₁ a₂).1, (ha₁ w₂).1, (ha₂ w₁).2, add_zero, zero_add]
        rw [hw₁_eq, hw₂_eq, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hxy]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin_span : Module.finrank F (Submodule.span F ({v * v} : Set L)) ≤ 1 := by
      by_cases hvv : v * v = 0
      · rw [hvv, Submodule.span_zero_singleton, finrank_bot]; omega
      · rw [finrank_span_singleton hvv]
    have hs_le : Module.finrank F L2 ≤ 1 := (Submodule.finrank_mono hL2_le_one).trans hfin_span
    omega
  have hr2 : Module.finrank F Ann = 2 := by omega
  have hV2 : Module.finrank F V = 2 := by omega
  have hs2 : Module.finrank F L2 = 2 :=
    le_antisymm ((Submodule.finrank_mono hL2_le_Ann).trans hr2.le) hs2_ge
  have hL2_eq_Ann : L2 = Ann := Submodule.eq_of_le_of_finrank_eq hL2_le_Ann (hs2.trans hr2.symm)
  by_cases hiso : ∃ w : V, w ≠ 0 ∧ w.1 * w.1 = 0
  · obtain ⟨w, hw_ne, hww⟩ := hiso
    obtain ⟨u, hwu_top⟩ := exists_compl_one_of_finrank_eq_two hV2 hw_ne
    rw [Set.pair_comm] at hwu_top
    exact Or.inr (equivAlgA14_of_isotropic_pair hdim hcomm hCompl hL2_eq_Ann hwu_top hww)
  · push Not at hiso
    let bV := Module.finBasisOfFinrankEq F V hV2
    let u : V := bV 0
    let v : V := bV 1
    have huu_ne : u.1 * u.1 ≠ 0 := hiso u (bV.ne_zero 0)
    have hV_uv_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u, v} : Set V) := fun x _ ↦ by
      have hrepr := bV.sum_repr x; rw [Fin.sum_univ_two] at hrepr; rw [← hrepr]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [u])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v])))
    by_cases huv_dep : u.1 * v.1 ∈ Submodule.span F ({u.1 * u.1} : Set L)
    · rw [Submodule.mem_span_singleton] at huv_dep
      obtain ⟨c, hc⟩ := huv_dep
      let v' : V := v - c • u
      have hV_uv'_top : (⊤ : Submodule F V) ≤ Submodule.span F ({u, v'} : Set V) := by
        refine hV_uv_top.trans (Submodule.span_le.mpr ?_)
        rintro z (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · rw [show v = v' + c • u by simp [v']]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have huv' : u.1 * v'.1 = 0 := by
        change u.1 * (v.1 - c • u.1) = 0; rw [mul_sub, mul_smul_comm, ← hc, sub_self]
      exact Or.inl (equivAlgA12AddA12_of_orth_pair hdim hcomm hCompl hL2_eq_Ann hV_uv'_top huv')
    · let q₁ : L2 := ⟨u.1 * u.1, NonAssocAlg.mul_mem_mulSubmodule trivial trivial⟩
      let q₂ : L2 := ⟨u.1 * v.1, NonAssocAlg.mul_mem_mulSubmodule trivial trivial⟩
      have hq_li : LinearIndependent F ![q₁, q₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg; rw [Fin.sum_univ_two] at hg
        have hg_val : g 0 • (u.1 * u.1) + g 1 • (u.1 * v.1) = 0 := congrArg Subtype.val hg
        have hg1 : g 1 = 0 := by
          by_contra hg1_ne; apply huv_dep; rw [Submodule.mem_span_singleton]
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have h1 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg_val)
          simpa [inv_smul_smul₀ hg1_ne, smul_neg, neg_smul, smul_smul] using h1.symm
        rw [hg1, zero_smul, add_zero] at hg_val
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg_val).resolve_right huu_ne
        intro i; fin_cases i <;> assumption
      let bQ : Module.Basis (Fin 2) F L2 :=
        basisOfLinearIndependentOfCardEqFinrank hq_li (by simp [hs2])
      let q₃ : L2 := ⟨v.1 * v.1, NonAssocAlg.mul_mem_mulSubmodule trivial trivial⟩
      have hq₃_sum := bQ.sum_repr q₃
      rw [Fin.sum_univ_two] at hq₃_sum
      have hq₃_val : bQ.repr q₃ 0 • (bQ 0 : L) + bQ.repr q₃ 1 • (bQ 1 : L) = v.1 * v.1 :=
        congrArg Subtype.val hq₃_sum
      have hbQ0 : (bQ 0 : L) = u.1 * u.1 := by simp [bQ, q₁]
      have hbQ1 : (bQ 1 : L) = u.1 * v.1 := by simp [bQ, q₂]
      let α : F := bQ.repr q₃ 0
      let β : F := (2 : F)⁻¹ * bQ.repr q₃ 1
      have hvv_eq : v.1 * v.1 = α • (u.1 * u.1) + (2 * β) • (u.1 * v.1) := by
        have h2β : 2 * β = bQ.repr q₃ 1 := by
          simp only [β, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
        rw [hbQ0, hbQ1, ← h2β] at hq₃_val
        exact hq₃_val.symm
      have hbilin_shift : ∀ c₁ c₂ : F,
          (v.1 + c₁ • u.1) * (v.1 + c₂ • u.1) =
            (α + c₁ * c₂) • (u.1 * u.1) + (2 * β + c₁ + c₂) • (u.1 * v.1) := by
        intro c₁ c₂
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, hcomm v.1 u.1, smul_smul, hvv_eq]
        simp only [add_smul]; abel
      have hw_ne : v + (-β) • u ≠ 0 := fun hw0 ↦ by
        have hlin : (-β) • bV 0 + (1 : F) • bV 1 = 0 := by simpa [u, v, add_comm] using hw0
        have hli := Fintype.linearIndependent_iff.mp bV.linearIndependent ![(-β), 1]
          (by simpa [Fin.sum_univ_two] using hlin) 1
        simp at hli
      have hdisc_ne : α + β * β ≠ 0 := fun hdisc0 ↦
        hiso (v + (-β) • u) hw_ne <| by
          change (v.1 + (-β) • u.1) * (v.1 + (-β) • u.1) = 0
          rw [hbilin_shift (-β) (-β)]
          have hc1 : α + -β * -β = 0 := by linear_combination hdisc0
          have hc2 : 2 * β + -β + -β = 0 := by ring
          rw [hc1, hc2, zero_smul, zero_smul, add_zero]
      obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (α + β * β)
      have hδ_sq : δ * δ = α + β * β := hδ.symm
      have hδ_ne : δ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hδ_sq; exact hdisc_ne hδ_sq.symm
      let e₁ : V := v + (-β + δ) • u
      let e₃ : V := v + (-β - δ) • u
      have he13 : e₁.1 * e₃.1 = 0 := by
        change (v.1 + (-β + δ) • u.1) * (v.1 + (-β - δ) • u.1) = 0
        rw [hbilin_shift (-β + δ) (-β - δ)]
        have hc1 : α + (-β + δ) * (-β - δ) = 0 := by linear_combination -hδ_sq
        have hc2 : 2 * β + (-β + δ) + (-β - δ) = 0 := by ring
        rw [hc1, hc2, zero_smul, zero_smul, add_zero]
      have hV_e13_top : (⊤ : Submodule F V) ≤ Submodule.span F ({e₁, e₃} : Set V) := by
        have he1_in : e₁ ∈ Submodule.span F ({e₁, e₃} : Set V) := Submodule.subset_span (by simp)
        have he3_in : e₃ ∈ Submodule.span F ({e₁, e₃} : Set V) := Submodule.subset_span (by simp)
        have hdiff : e₁ - e₃ = (2 * δ) • u := by
          simp only [e₁, e₃, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
        have hu_in : u ∈ Submodule.span F ({e₁, e₃} : Set V) := by
          rw [show u = (2 * δ)⁻¹ • (e₁ - e₃) by rw [hdiff, inv_smul_smul₀ (mul_ne_zero h2 hδ_ne)]]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ he1_in he3_in)
        have hv_in : v ∈ Submodule.span F ({e₁, e₃} : Set V) := by
          rw [show v = e₁ - (-β + δ) • u by simp [e₁]]
          exact Submodule.sub_mem _ he1_in (Submodule.smul_mem _ _ hu_in)
        refine hV_uv_top.trans (Submodule.span_le.mpr ?_)
        rintro z (rfl | rfl); exacts [hu_in, hv_in]
      exact Or.inl (equivAlgA12AddA12_of_orth_pair hdim hcomm hCompl hL2_eq_Ann hV_e13_top he13)

end CaseMulDimGeTwo

/-- Every `4`-dimensional Mock-Lie algebra `L` over an algebraically closed field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0` is isomorphic as a non-unital `F`-algebra to one of the six
`4`-dimensional models in Table 1: `AbelianMockLie F 4`, `AlgA12AddA01Sq F`, `AlgA13AddA01 F`,
`AlgA12AddA12 F`, `AlgA14 F`, or `AlgA24 F`. -/
theorem classification_dim4 {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F L = 4) (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[F] AbelianMockLie F 4) ∨
      Nonempty (L ≃ₙₐ[F] AlgA12AddA01Sq F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA13AddA01 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA12AddA12 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA14 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA24 F) := by
  have hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L :=
    hml.isTwoStepNilpotentAlg_of_finrank_le_four h2 h3 hdim.le
  let L2 := NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤
  rcases Nat.lt_trichotomy (Module.finrank F L2) 1 with hs0 | hs1 | hs2
  · have hL2_bot : L2 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hs0)
    have hmul0 : ∀ x y : L, x * y = 0 := fun x y ↦ by
      have hmem : x * y ∈ L2 := NonAssocAlg.mul_mem_mulSubmodule trivial trivial
      rwa [hL2_bot, Submodule.mem_bot] at hmem
    let b := Module.finBasisOfFinrankEq F L hdim
    refine Or.inl ⟨equivBilinAlgOfBasis (abelianMul F 4) b fun i j k ↦ ?_⟩
    simp [hmul0]
  · rcases classify_mulSubmodule_dim_one h2 hdim hml.mul_comm hnilp hs1 with hA | hB | hE
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr (Or.inl hB))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hE))))
  · rcases classify_mulSubmodule_dim_ge_two h2 hdim hml.mul_comm hnilp hs2 with hC | hD
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hD))))

/-- Every non-abelian `4`-dimensional Mock-Lie algebra `L` over an algebraically closed field `F`
with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` is isomorphic as a non-unital `F`-algebra to one of the five
non-abelian `4`-dimensional models in Table 1: `AlgA12AddA01Sq F`, `AlgA13AddA01 F`,
`AlgA12AddA12 F`, `AlgA14 F`, or `AlgA24 F`. -/
theorem classification_dim4_nonabelian {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F L = 4) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[F] AlgA12AddA01Sq F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA13AddA01 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA12AddA12 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA14 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA24 F) := by
  rcases classification_dim4 h2 h3 hdim hml with h0 | hrest
  · obtain ⟨e⟩ := h0; obtain ⟨x, y, hxy⟩ := hne
    exact False.elim (hxy (e.injective (by rw [map_mul, abelianMockLie_mul_eq_zero, map_zero])))
  · exact hrest

/-- Every `4`-dimensional complex Mock-Lie algebra is isomorphic as a non-unital `ℂ`-algebra to
`AbelianMockLie ℂ 4`, `AlgA12AddA01Sq ℂ`, `AlgA13AddA01 ℂ`, `AlgA12AddA12 ℂ`, `AlgA14 ℂ`, or
`AlgA24 ℂ`. -/
theorem classification_dim4_complex {L : Type*}
    [NonUnitalNonAssocRing L] [Module ℂ L] [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [Module.Finite ℂ L] (hdim : Module.finrank ℂ L = 4) (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[ℂ] AbelianMockLie ℂ 4) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01Sq ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA13AddA01 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA12 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA14 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA24 ℂ) :=
  classification_dim4 (by norm_num) (by norm_num) hdim hml

/-- Every non-abelian `4`-dimensional complex Mock-Lie algebra is isomorphic as a non-unital
`ℂ`-algebra to `AlgA12AddA01Sq ℂ`, `AlgA13AddA01 ℂ`, `AlgA12AddA12 ℂ`, `AlgA14 ℂ`, or
`AlgA24 ℂ`. -/
theorem classification_dim4_nonabelian_complex {L : Type*}
    [NonUnitalNonAssocRing L] [Module ℂ L] [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [Module.Finite ℂ L] (hdim : Module.finrank ℂ L = 4) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01Sq ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA13AddA01 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA12 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA14 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA24 ℂ) :=
  classification_dim4_nonabelian (by norm_num) (by norm_num) hdim hml hne

end DimFourClassification

end Papers.arxiv_2504_15064
