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
# Classification of Low-Dimensional Mock-Lie Algebras (Dimensions 1 to 3)

Proves the isomorphism classification of Mock-Lie algebras of dimensions `1`, `2`, and `3`
summarized in Table 1 of `arXiv:2504.15064` (and used in Section 3 Theorems 3.1 and 3.2):

- **Dimension 1** (`classification_dim1`): over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
  every `1`-dimensional Mock-Lie algebra `L` has zero multiplication and satisfies
  `Nonempty (L ≃ₙₐ[F] AbelianMockLie F 1)` (`A_{0,1}`).
- **Dimension 2** (`classification_dim2`, `classification_dim2_nonabelian`): over any field `F`
  with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every `2`-dimensional Mock-Lie algebra `L` is isomorphic to
  `AbelianMockLie F 2` (`A_{0,1} ⊕ A_{0,1}`) or `AlgA12 F` (`A_{1,2}`), and every non-abelian one
  is isomorphic to `AlgA12 F`.
- **Dimension 3** (`classification_dim3`, `classification_dim3_nonabelian`): over any algebraically
  closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every `3`-dimensional Mock-Lie algebra `L`
  is isomorphic to `AbelianMockLie F 3` (`A_{0,1} ⊕ A_{0,1} ⊕ A_{0,1}`), `AlgA12AddA01 F`
  (`A_{1,2} ⊕ A_{0,1}`), or `AlgA13 F` (`A_{1,3}`), and every non-abelian one is isomorphic to
  `AlgA12AddA01 F` or `AlgA13 F`.
- **Complex specializations** (`classification_dim1_complex`, `classification_dim2_complex`,
  `classification_dim2_nonabelian_complex`, `classification_dim3_complex`,
  `classification_dim3_nonabelian_complex`): unconditional specializations over `ℂ`.

## Main declarations

- `Papers.arxiv_2504_15064.classification_dim1`,
  `Papers.arxiv_2504_15064.classification_dim1_complex`
- `Papers.arxiv_2504_15064.classification_dim2`,
  `Papers.arxiv_2504_15064.classification_dim2_nonabelian`,
  `Papers.arxiv_2504_15064.classification_dim2_complex`,
  `Papers.arxiv_2504_15064.classification_dim2_nonabelian_complex`
- `Papers.arxiv_2504_15064.classification_dim3`,
  `Papers.arxiv_2504_15064.classification_dim3_nonabelian`,
  `Papers.arxiv_2504_15064.classification_dim3_complex`,
  `Papers.arxiv_2504_15064.classification_dim3_nonabelian_complex`

## Source correspondence

- `main.tex`: Table 1 (`main.tex:243-265`), Theorem 3.1
  (`main.tex:268-277`), and Theorem 3.2 (`main.tex:303-323`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section Helpers

variable {F L : Type*} [Field F] [NonUnitalNonAssocRing L] [Module F L]
  [IsScalarTower F L L] [SMulCommClass F L L]

private noncomputable def equivAbelianOfMulEqZero [Module.Finite F L] {n : ℕ}
    (hdim : Module.finrank F L = n) (hzero : ∀ x y : L, x * y = 0) :
    L ≃ₙₐ[F] AbelianMockLie F n :=
  let b := Module.finBasisOfFinrankEq F L hdim
  equivBilinAlgOfBasis (abelianMul F n) b fun i j k ↦ by
    simp [hzero (b i) (b j)]

private lemma mulSubmodule_top_le_annihilator (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L) :
    NonAssocAlg.mulSubmodule F (⊤ : Submodule F L) ⊤ ≤ NonAssocAlg.annihilatorSubmodule F L :=
  NonAssocAlg.mulSubmodule_le_iff.mpr fun x _ y _ ↦
    NonAssocAlg.mem_annihilatorSubmodule_iff.mpr fun z ↦ ⟨(hnilp x y z).1, (hnilp z x y).2⟩

private lemma mul_mem_annihilator (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L) (x y : L) :
    x * y ∈ NonAssocAlg.annihilatorSubmodule F L :=
  mulSubmodule_top_le_annihilator hnilp (NonAssocAlg.mul_mem_mulSubmodule trivial trivial)

private lemma one_le_finrank_annihilator [Module.Finite F L]
    (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L) (hne : ∃ x y : L, x * y ≠ 0) :
    1 ≤ Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) := by
  refine Submodule.one_le_finrank_iff.mpr fun hbot ↦ ?_
  obtain ⟨x, y, hxy⟩ := hne
  have hmem := mul_mem_annihilator (F := F) hnilp x y
  rw [hbot, Submodule.mem_bot] at hmem
  exact hxy hmem

private lemma finrank_annihilator_lt [Module.Finite F L] (hne : ∃ x y : L, x * y ≠ 0) :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) < Module.finrank F L := by
  refine Submodule.finrank_lt fun htop ↦ ?_
  obtain ⟨x, y, hxy⟩ := hne
  have hx : x ∈ NonAssocAlg.annihilatorSubmodule F L := htop ▸ trivial
  exact hxy ((NonAssocAlg.mem_annihilatorSubmodule_iff.mp hx y).1)

private lemma exists_outside_annihilator_of_codim_one [Module.Finite F L]
    (hc : NonAssocAlg.IsCommutativeMul L) (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L)
    (hcodim : Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) + 1 = Module.finrank F L) :
    ∃ e₁ : L, e₁ ∉ NonAssocAlg.annihilatorSubmodule F L ∧
      e₁ * e₁ ∈ NonAssocAlg.annihilatorSubmodule F L ∧ e₁ * e₁ ≠ 0 := by
  set Ann := NonAssocAlg.annihilatorSubmodule F L
  have hne_top : Ann ≠ ⊤ := by
    intro htop
    have hf : Module.finrank F Ann = Module.finrank F L := by
      rw [htop, finrank_top]
    omega
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : L, e₁ ∉ Ann := by
    by_contra! hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  refine ⟨e₁, he₁, mul_mem_annihilator hnilp e₁ e₁, fun hsq ↦ he₁ ?_⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₁ (h0 ▸ Ann.zero_mem)
  have hinf : Submodule.span F ({e₁} : Set L) ⊓ Ann = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hv_span, hv_ann⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rw [Submodule.mem_bot]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      exact he₁ (by simpa [hc0] using Ann.smul_mem c⁻¹ hv_ann)
  have hsup : Submodule.span F ({e₁} : Set L) ⊔ Ann = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F ({e₁} : Set L)) Ann
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton he₁_ne] at hgrass
    omega
  rw [hc.mem_annihilatorSubmodule_iff]
  intro y
  have hy : y ∈ Submodule.span F ({e₁} : Set L) ⊔ Ann := hsup ▸ trivial
  obtain ⟨u, hu, a, ha, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [mul_add, mul_smul_comm, hsq, smul_zero, zero_add,
    (NonAssocAlg.mem_annihilatorSubmodule_iff.mp ha e₁).2]

end Helpers

/-! ### 1. Dimension 1 Classification -/

section Dim1

/-- Over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every `1`-dimensional Mock-Lie
algebra `L` has identically zero multiplication and is isomorphic to `AbelianMockLie F 1`. -/
theorem classification_dim1 {F L : Type*} [Field F] [NonUnitalNonAssocRing L] [Module F L]
    [IsScalarTower F L L] [SMulCommClass F L L] [Module.Finite F L]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F L = 1)
    (hml : NonAssocAlg.IsMockLieAlg L) :
    (∀ x y : L, x * y = 0) ∧ Nonempty (L ≃ₙₐ[F] AbelianMockLie F 1) := by
  have hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L :=
    hml.isTwoStepNilpotentAlg_of_finrank_le_four h2 h3 (by omega)
  let b : Module.Basis (Fin 1) F L := Module.finBasisOfFinrankEq F L hdim
  have hrepr_one : ∀ z : L, z = b.repr z 0 • b 0 := fun z ↦ by
    have hs := b.sum_repr z
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
    exact hs.symm
  have hb0_sq : b 0 * b 0 = 0 := by
    set c : F := b.repr (b 0 * b 0) 0
    have hsq : b 0 * b 0 = c • b 0 := hrepr_one (b 0 * b 0)
    have hcube : (b 0 * b 0) * b 0 = 0 := (hnilp (b 0) (b 0) (b 0)).1
    rw [hsq, smul_mul_assoc, hsq, smul_smul] at hcube
    have hc2 : c * c = 0 := (smul_eq_zero.mp hcube).resolve_right (b.ne_zero 0)
    rw [hsq, mul_self_eq_zero.mp hc2, zero_smul]
  have hzero : ∀ x y : L, x * y = 0 := fun x y ↦ by
    rw [hrepr_one x, hrepr_one y, smul_mul_assoc, mul_smul_comm, hb0_sq, smul_zero, smul_zero]
  exact ⟨hzero, ⟨equivAbelianOfMulEqZero hdim hzero⟩⟩

end Dim1

/-! ### 2. Dimension 2 Classification -/

section Dim2

/-- Over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every non-abelian `2`-dimensional
Mock-Lie algebra `L` is isomorphic to `AlgA12 F` (`A_{1,2}`). -/
theorem classification_dim2_nonabelian {F L : Type*} [Field F] [NonUnitalNonAssocRing L]
    [Module F L] [IsScalarTower F L L] [SMulCommClass F L L] [Module.Finite F L]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F L = 2)
    (hml : NonAssocAlg.IsMockLieAlg L) (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[F] AlgA12 F) := by
  have hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L :=
    hml.isTwoStepNilpotentAlg_of_finrank_le_four h2 h3 (by omega)
  have hlo := one_le_finrank_annihilator (F := F) hnilp hne
  have hhi := finrank_annihilator_lt (F := F) hne
  obtain ⟨e₁, he₁_not_ann, he₂_ann, he₂_ne⟩ :=
    exists_outside_annihilator_of_codim_one (F := F) hml.1 hnilp (by omega)
  set e₂ : L := e₁ * e₁
  have hli : LinearIndependent F ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hg
    have hg0 : g 0 = 0 := by
      by_contra hg0
      have he₁_eq : e₁ = (-(g 0)⁻¹ * g 1) • e₂ := by
        apply smul_right_injective L hg0
        dsimp only
        have hsc : g 0 * (-(g 0)⁻¹ * g 1) = -g 1 := by field_simp
        rw [smul_smul, hsc, neg_smul]
        exact eq_neg_of_add_eq_zero_left hg
      exact he₁_not_ann (he₁_eq ▸ (NonAssocAlg.annihilatorSubmodule F L).smul_mem _ he₂_ann)
    rw [hg0, zero_smul, zero_add] at hg
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right he₂_ne
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) F L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb00 : b 0 * b 0 = b 1 := by rw [hb0, hb1]
  have hb1_l : ∀ y : L, b 1 * y = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).1
  have hb1_r : ∀ y : L, y * b 1 = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).2
  refine ⟨equivBilinAlgOfBasis (a12Mul F) b fun i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hb00, hb1_l, hb1_r]

/-- Over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every `2`-dimensional Mock-Lie
algebra `L` is isomorphic either to `AbelianMockLie F 2` (`A_{0,1} ⊕ A_{0,1}`) or to `AlgA12 F`
(`A_{1,2}`). -/
theorem classification_dim2 {F L : Type*} [Field F] [NonUnitalNonAssocRing L] [Module F L]
    [IsScalarTower F L L] [SMulCommClass F L L] [Module.Finite F L]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F L = 2)
    (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[F] AbelianMockLie F 2) ∨ Nonempty (L ≃ₙₐ[F] AlgA12 F) := by
  by_cases hne : ∃ x y : L, x * y ≠ 0
  · exact Or.inr (classification_dim2_nonabelian h2 h3 hdim hml hne)
  · push Not at hne
    exact Or.inl ⟨equivAbelianOfMulEqZero hdim hne⟩

end Dim2

/-! ### 3. Dimension 3 Classification -/

section Dim3

private lemma classification_dim3_ann_two {F L : Type*} [Field F] [NonUnitalNonAssocRing L]
    [Module F L] [IsScalarTower F L L] [SMulCommClass F L L] [Module.Finite F L]
    (hc : NonAssocAlg.IsCommutativeMul L) (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L)
    (hdim : Module.finrank F L = 3)
    (hAnn2 : Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) = 2) :
    Nonempty (L ≃ₙₐ[F] AlgA12AddA01 F) := by
  obtain ⟨e₁, he₁_not_ann, he₂_ann, he₂_ne⟩ :=
    exists_outside_annihilator_of_codim_one (F := F) hc hnilp (by omega)
  set Ann := NonAssocAlg.annihilatorSubmodule F L
  set e₂ : L := e₁ * e₁
  have hex_e₃ : ∃ e₃ ∈ Ann, e₃ ∉ Submodule.span F ({e₂} : Set L) := by
    by_contra! hsub
    have hle : Ann ≤ Submodule.span F ({e₂} : Set L) := hsub
    have hfin := Submodule.finrank_mono hle
    rw [finrank_span_singleton he₂_ne] at hfin
    omega
  obtain ⟨e₃, he₃_ann, he₃_not_span⟩ := hex_e₃
  have hli : LinearIndependent F ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hg0 : g 0 = 0 := by
      by_contra hg0
      have he₁_mem : e₁ ∈ Ann := by
        have hsum_ann : g 1 • e₂ + g 2 • e₃ ∈ Ann :=
          Ann.add_mem (Ann.smul_mem _ he₂_ann) (Ann.smul_mem _ he₃_ann)
        have heq : g 0 • e₁ = -(g 1 • e₂ + g 2 • e₃) :=
          eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hg)
        have hsmul : (g 0)⁻¹ • (g 0 • e₁) ∈ Ann := by
          rw [heq]
          exact Ann.smul_mem _ (Ann.neg_mem hsum_ann)
        simpa [hg0] using hsmul
      exact he₁_not_ann he₁_mem
    rw [hg0, zero_smul, zero_add] at hg
    have hg2 : g 2 = 0 := by
      by_contra hg2
      have he₃_eq : e₃ = (-(g 2)⁻¹ * g 1) • e₂ := by
        apply smul_right_injective L hg2
        dsimp only
        have hsc : g 2 * (-(g 2)⁻¹ * g 1) = -g 1 := by field_simp
        rw [smul_smul, hsc, neg_smul]
        exact eq_neg_of_add_eq_zero_right hg
      exact he₃_not_span (Submodule.mem_span_singleton.mpr ⟨_, he₃_eq.symm⟩)
    rw [hg2, zero_smul, add_zero] at hg
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right he₂_ne
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) F L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb2 : b 2 = e₃ := by simp [b]
  have hb00 : b 0 * b 0 = b 1 := by rw [hb0, hb1]
  have hb1_l : ∀ y : L, b 1 * y = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).1
  have hb1_r : ∀ y : L, y * b 1 = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).2
  have hb2_l : ∀ y : L, b 2 * y = 0 :=
    fun y ↦ hb2 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₃_ann y).1
  have hb2_r : ∀ y : L, y * b 2 = 0 :=
    fun y ↦ hb2 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₃_ann y).2
  refine ⟨equivBilinAlgOfBasis (a12AddA01Mul F) b fun i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hb00, hb1_l, hb1_r, hb2_l, hb2_r]

private lemma classification_dim3_ann_one {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0)
    (hc : NonAssocAlg.IsCommutativeMul L) (hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L)
    (hdim : Module.finrank F L = 3)
    (hAnn1 : Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) = 1) :
    Nonempty (L ≃ₙₐ[F] AlgA13 F) := by
  set Ann := NonAssocAlg.annihilatorSubmodule F L
  let bAnn : Module.Basis (Fin 1) F Ann := Module.finBasisOfFinrankEq F Ann hAnn1
  let e₂ : L := (bAnn 0 : L)
  have he₂_ann : e₂ ∈ Ann := (bAnn 0).2
  have he₂_ne : e₂ ≠ 0 := fun h ↦ bAnn.ne_zero 0 (Subtype.ext h)
  let B : L →ₗ[F] L →ₗ[F] F :=
    { toFun := fun x ↦
        { toFun := fun y ↦ bAnn.repr ⟨x * y, mul_mem_annihilator hnilp x y⟩ 0
          map_add' := fun y₁ y₂ ↦ by
            have hsub : (⟨x * (y₁ + y₂), mul_mem_annihilator hnilp x (y₁ + y₂)⟩ : Ann) =
                ⟨x * y₁, mul_mem_annihilator hnilp x y₁⟩ +
                  ⟨x * y₂, mul_mem_annihilator hnilp x y₂⟩ :=
              Subtype.ext (mul_add x y₁ y₂)
            rw [hsub, map_add, Finsupp.add_apply]
          map_smul' := fun r y ↦ by
            have hsub : (⟨x * (r • y), mul_mem_annihilator hnilp x (r • y)⟩ : Ann) =
                r • ⟨x * y, mul_mem_annihilator hnilp x y⟩ :=
              Subtype.ext (mul_smul_comm r x y)
            rw [hsub, map_smul, Finsupp.smul_apply, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hsub : (⟨(x₁ + x₂) * y, mul_mem_annihilator hnilp (x₁ + x₂) y⟩ : Ann) =
            ⟨x₁ * y, mul_mem_annihilator hnilp x₁ y⟩ +
              ⟨x₂ * y, mul_mem_annihilator hnilp x₂ y⟩ :=
          Subtype.ext (add_mul x₁ x₂ y)
        rw [hsub, map_add, Finsupp.add_apply]
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have hsub : (⟨(r • x) * y, mul_mem_annihilator hnilp (r • x) y⟩ : Ann) =
            r • ⟨x * y, mul_mem_annihilator hnilp x y⟩ :=
          Subtype.ext (smul_mul_assoc r x y)
        rw [hsub, map_smul, Finsupp.smul_apply] }
  have hB_mul : ∀ x y : L, x * y = B x y • e₂ := fun x y ↦ by
    have hs := bAnn.sum_repr ⟨x * y, mul_mem_annihilator hnilp x y⟩
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
    exact (congrArg Subtype.val hs).symm
  have hB_symm : ∀ x y : L, B x y = B y x := fun x y ↦ by
    apply smul_left_injective F he₂_ne
    dsimp only
    rw [← hB_mul, ← hB_mul, hc x y]
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl Ann
  have hVdim : Module.finrank F V = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hV
    omega
  have hV_nondeg : ∀ u ∈ V, (∀ v ∈ V, B u v = 0) → u = 0 := by
    intro u hu huv
    have hu_ann : u ∈ Ann := by
      rw [hc.mem_annihilatorSubmodule_iff]
      intro y
      have hy : y ∈ Ann ⊔ V := hV.sup_eq_top ▸ trivial
      obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      rw [mul_add, (NonAssocAlg.mem_annihilatorSubmodule_iff.mp ha u).2, zero_add, hB_mul,
        huv v hv, zero_smul]
    have hmem : u ∈ Ann ⊓ V := ⟨hu_ann, hu⟩
    rw [hV.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  let bV : Module.Basis (Fin 2) F V := Module.finBasisOfFinrankEq F V hVdim
  have hex_u₁ : ∃ u₁ ∈ V, B u₁ u₁ ≠ 0 := by
    by_contra! hiso
    let u₀ : L := (bV 0 : L)
    have hu₀_zero : u₀ = 0 := hV_nondeg u₀ (bV 0).2 fun v hv ↦ by
      have hpol : B (u₀ + v) (u₀ + v) = 0 := hiso (u₀ + v) (V.add_mem (bV 0).2 hv)
      simp only [map_add, LinearMap.add_apply, hiso u₀ (bV 0).2, hiso v hv, hB_symm v u₀,
        zero_add, add_zero] at hpol
      rw [← two_mul] at hpol
      exact (mul_eq_zero.mp hpol).resolve_left h2
    exact bV.ne_zero 0 (Subtype.ext hu₀_zero)
  obtain ⟨u₁, hu₁_V, hu₁_ne⟩ := hex_u₁
  obtain ⟨s₁, hs₁⟩ := IsAlgClosed.isSquare (B u₁ u₁)⁻¹
  let e₁ : L := s₁ • u₁
  have he₁_V : e₁ ∈ V := V.smul_mem s₁ hu₁_V
  have hBe₁ : B e₁ e₁ = 1 := by
    simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hs₁, inv_mul_cancel₀ hu₁_ne]
  have hex_u₃ : ∃ u₃ ∈ V, u₃ ≠ 0 ∧ B e₁ u₃ = 0 := by
    let w : Fin 2 → L := fun i ↦ (bV i : L) - B e₁ (bV i : L) • e₁
    have hw_V : ∀ i : Fin 2, w i ∈ V :=
      fun i ↦ V.sub_mem (bV i).2 (V.smul_mem _ he₁_V)
    have hw_orth : ∀ i : Fin 2, B e₁ (w i) = 0 := fun i ↦ by
      simp [w, hBe₁]
    by_cases hw0 : w 0 ≠ 0
    · exact ⟨w 0, hw_V 0, hw0, hw_orth 0⟩
    · push Not at hw0
      refine ⟨w 1, hw_V 1, ?_, hw_orth 1⟩
      intro hw1
      set c₀ : F := B e₁ (bV 0 : L)
      set c₁ : F := B e₁ (bV 1 : L)
      let e₁V : V := ⟨e₁, he₁_V⟩
      have hbV0 : bV 0 = c₀ • e₁V := Subtype.ext (sub_eq_zero.mp hw0)
      have hbV1 : bV 1 = c₁ • e₁V := Subtype.ext (sub_eq_zero.mp hw1)
      have hrel : c₁ • bV 0 - c₀ • bV 1 = 0 := by
        rw [hbV0, hbV1, smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
      have hcoord := congrArg (fun z : V ↦ bV.repr z 1) hrel
      simp only [map_sub, map_smul, map_zero, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, bV.repr_self, smul_eq_mul] at hcoord
      have h01 : (Finsupp.single (0 : Fin 2) (1 : F)) 1 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h11 : (Finsupp.single (1 : Fin 2) (1 : F)) 1 = 1 :=
        Finsupp.single_eq_same
      rw [h01, h11, mul_zero, mul_one, zero_sub, neg_eq_zero] at hcoord
      rw [hcoord, zero_smul] at hbV0
      exact bV.ne_zero 0 hbV0
  obtain ⟨u₃, hu₃_V, hu₃_ne, he₁u₃_orth⟩ := hex_u₃
  have hliV : LinearIndependent F ![((⟨e₁, he₁_V⟩ : V)), ⟨u₃, hu₃_V⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hg
    have hgL : g 0 • e₁ + g 1 • u₃ = 0 := congrArg Subtype.val hg
    have hg0 : g 0 = 0 := by
      have happ := congrArg (B e₁) hgL
      simpa [hBe₁, he₁u₃_orth] using happ
    rw [hg0, zero_smul, zero_add] at hgL
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hgL).resolve_right hu₃_ne
    intro i; fin_cases i <;> assumption
  let bOrth : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hliV (by simp [hVdim])
  have hBu₃_ne : B u₃ u₃ ≠ 0 := by
    intro hBu₃
    have hu₃e₁_orth : B u₃ e₁ = 0 := by rw [hB_symm, he₁u₃_orth]
    have hu₃_zero : u₃ = 0 := hV_nondeg u₃ hu₃_V fun v hv ↦ by
      have hv_eq := bOrth.sum_repr ⟨v, hv⟩
      rw [Fin.sum_univ_two] at hv_eq
      have hvL : v = bOrth.repr ⟨v, hv⟩ 0 • e₁ + bOrth.repr ⟨v, hv⟩ 1 • u₃ := by
        simpa [bOrth] using (congrArg Subtype.val hv_eq).symm
      rw [hvL, (B u₃).map_add, (B u₃).map_smul _ e₁, (B u₃).map_smul _ u₃, hu₃e₁_orth, hBu₃,
        smul_zero, smul_zero, add_zero]
    exact hu₃_ne hu₃_zero
  obtain ⟨s₃, hs₃⟩ := IsAlgClosed.isSquare (B u₃ u₃)⁻¹
  let e₃ : L := s₃ • u₃
  have he₃_V : e₃ ∈ V := V.smul_mem s₃ hu₃_V
  have hBe₃ : B e₃ e₃ = 1 := by
    simp only [e₃, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hs₃, inv_mul_cancel₀ hBu₃_ne]
  have he₁e₃_orth : B e₁ e₃ = 0 := by simp [e₃, he₁u₃_orth]
  have he₃e₁_orth : B e₃ e₁ = 0 := by rw [hB_symm, he₁e₃_orth]
  have hliL : LinearIndependent F ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hg1_e₂ : g 1 • e₂ = -(g 0 • e₁ + g 2 • e₃) := by
      apply eq_neg_of_add_eq_zero_left
      calc g 1 • e₂ + (g 0 • e₁ + g 2 • e₃)
          = g 0 • e₁ + g 1 • e₂ + g 2 • e₃ := by abel
        _ = 0 := hg
    have hmem_inf : g 1 • e₂ ∈ Ann ⊓ V := by
      refine ⟨Ann.smul_mem _ he₂_ann, ?_⟩
      rw [hg1_e₂]
      exact V.neg_mem (V.add_mem (V.smul_mem _ he₁_V) (V.smul_mem _ he₃_V))
    rw [hV.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hmem_inf).resolve_right he₂_ne
    rw [hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := by
      have happ := congrArg (B e₁) hg
      simpa [hBe₁, he₁e₃_orth] using happ
    have hg2 : g 2 = 0 := by
      have happ := congrArg (B e₃) hg
      simpa [hBe₃, he₃e₁_orth] using happ
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) F L :=
    basisOfLinearIndependentOfCardEqFinrank hliL (by simp [hdim])
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb2 : b 2 = e₃ := by simp [b]
  have hb1_l : ∀ y : L, b 1 * y = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).1
  have hb1_r : ∀ y : L, y * b 1 = 0 :=
    fun y ↦ hb1 ▸ (NonAssocAlg.mem_annihilatorSubmodule_iff.mp he₂_ann y).2
  have hb00 : b 0 * b 0 = b 1 := by rw [hb0, hB_mul, hBe₁, one_smul, hb1]
  have hb22 : b 2 * b 2 = b 1 := by rw [hb2, hB_mul, hBe₃, one_smul, hb1]
  have hb02 : b 0 * b 2 = 0 := by rw [hb0, hb2, hB_mul, he₁e₃_orth, zero_smul]
  have hb20 : b 2 * b 0 = 0 := by rw [hb2, hb0, hB_mul, he₃e₁_orth, zero_smul]
  refine ⟨equivBilinAlgOfBasis (a13Mul F) b fun i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hb00, hb22, hb02, hb20, hb1_l, hb1_r]

/-- Over any algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every
non-abelian `3`-dimensional Mock-Lie algebra `L` is isomorphic either to `AlgA12AddA01 F`
(`A_{1,2} ⊕ A_{0,1}`) or to `AlgA13 F` (`A_{1,3}`). -/
theorem classification_dim3_nonabelian {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F L = 3)
    (hml : NonAssocAlg.IsMockLieAlg L) (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[F] AlgA12AddA01 F) ∨ Nonempty (L ≃ₙₐ[F] AlgA13 F) := by
  have hnilp : NonAssocAlg.IsTwoStepNilpotentAlg L :=
    hml.isTwoStepNilpotentAlg_of_finrank_le_four h2 h3 (by omega)
  have hlo := one_le_finrank_annihilator (F := F) hnilp hne
  have hhi := finrank_annihilator_lt (F := F) hne
  have hcases : Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) = 2 ∨
      Module.finrank F (NonAssocAlg.annihilatorSubmodule F L) = 1 := by omega
  rcases hcases with hAnn2 | hAnn1
  · exact Or.inl (classification_dim3_ann_two hml.1 hnilp hdim hAnn2)
  · exact Or.inr (classification_dim3_ann_one h2 hml.1 hnilp hdim hAnn1)

/-- Over any algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every
`3`-dimensional Mock-Lie algebra `L` is isomorphic to `AbelianMockLie F 3`
(`A_{0,1} ⊕ A_{0,1} ⊕ A_{0,1}`), `AlgA12AddA01 F` (`A_{1,2} ⊕ A_{0,1}`), or `AlgA13 F`
(`A_{1,3}`). -/
theorem classification_dim3 {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F L = 3)
    (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[F] AbelianMockLie F 3) ∨ Nonempty (L ≃ₙₐ[F] AlgA12AddA01 F) ∨
      Nonempty (L ≃ₙₐ[F] AlgA13 F) := by
  by_cases hne : ∃ x y : L, x * y ≠ 0
  · exact Or.inr (classification_dim3_nonabelian h2 h3 hdim hml hne)
  · push Not at hne
    exact Or.inl ⟨equivAbelianOfMulEqZero hdim hne⟩

end Dim3

/-! ### 4. Specializations Over `ℂ` -/

section ComplexSpecializations

/-- Every `1`-dimensional complex Mock-Lie algebra has zero multiplication and is isomorphic to
`AbelianMockLie ℂ 1` (`A_{0,1}`). -/
theorem classification_dim1_complex {L : Type*} [NonUnitalNonAssocRing L] [Module ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] [Module.Finite ℂ L]
    (hdim : Module.finrank ℂ L = 1) (hml : NonAssocAlg.IsMockLieAlg L) :
    (∀ x y : L, x * y = 0) ∧ Nonempty (L ≃ₙₐ[ℂ] AbelianMockLie ℂ 1) :=
  classification_dim1 (by norm_num) (by norm_num) hdim hml

/-- Every `2`-dimensional complex Mock-Lie algebra is isomorphic either to `AbelianMockLie ℂ 2`
(`A_{0,1} ⊕ A_{0,1}`) or to `AlgA12 ℂ` (`A_{1,2}`). -/
theorem classification_dim2_complex {L : Type*} [NonUnitalNonAssocRing L] [Module ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] [Module.Finite ℂ L]
    (hdim : Module.finrank ℂ L = 2) (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[ℂ] AbelianMockLie ℂ 2) ∨ Nonempty (L ≃ₙₐ[ℂ] AlgA12 ℂ) :=
  classification_dim2 (by norm_num) (by norm_num) hdim hml

/-- Every non-abelian `2`-dimensional complex Mock-Lie algebra is isomorphic to `AlgA12 ℂ`
(`A_{1,2}`). -/
theorem classification_dim2_nonabelian_complex {L : Type*} [NonUnitalNonAssocRing L] [Module ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] [Module.Finite ℂ L]
    (hdim : Module.finrank ℂ L = 2) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[ℂ] AlgA12 ℂ) :=
  classification_dim2_nonabelian (by norm_num) (by norm_num) hdim hml hne

/-- Every `3`-dimensional complex Mock-Lie algebra is isomorphic to `AbelianMockLie ℂ 3`
(`A_{0,1} ⊕ A_{0,1} ⊕ A_{0,1}`), `AlgA12AddA01 ℂ` (`A_{1,2} ⊕ A_{0,1}`), or `AlgA13 ℂ`
(`A_{1,3}`). -/
theorem classification_dim3_complex {L : Type*} [NonUnitalNonAssocRing L] [Module ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] [Module.Finite ℂ L]
    (hdim : Module.finrank ℂ L = 3) (hml : NonAssocAlg.IsMockLieAlg L) :
    Nonempty (L ≃ₙₐ[ℂ] AbelianMockLie ℂ 3) ∨ Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01 ℂ) ∨
      Nonempty (L ≃ₙₐ[ℂ] AlgA13 ℂ) :=
  classification_dim3 (by norm_num) (by norm_num) hdim hml

/-- Every non-abelian `3`-dimensional complex Mock-Lie algebra is isomorphic either to
`AlgA12AddA01 ℂ` (`A_{1,2} ⊕ A_{0,1}`) or to `AlgA13 ℂ` (`A_{1,3}`). -/
theorem classification_dim3_nonabelian_complex {L : Type*} [NonUnitalNonAssocRing L] [Module ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] [Module.Finite ℂ L]
    (hdim : Module.finrank ℂ L = 3) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01 ℂ) ∨ Nonempty (L ≃ₙₐ[ℂ] AlgA13 ℂ) :=
  classification_dim3_nonabelian (by norm_num) (by norm_num) hdim hml hne

end ComplexSpecializations

end Papers.arxiv_2504_15064
