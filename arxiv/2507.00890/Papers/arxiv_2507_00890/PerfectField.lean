module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "Une remarque sur l'invariant
   de Arf", arXiv:2507.00890, https://arxiv.org/abs/2507.00890. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00890/README.md.
-/

public import PaperLib.FieldTheory.PurelyInseparable.ArtinSchreier
public import PaperLib.FieldTheory.QuadraticForm.CharFreeWitt
public import PaperLib.LinearAlgebra.BilinearForm.Metabolic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Quadratic Forms and the `Parf` Isomorphism over Perfect Fields of Characteristic 2

This module formalizes Sections 1–3 of Alexis Marin, *Une remarque sur l'invariant de Arf*
(`arXiv:2507.00890`):

1. **Section 1 (*Conoyau d'Artin–Schreier et extensions radicielles*)**: invariance of the
   Artin–Schreier cokernel `k / ℘_k(k)` (`Field.ArtinSchreierCoker k p`) under purely inseparable
   field extensions (`lemme0`).
2. **Section 2 (*Vocabulaire du formalisme de Witt*)**: connects Marin's monoid-quotient
   characterization of the quadratic Witt group `WQ(k)` by neutral quadratic forms to the
   canonical carrier `QuadraticForm.PolarWittGroup k`
   (`polarWittClass_eq_iff_exists_neutral_prod_equivalent`).
3. **Section 3 (*Formes quadratiques sur un corps parfait de caractéristique 2*)**: over a perfect
   field `K` of characteristic `2`, proves that the polar bilinear form `b` of any
   finite-dimensional polar-regular quadratic form `q` is alternating and admits a `b`-Lagrangian
   `L`, that `√q` is `K`-linear on `L`, constructs Wu vectors `ω` of `L` (`IsWuVector`) unique
   modulo `L`, proves **Lemme 1** (`lemme1`) describing the values `q(ω + l)` as `l` ranges over
   `L`, shows that any two `b`-Lagrangians share a common Wu vector (`exists_common_isWuVector`),
   and constructs Marin's additive isomorphism
   `parf : QuadraticForm.PolarWittGroup K ≃+ Field.ArtinSchreierCoker K 2` (**Proposition**),
   proving injectivity via anisotropic representatives and surjectivity via the binary test forms
   `parfModelForm K λ`.

## Main declarations

- `Papers.arxiv_2507_00890.lemme0`: invariance of `Field.ArtinSchreierCoker` under purely
  inseparable extensions (Section 1, Lemme 0).
- `Papers.arxiv_2507_00890.polarWittClass_eq_iff_exists_neutral_prod_equivalent`: equivalence of
  the Witt-group relation with stabilization by neutral forms (Section 2).
- `Papers.arxiv_2507_00890.invFrobenius`, `Papers.arxiv_2507_00890.sqrtQuadraticLinearMap`,
  `Papers.arxiv_2507_00890.IsWuVector`, `Papers.arxiv_2507_00890.exists_isWuVector`,
  `Papers.arxiv_2507_00890.isWuVector_iff_sub_mem`: inverse Frobenius `√·`, linearity of `√q` on
  a `b`-Lagrangian, and Wu vectors.
- `Papers.arxiv_2507_00890.lemme1`: image of `l ↦ q(ω + l)` on a `b`-Lagrangian `L`
  (Section 3, Lemme 1).
- `Papers.arxiv_2507_00890.exists_common_isWuVector`,
  `Papers.arxiv_2507_00890.parfModelForm`, `Papers.arxiv_2507_00890.parf`,
  `Papers.arxiv_2507_00890.parf_polarWittClass_eq_of_isWuVector`: common Wu vector theorem,
  surjectivity model forms, and the isomorphism `Parf : WQ(K) ≃+ K / ℘(K)` (Section 3,
  Proposition).

## Source correspondence

- `Arf.tex` (`arXiv:2507.00890`):
  - Section 1 (`Arf.tex:179–205`), **Lemme 0** (`Arf.tex:189–193`): `lemme0`, `lemme0_mk`.
  - Section 2 (`Arf.tex:208–225`): `polarWittClass_eq_iff_exists_neutral_prod_equivalent`.
  - Section 3 (`Arf.tex:228–308`):
    - Alternating polar form & existence of a `b`-Lagrangian (`Arf.tex:234–238`):
      `polarBilin_isAlt_of_charTwo`, `isLagrangian_span_inl_of_toMatrix_eq_J`,
      `exists_polarLagrangian_of_charTwo`.
    - Linearity of `√q` on `L` & Wu vectors (`Arf.tex:238–256`): `invFrobenius`,
      `sqrtQuadraticLinearMap`, `IsWuVector`, `exists_isWuVector`, `isWuVector_iff_sub_mem`,
      `apply_add_of_isWuVector`.
    - **Lemme 1** (`Arf.tex:257–261`): `lemme1`.
    - **Proposition** (`Arf.tex:265–307`): `exists_common_isWuVector`, `parfModelForm`, `parf`,
      `parf_polarWittClass_eq_of_isWuVector`, `parf_polarWittClass_parfModelForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00890

open QuadraticMap QuadraticForm LinearMap PaperLib.LinearMap

/-! ### Section 1: Artin–Schreier Cokernel and Purely Inseparable Extensions -/

section Section1

/-- **Lemme 0** (`Arf.tex:189–193`): a purely inseparable field extension `k ↪ K` of prime
characteristic `p` induces an additive isomorphism
`Field.ArtinSchreierCoker k p ≃+ Field.ArtinSchreierCoker K p` between Artin–Schreier cokernels. -/
def lemme0 (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    Field.ArtinSchreierCoker k p ≃+ Field.ArtinSchreierCoker K p :=
  Field.ArtinSchreierCoker.algebraMapEquiv k K p

/-- Definitional unfolding of `lemme0`. -/
theorem lemme0_def (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    lemme0 k K p = Field.ArtinSchreierCoker.algebraMapEquiv k K p := by
  rfl

/-- On coset representatives, `lemme0` sends `[a]` to `[algebraMap k K a]`. -/
@[simp]
theorem lemme0_mk (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] [IsPurelyInseparable k K] (a : k) :
    lemme0 k K p (Field.artinSchreierCokerMk k p a) =
      Field.artinSchreierCokerMk K p (algebraMap k K a) :=
  Field.ArtinSchreierCoker.algebraMapEquiv_mk k K p a

/-- The inverse of `lemme0` recovers `[a]` from `[algebraMap k K a]`. -/
@[simp]
theorem lemme0_symm_mk_algebraMap (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] (a : k) :
    (lemme0 k K p).symm (Field.artinSchreierCokerMk K p (algebraMap k K a)) =
      Field.artinSchreierCokerMk k p a :=
  Field.ArtinSchreierCoker.algebraMapEquiv_symm_mk_algebraMap k K p a

end Section1

/-! ### Section 2: Vocabulary of the Witt Formalism -/

section Section2

universe u v w

/-- **Monoid-quotient characterization of `PolarWittGroup`** (`Arf.tex:221–224`): two
finite-dimensional polar-regular quadratic forms `Q₁`, `Q₂` over a field `k` represent the same
class in `QuadraticForm.PolarWittGroup k` if and only if they become isometric after orthogonal
addition of finite-dimensional neutral quadratic forms. -/
theorem polarWittClass_eq_iff_exists_neutral_prod_equivalent {k : Type u} [Field k]
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {Q₁ : QuadraticForm k V₁} {Q₂ : QuadraticForm k V₂}
    (hQ₁ : Q₁.IsPolarRegular) (hQ₂ : Q₂.IsPolarRegular) :
    polarWittClass Q₁ hQ₁ = polarWittClass Q₂ hQ₂ ↔
      ∃ (n₁ n₂ : ℕ) (H₁ : QuadraticForm k (Fin n₁ → k)) (H₂ : QuadraticForm k (Fin n₂ → k)),
        H₁.IsNeutral ∧ H₂.IsNeutral ∧ (Q₁.prod H₁).Equivalent (Q₂.prod H₂) := by
  constructor
  · intro heq
    obtain ⟨A₁, N₁, _, _, hRegA₁, hAniA₁, hNeutN₁, ⟨e₁⟩⟩ := exists_anisotropic_prod_neutral hQ₁
    obtain ⟨A₂, N₂, _, _, hRegA₂, hAniA₂, hNeutN₂, ⟨e₂⟩⟩ := exists_anisotropic_prod_neutral hQ₂
    have hCoreEq : polarWittClass (Q₁.restrict A₁) hRegA₁ =
        polarWittClass (Q₂.restrict A₂) hRegA₂ := by
      have h1 : polarWittClass Q₁ hQ₁ = polarWittClass (Q₁.restrict A₁) hRegA₁ := by
        rw [polarWittClass_eq_of_isometryEquiv e₁ hQ₁,
          polarWittClass_prod hRegA₁ hNeutN₁.isPolarRegular,
          (polarWittClass_eq_zero_iff hNeutN₁.isPolarRegular).mpr hNeutN₁, add_zero]
      have h2 : polarWittClass Q₂ hQ₂ = polarWittClass (Q₂.restrict A₂) hRegA₂ := by
        rw [polarWittClass_eq_of_isometryEquiv e₂ hQ₂,
          polarWittClass_prod hRegA₂ hNeutN₂.isPolarRegular,
          (polarWittClass_eq_zero_iff hNeutN₂.isPolarRegular).mpr hNeutN₂, add_zero]
      rw [← h1, ← h2, heq]
    obtain ⟨eA⟩ := (polarWittClass_eq_iff_equivalent_of_anisotropic hRegA₁ hAniA₁ hRegA₂ hAniA₂).mp
      hCoreEq
    let bN₁ := Module.finBasis k N₁
    let bN₂ := Module.finBasis k N₂
    let H₁ : QuadraticForm k (Fin (Module.finrank k N₂) → k) :=
      (Q₂.restrict N₂).comp bN₂.equivFun.symm.toLinearMap
    let H₂ : QuadraticForm k (Fin (Module.finrank k N₁) → k) :=
      (Q₁.restrict N₁).comp bN₁.equivFun.symm.toLinearMap
    let eH₁ : (Q₂.restrict N₂).IsometryEquiv H₁ :=
      { toLinearEquiv := bN₂.equivFun
        map_app' := fun x ↦ by
          change (Q₂.restrict N₂) (bN₂.equivFun.symm (bN₂.equivFun x)) = (Q₂.restrict N₂) x
          rw [LinearEquiv.symm_apply_apply] }
    let eH₂ : (Q₁.restrict N₁).IsometryEquiv H₂ :=
      { toLinearEquiv := bN₁.equivFun
        map_app' := fun x ↦ by
          change (Q₁.restrict N₁) (bN₁.equivFun.symm (bN₁.equivFun x)) = (Q₁.restrict N₁) x
          rw [LinearEquiv.symm_apply_apply] }
    refine ⟨Module.finrank k N₂, Module.finrank k N₁, H₁, H₂,
      eH₁.isNeutral_iff.mp hNeutN₂, eH₂.isNeutral_iff.mp hNeutN₁, ?_⟩
    let step1 : (Q₁.prod H₁).IsometryEquiv
        (((Q₁.restrict A₁).prod (Q₁.restrict N₁)).prod (Q₂.restrict N₂)) :=
      e₁.prod eH₁.symm
    let step2 : (((Q₁.restrict A₁).prod (Q₁.restrict N₁)).prod (Q₂.restrict N₂)).IsometryEquiv
        (((Q₁.restrict A₁).prod (Q₂.restrict N₂)).prod (Q₁.restrict N₁)) :=
      ((IsometryEquiv.prodAssoc _ _ _).trans
        ((QuadraticMap.IsometryEquiv.refl _).prod (IsometryEquiv.prodComm _ _))).trans
          (IsometryEquiv.prodAssoc _ _ _).symm
    let step3 : (((Q₁.restrict A₁).prod (Q₂.restrict N₂)).prod (Q₁.restrict N₁)).IsometryEquiv
        (((Q₂.restrict A₂).prod (Q₂.restrict N₂)).prod (Q₁.restrict N₁)) :=
      (eA.prod (QuadraticMap.IsometryEquiv.refl _)).prod (QuadraticMap.IsometryEquiv.refl _)
    let step4 : (((Q₂.restrict A₂).prod (Q₂.restrict N₂)).prod (Q₁.restrict N₁)).IsometryEquiv
        (Q₂.prod H₂) :=
      e₂.symm.prod eH₂
    exact ⟨((step1.trans step2).trans step3).trans step4⟩
  · rintro ⟨n₁, n₂, H₁, H₂, hH₁, hH₂, ⟨e⟩⟩
    have h1 : polarWittClass (Q₁.prod H₁) (hQ₁.prod hH₁.isPolarRegular) =
        polarWittClass Q₁ hQ₁ := by
      rw [polarWittClass_prod hQ₁ hH₁.isPolarRegular,
        (polarWittClass_eq_zero_iff hH₁.isPolarRegular).mpr hH₁, add_zero]
    have h2 : polarWittClass (Q₂.prod H₂) (hQ₂.prod hH₂.isPolarRegular) =
        polarWittClass Q₂ hQ₂ := by
      rw [polarWittClass_prod hQ₂ hH₂.isPolarRegular,
        (polarWittClass_eq_zero_iff hH₂.isPolarRegular).mpr hH₂, add_zero]
    rw [← h1, ← h2]
    exact polarWittClass_eq_of_isometryEquiv e (hQ₁.prod hH₁.isPolarRegular)

/-- On a finite-dimensional space with a nondegenerate reflexive bilinear form `B`,
`(L₁ ⊓ L₂)^⊥ = L₁^⊥ ⊔ L₂^⊥` (`Arf.tex:289`). -/
theorem orthogonal_inf_eq_sup_orthogonal {k : Type*} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {B : LinearMap.BilinForm k V} (hRefl : B.IsRefl)
    (hnd : B.Nondegenerate) (L₁ L₂ : Submodule k V) :
    B.orthogonal (L₁ ⊓ L₂) = B.orthogonal L₁ ⊔ B.orthogonal L₂ := by
  have hle : B.orthogonal L₁ ⊔ B.orthogonal L₂ ≤ B.orthogonal (L₁ ⊓ L₂) :=
    sup_le (B.orthogonal_le inf_le_left) (B.orthogonal_le inf_le_right)
  have hbot : B.orthogonal ⊤ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact hnd.2 x fun y ↦ (BilinForm.mem_orthogonal_iff.mp hx) y Submodule.mem_top
  have hdim : ∀ W : Submodule k V,
      Module.finrank k W + Module.finrank k (B.orthogonal W) = Module.finrank k V := by
    intro W
    have h := B.finrank_add_finrank_orthogonal hRefl W
    rw [hbot, inf_bot_eq, finrank_bot, add_zero] at h
    exact h
  have hcap : B.orthogonal L₁ ⊓ B.orthogonal L₂ = B.orthogonal (L₁ ⊔ L₂) := by
    apply le_antisymm
    · intro x hx
      rw [BilinForm.mem_orthogonal_iff]
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [map_add, LinearMap.add_apply,
        (BilinForm.mem_orthogonal_iff.mp hx.1) y₁ hy₁,
        (BilinForm.mem_orthogonal_iff.mp hx.2) y₂ hy₂, add_zero]
    · exact le_inf (B.orthogonal_le le_sup_left) (B.orthogonal_le le_sup_right)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := hdim L₁
  have h2 := hdim L₂
  have hinf := hdim (L₁ ⊓ L₂)
  have hsup := hdim (L₁ ⊔ L₂)
  have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal L₁) (B.orthogonal L₂)
  rw [hcap] at hmod2
  omega

end Section2

/-! ### Section 3: Quadratic Forms over a Perfect Field of Characteristic 2 -/

section CharTwoBilinearAndModel

variable {k : Type*} [Field k] [CharP k 2]

/-- Over any field of characteristic `2`, the polar bilinear form `Q.polarBilin` of any quadratic
form `Q` is alternating (`b(x, x) = 2 Q(x) = 0`). -/
theorem polarBilin_isAlt_of_charTwo {V : Type*} [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) : Q.polarBilin.IsAlt := by
  intro x
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul,
    CharTwo.add_self_eq_zero]

/-- For a symplectic basis `b : Basis (Fin m ⊕ Fin m) k V` of a bilinear form `B`
(`toMatrix b B = Matrix.J (Fin m) k`), the span of the first half `{b (.inl i)}` is a
`B`-Lagrangian subspace. -/
theorem isLagrangian_span_inl_of_toMatrix_eq_J {V : Type*} [AddCommGroup V] [Module k V]
    {B : LinearMap.BilinForm k V} {m : ℕ} (b : Module.Basis (Fin m ⊕ Fin m) k V)
    (hb : BilinForm.toMatrix b B = Matrix.J (Fin m) k) :
    BilinForm.IsLagrangian B (Submodule.span k (Set.range fun i : Fin m ↦ b (.inl i))) := by
  have hval : ∀ x y : Fin m ⊕ Fin m, B (b x) (b y) = Matrix.J (Fin m) k x y := by
    intro x y
    simpa [BilinForm.toMatrix_apply] using congr_fun (congr_fun hb x) y
  have hB_ee : ∀ i j : Fin m, B (b (.inl i)) (b (.inl j)) = 0 := by
    intro i j
    rw [hval]
    simp [Matrix.J]
  have hB_ef : ∀ i j : Fin m, B (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hval]
    simp [Matrix.J, Matrix.one_apply, CharTwo.neg_eq]
  let L : Submodule k V := Submodule.span k (Set.range fun i : Fin m ↦ b (.inl i))
  rw [BilinForm.isLagrangian_iff_orthogonal_eq]
  apply le_antisymm
  · intro v hv
    have hcoeff : ∀ j : Fin m, b.repr v (.inr j) = 0 := by
      intro j
      have hvj : B (b (.inl j)) v = 0 :=
        (BilinForm.mem_orthogonal_iff.mp hv) (b (.inl j)) (Submodule.subset_span ⟨j, rfl⟩)
      have hv_eq : v = ∑ x : Fin m ⊕ Fin m, b.repr v x • b x := (b.sum_repr v).symm
      rw [hv_eq, map_sum] at hvj
      simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type, hB_ee, hB_ef, mul_zero,
        Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hvj
      exact hvj
    rw [← b.sum_repr v, Fintype.sum_sum_type]
    have hright : (∑ j : Fin m, b.repr v (.inr j) • b (.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcoeff j, zero_smul]
    rw [hright, add_zero]
    exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro v hv
    rw [BilinForm.mem_orthogonal_iff]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨j, rfl⟩
        exact hB_ee i j
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | smul c y _ hy => simp [map_smul, hy]
    | zero => simp
    | add x₁ x₂ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | smul c x _ hx => simp [map_smul, hx]

/-- Every finite-dimensional polar-regular quadratic form over a field of characteristic `2` admits
a `b`-Lagrangian subspace (via existence of a symplectic basis for its alternating polar form). -/
theorem exists_polarLagrangian_of_charTwo {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {Q : QuadraticForm k V} (hQ : Q.IsPolarRegular) :
    ∃ L : Submodule k V, BilinForm.IsLagrangian Q.polarBilin L := by
  obtain ⟨m, b, hb⟩ :=
    BilinForm.IsAlt.exists_basis_toMatrix_eq_J (polarBilin_isAlt_of_charTwo Q) hQ
  exact ⟨Submodule.span k (Set.range fun i : Fin m ↦ b (.inl i)),
    isLagrangian_span_inl_of_toMatrix_eq_J b hb⟩

end CharTwoBilinearAndModel

/-- **Marin's surjectivity test form** (`Arf.tex:300–307`): over any field `k`, for `lam : k`, the
binary quadratic form `q_λ(x, y) = x^2 + x y + λ y^2` on `k²`, satisfying `q_λ(e) = 1`,
`b_λ(e, f) = 1`, and `q_λ(f) = λ` on the standard basis `e = (1, 0)`, `f = (0, 1)`. -/
def parfModelForm (k : Type*) [Field k] (lam : k) : QuadraticForm k (Fin 2 → k) :=
  QuadraticMap.proj (R := k) (A := k) (0 : Fin 2) (0 : Fin 2) +
    QuadraticMap.proj (R := k) (A := k) (0 : Fin 2) (1 : Fin 2) +
    lam • QuadraticMap.proj (R := k) (A := k) (1 : Fin 2) (1 : Fin 2)

/-- Evaluation formula for `parfModelForm k lam`. -/
@[simp]
theorem parfModelForm_apply (k : Type*) [Field k] (lam : k) (x : Fin 2 → k) :
    parfModelForm k lam x = x 0 ^ 2 + x 0 * x 1 + lam * x 1 ^ 2 := by
  simp only [parfModelForm, add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul, _root_.sq]

section CharTwoModel

variable {k : Type*} [Field k] [CharP k 2]

/-- Polar bilinear form of `parfModelForm k lam` in characteristic `2`. -/
@[simp]
theorem polar_parfModelForm (lam : k) (x y : Fin 2 → k) :
    polar (parfModelForm k lam) x y = x 0 * y 1 + y 0 * x 1 := by
  simp only [polar, parfModelForm_apply, Pi.add_apply]
  have h0 : (x 0 + y 0) ^ 2 = x 0 ^ 2 + y 0 ^ 2 := by
    rw [add_pow_char]
  have h1 : (x 1 + y 1) ^ 2 = x 1 ^ 2 + y 1 ^ 2 := by
    rw [add_pow_char]
  rw [h0, h1]
  ring

/-- `parfModelForm k lam` is polar-regular in characteristic `2`. -/
theorem isPolarRegular_parfModelForm (lam : k) : (parfModelForm k lam).IsPolarRegular := by
  rw [isPolarRegular_iff]
  have hsep : (parfModelForm k lam).polarBilin.SeparatingLeft := by
    intro x hx
    ext i
    fin_cases i
    · have h1 := hx ![0, 1]
      simp only [polarBilin_apply_apply, polar_parfModelForm, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, zero_mul, add_zero] at h1
      exact h1
    · have h0 := hx ![1, 0]
      simp only [polarBilin_apply_apply, polar_parfModelForm, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, one_mul, zero_add] at h0
      exact h0
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    rw [(QuadraticMap.isSymm_polarBilin _).eq y x]; exact hy x⟩

/-- The line `k · (1, 0)` is a `b`-Lagrangian for `parfModelForm k lam` in characteristic `2`. -/
theorem isLagrangian_parfModelForm_e0 (lam : k) :
    BilinForm.IsLagrangian (parfModelForm k lam).polarBilin (k ∙ (![1, 0] : Fin 2 → k)) := by
  rw [BilinForm.isLagrangian_iff_orthogonal_eq]
  apply le_antisymm
  · intro x hx
    have h0 : (parfModelForm k lam).polarBilin ![1, 0] x = 0 :=
      (BilinForm.mem_orthogonal_iff.mp hx) ![1, 0] (Submodule.mem_span_singleton_self _)
    simp only [polarBilin_apply_apply, polar_parfModelForm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_zero, add_zero] at h0
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [h0]
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rw [BilinForm.mem_orthogonal_iff]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    simp [polarBilin_apply_apply, polar_parfModelForm]

end CharTwoModel

section PerfectCharTwo

variable {K : Type*} [Field K] [CharP K 2] [PerfectField K]

variable (K) in
/-- **Inverse Frobenius (`√·`)** (`Arf.tex:233–234`): on a perfect field `K` of characteristic `2`,
the inverse of the Frobenius automorphism `Φ_K(x) = x^2`. -/
def invFrobenius : K ≃+* K :=
  (frobeniusEquiv K 2).symm

variable (K) in
/-- Definitional unfolding of `invFrobenius`. -/
theorem invFrobenius_def : invFrobenius K = (frobeniusEquiv K 2).symm := by
  rfl

/-- Squaring `invFrobenius K x` recovers `x`. -/
@[simp]
theorem invFrobenius_sq (x : K) : invFrobenius K x ^ 2 = x :=
  frobeniusEquiv_symm_pow_p K 2 x

/-- Applying `invFrobenius K` to `x ^ 2` recovers `x`. -/
@[simp]
theorem invFrobenius_pow_two (x : K) : invFrobenius K (x ^ 2) = x :=
  frobeniusEquiv_symm_pow K 2 x

/-- On any `b`-Lagrangian `L` of a quadratic form `Q` over a perfect field `K` of characteristic
`2`, the map `l ↦ √(Q l)` is `K`-linear (`Arf.tex:238–247`). -/
def sqrtQuadraticLinearMap {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (L : Submodule K V) (hL : BilinForm.IsLagrangian Q.polarBilin L) :
    L →ₗ[K] K where
  toFun x := invFrobenius K (Q x)
  map_add' x y := by
    have hxy : Q.polarBilin x y = 0 := hL.apply_eq_zero x.2 y.2
    have hadd : Q (x + y : V) = Q x + Q y := by
      have hpol := QuadraticMap.map_add Q (x : V) (y : V)
      rw [show polar Q (x : V) (y : V) = Q.polarBilin x y from rfl, hxy, add_zero] at hpol
      exact hpol
    change invFrobenius K (Q (x + y : V)) = invFrobenius K (Q x) + invFrobenius K (Q y)
    rw [hadd, map_add]
  map_smul' c x := by
    change invFrobenius K (Q (c • (x : V))) = c * invFrobenius K (Q x)
    rw [QuadraticMap.map_smul, smul_eq_mul, map_mul, ← _root_.sq, invFrobenius_pow_two]

/-- Evaluation of `sqrtQuadraticLinearMap`. -/
@[simp]
theorem sqrtQuadraticLinearMap_apply {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (L : Submodule K V) (hL : BilinForm.IsLagrangian Q.polarBilin L)
    (x : L) :
    sqrtQuadraticLinearMap Q L hL x = invFrobenius K (Q x) := by
  rfl

/-- **Wu vector of a `b`-Lagrangian** (`Arf.tex:248–252`): an element `ω ∈ V` is a *Wu vector* of
a `b`-Lagrangian `L` of `Q` if `b(ω, l) = -√(q(l))` for all `l ∈ L`. -/
def IsWuVector {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (L : Submodule K V) (ω : V) : Prop :=
  ∀ l ∈ L, Q.polarBilin ω l = -invFrobenius K (Q l)

/-- Definitional unfolding of `IsWuVector`. -/
theorem isWuVector_def {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (L : Submodule K V) (ω : V) :
    IsWuVector Q L ω = ∀ l ∈ L, Q.polarBilin ω l = -invFrobenius K (Q l) := by
  rfl

/-- In characteristic `2`, the Wu vector equation simplifies to `b(ω, l) = √(q(l))`. -/
theorem isWuVector_iff_eq_invFrobenius {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L : Submodule K V} {ω : V} :
    IsWuVector Q L ω ↔ ∀ l ∈ L, Q.polarBilin ω l = invFrobenius K (Q l) := by
  simp [IsWuVector, CharTwo.neg_eq]

/-- **Existence of a Wu vector** (`Arf.tex:248–252`): for any finite-dimensional polar-regular
quadratic form `Q` over a perfect field `K` of characteristic `2`, every `b`-Lagrangian `L` admits
a Wu vector `ω ∈ V`. -/
theorem exists_isWuVector {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) {L : Submodule K V}
    (hL : BilinForm.IsLagrangian Q.polarBilin L) :
    ∃ ω : V, IsWuVector Q L ω := by
  obtain ⟨φ, hφ⟩ := (-sqrtQuadraticLinearMap Q L hL).exists_extend
  have hinj : Function.Injective Q.polarBilin :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1)
  have hsurj : Function.Surjective Q.polarBilin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨ω, hω⟩ := hsurj φ
  refine ⟨ω, fun l hl ↦ ?_⟩
  have h1 : Q.polarBilin ω l = φ l := by
    rw [hω]
  have h2 : φ l = -sqrtQuadraticLinearMap Q L hL ⟨l, hl⟩ := by
    have := LinearMap.congr_fun hφ ⟨l, hl⟩
    simpa [LinearMap.comp_apply, Submodule.coe_subtype] using this
  rw [h1, h2]
  simp

/-- **Uniqueness of Wu vectors modulo `L`** (`Arf.tex:250`): given a Wu vector `ω` of a
`b`-Lagrangian `L`, another vector `ω'` is a Wu vector of `L` if and only if `ω' - ω ∈ L`. -/
theorem isWuVector_iff_sub_mem {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L : Submodule K V} (hL : BilinForm.IsLagrangian Q.polarBilin L)
    {ω : V} (hω : IsWuVector Q L ω) (ω' : V) :
    IsWuVector Q L ω' ↔ ω' - ω ∈ L := by
  have hL_orth : BilinForm.orthogonal Q.polarBilin L = L :=
    BilinForm.isLagrangian_iff_orthogonal_eq.mp hL
  constructor
  · intro hω'
    rw [← hL_orth, BilinForm.mem_orthogonal_iff]
    intro l hl
    rw [(QuadraticMap.isSymm_polarBilin Q).eq l (ω' - ω), map_sub, LinearMap.sub_apply,
      hω' l hl, hω l hl, sub_self]
  · intro hdiff l hl
    have horth : Q.polarBilin l (ω' - ω) = 0 :=
      (BilinForm.mem_orthogonal_iff.mp (hL_orth.symm ▸ hdiff)) l hl
    rw [(QuadraticMap.isSymm_polarBilin Q).eq l (ω' - ω), map_sub, LinearMap.sub_apply,
      sub_eq_zero] at horth
    rw [horth, hω l hl]

/-- Adding an element `l ∈ L` to a Wu vector `ω` preserves being a Wu vector of `L`. -/
theorem IsWuVector.add_mem {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L : Submodule K V} (hL : BilinForm.IsLagrangian Q.polarBilin L)
    {ω : V} (hω : IsWuVector Q L ω) {l : V} (hl : l ∈ L) :
    IsWuVector Q L (ω + l) :=
  (isWuVector_iff_sub_mem hL hω (ω + l)).mpr (by simpa using hl)

/-- **Artin–Schreier shift formula** (`Arf.tex:253–255`): for any Wu vector `ω` of a
`b`-Lagrangian `L` and any `l ∈ L`, `q(ω + l) = q(ω) + ℘(√(q(l)))`. -/
theorem apply_add_of_isWuVector {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L : Submodule K V} {ω : V} (hω : IsWuVector Q L ω)
    {l : V} (hl : l ∈ L) :
    Q (ω + l) = Q ω + ExpChar.artinSchreierHom K 2 (invFrobenius K (Q l)) := by
  rw [QuadraticMap.map_add Q ω l, show polar Q ω l = Q.polarBilin ω l from rfl, hω l hl,
    ExpChar.artinSchreierHom_apply, invFrobenius_sq]
  ring

/-- **Lemme 1** (`Arf.tex:257–261`): as `ω + l` ranges over the coset `ω + L` of a Wu vector `ω`
of a `b`-Lagrangian `L`:
- if `q` vanishes identically on `L`, then `q(ω + l) = 0` for every `l ∈ L`;
- otherwise (`q` does not vanish identically on `L`), `q(ω + l)` ranges over the entire coset
  `q(ω) + ℘(K)` modulo the Artin–Schreier image `℘(K)`. -/
theorem lemme1 {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L : Submodule K V} (hL : BilinForm.IsLagrangian Q.polarBilin L)
    {ω : V} (hω : IsWuVector Q L ω) :
    (Q.IsTotallyIsotropic L → ∀ l ∈ L, Q (ω + l) = 0) ∧
    (¬ Q.IsTotallyIsotropic L →
      ∀ a : K, (∃ l ∈ L, Q (ω + l) = a) ↔
        a - Q ω ∈ (ExpChar.artinSchreierHom K 2).range) := by
  constructor
  · intro hTI l hl
    have hωL : ω ∈ L := by
      have h0 : IsWuVector Q L 0 := by
        intro x hx
        simp [hTI.apply_eq_zero hx]
      simpa using (isWuVector_iff_sub_mem hL h0 ω).mp hω
    exact hTI.apply_eq_zero (L.add_mem hωL hl)
  · intro hnotTI a
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨invFrobenius K (Q l), ?_⟩
      rw [apply_add_of_isWuVector hω hl, add_sub_cancel_left]
    · rintro ⟨t, ht⟩
      have hne : ∃ l₀ ∈ L, Q l₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hnotTI (QuadraticMap.isTotallyIsotropic_iff.mpr h)
      rcases hne with ⟨l₀, hl₀, hQl₀⟩
      have hsq_ne : invFrobenius K (Q l₀) ≠ 0 := by
        intro hzero
        apply hQl₀
        have := congrArg (fun z : K ↦ z ^ 2) hzero
        simpa using this
      let c : K := t * (invFrobenius K (Q l₀))⁻¹
      refine ⟨c • l₀, L.smul_mem c hl₀, ?_⟩
      rw [apply_add_of_isWuVector hω (L.smul_mem c hl₀)]
      have hsqrt : invFrobenius K (Q (c • l₀)) = t := by
        change sqrtQuadraticLinearMap Q L hL (c • (⟨l₀, hl₀⟩ : L)) = t
        rw [map_smul, sqrtQuadraticLinearMap_apply, smul_eq_mul,
          mul_assoc, inv_mul_cancel₀ hsq_ne, mul_one]
      rw [hsqrt, ht]
      ring

/-- If `L` is a `q`-Lagrangian and `ω` is a Wu vector of `L`, then `q(ω) = 0`
(`Arf.tex:273–274`). -/
theorem apply_eq_zero_of_isWuVector_of_isQuadraticLagrangian {V : Type*} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {L : Submodule K V}
    (hL : Q.IsQuadraticLagrangian L) {ω : V} (hω : IsWuVector Q L ω) :
    Q ω = 0 := by
  simpa using (lemme1 hL.isLagrangian_polarBilin hω).1 hL.isTotallyIsotropic 0 L.zero_mem

/-- Compatibility of Wu vectors with orthogonal direct sums (`Arf.tex:274–279`). -/
theorem isWuVector_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    {L₁ : Submodule K V₁} {L₂ : Submodule K V₂} {ω₁ : V₁} {ω₂ : V₂}
    (hω₁ : IsWuVector Q₁ L₁ ω₁) (hω₂ : IsWuVector Q₂ L₂ ω₂) :
    IsWuVector (Q₁.prod Q₂) (L₁.prod L₂) (ω₁, ω₂) := by
  intro l hl
  rw [polarBilin_prod_eq_bilinProd, BilinForm.prod_apply, hω₁ l.1 hl.1, hω₂ l.2 hl.2,
    QuadraticMap.prod_apply, map_add, neg_add]

/-- **Common Wu vector theorem** (`Arf.tex:283–292`): any two `b`-Lagrangians `L₁`, `L₂` of a
finite-dimensional polar-regular quadratic form `Q` over a perfect field `K` of characteristic `2`
admit a common Wu vector `ω`. -/
theorem exists_common_isWuVector {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular)
    {L₁ L₂ : Submodule K V} (hL₁ : BilinForm.IsLagrangian Q.polarBilin L₁)
    (hL₂ : BilinForm.IsLagrangian Q.polarBilin L₂) :
    ∃ ω : V, IsWuVector Q L₁ ω ∧ IsWuVector Q L₂ ω := by
  obtain ⟨ω₁, hω₁⟩ := exists_isWuVector hQ hL₁
  obtain ⟨ω₂, hω₂⟩ := exists_isWuVector hQ hL₂
  have hdiff_orth : ω₁ - ω₂ ∈ BilinForm.orthogonal Q.polarBilin (L₁ ⊓ L₂) := by
    rw [BilinForm.mem_orthogonal_iff]
    intro l hl
    rw [(QuadraticMap.isSymm_polarBilin Q).eq l (ω₁ - ω₂), map_sub, LinearMap.sub_apply,
      hω₁ l hl.1, hω₂ l hl.2, sub_self]
  rw [orthogonal_inf_eq_sup_orthogonal (QuadraticMap.isSymm_polarBilin Q).isRefl hQ,
    BilinForm.isLagrangian_iff_orthogonal_eq.mp hL₁,
    BilinForm.isLagrangian_iff_orthogonal_eq.mp hL₂] at hdiff_orth
  rcases Submodule.mem_sup.mp hdiff_orth with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
  have hω_eq : ω₁ - m₁ = ω₂ + m₂ := by
    have := congrArg (fun z ↦ z + ω₂ - m₁) hm_eq
    abel_nf at this ⊢
    exact this.symm
  refine ⟨ω₁ - m₁, ?_, ?_⟩
  · exact (isWuVector_iff_sub_mem hL₁ hω₁ (ω₁ - m₁)).mpr (by simpa using L₁.neg_mem hm₁)
  · rw [hω_eq]
    exact hω₂.add_mem hL₂ hm₂

/-- Any two Wu vectors (for possibly different `b`-Lagrangians `L₁`, `L₂`) of a finite-dimensional
polar-regular quadratic form `Q` evaluate to the same class in `K / ℘(K)`. -/
theorem artinSchreierCokerMk_eq_of_isWuVector {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular)
    {L₁ L₂ : Submodule K V} (hL₁ : BilinForm.IsLagrangian Q.polarBilin L₁)
    (hL₂ : BilinForm.IsLagrangian Q.polarBilin L₂) {ω₁ ω₂ : V}
    (hω₁ : IsWuVector Q L₁ ω₁) (hω₂ : IsWuVector Q L₂ ω₂) :
    Field.artinSchreierCokerMk K 2 (Q ω₁) = Field.artinSchreierCokerMk K 2 (Q ω₂) := by
  have hsame : ∀ {L : Submodule K V} (_hL : BilinForm.IsLagrangian Q.polarBilin L) {u v : V},
      IsWuVector Q L u → IsWuVector Q L v →
      Field.artinSchreierCokerMk K 2 (Q u) = Field.artinSchreierCokerMk K 2 (Q v) := by
    intro L hL u v hu hv
    have hdiff : v - u ∈ L := (isWuVector_iff_sub_mem hL hu v).mp hv
    have hvu : v = u + (v - u) := by abel
    rw [hvu, apply_add_of_isWuVector hu hdiff, map_add,
      Field.artinSchreierCokerMk_artinSchreierHom, add_zero]
  obtain ⟨ω, hωL₁, hωL₂⟩ := exists_common_isWuVector hQ hL₁ hL₂
  exact (hsame hL₁ hω₁ hωL₁).trans (hsame hL₂ hωL₂ hω₂)

/-- Isometric transport of Wu vectors. -/
private theorem isWuVector_map {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) {L : Submodule K V₁} {ω : V₁} (hω : IsWuVector Q₁ L ω) :
    IsWuVector Q₂ (L.map e.toLinearEquiv.toLinearMap) (e ω) := by
  intro y hy
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  change Q₂.polarBilin (e ω) (e x) = -invFrobenius K (Q₂ (e x))
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, e.map_app, e.map_app,
    e.map_app]
  exact hω x hx

/-- On a polar-regular finite-dimensional space over a perfect field of characteristic `2`, the
Artin–Schreier class `[Q ω]` of a Wu vector `ω` of any `b`-Lagrangian `L`. -/
private def parfOfForm {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) : Field.ArtinSchreierCoker K 2 :=
  let hL := (exists_polarLagrangian_of_charTwo hQ).choose_spec
  let ω := (exists_isWuVector hQ hL).choose
  Field.artinSchreierCokerMk K 2 (Q ω)

private theorem parfOfForm_eq_of_isWuVector {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular)
    {L : Submodule K V} (hL : BilinForm.IsLagrangian Q.polarBilin L) {ω : V}
    (hω : IsWuVector Q L ω) :
    parfOfForm Q hQ = Field.artinSchreierCokerMk K 2 (Q ω) := by
  let L₀ := (exists_polarLagrangian_of_charTwo hQ).choose
  let hL₀ := (exists_polarLagrangian_of_charTwo hQ).choose_spec
  let ω₀ := (exists_isWuVector hQ hL₀).choose
  let hω₀ := (exists_isWuVector hQ hL₀).choose_spec
  exact artinSchreierCokerMk_eq_of_isWuVector hQ hL₀ hL hω₀ hω

private theorem parfOfForm_eq_zero_of_isNeutral {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hN : Q.IsNeutral) :
    parfOfForm Q hN.isPolarRegular = 0 := by
  obtain ⟨L, hL⟩ := hN.hasQuadraticLagrangian
  obtain ⟨ω, hω⟩ := exists_isWuVector hN.isPolarRegular hL.isLagrangian_polarBilin
  rw [parfOfForm_eq_of_isWuVector hN.isPolarRegular hL.isLagrangian_polarBilin hω,
    apply_eq_zero_of_isWuVector_of_isQuadraticLagrangian hL hω, map_zero]

private theorem parfOfForm_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.IsPolarRegular) (hQ₂ : Q₂.IsPolarRegular) :
    parfOfForm (Q₁.prod Q₂) (hQ₁.prod hQ₂) = parfOfForm Q₁ hQ₁ + parfOfForm Q₂ hQ₂ := by
  obtain ⟨L₁, hL₁⟩ := exists_polarLagrangian_of_charTwo hQ₁
  obtain ⟨L₂, hL₂⟩ := exists_polarLagrangian_of_charTwo hQ₂
  obtain ⟨ω₁, hω₁⟩ := exists_isWuVector hQ₁ hL₁
  obtain ⟨ω₂, hω₂⟩ := exists_isWuVector hQ₂ hL₂
  have hLprod : BilinForm.IsLagrangian (Q₁.prod Q₂).polarBilin (L₁.prod L₂) := by
    rw [polarBilin_prod_eq_bilinProd]
    exact hL₁.prod hL₂
  rw [parfOfForm_eq_of_isWuVector (hQ₁.prod hQ₂) hLprod (isWuVector_prod hω₁ hω₂),
    parfOfForm_eq_of_isWuVector hQ₁ hL₁ hω₁,
    parfOfForm_eq_of_isWuVector hQ₂ hL₂ hω₂,
    QuadraticMap.prod_apply, map_add]

private theorem parfOfForm_neg {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) :
    parfOfForm (-Q) hQ.neg = -parfOfForm Q hQ := by
  have hsum : parfOfForm (Q.prod (-Q)) (hQ.prod hQ.neg) = 0 :=
    parfOfForm_eq_zero_of_isNeutral (isNeutral_prod_neg hQ)
  rw [parfOfForm_prod hQ hQ.neg] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem parfOfForm_eq_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) (hQ₁ : Q₁.IsPolarRegular) :
    parfOfForm Q₁ hQ₁ = parfOfForm Q₂ (e.isPolarRegular_iff.mp hQ₁) := by
  obtain ⟨L₁, hL₁⟩ := exists_polarLagrangian_of_charTwo hQ₁
  obtain ⟨ω₁, hω₁⟩ := exists_isWuVector hQ₁ hL₁
  have hL₂ : BilinForm.IsLagrangian Q₂.polarBilin (L₁.map e.toLinearEquiv.toLinearMap) := by
    have hpol : ∀ x y : V₁, Q₂.polarBilin (e x) (e y) = Q₁.polarBilin x y := by
      intro x y
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, e.map_app]
    rw [BilinForm.isLagrangian_iff_orthogonal_eq]
    have hL₁_orth := BilinForm.isLagrangian_iff_orthogonal_eq.mp hL₁
    apply le_antisymm
    · intro y hy
      rw [Submodule.mem_map]
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [← hL₁_orth, BilinForm.mem_orthogonal_iff]
      intro x hx
      rw [← hpol x (e.symm y), e.apply_symm_apply y]
      exact (BilinForm.mem_orthogonal_iff.mp hy) (e x) (Submodule.mem_map_of_mem hx)
    · intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [BilinForm.mem_orthogonal_iff]
      intro z hz
      rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
      change Q₂.polarBilin (e w) (e x) = 0
      rw [hpol w x]
      exact (BilinForm.mem_orthogonal_iff.mp (hL₁_orth.symm ▸ hx)) w hw
  rw [parfOfForm_eq_of_isWuVector hQ₁ hL₁ hω₁,
    parfOfForm_eq_of_isWuVector (e.isPolarRegular_iff.mp hQ₁) hL₂ (isWuVector_map e hω₁),
    e.map_app]

/-- `e₁ = (0, 1)` is a Wu vector of `K · (1, 0)` for `parfModelForm K lam` (`Arf.tex:300–307`). -/
theorem isWuVector_parfModelForm_e1 (lam : K) :
    IsWuVector (parfModelForm K lam) (K ∙ (![1, 0] : Fin 2 → K)) ![0, 1] := by
  rw [isWuVector_iff_eq_invFrobenius]
  intro l hl
  rcases Submodule.mem_span_singleton.mp hl with ⟨c, rfl⟩
  simp only [polarBilin_apply_apply, polar_parfModelForm, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero,
    zero_add, parfModelForm_apply, zero_pow two_ne_zero, add_zero, invFrobenius_pow_two]

variable (K) in
private def parfHom : PolarWittGroup K →+ Field.ArtinSchreierCoker K 2 where
  toFun := Quotient.lift (fun p : PolarRegularPresentation K ↦ parfOfForm p.2.1 p.2.2)
    (fun p₁ p₂ hrel ↦ by
      have hneut : (p₁.2.1.prod (-p₂.2.1)).IsNeutral := hrel
      have h0 : parfOfForm (p₁.2.1.prod (-p₂.2.1)) (p₁.2.2.prod p₂.2.2.neg) = 0 :=
        parfOfForm_eq_zero_of_isNeutral hneut
      rw [parfOfForm_prod p₁.2.2 p₂.2.2.neg, parfOfForm_neg p₂.2.2] at h0
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0))
  map_zero' := by
    change parfOfForm (0 : QuadraticForm K (Fin 0 → K)) _ = 0
    exact parfOfForm_eq_zero_of_isNeutral (isNeutral_of_subsingleton _)
  map_add' x y := by
    induction x using Quotient.inductionOn with
    | h p₁ =>
      induction y using Quotient.inductionOn with
      | h p₂ =>
        change parfOfForm (p₁.add p₂).2.1 (p₁.add p₂).2.2 =
          parfOfForm p₁.2.1 p₁.2.2 + parfOfForm p₂.2.1 p₂.2.2
        rw [← parfOfForm_eq_of_isometryEquiv (p₁.addIsometryEquiv p₂) (p₁.2.2.prod p₂.2.2),
          parfOfForm_prod p₁.2.2 p₂.2.2]

private theorem parfHom_polarWittClass {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    parfHom K (polarWittClass Q hQ) = parfOfForm Q hQ := by
  obtain ⟨p, ⟨e⟩⟩ := exists_polarRegularPresentation_isometryEquiv Q hQ
  have hcls : polarWittClass Q hQ = Quotient.mk (polarWittSetoid K) p := by
    rw [polarWittClass_eq_of_isometryEquiv e hQ, polarWittClass_presentation]
  rw [hcls]
  exact (parfOfForm_eq_of_isometryEquiv e hQ).symm

variable (K) in
private theorem parfHom_bijective : Function.Bijective (parfHom K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨n, Q, hQ, hAni, rfl⟩ := exists_anisotropic_polarWittClass_eq w
    obtain ⟨L, hL⟩ := exists_polarLagrangian_of_charTwo hQ
    obtain ⟨ω₀, hω₀⟩ := exists_isWuVector hQ hL
    rw [parfHom_polarWittClass Q hQ, parfOfForm_eq_of_isWuVector hQ hL hω₀] at hw
    -- By Lemme 1, L admits a Wu vector ω with Q ω = 0
    have hex0 : ∃ ω : Fin n → K, IsWuVector Q L ω ∧ Q ω = 0 := by
      by_cases hTI : Q.IsTotallyIsotropic L
      · exact ⟨ω₀, hω₀, by simpa using (lemme1 hL hω₀).1 hTI 0 L.zero_mem⟩
      · have hmem : (0 : K) - Q ω₀ ∈ (ExpChar.artinSchreierHom K 2).range := by
          rw [zero_sub, CharTwo.neg_eq]
          obtain ⟨t, ht⟩ := (Field.artinSchreierCokerMk_eq_zero_iff (k := K) (p := 2) (Q ω₀)).mp hw
          exact ⟨t, ht⟩
        obtain ⟨l, hl, hQl⟩ := ((lemme1 hL hω₀).2 hTI 0).mpr hmem
        exact ⟨ω₀ + l, hω₀.add_mem hL hl, hQl⟩
    obtain ⟨ω, hω, hQω⟩ := hex0
    have hω_zero : ω = 0 := hAni ω hQω
    have hL_bot : L = ⊥ := by
      rw [eq_bot_iff]
      intro l hl
      have hql : Q l = 0 := by
        have h1 := hω l hl
        rw [hω_zero, map_zero, LinearMap.zero_apply, zero_eq_neg] at h1
        have h2 := congrArg (fun z : K ↦ z ^ 2) h1
        simpa using h2
      rw [Submodule.mem_bot]
      exact hAni l hql
    have hV_sub : Subsingleton (Fin n → K) := by
      refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
      have hmem : x - y ∈ BilinForm.orthogonal Q.polarBilin L := by
        rw [BilinForm.mem_orthogonal_iff]
        intro l hl
        rw [hL_bot, Submodule.mem_bot] at hl
        rw [hl, map_zero, LinearMap.zero_apply]
      rw [BilinForm.isLagrangian_iff_orthogonal_eq.mp hL, hL_bot, Submodule.mem_bot] at hmem
      exact hmem
    exact (polarWittClass_eq_zero_iff hQ).mpr (isNeutral_of_subsingleton Q)
  · intro y
    obtain ⟨lam, rfl⟩ := Field.artinSchreierCokerMk_surjective K 2 y
    refine ⟨polarWittClass (parfModelForm K lam) (isPolarRegular_parfModelForm lam), ?_⟩
    rw [parfHom_polarWittClass,
      parfOfForm_eq_of_isWuVector (isPolarRegular_parfModelForm lam)
        (isLagrangian_parfModelForm_e0 lam) (isWuVector_parfModelForm_e1 lam)]
    simp [parfModelForm_apply]

variable (K) in
/-- **Proposition (`Parf`)** (`Arf.tex:265–272`): for any perfect field `K` of characteristic `2`,
sending the Witt class `[q]` of a finite-dimensional polar-regular quadratic form `q` to the
Artin–Schreier class `[q(ω)]` of a Wu vector `ω` of any `b`-Lagrangian yields a group isomorphism
`Parf : WQ(K) ≃+ K / ℘(K)`. -/
def parf : PolarWittGroup K ≃+ Field.ArtinSchreierCoker K 2 :=
  AddEquiv.ofBijective (parfHom K) (parfHom_bijective K)

/-- Evaluation of `parf K` on any finite-dimensional polar-regular quadratic form `Q` via any
Wu vector `ω` of any `b`-Lagrangian `L` (`Arf.tex:265–269`). -/
theorem parf_polarWittClass_eq_of_isWuVector {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular)
    {L : Submodule K V} (hL : BilinForm.IsLagrangian Q.polarBilin L) {ω : V}
    (hω : IsWuVector Q L ω) :
    parf K (polarWittClass Q hQ) = Field.artinSchreierCokerMk K 2 (Q ω) :=
  (parfHom_polarWittClass Q hQ).trans (parfOfForm_eq_of_isWuVector hQ hL hω)

/-- On Marin's model form `parfModelForm K lam`, `parf K` evaluates to `[lam]`
(`Arf.tex:300–307`). -/
@[simp]
theorem parf_polarWittClass_parfModelForm (lam : K) :
    parf K (polarWittClass (parfModelForm K lam) (isPolarRegular_parfModelForm lam)) =
      Field.artinSchreierCokerMk K 2 lam := by
  rw [parf_polarWittClass_eq_of_isWuVector (isPolarRegular_parfModelForm lam)
    (isLagrangian_parfModelForm_e0 lam) (isWuVector_parfModelForm_e1 lam)]
  simp [parfModelForm_apply]

end PerfectCharTwo

end Papers.arxiv_2507_00890
