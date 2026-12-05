module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "Une remarque sur l'invariant
   de Arf", arXiv:2507.00890, https://arxiv.org/abs/2507.00890. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00890/README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson
public import Papers.arxiv_2507_00890.PerfectField

import PaperLib.LinearAlgebra.CliffordAlgebra.CasimirArf
import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# The Arf Invariant in Characteristic 2 via Perfect Closure

This module formalizes Section 4 (*L'invariant de Arf*) of Alexis Marin, *Une remarque sur
l'invariant de Arf* (`arXiv:2507.00890`):

1. **Construction of `Arf : WQ(k) →+ k / ℘(k)` via a perfect closure** (`Arf.tex:314–325`): for
   any field `k` of characteristic `2` and any purely inseparable extension `ι : k ↪ K` into a
   perfect field `K` (in particular `PerfectClosure k 2`), defines `arfVia k K` and the canonical
   homomorphism `arf k := arfVia k (PerfectClosure k 2)` making the square
   `[ι] ∘ Arf = Parf ∘ WQ(ι)` commute (`arfVia_comm_diagram`, `arfVia_unique`, `arf_comm_diagram`).
2. **Explicit Wu vector over `K ⊗_k V` for a symplectic basis** (`Arf.tex:331–341`): given any
   symplectic basis `e₁, f₁, …, eₙ, fₙ` of the polar bilinear form `b` of `q`, shows that
   `ω = ∑ i, √(q(eᵢ)) ⊗ fᵢ` (`symplecticWuVector`) is a Wu vector of the Lagrangian
   `span_K {1 ⊗ eᵢ}` of `q_K` (`isWuVector_symplecticWuVector`) with
   `q_K(ω) = ι(∑ i, q(eᵢ) q(fᵢ))` (`charFreeBaseChange_symplecticWuVector`).
3. **Théorème de Arf** (`Arf.tex:343–355`): deduces that the class of `∑ i, q(eᵢ) q(fᵢ)` modulo
   `℘(k)` is independent of the choice of symplectic basis (`arf_symplectic_sum_independent`) and
   equals `arf k [q]` (`arf_polarWittClass_eq_sum_symplectic`), proves surjectivity onto
   `k / ℘(k)` (`arf_surjective`), proves the canonical identification with
   `WQ(ι) : WQ(k) → WQ(K)` under `WQ(K) ≃+ k / ℘(k)`
   (`arf_identifies_with_perfectClosure_baseChange`), establishes agreement with the
   Clifford-algebra Arf invariant `QuadraticForm.arfInvariant`
   (`arf_polarWittClass_eq_arfInvariant`), and provides non-vacuity witnesses on both the perfect
   field `ZMod 2` and the imperfect characteristic-`2` field `RatFunc (ZMod 2)`.

## Main declarations

- `Papers.arxiv_2507_00890.arfVia`, `Papers.arxiv_2507_00890.arf`,
  `Papers.arxiv_2507_00890.arfVia_comm_diagram`, `Papers.arxiv_2507_00890.arfVia_unique`,
  `Papers.arxiv_2507_00890.arfVia_eq_arf`, `Papers.arxiv_2507_00890.arf_comm_diagram`:
  perfect-closure construction, uniqueness, and independence of the chosen perfect closure.
- `Papers.arxiv_2507_00890.symplecticWuVector`,
  `Papers.arxiv_2507_00890.isWuVector_symplecticWuVector`,
  `Papers.arxiv_2507_00890.charFreeBaseChange_symplecticWuVector`: explicit Wu vector in
  `K ⊗[k] V` for any symplectic basis and its quadratic evaluation.
- `Papers.arxiv_2507_00890.arf_polarWittClass_eq_sum_symplectic`,
  `Papers.arxiv_2507_00890.arf_symplectic_sum_independent`,
  `Papers.arxiv_2507_00890.arf_surjective`,
  `Papers.arxiv_2507_00890.arf_identifies_with_perfectClosure_baseChange`,
  `Papers.arxiv_2507_00890.theoreme_de_arf`: Marin's **Théorème de Arf**.
- `Papers.arxiv_2507_00890.arf_polarWittClass_eq_arfInvariant`: compatibility with the
  Clifford-algebra invariant `QuadraticForm.arfInvariant`.
- `Papers.arxiv_2507_00890.parf_zmod_two_witnesses`,
  `Papers.arxiv_2507_00890.arf_ratFunc_zmod_two_witness`: intended-domain non-vacuity
  witnesses over `ZMod 2` and the imperfect field `RatFunc (ZMod 2)`.

## Source correspondence

- `Arf.tex` (`arXiv:2507.00890`):
  - Section 4 (`Arf.tex:311–355`):
    - Diagram & definition of `Arf` (`Arf.tex:314–325`): `arfVia`, `arf`, `arfVia_comm_diagram`,
      `arfVia_unique`, `arfVia_eq_arf`, `arf_comm_diagram`.
    - Symplectic basis Wu-vector evaluation (`Arf.tex:331–341`): `symplecticWuVector`,
      `isWuVector_symplecticWuVector`, `charFreeBaseChange_symplecticWuVector`.
    - **Théorème de Arf** (`Arf.tex:343–355`): `arf_polarWittClass_eq_sum_symplectic`,
      `arf_symplectic_sum_independent`, `arf_surjective`,
      `arf_identifies_with_perfectClosure_baseChange`, `theoreme_de_arf`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00890

open scoped TensorProduct
open QuadraticMap QuadraticForm LinearMap PaperLib.LinearMap

/-! ### Section 4.1: Definition of `Arf` via Perfect Closure -/

section DiagramDefinition

/-- The additive homomorphism `Arf : WQ(k) →+ k / ℘(k)` constructed via any purely inseparable
extension `ι : k ↪ K` into a perfect field `K` of characteristic `2`, as
`[ι]⁻¹ ∘ Parf_K ∘ WQ(ι)` (`Arf.tex:314–325`). -/
def arfVia (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2] [PerfectField K]
    [Algebra k K] [IsPurelyInseparable k K] :
    PolarWittGroup k →+ Field.ArtinSchreierCoker k 2 :=
  (lemme0 k K 2).symm.toAddMonoidHom.comp
    ((parf K).toAddMonoidHom.comp (PolarWittGroup.baseChange k K))

/-- Definitional unfolding of `arfVia`. -/
theorem arfVia_def (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2] [PerfectField K]
    [Algebra k K] [IsPurelyInseparable k K] :
    arfVia k K =
      (lemme0 k K 2).symm.toAddMonoidHom.comp
        ((parf K).toAddMonoidHom.comp (PolarWittGroup.baseChange k K)) := by
  rfl

/-- Evaluation formula for `arfVia k K`. -/
theorem arfVia_apply (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2] [PerfectField K]
    [Algebra k K] [IsPurelyInseparable k K] (w : PolarWittGroup k) :
    arfVia k K w = (lemme0 k K 2).symm (parf K (PolarWittGroup.baseChange k K w)) := by
  rfl

/-- **Commutative square for `Arf`** (`Arf.tex:319–325`):
`[ι] (arfVia k K w) = parf K (WQ(ι) w)`. -/
theorem arfVia_comm_diagram (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [IsPurelyInseparable k K] (w : PolarWittGroup k) :
    lemme0 k K 2 (arfVia k K w) = parf K (PolarWittGroup.baseChange k K w) := by
  rw [arfVia_apply, AddEquiv.apply_symm_apply]

/-- **Uniqueness of `Arf`** (`Arf.tex:316–325`): `arfVia k K` is the unique group homomorphism
making the diagram `[ι] ∘ f = Parf_K ∘ WQ(ι)` commute. -/
theorem arfVia_unique (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [IsPurelyInseparable k K]
    (f : PolarWittGroup k →+ Field.ArtinSchreierCoker k 2)
    (hf : ∀ w : PolarWittGroup k,
      lemme0 k K 2 (f w) = parf K (PolarWittGroup.baseChange k K w)) :
    f = arfVia k K := by
  ext w
  apply (lemme0 k K 2).injective
  rw [hf w, arfVia_comm_diagram]

/-- **Marin's Arf invariant homomorphism** `Arf : WQ(k) →+ k / ℘(k)` (`Arf.tex:314–325`), defined
canonically via the absolute perfect closure `PerfectClosure k 2`. -/
def arf (k : Type*) [Field k] [CharP k 2] :
    PolarWittGroup k →+ Field.ArtinSchreierCoker k 2 :=
  let _ := PerfectClosure.algebra k 2
  let _ := PerfectClosure.instIsPurelyInseparable k 2
  arfVia k (PerfectClosure k 2)

open scoped PerfectClosure in
/-- Definitional unfolding of `arf k`. -/
theorem arf_def (k : Type*) [Field k] [CharP k 2] :
    arf k = arfVia k (PerfectClosure k 2) := by
  rfl

end DiagramDefinition

/-! ### Section 4.2: Symplectic Basis Wu-Vector Computation over `K ⊗_k V` -/

section SymplecticWuVector

/-- Over any field, if `b : Basis (Fin n ⊕ Fin n) k V` satisfies `toMatrix b B = Matrix.J`, then
`B` is nondegenerate. -/
private theorem nondegenerate_of_toMatrix_eq_J {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {B : LinearMap.BilinForm k V} {n : ℕ} (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b B = Matrix.J (Fin n) k) :
    B.Nondegenerate := by
  have hval : ∀ x y : Fin n ⊕ Fin n, B (b x) (b y) = Matrix.J (Fin n) k x y := by
    intro x y
    simpa [BilinForm.toMatrix_apply] using congr_fun (congr_fun hb x) y
  have hsepL : B.SeparatingLeft := by
    intro v hv
    apply b.repr.injective
    ext idx
    rw [map_zero, Finsupp.zero_apply]
    rcases idx with i | i
    · have h := hv (b (.inr i))
      rw [← b.sum_repr v, map_sum, LinearMap.sum_apply] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Fintype.sum_sum_type, hval,
        Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.one_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
        mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h
      exact h
    · have h := hv (b (.inl i))
      rw [← b.sum_repr v, map_sum, LinearMap.sum_apply] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Fintype.sum_sum_type, hval,
        Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Matrix.one_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
  have hsepR : B.SeparatingRight := by
    intro v hv
    apply b.repr.injective
    ext idx
    rw [map_zero, Finsupp.zero_apply]
    rcases idx with i | i
    · have h := hv (b (.inr i))
      rw [← b.sum_repr v, map_sum] at h
      simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type, hval,
        Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      exact h
    · have h := hv (b (.inl i))
      rw [← b.sum_repr v, map_sum] at h
      simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type, hval,
        Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero, zero_add,
        mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h
      exact h
  exact ⟨hsepL, hsepR⟩

/-- Evaluating a quadratic form on a finite sum of pairwise `polar`-orthogonal vectors equals the
sum of its values on the summands. -/
private theorem map_sum_of_polar_eq_zero {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (s : Finset ι) (v : ι → M)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → polar Q (v i) (v j) = 0) :
    Q (∑ i ∈ s, v i) = ∑ i ∈ s, Q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q (v a)]
    have hpol : polar Q (v a) (∑ i ∈ s, v i) = 0 := by
      change Q.polarBilin (v a) (∑ i ∈ s, v i) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    rw [hpol, add_zero, ih (fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Base change preserves the symplectic Gram matrix `Matrix.J` of `Q.polarBilin`. -/
theorem toMatrix_baseChange_symplectic {k K V : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] {Q : QuadraticForm k V} {n : ℕ}
    (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k) :
    BilinForm.toMatrix (b.baseChange K) (Q.charFreeBaseChange K).polarBilin =
      Matrix.J (Fin n) K := by
  ext x y
  rw [BilinForm.toMatrix_apply, Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticForm.polar_charFreeBaseChange_tmul, mul_one,
    Algebra.smul_def, mul_one]
  have hxy : polar Q (b x) (b y) = Matrix.J (Fin n) k x y := by
    simpa [BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply] using
      congr_fun (congr_fun hb x) y
  rw [hxy]
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

/-- **Explicit symplectic Wu vector** (`Arf.tex:337`): given a symplectic basis `e₁, f₁, …, eₙ, fₙ`
of `Q.polarBilin` over `k` and a perfect extension `K / k` of characteristic `2`, the element
`ω = ∑ i, √(q(eᵢ)) ⊗ fᵢ ∈ K ⊗[k] V`. -/
def symplecticWuVector (K : Type*) {k V : Type*} [Field k] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) {n : ℕ} (b : Module.Basis (Fin n ⊕ Fin n) k V) :
    K ⊗[k] V :=
  ∑ i : Fin n, invFrobenius K (algebraMap k K (Q (b (.inl i)))) ⊗ₜ[k] b (.inr i)

/-- Definitional unfolding of `symplecticWuVector`. -/
theorem symplecticWuVector_def (K : Type*) {k V : Type*} [Field k] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) {n : ℕ} (b : Module.Basis (Fin n ⊕ Fin n) k V) :
    symplecticWuVector K Q b =
      ∑ i : Fin n, invFrobenius K (algebraMap k K (Q (b (.inl i)))) ⊗ₜ[k] b (.inr i) := by
  rfl

/-- **Wu vector verification for a symplectic basis** (`Arf.tex:337–339`): `symplecticWuVector` is
a Wu vector of the base-changed Lagrangian `span_K {1 ⊗ eᵢ}` of `Q.charFreeBaseChange K`. -/
theorem isWuVector_symplecticWuVector {k K V : Type*} [Field k] [Field K]
    [CharP K 2] [PerfectField K] [Algebra k K] [AddCommGroup V] [Module k V]
    {Q : QuadraticForm k V} {n : ℕ} (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k) :
    IsWuVector (Q.charFreeBaseChange K)
      (Submodule.span K (Set.range fun i : Fin n ↦ (1 : K) ⊗ₜ[k] b (.inl i)))
      (symplecticWuVector K Q b) := by
  have hval : ∀ x y : Fin n ⊕ Fin n, polar Q (b x) (b y) = Matrix.J (Fin n) k x y := by
    intro x y
    simpa [BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply] using
      congr_fun (congr_fun hb x) y
  let L : Submodule K (K ⊗[k] V) :=
    Submodule.span K (Set.range fun i : Fin n ↦ (1 : K) ⊗ₜ[k] b (.inl i))
  have hLag : BilinForm.IsLagrangian (Q.charFreeBaseChange K).polarBilin L := by
    simpa [L, Module.Basis.baseChange_apply] using
      isLagrangian_span_inl_of_toMatrix_eq_J (b.baseChange K)
        (toMatrix_baseChange_symplectic (K := K) b hb)
  rw [isWuVector_iff_eq_invFrobenius]
  intro l hl
  have hlin : (Q.charFreeBaseChange K).polarBilin (symplecticWuVector K Q b) l =
      sqrtQuadraticLinearMap (Q.charFreeBaseChange K) L hLag ⟨l, hl⟩ := by
    induction hl using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [sqrtQuadraticLinearMap_apply, QuadraticForm.charFreeBaseChange_one_tmul,
        symplecticWuVector_def, map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : Fin n,
          (Q.charFreeBaseChange K).polarBilin
              (invFrobenius K (algebraMap k K (Q (b (.inl i)))) ⊗ₜ[k] b (.inr i))
              ((1 : K) ⊗ₜ[k] b (.inl j)) =
            if i = j then invFrobenius K (algebraMap k K (Q (b (.inl i)))) else 0 := by
        intro i
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticForm.polar_charFreeBaseChange_tmul,
          hval (.inr i) (.inl j)]
        simp [Matrix.J, Matrix.one_apply]
      simp [hterm]
    | zero =>
      simp
    | add x y hx hy ihx ihy =>
      change (Q.charFreeBaseChange K).polarBilin (symplecticWuVector K Q b) (x + y) =
        sqrtQuadraticLinearMap (Q.charFreeBaseChange K) L hLag (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | smul c x hx ihx =>
      change (Q.charFreeBaseChange K).polarBilin (symplecticWuVector K Q b) (c • x) =
        sqrtQuadraticLinearMap (Q.charFreeBaseChange K) L hLag (c • ⟨x, hx⟩)
      rw [map_smul, map_smul, ihx]
  exact hlin.trans (sqrtQuadraticLinearMap_apply _ _ _ _)

/-- **Evaluation of `q_K` on the symplectic Wu vector** (`Arf.tex:340`):
`q_K(∑ i, √(q(eᵢ)) ⊗ fᵢ) = ι(∑ i, q(eᵢ) q(fᵢ))`. -/
theorem charFreeBaseChange_symplecticWuVector {k K V : Type*} [Field k] [Field K]
    [CharP K 2] [PerfectField K] [Algebra k K] [AddCommGroup V] [Module k V]
    {Q : QuadraticForm k V} {n : ℕ} (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k) :
    Q.charFreeBaseChange K (symplecticWuVector K Q b) =
      algebraMap k K (∑ i : Fin n, Q (b (.inl i)) * Q (b (.inr i))) := by
  have hff : ∀ i j : Fin n, polar Q (b (.inr i)) (b (.inr j)) = 0 := by
    intro i j
    have h := congr_fun (congr_fun hb (.inr i)) (.inr j)
    simpa [BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply, Matrix.J] using h
  rw [symplecticWuVector_def, map_sum_of_polar_eq_zero]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QuadraticForm.charFreeBaseChange_tmul, invFrobenius_sq, Algebra.smul_def, map_mul,
      mul_comm]
  · intro i _ j _ _
    rw [QuadraticForm.polar_charFreeBaseChange_tmul, hff i j, zero_smul]

end SymplecticWuVector

/-! ### Section 4.3: Théorème de Arf and Compatibility with `QuadraticForm.arfInvariant` -/

section TheoremeDeArf

/-- Evaluating `arfVia k K` on any finite-dimensional polar-regular quadratic form `Q` via any
symplectic basis `b` yields `[∑ i, Q(eᵢ) Q(fᵢ)] ∈ k / ℘(k)` (`Arf.tex:340–347`). -/
theorem arfVia_polarWittClass_eq_sum_symplectic {k K V : Type*} [Field k] [CharP k 2]
    [Field K] [CharP K 2] [PerfectField K] [Algebra k K] [IsPurelyInseparable k K]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Q : QuadraticForm k V} (hQ : Q.IsPolarRegular) {n : ℕ}
    (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k) :
    arfVia k K (polarWittClass Q hQ) =
      Field.artinSchreierCokerMk k 2 (∑ i : Fin n, Q (b (.inl i)) * Q (b (.inr i))) := by
  have hLag : BilinForm.IsLagrangian (Q.charFreeBaseChange K).polarBilin
      (Submodule.span K (Set.range fun i : Fin n ↦ (1 : K) ⊗ₜ[k] b (.inl i))) := by
    simpa [Module.Basis.baseChange_apply] using
      isLagrangian_span_inl_of_toMatrix_eq_J (b.baseChange K)
        (toMatrix_baseChange_symplectic (K := K) b hb)
  rw [arfVia_apply, PolarWittGroup.baseChange_polarWittClass,
    parf_polarWittClass_eq_of_isWuVector (isPolarRegular_charFreeBaseChange hQ) hLag
      (isWuVector_symplecticWuVector b hb),
    charFreeBaseChange_symplecticWuVector b hb, lemme0_symm_mk_algebraMap]

/-- `arfVia k K` is independent of the choice of perfect purely inseparable extension `K / k`,
hence always coincides with `arf k`. -/
theorem arfVia_eq_arf (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [IsPurelyInseparable k K] :
    arfVia k K = arf k := by
  open scoped PerfectClosure in
  ext w
  induction w using Quotient.inductionOn with
  | h p =>
    rw [← polarWittClass_presentation p]
    obtain ⟨m, b, hb⟩ :=
      BilinForm.IsAlt.exists_basis_toMatrix_eq_J (polarBilin_isAlt_of_charTwo p.2.1)
        (isPolarRegular_iff.mp p.2.2)
    rw [arfVia_polarWittClass_eq_sum_symplectic p.2.2 b hb, arf_def,
      arfVia_polarWittClass_eq_sum_symplectic p.2.2 b hb]

/-- **Commutative square for `arf k`** (`Arf.tex:319–325`): for every perfect purely inseparable
extension `ι : k ↪ K`, `[ι] (arf k w) = parf K (WQ(ι) w)`. -/
theorem arf_comm_diagram (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [IsPurelyInseparable k K] (w : PolarWittGroup k) :
    lemme0 k K 2 (arf k w) = parf K (PolarWittGroup.baseChange k K w) := by
  rw [← arfVia_eq_arf k K, arfVia_comm_diagram]

/-- **Symplectic-basis formula for `arf k`** (`Arf.tex:345–350`): for any finite-dimensional
polar-regular quadratic form `Q` over a field `k` of characteristic `2` and any symplectic basis
`b` of `Q.polarBilin`, `arf k [Q] = [∑ i, Q(eᵢ) Q(fᵢ)] ∈ k / ℘(k)`. -/
theorem arf_polarWittClass_eq_sum_symplectic {k V : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Q : QuadraticForm k V} (hQ : Q.IsPolarRegular) {n : ℕ}
    (b : Module.Basis (Fin n ⊕ Fin n) k V)
    (hb : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k) :
    arf k (polarWittClass Q hQ) =
      Field.artinSchreierCokerMk k 2 (∑ i : Fin n, Q (b (.inl i)) * Q (b (.inr i))) := by
  open scoped PerfectClosure in
  rw [arf_def]
  exact arfVia_polarWittClass_eq_sum_symplectic hQ b hb

/-- **Independence of symplectic basis** (`Arf.tex:345–347`): for any quadratic form `Q` on a
vector space `V` over a field `k` of characteristic `2`, the class in `k / ℘(k)` of
`∑ i, Q(eᵢ) Q(fᵢ)` does not depend on the choice of symplectic basis `(eᵢ, fᵢ)` of `Q.polarBilin`.
-/
theorem arf_symplectic_sum_independent {k V : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] {Q : QuadraticForm k V} {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁ ⊕ Fin n₁) k V)
    (b₂ : Module.Basis (Fin n₂ ⊕ Fin n₂) k V)
    (hb₁ : BilinForm.toMatrix b₁ Q.polarBilin = Matrix.J (Fin n₁) k)
    (hb₂ : BilinForm.toMatrix b₂ Q.polarBilin = Matrix.J (Fin n₂) k) :
    Field.artinSchreierCokerMk k 2 (∑ i : Fin n₁, Q (b₁ (.inl i)) * Q (b₁ (.inr i))) =
      Field.artinSchreierCokerMk k 2 (∑ j : Fin n₂, Q (b₂ (.inl j)) * Q (b₂ (.inr j))) := by
  have _ : FiniteDimensional k V := Module.Finite.of_basis b₁
  have hQ : Q.IsPolarRegular := nondegenerate_of_toMatrix_eq_J b₁ hb₁
  rw [← arf_polarWittClass_eq_sum_symplectic hQ b₁ hb₁,
    arf_polarWittClass_eq_sum_symplectic hQ b₂ hb₂]

/-- Evaluating `arf k` on Marin's binary model form `parfModelForm k lam` gives `[lam]`. -/
@[simp]
theorem arf_polarWittClass_parfModelForm {k : Type*} [Field k] [CharP k 2] (lam : k) :
    arf k (polarWittClass (parfModelForm k lam) (isPolarRegular_parfModelForm lam)) =
      Field.artinSchreierCokerMk k 2 lam := by
  let b : Module.Basis (Fin 1 ⊕ Fin 1) k (Fin 2 → k) :=
    (Pi.basisFun k (Fin 2)).reindex
      { toFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
        invFun := fun s ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) s
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
  have hb : BilinForm.toMatrix b (parfModelForm k lam).polarBilin = Matrix.J (Fin 1) k := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [b, BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply, polar_parfModelForm,
        Matrix.J, CharTwo.neg_eq, CharTwo.two_eq_zero]
  rw [arf_polarWittClass_eq_sum_symplectic (isPolarRegular_parfModelForm lam) b hb]
  simp [b, parfModelForm_apply]

/-- **Surjectivity of `Arf`** (`Arf.tex:349–351`): `arf k : WQ(k) →+ k / ℘(k)` is surjective onto
the Artin–Schreier cokernel `k / ℘(k)`. -/
theorem arf_surjective (k : Type*) [Field k] [CharP k 2] :
    Function.Surjective (arf k) := by
  intro y
  obtain ⟨lam, rfl⟩ := Field.artinSchreierCokerMk_surjective k 2 y
  exact ⟨polarWittClass (parfModelForm k lam) (isPolarRegular_parfModelForm lam),
    arf_polarWittClass_parfModelForm lam⟩

/-- **Identification with passage to the perfect closure** (`Arf.tex:351–354`): for any perfect
purely inseparable extension `ι : k ↪ K`, under the isomorphism
`WQ(K) ≃+ k / ℘(k)` given by `(parf K).trans (lemme0 k K 2).symm`, the Arf invariant
`arf k : WQ(k) →+ k / ℘(k)` identifies with `WQ(ι) : WQ(k) →+ WQ(K)`. -/
theorem arf_identifies_with_perfectClosure_baseChange (k K : Type*) [Field k] [CharP k 2]
    [Field K] [CharP K 2] [PerfectField K] [Algebra k K] [IsPurelyInseparable k K]
    (w : PolarWittGroup k) :
    ((parf K).trans (lemme0 k K 2).symm) (PolarWittGroup.baseChange k K w) = arf k w := by
  change (lemme0 k K 2).symm (parf K (PolarWittGroup.baseChange k K w)) = arf k w
  rw [← arfVia_apply k K w, arfVia_eq_arf k K]

/-- **Théorème de Arf** (`Arf.tex:343–355`): bundles all conclusions of Marin's main theorem for a
field `k` of characteristic `2` and any perfect closure `ι : k ↪ K`:
1. The class of `∑ i, q(eᵢ) q(fᵢ)` modulo `℘(k)` is independent of the symplectic basis `(eᵢ, fᵢ)`
   and equals `arf k [q]`.
2. `arf k : WQ(k) →+ k / ℘(k)` is a surjective group homomorphism.
3. Under the isomorphism `WQ(K) ≃+ k / ℘(k)` induced by `Parf` and `Lemme 0`, `arf k` identifies
   with base change `WQ(ι) : WQ(k) →+ WQ(K)`. -/
theorem theoreme_de_arf (k K : Type*) [Field k] [CharP k 2] [Field K] [CharP K 2]
    [PerfectField K] [Algebra k K] [IsPurelyInseparable k K] :
    (∀ {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (Q : QuadraticForm k V) (hQ : Q.IsPolarRegular) {n : ℕ}
        (b : Module.Basis (Fin n ⊕ Fin n) k V),
        BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin n) k →
        arf k (polarWittClass Q hQ) =
          Field.artinSchreierCokerMk k 2 (∑ i : Fin n, Q (b (.inl i)) * Q (b (.inr i)))) ∧
    Function.Surjective (arf k) ∧
    (∀ w : PolarWittGroup k,
      ((parf K).trans (lemme0 k K 2).symm) (PolarWittGroup.baseChange k K w) = arf k w) :=
  ⟨fun _ hQ _ b hb ↦ arf_polarWittClass_eq_sum_symplectic hQ b hb,
    arf_surjective k,
    arf_identifies_with_perfectClosure_baseChange k K⟩

/-- **Compatibility with the Clifford-algebra Arf invariant**: for any finite-dimensional
polar-regular quadratic form `Q` over a field `k` of characteristic `2`, Marin's Witt-theoretic
`arf k [Q]` agrees identically with `QuadraticForm.arfInvariant Q h` (defined via the center of
the even Clifford algebra). -/
theorem arf_polarWittClass_eq_arfInvariant {k V : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Q : QuadraticForm k V} (hQ : Q.IsPolarRegular) (hBasis : Q.HasSymplecticPolarBasis) :
    arf k (polarWittClass Q hQ) = Q.arfInvariant hBasis := by
  obtain ⟨m, b, hbFrame⟩ := QuadraticForm.hasSymplecticPolarBasis_iff.mp hBasis
  have hbMat : BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin m) k := by
    ext x y
    rw [BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply]
    have ⟨hef, hee, hff⟩ := QuadraticForm.isSymplecticPolarFrame_iff.mp hbFrame
    rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j
      · subst hij
        simpa [Matrix.J, QuadraticMap.polarBilin_apply_apply] using
          polarBilin_isAlt_of_charTwo Q (b (.inl i))
      · simp [hee i j hij, Matrix.J]
    · simp [hef i j, Matrix.J, Matrix.one_apply, CharTwo.neg_eq]
    · rw [QuadraticMap.polar_comm]
      simp [hef j i, Matrix.J, Matrix.one_apply, eq_comm]
    · by_cases hij : i = j
      · subst hij
        simpa [Matrix.J, QuadraticMap.polarBilin_apply_apply] using
          polarBilin_isAlt_of_charTwo Q (b (.inr i))
      · simp [hff i j hij, Matrix.J]
  have h1 := arf_polarWittClass_eq_sum_symplectic hQ b hbMat
  have h2 := QuadraticForm.arfInvariant_eq_mk hBasis b hbFrame
  rw [CliffordAlgebra.arfScalar_eq_sum_charTwo] at h2
  rw [h1, h2, Field.artinSchreierCokerMk_def]
  convert rfl

/-! ### Non-Vacuity Witnesses (Perfect and Imperfect Fields of Characteristic 2) -/

/-- Non-vacuity witness over the perfect field `ZMod 2`: `parf (ZMod 2)` vanishes on the
hyperbolic plane and is nonzero on the anisotropic binary norm form `charTwoNormOnePlane`. -/
theorem parf_zmod_two_witnesses :
    parf (ZMod 2) (polarWittClass (polarHyperbolicPlane (ZMod 2))
        (isPolarRegular_polarHyperbolicPlane (ZMod 2))) = 0 ∧
      parf (ZMod 2)
        (polarWittClass charTwoNormOnePlane isPolarRegular_charTwoNormOnePlane) ≠ 0 := by
  refine ⟨by rw [polarWittClass_polarHyperbolicPlane, map_zero], ?_⟩
  intro hzero
  exact polarWittClass_charTwoNormOnePlane_ne_zero
    ((parf (ZMod 2)).injective (by simpa using hzero))

/-- Non-vacuity witness over the **imperfect** characteristic-`2` field `RatFunc (ZMod 2)`:
`parfModelForm (RatFunc (ZMod 2)) RatFunc.X` has nonzero Arf invariant `[X]` in
`Field.ArtinSchreierCoker (RatFunc (ZMod 2)) 2`, and is therefore not neutral. -/
theorem arf_ratFunc_zmod_two_witness :
    arf (RatFunc (ZMod 2))
        (polarWittClass (parfModelForm (RatFunc (ZMod 2)) RatFunc.X)
          (isPolarRegular_parfModelForm RatFunc.X)) =
      Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X ∧
    arf (RatFunc (ZMod 2))
        (polarWittClass (parfModelForm (RatFunc (ZMod 2)) RatFunc.X)
          (isPolarRegular_parfModelForm RatFunc.X)) ≠ 0 ∧
    ¬ (parfModelForm (RatFunc (ZMod 2)) RatFunc.X).IsNeutral := by
  have heq := arf_polarWittClass_parfModelForm (k := RatFunc (ZMod 2)) RatFunc.X
  have hne : arf (RatFunc (ZMod 2))
      (polarWittClass (parfModelForm (RatFunc (ZMod 2)) RatFunc.X)
        (isPolarRegular_parfModelForm RatFunc.X)) ≠ 0 := by
    rw [heq]
    exact Field.ArtinSchreierCoker.ratFunc_zmod_two_X_ne_zero
  refine ⟨heq, hne, fun hneut ↦ hne ?_⟩
  rw [(polarWittClass_eq_zero_iff (isPolarRegular_parfModelForm RatFunc.X)).mpr hneut, map_zero]

end TheoremeDeArf

end Papers.arxiv_2507_00890
