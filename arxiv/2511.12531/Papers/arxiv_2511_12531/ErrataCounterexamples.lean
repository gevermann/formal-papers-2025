module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.AlmostAbelianClassification
public import Papers.arxiv_2511_12531.AlmostAbelianExamples
public import Papers.arxiv_2511_12531.CocompleteCohomology
public import Papers.arxiv_2511_12531.CocompleteExamples
public import Papers.arxiv_2511_12531.CompleteLie
public import Papers.arxiv_2511_12531.Extensions
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import PaperLib.Algebra.Lie.CentralExtension.Extension
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Counterexamples for Source Discrepancies (`arXiv:2511.12531`)

This module constructs compiling counterexamples on canonical Lie algebra carriers verifying
every mathematical discrepancy logged in `README.md#formalization-notes`:

1. **Erratum 1 (`ArXiv_Version.tex:114-115, 346-354`)**: every extension by the complete Lie
   algebra `AffineLine K` splits trivially, and `L ⋊_ad L ≃ L × L` for every Lie algebra `L`.
2. **Erratum 2 (`ArXiv_Version.tex:500-518`)**: on the 3-dimensional Heisenberg Lie algebra
   `heisenberg K`, the rank-one derivation `x ↦ ρ(x) • z₀` is inner and its extension splits
   trivially.
3. **Erratum 3 (`ArXiv_Version.tex:558-560, 632-633`)**: for every odd-dimensional Lie algebra
   (including `sl₂(ℝ)`), the collapsed structure-constant matrix `∑_k c_{ij}^k` is skew-symmetric
   of odd order and thus singular; `sl₂(K) ⊕ K` and `so₃(ℝ) ⊕ ℝ` have nontrivial center.
4. **Erratum 4 (`ArXiv_Version.tex:770-772, 843-855`)**: 1-dimensional abelian Lie algebras are
   cocomplete, 2-dimensional abelian Lie algebras have `b₂ = 1 < 2`, and unguarded Table 2
   parameters fail cocompleteness.
5. **Erratum 5 (`ArXiv_Version.tex:878, 953-956`)**: `aff(ℝ) × ℝ` admits a codimension-1
   abelian subalgebra that is not an ideal, and the wedge of dual-basis vectors to eigenvectors
   `v₀, w₀` of a non-diagonalizable operator `D` need not belong to `dualCancelSubmodule D`.
6. **Erratum 6 (`ArXiv_Version.tex:986, 1096-1097, 1113-1116`)**: `C41 2 3 ≇ C41 (1/3) (3/2)`
   (refuting `(1/μ, μ/λ)` in Table 3, compared with `(1/μ, λ/μ)`), `R43 a b ≃ R43 (-a) (-b)`, and
   `PropSimilar M N` via `α` equates `M` and `α • N` rather than `α • M` and `N`.

## Source correspondence

* `ArXiv_Version.tex`: Sections 1–4; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra LieModule.Cohomology Module TauCeti TauCeti.LieAlgebra

section Erratum1

/-- **Erratum 1a**: every extension by the complete Lie algebra `AffineLine K` splits trivially,
so no non-trivially splitting extension exists when `A = AffineLine K`. -/
theorem erratum1_aff_extension_splitsTrivially
    {K : Type*} [Field K] {C : Type*} [LieRing C] [LieAlgebra K C]
    (E : LieAlgebra.Extension K (AffineLine K) C) : SplitsTrivially E :=
  @splitsTrivially_of_isComplete K _ (AffineLine K) _ _ (isComplete_affineLine (R := K)) C _ _ E

/-- For any Lie algebra `L` over `R`, the semidirect sum `L ⋊_ad L` via the adjoint action is
isomorphic to the direct product `L × L` via `(x, y) ↦ (x + y, y)`. -/
def semidirectAdEquivProd
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (L ⋊⁅LieDerivation.ad R L⁆ L) ≃ₗ⁅R⁆ (L × L) where
  toFun p := (p.left + p.right, p.right)
  invFun q := ⟨q.1 - q.2, q.2⟩
  map_add' _ _ := Prod.ext (by simp; abel) rfl
  map_smul' r p := Prod.ext (by simp [smul_add]) rfl
  map_lie' {p₁ p₂} := by
    refine Prod.ext ?_ ?_
    · rw [SemiDirectSum.lie_eq_mk]
      change (⁅p₁.left, p₂.left⁆ + LieDerivation.ad R L p₁.right p₂.left -
          LieDerivation.ad R L p₂.right p₁.left) + ⁅p₁.right, p₂.right⁆ =
        ⁅p₁.left + p₁.right, p₂.left + p₂.right⁆
      rw [LieDerivation.ad_apply_apply, LieDerivation.ad_apply_apply,
        add_lie, lie_add, lie_add, ← lie_skew p₁.left p₂.right]
      abel
    · rw [SemiDirectSum.lie_eq_mk]
      rfl
  left_inv p := SemiDirectSum.ext (add_sub_cancel_right p.left p.right) rfl
  right_inv q := Prod.ext (sub_add_cancel q.1 q.2) rfl

/-- **Erratum 1b**: on `A = AffineLine K`, `A ⋊_ad A` is isomorphic to `A × A`. -/
def erratum1_aff_semidirect_ad_equiv_prod (K : Type*) [Field K] :
    @LieEquiv K
      (AffineLine K ⋊⁅LieDerivation.ad K (AffineLine K)⁆ AffineLine K)
      (AffineLine K × AffineLine K) _ _ _
      LieAlgebra.Prod.instLieRing LieAlgebra.Prod.instLieAlgebra :=
  @semidirectAdEquivProd K (AffineLine K) _ _ _

end Erratum1

section Erratum2

/-- The 3-dimensional Heisenberg Lie algebra has nontrivial center. -/
theorem heisenberg_center_ne_bot (K : Type*) [Field K] :
    LieAlgebra.center K (heisenberg K) ≠ ⊥ := by
  intro hbot
  have hmem : heisenbergZ K ∈ LieAlgebra.center K (heisenberg K) :=
    (LieModule.mem_maxTrivSubmodule K (heisenberg K) (heisenberg K) _).mpr fun A ↦
      lie_heisenbergZ A
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact heisenbergZ_ne_zero (R := K) hmem

/-- The 3-dimensional Heisenberg Lie algebra is non-abelian (derived ideal is nontrivial). -/
theorem heisenberg_derivedSeries_one_ne_bot (K : Type*) [Field K] :
    LieAlgebra.derivedSeries K (heisenberg K) 1 ≠ ⊥ := by
  intro hbot
  have hmem : heisenbergZ K ∈ LieAlgebra.derivedSeries K (heisenberg K) 1 := by
    rw [← lie_heisenbergX_heisenbergY (R := K), LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact heisenbergZ_ne_zero (R := K) hmem

/-- **Erratum 2a**: over any field `K`, for any linear functional `ρ` on `heisenberg K`
vanishing on `[heisenberg K, heisenberg K]` (namely `ρ (heisenbergZ K) = 0`) and any central
element `z₀ ∈ center K (heisenberg K)`, the derivation `D(x) = ρ(x) • z₀` is inner. -/
theorem erratum2_heisenberg_deriv_is_inner
    {K : Type*} [Field K] (ρ : heisenberg K →ₗ[K] K) (hρz : ρ (heisenbergZ K) = 0)
    (z₀ : heisenberg K) (hz₀ : z₀ ∈ LieAlgebra.center K (heisenberg K)) :
    let D : LieDerivation K (heisenberg K) (heisenberg K) :=
      { toLinearMap := (LinearMap.toSpanSingleton K (heisenberg K) z₀).comp ρ
        leibniz' := fun x y ↦ by
          have hz_right (u : heisenberg K) : ⁅u, z₀⁆ = 0 :=
            (LieModule.mem_maxTrivSubmodule K (heisenberg K) (heisenberg K) z₀).mp hz₀ u
          change (LinearMap.toSpanSingleton K (heisenberg K) z₀) (ρ ⁅x, y⁆) =
            ⁅x, ρ y • z₀⁆ - ⁅y, ρ x • z₀⁆
          simp only [lie_eq_smul_heisenbergZ, map_smul, hρz, smul_zero, map_zero,
            lie_smul, hz_right, sub_self] }
    D ∈ Set.range (LieDerivation.ad K (heisenberg K)) := by
  intro D
  have hz_span : z₀ ∈ K ∙ heisenbergZ K := by
    rw [← center_heisenberg_toSubmodule_eq_span_heisenbergZ]
    exact hz₀
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
  let α : K := ρ (heisenbergX K)
  let β : K := ρ (heisenbergY K)
  let a : heisenberg K := (c * β) • heisenbergX K - (c * α) • heisenbergY K
  refine ⟨a, LieDerivation.ext fun x ↦ ?_⟩
  rw [LieDerivation.ad_apply_apply]
  change ⁅a, x⁆ = ρ x • (c • heisenbergZ K)
  have hx : x = (x : Matrix (Fin 3) (Fin 3) K) 0 1 • heisenbergX K +
      (x : Matrix (Fin 3) (Fin 3) K) 1 2 • heisenbergY K +
      (x : Matrix (Fin 3) (Fin 3) K) 0 2 • heisenbergZ K :=
    eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ x
  have hρx : ρ x = (x : Matrix (Fin 3) (Fin 3) K) 0 1 * α +
      (x : Matrix (Fin 3) (Fin 3) K) 1 2 * β := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, hρz, mul_zero, add_zero, smul_eq_mul]
    rfl
  conv_lhs => rw [hx]
  simp only [a, sub_lie, lie_add, smul_lie, lie_smul,
    lie_self, lie_heisenbergX_heisenbergY, lie_heisenbergY_heisenbergX,
    lie_heisenbergZ, smul_zero, add_zero, sub_zero, zero_sub, smul_neg, neg_neg, smul_smul]
  rw [hρx, ← add_smul]
  congr 1
  ring

/-- Concrete nonzero functional `ρ₀` on `heisenberg K` vanishing on `[heisenberg K, heisenberg K]`,
yielding the rank-one derivation `D(x) = ρ₀(x) • heisenbergZ K` whose semidirect-sum extension
still splits trivially. -/
theorem erratum2_heisenberg_extension_splitsTrivially {K : Type*} [Field K] :
    ∃ (ρ₀ : heisenberg K →ₗ[K] K) (D : LieDerivation K (heisenberg K) (heisenberg K)),
      ρ₀ ≠ 0 ∧ (∀ x y : heisenberg K, ρ₀ ⁅x, y⁆ = 0) ∧
      (∀ x : heisenberg K, D x = ρ₀ x • heisenbergZ K) ∧
      SplitsTrivially (semiDirectSumExtension (R := K) (A := heisenberg K) (C := AbelianLie K)
        { toFun := fun t ↦ t.val • D
          map_add' := fun _ _ ↦ add_smul _ _ D
          map_smul' := fun r t ↦ smul_assoc r t.val D
          map_lie' := fun {t₁ t₂} ↦ by
            simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
            apply LieDerivation.ext
            intro x
            rw [LieDerivation.commutator_apply, LieDerivation.zero_apply]
            simp only [LieDerivation.smul_apply, map_smul, smul_smul,
              mul_comm t₁.val t₂.val, sub_self] }) := by
  let ρ₀ : heisenberg K →ₗ[K] K :=
    { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) K) 0 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hρ₀_ne : ρ₀ ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 (heisenbergX K)
    change (heisenbergX K : Matrix (Fin 3) (Fin 3) K) 0 1 = 0 at h1
    rw [coe_heisenbergX, Matrix.single_apply_same] at h1
    exact one_ne_zero h1
  have hρ₀z : ρ₀ (heisenbergZ K) = 0 := by
    change (heisenbergZ K : Matrix (Fin 3) (Fin 3) K) 0 1 = 0
    rw [coe_heisenbergZ]
    simp
  have hρ₀_der (x y : heisenberg K) : ρ₀ ⁅x, y⁆ = 0 := by
    rw [lie_eq_smul_heisenbergZ, map_smul, hρ₀z, smul_zero]
  have hz₀ : heisenbergZ K ∈ LieAlgebra.center K (heisenberg K) :=
    (LieModule.mem_maxTrivSubmodule K (heisenberg K) (heisenberg K) _).mpr fun A ↦
      lie_heisenbergZ A
  let D : LieDerivation K (heisenberg K) (heisenberg K) :=
    { toLinearMap := (LinearMap.toSpanSingleton K (heisenberg K) (heisenbergZ K)).comp ρ₀
      leibniz' := fun x y ↦ by
        change (LinearMap.toSpanSingleton K (heisenberg K) (heisenbergZ K)) (ρ₀ ⁅x, y⁆) =
          ⁅x, ρ₀ y • heisenbergZ K⁆ - ⁅y, ρ₀ x • heisenbergZ K⁆
        simp only [hρ₀_der, map_zero, lie_smul, lie_heisenbergZ, smul_zero, sub_self] }
  obtain ⟨a, ha⟩ := erratum2_heisenberg_deriv_is_inner ρ₀ hρ₀z (heisenbergZ K) hz₀
  have hsplit : SplitsTrivially (semiDirectSumExtension (R := K) (A := heisenberg K)
      (C := AbelianLie K)
      { toFun := fun t ↦ t.val • D
        map_add' := fun _ _ ↦ add_smul _ _ D
        map_smul' := fun r t ↦ smul_assoc r t.val D
        map_lie' := fun {t₁ t₂} ↦ by
          simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
          apply LieDerivation.ext
          intro x
          rw [LieDerivation.commutator_apply, LieDerivation.zero_apply]
          simp only [LieDerivation.smul_apply, map_smul, smul_smul,
            mul_comm t₁.val t₂.val, sub_self] }) := by
    have hD_eq : D = LieDerivation.ad K (heisenberg K) a := ha.symm
    have hψ :
        ({ toFun := fun t : AbelianLie K ↦ t.val • D
           map_add' := fun _ _ ↦ add_smul _ _ D
           map_smul' := fun r t ↦ smul_assoc r t.val D
           map_lie' := fun {t₁ t₂} ↦ by
             simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
             apply LieDerivation.ext
             intro x
             rw [LieDerivation.commutator_apply, LieDerivation.zero_apply]
             simp only [LieDerivation.smul_apply, map_smul, smul_smul,
               mul_comm t₁.val t₂.val, sub_self] } :
          AbelianLie K →ₗ⁅K⁆ LieDerivation K (heisenberg K) (heisenberg K)) =
        { toFun := fun t ↦ t.val • LieDerivation.ad K (heisenberg K) a
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun r t ↦ smul_assoc r t.val _
          map_lie' := fun {t₁ t₂} ↦ by
            simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
            apply LieDerivation.ext
            intro x
            rw [LieDerivation.commutator_apply, LieDerivation.zero_apply]
            simp only [LieDerivation.smul_apply, map_smul, smul_smul,
              mul_comm t₁.val t₂.val, sub_self] } := by
      apply LieHom.ext
      intro t
      apply LieDerivation.ext
      intro x
      change t.val • D x = t.val • (LieDerivation.ad K (heisenberg K) a) x
      rw [hD_eq]
    rw [hψ]
    exact splitsTrivially_semiDirectSum_ad a
  exact ⟨ρ₀, D, hρ₀_ne, hρ₀_der, fun _ ↦ rfl, hsplit⟩

end Erratum2

section Erratum3

/-- **Erratum 3a**: for any odd-dimensional Lie algebra over a field of characteristic not `2`
with any basis `b`, the collapsed structure-constant matrix `M i j := ∑ k, c_{ij}^k` is
skew-symmetric of odd order and hence has determinant `0`. -/
theorem erratum3_odd_dim_det_sum_structureConstants_eq_zero
    {K A : Type*} [Field K] [NeZero (2 : K)] [LieRing A] [LieAlgebra K A]
    {m : ℕ} (b : Basis (Fin (2 * m + 1)) K A) :
    Matrix.det (fun i j : Fin (2 * m + 1) ↦ ∑ k : Fin (2 * m + 1), b.repr ⁅b i, b j⁆ k) = 0 := by
  let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
    fun i j ↦ ∑ k : Fin (2 * m + 1), b.repr ⁅b i, b j⁆ k
  have hMT : M.transpose = -M := by
    ext j i
    change (∑ k, b.repr ⁅b i, b j⁆ k) = -(∑ k, b.repr ⁅b j, b i⁆ k)
    rw [← lie_skew (b i) (b j), map_neg]
    simp only [Finsupp.coe_neg, Pi.neg_apply, Finset.sum_neg_distrib]
  have hdet : M.det = -M.det := by
    calc M.det = M.transpose.det := (Matrix.det_transpose M).symm
      _ = (-M).det := congrArg Matrix.det hMT
      _ = (-1 : K) ^ (2 * m + 1) * M.det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -M.det := by simp [pow_add, pow_mul]
  have h2 : (2 : K) * M.det = 0 := by linear_combination hdet
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

/-- **Erratum 3b**: `sl₂(ℝ)` is complete (`center = ⊥`), yet its collapsed structure-constant
matrix with respect to the standard basis has determinant `0`. -/
theorem erratum3_slFinTwo_complete_yet_det_zero :
    LieAlgebra.IsComplete ℝ (SpecialLinear.sl (Fin 2) ℝ) ∧
      ∃ b : Basis (Fin 3) ℝ (SpecialLinear.sl (Fin 2) ℝ),
        Matrix.det (fun i j : Fin 3 ↦ ∑ k : Fin 3, b.repr ⁅b i, b j⁆ k) = 0 :=
  ⟨isComplete_slFinTwo, det_sum_structureConstants_slFinTwo_eq_zero⟩

/-- **Erratum 3c**: `sl₂(K) × K` is never complete. -/
theorem erratum3_not_isComplete_slFinTwo_prod_field (K : Type*) [Field K] :
    ¬ LieAlgebra.IsComplete K (SpecialLinear.sl (Fin 2) K × AbelianLie K) := by
  have _ : Nontrivial (AbelianLie K) := ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg AbelianLie.val h)⟩⟩
  exact not_isComplete_prod_of_isLieAbelian

/-- **Erratum 3d**: `so₃(ℝ) × ℝ` is never complete. -/
theorem erratum3_not_isComplete_so3_prod_real :
    ¬ LieAlgebra.IsComplete ℝ (Orthogonal.so (Fin 3) ℝ × AbelianLie ℝ) := by
  have _ : Nontrivial (AbelianLie ℝ) :=
    ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg AbelianLie.val h)⟩⟩
  exact not_isComplete_prod_of_isLieAbelian

end Erratum3

section Erratum4

/-- **Erratum 4a**: the 1-dimensional abelian Lie algebra `AbelianLie K` is nilpotent,
1-dimensional, and cocomplete. -/
theorem erratum4_isCocomplete_abelian_one (K : Type*) [Field K] :
    LieRing.IsNilpotent (AbelianLie K) ∧
      Module.finrank K (AbelianLie K) = 1 ∧
      IsCocomplete K (AbelianLie K) := by
  have _ : FiniteDimensional K (AbelianLie K) := Module.Finite.equiv (AbelianLie.linearEquiv K K)
  have hdim : Module.finrank K (AbelianLie K) = 1 := by
    rw [← (AbelianLie.linearEquiv K K).finrank_eq, Module.finrank_self]
  refine ⟨inferInstance, hdim, ?_⟩
  rw [isCocomplete_iff_subsingleton_secondCohomology,
    LieModule.Cohomology.subsingleton_secondCohomology_iff]
  intro c
  refine ⟨0, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [map_zero]
  change 0 = c.1 x y
  have hx : x = x.val • ⟨(1 : K)⟩ := AbelianLie.ext (by simp)
  have hy : y = y.val • ⟨(1 : K)⟩ := AbelianLie.ext (by simp)
  conv_rhs => rw [hx, hy]
  rw [map_smul, map_smul, LinearMap.smul_apply, twoCochain_alt c.1, smul_zero, smul_zero]

private noncomputable def abelianTwoSecondCohomologyEquiv (K : Type*) [Field K] :
    LieModule.Cohomology.secondCohomology K (AbelianLie (Fin 2 → K))
      (TrivialLieModule K (AbelianLie (Fin 2 → K)) K) ≃ₗ[K] K := by
  let D0 : Module.End K (Fin 1 → K) := 0
  let eL : AbelianLie (Fin 2 → K) ≃ₗ⁅K⁆ almostAbelianLie D0 :=
    { toFun := fun v ↦ ⟨⟨fun _ ↦ v.val 0⟩, ⟨v.val 1⟩⟩
      invFun := fun p ↦ ⟨![p.left.val 0, p.right.val]⟩
      left_inv := fun v ↦ AbelianLie.ext (by ext i; fin_cases i <;> rfl)
      right_inv := fun p ↦ by
        rcases p with ⟨⟨l⟩, ⟨r⟩⟩
        apply SemiDirectSum.ext
        · apply AbelianLie.ext; ext i; fin_cases i; rfl
        · rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {x y} ↦ by
        change (⟨⟨fun _ ↦ (⁅x, y⁆ : AbelianLie (Fin 2 → K)).val 0⟩,
            ⟨(⁅x, y⁆ : AbelianLie (Fin 2 → K)).val 1⟩⟩ : almostAbelianLie D0) =
          ⁅(⟨⟨fun _ ↦ x.val 0⟩, ⟨x.val 1⟩⟩ : almostAbelianLie D0),
            ⟨⟨fun _ ↦ y.val 0⟩, ⟨y.val 1⟩⟩⁆
        rw [AbelianLie.lie_eq_zero, almostAbelianLie_lie_mk]
        apply SemiDirectSum.ext
        · apply AbelianLie.ext; ext i; simp [D0]
        · apply AbelianLie.ext; simp }
  let eM : TrivialLieModule K (AbelianLie (Fin 2 → K)) K ≃ₗ[K]
      TrivialLieModule K (almostAbelianLie D0) K :=
    (TrivialLieModule.equiv K (AbelianLie (Fin 2 → K)) K).trans
      (TrivialLieModule.equiv K (almostAbelianLie D0) K).symm
  let e1 := LieModule.Cohomology.secondCohomologyEquiv eM eL.symm
  let e2 := secondCohomology_almostAbelianLie_equiv D0
  have hsub : Subsingleton (dualCancelSubmodule D0) := by
    refine ⟨fun a b ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ ?_⟩
    have hvan (ω : (Fin 1 → K) [⋀^Fin 2]→ₗ[K] K) : ω v = 0 := by
      let u : Fin 1 → K := fun _ ↦ 1
      have h0 : v = Function.update ![u, v 1] 0 (v 0 0 • u) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [u, smul_eq_mul]
      have h1 : Function.update ![u, v 1] 0 u = ![u, v 1] := by
        ext i j; fin_cases i <;> rfl
      have h2 : (![u, v 1] : Fin 2 → Fin 1 → K) = Function.update ![u, u] 1 (v 1 0 • u) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [u, smul_eq_mul]
      have h3 : Function.update ![u, u] 1 u = ![u, u] := by
        ext i j; fin_cases i <;> rfl
      rw [h0, ω.map_update_smul, h1, h2, ω.map_update_smul, h3,
        ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide), smul_zero, smul_zero]
    rw [hvan a.1, hvan b.1]
  let e3 : (dualCancelSubmodule D0 ×
      (Module.Dual K (Fin 1 → K) ⧸ LinearMap.range D0.dualMap)) ≃ₗ[K]
      (Module.Dual K (Fin 1 → K) ⧸ LinearMap.range D0.dualMap) :=
    { toFun := fun p ↦ p.2
      invFun := fun q ↦ (0, q)
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e4 : (Module.Dual K (Fin 1 → K) ⧸ LinearMap.range D0.dualMap) ≃ₗ[K]
      Module.Dual K (Fin 1 → K) :=
    Submodule.quotEquivOfEqBot _ (by
      rw [show D0.dualMap = 0 from by ext f v; simp [D0], LinearMap.range_zero])
  let e5 : Module.Dual K (Fin 1 → K) ≃ₗ[K] K :=
    { toFun := fun f ↦ f (fun _ ↦ 1)
      invFun := fun c ↦
        { toFun := fun v ↦ c * v 0
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun r v ↦ by simp [smul_eq_mul]; ring }
      left_inv := fun f ↦ LinearMap.ext fun v ↦ by
        have hv : v = v 0 • (fun _ : Fin 1 ↦ (1 : K)) := by
          ext i; fin_cases i; simp [smul_eq_mul]
        conv_rhs => rw [hv]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
        ring
      right_inv := fun c ↦ mul_one c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ((e1.trans e2).trans e3).trans (e4.trans e5)

/-- **Erratum 4b**: the 2-dimensional abelian Lie algebra `AbelianLie (Fin 2 → K)` is nilpotent,
2-dimensional, and has second Betti number `b₂ = 1 < 2`. -/
theorem erratum4_bettiNumber_abelian_two (K : Type*) [Field K] :
    LieRing.IsNilpotent (AbelianLie (Fin 2 → K)) ∧
      Module.finrank K (AbelianLie (Fin 2 → K)) = 2 ∧
      bettiNumber K (AbelianLie (Fin 2 → K)) 2 = 1 ∧
      bettiNumber K (AbelianLie (Fin 2 → K)) 2 < 2 := by
  have _ : FiniteDimensional K (AbelianLie (Fin 2 → K)) :=
    Module.Finite.equiv (AbelianLie.linearEquiv K (Fin 2 → K))
  have hdim : Module.finrank K (AbelianLie (Fin 2 → K)) = 2 := by
    rw [← (AbelianLie.linearEquiv K (Fin 2 → K)).finrank_eq, Module.finrank_fin_fun]
  have hb2 : bettiNumber K (AbelianLie (Fin 2 → K)) 2 = 1 := by
    rw [bettiNumber_def, (cohomologyTwoEquivSecondCohomology K (AbelianLie (Fin 2 → K))
      (TrivialLieModule K (AbelianLie (Fin 2 → K)) K)).finrank_eq,
      (abelianTwoSecondCohomologyEquiv K).finrank_eq, Module.finrank_self]
  exact ⟨inferInstance, hdim, hb2, by omega⟩

/-- **Erratum 4c**: Table 2 parameter values omitted by the paper where the listed Lie algebras
fail to be cocomplete (`S3_1(0)`, `S3_1(-1)`, `S3_3(0)`, `S4_3(1,-1)`, `S4_4(-1)`, `S4_5(0,1)`,
`S4_5(1,0)`, `S4_8(-1/2)`, `S4_8(-2)`, `S4_9(0)`). -/
theorem erratum4_table2_excluded_parameters :
    ¬ IsCocomplete ℂ (S3_1 (0 : ℂ)) ∧ ¬ IsCocomplete ℂ (S3_1 (-1 : ℂ)) ∧
      ¬ IsCocomplete ℝ (S3_3 0) ∧ ¬ IsCocomplete ℂ (S4_3 (1 : ℂ) (-1)) ∧
      ¬ IsCocomplete ℂ (S4_4 (-1 : ℂ)) ∧ ¬ IsCocomplete ℝ (S4_5 0 1) ∧
      ¬ IsCocomplete ℝ (S4_5 1 0) ∧ ¬ IsCocomplete ℝ (S4_8 (-(2 : ℝ)⁻¹)) ∧
      ¬ IsCocomplete ℝ (S4_8 (-2 : ℝ)) ∧ ¬ IsCocomplete ℝ (S4_9 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCocomplete_s3_1_iff_complex]; simp
  · rw [isCocomplete_s3_1_iff_complex]; simp
  · rw [isCocomplete_s3_3_iff]; simp
  · rw [isCocomplete_s4_3_iff_complex]; norm_num
  · rw [isCocomplete_s4_4_iff_complex]; simp
  · rw [isCocomplete_s4_5_iff]; simp
  · rw [isCocomplete_s4_5_iff]; simp
  · rw [isCocomplete_s4_8_iff_real]; norm_num
  · rw [isCocomplete_s4_8_iff_real]; norm_num
  · rw [isCocomplete_s4_9_iff]; simp

end Erratum4

section Erratum5

/-- **Erratum 5a**: `AffineLine ℝ × AbelianLie ℝ` contains a codimension-1 abelian subalgebra `S`
(spanned by `(dilation ℝ, 0)` and `(0, ⟨1⟩)`) that is **not** a Lie ideal. -/
theorem erratum5_codimOne_abelian_nonIdeal :
    ∃ S : LieSubalgebra ℝ (AffineLine ℝ × AbelianLie ℝ),
      IsLieAbelian S ∧
      Module.finrank ℝ S + 1 = Module.finrank ℝ (AffineLine ℝ × AbelianLie ℝ) ∧
      ¬ (∀ x y : AffineLine ℝ × AbelianLie ℝ, y ∈ S → ⁅x, y⁆ ∈ S) := by
  let L := AffineLine ℝ × AbelianLie ℝ
  let d : L := (AffineLine.dilation ℝ, 0)
  let t : L := (AffineLine.translation ℝ, 0)
  let z : L := (0, ⟨(1 : ℝ)⟩)
  let S : LieSubalgebra ℝ L :=
    { toSubmodule := Submodule.span ℝ {d, z}
      lie_mem' := fun {a b} ha hb ↦ by
        have hdz : ⁅d, z⁆ = 0 := Prod.ext (lie_zero _) (zero_lie _)
        have hzd : ⁅z, d⁆ = 0 := Prod.ext (zero_lie _) (lie_zero _)
        rcases Submodule.mem_span_pair.mp ha with ⟨a₁, a₂, rfl⟩
        rcases Submodule.mem_span_pair.mp hb with ⟨b₁, b₂, rfl⟩
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hdz, hzd,
          smul_zero, add_zero]
        exact Submodule.zero_mem _ }
  have hSab : IsLieAbelian S := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    have hdz : ⁅d, z⁆ = 0 := Prod.ext (lie_zero _) (zero_lie _)
    have hzd : ⁅z, d⁆ = 0 := Prod.ext (zero_lie _) (lie_zero _)
    rcases Submodule.mem_span_pair.mp ha with ⟨a₁, a₂, rfl⟩
    rcases Submodule.mem_span_pair.mp hb with ⟨b₁, b₂, rfl⟩
    simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, hdz, hzd]⟩
  have hlin : LinearIndependent ℝ ![d, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : (c 0 • d + c 1 • z).1.1 = 0 := congrArg (fun p : L ↦ p.1.1) (by
      simpa [Fin.sum_univ_two] using hc)
    have h2 : (c 0 • d + c 1 • z).2.val = 0 := congrArg (fun p : L ↦ p.2.val) (by
      simpa [Fin.sum_univ_two] using hc)
    have hc0 : c 0 = 0 := by
      have h1' : c 0 * (AffineLine.dilation ℝ).1 + c 1 * (0 : ℝ) = 0 := h1
      rw [AffineLine.fst_dilation, mul_one, mul_zero, add_zero] at h1'
      exact h1'
    have hc1 : c 1 = 0 := by
      have h2' : c 0 * (0 : ℝ) + c 1 * (1 : ℝ) = 0 := h2
      rw [mul_zero, mul_one, zero_add] at h2'
      exact h2'
    fin_cases i <;> assumption
  have hSdim : Module.finrank ℝ S = 2 := by
    have hsr : Set.range ![d, z] = ({d, z} : Set L) := by ext x; simp; tauto
    change Module.finrank ℝ (Submodule.span ℝ {d, z}) = 2
    rw [← hsr, finrank_span_eq_card hlin, Fintype.card_fin]
  have hLdim : Module.finrank ℝ (AffineLine ℝ × AbelianLie ℝ) = 3 := by
    have _ : FiniteDimensional ℝ (AbelianLie ℝ) :=
      Module.Finite.equiv (AbelianLie.linearEquiv ℝ ℝ)
    rw [Module.finrank_prod, show Module.finrank ℝ (AffineLine ℝ) = 2 from by
      change Module.finrank ℝ (ℝ × ℝ) = 2; rw [Module.finrank_prod, Module.finrank_self],
      ← (AbelianLie.linearEquiv ℝ ℝ).finrank_eq, Module.finrank_self]
  have hdim : Module.finrank ℝ S + 1 = Module.finrank ℝ (AffineLine ℝ × AbelianLie ℝ) := by
    erw [hSdim, hLdim]
  have hnideal : ¬ (∀ x y : L, y ∈ S → ⁅x, y⁆ ∈ S) := by
    intro hid
    have hdmem : d ∈ S := Submodule.subset_span (by left; rfl)
    have hbr : ⁅t, d⁆ ∈ S := hid t d hdmem
    have hbr_eq : ⁅t, d⁆ = -t := by
      refine Prod.ext ?_ (by
        change ⁅(0 : AbelianLie ℝ), (0 : AbelianLie ℝ)⁆ = -(0 : AbelianLie ℝ)
        rw [lie_zero, neg_zero])
      change ⁅AffineLine.translation ℝ, AffineLine.dilation ℝ⁆ = -AffineLine.translation ℝ
      rw [← lie_skew, AffineLine.lie_dilation_translation]
    rw [hbr_eq] at hbr
    rcases Submodule.mem_span_pair.mp hbr with ⟨c₁, c₂, hceq⟩
    have hc1 : c₁ = 0 := by
      have hfst : (c₁ • d + c₂ • z).1.1 = (-t).1.1 := congrArg (fun p : L ↦ p.1.1) hceq
      have hfst' : c₁ * (AffineLine.dilation ℝ).1 + c₂ * (0 : ℝ) =
          -(AffineLine.translation ℝ).1 := hfst
      rw [AffineLine.fst_dilation, AffineLine.fst_translation, mul_one, mul_zero,
        add_zero, neg_zero] at hfst'
      exact hfst'
    have h01 : (0 : ℝ) = -1 := by
      have hsnd : (c₁ • d + c₂ • z).1.2 = (-t).1.2 := congrArg (fun p : L ↦ p.1.2) hceq
      have hsnd' : c₁ * (AffineLine.dilation ℝ).2 + c₂ * (0 : ℝ) =
          -(AffineLine.translation ℝ).2 := hsnd
      rw [AffineLine.snd_dilation, AffineLine.snd_translation, mul_zero, mul_zero,
        add_zero] at hsnd'
      exact hsnd'
    linarith
  exact ⟨S, hSab, hdim, hnideal⟩

/-- The alternating 2-form `e₀^* ∧ e₂^*` on `Fin 3 → ℝ`. -/
def e0e2Wedge : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun m := m 0 0 * m 1 2 - m 0 2 * m 1 0
  map_update_add' m i x y := by fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' m i r x := by fin_cases i <;> simp [Function.update, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' m i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · have h0 : m 0 0 = m 1 0 := congrFun hij 0
      have h2 : m 0 2 = m 1 2 := congrFun hij 2
      rw [h0, h2]; ring
    · have h0 : m 1 0 = m 0 0 := congrFun hij 0
      have h2 : m 1 2 = m 0 2 := congrFun hij 2
      rw [h0, h2]; ring
    · exact absurd rfl hne

/-- The alternating 2-form `e₁^* ∧ e₂^*` on `Fin 3 → ℝ`. -/
def e1e2Wedge : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun m := m 0 1 * m 1 2 - m 0 2 * m 1 1
  map_update_add' m i x y := by fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' m i r x := by fin_cases i <;> simp [Function.update, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' m i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · have h1 : m 0 1 = m 1 1 := congrFun hij 1
      have h2 : m 0 2 = m 1 2 := congrFun hij 2
      rw [h1, h2]; ring
    · have h1 : m 1 1 = m 0 1 := congrFun hij 1
      have h2 : m 1 2 = m 0 2 := congrFun hij 2
      rw [h1, h2]; ring
    · exact absurd rfl hne

/-- **Erratum 5b**: on `D = diag_block(J_2(1), -1)` over `ℝ`, `v₀ = e₀` and `w₀ = e₂` are
eigenvectors for `1` and `-1` (`1 + (-1) = 0`), yet their dual-basis wedge `v₀^* ∧ w₀^*` fails to
belong to `dualCancelSubmodule D` (whereas the wedge of eigenvectors `e₁^*, e₂^*` of `D.dualMap`
does lie in `dualCancelSubmodule D`). -/
theorem erratum5_eigendual_wedge_not_mem_dualCancelSubmodule :
    let D : Module.End ℝ (Fin 3 → ℝ) :=
      { toFun := fun v ↦ ![v 0 + v 1, v 1, -v 2]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
    D ![1, 0, 0] = (1 : ℝ) • ![1, 0, 0] ∧
      D ![0, 0, 1] = (-1 : ℝ) • ![0, 0, 1] ∧
      e0e2Wedge ≠ 0 ∧
      e0e2Wedge ∉ dualCancelSubmodule D ∧
      e1e2Wedge ≠ 0 ∧
      e1e2Wedge ∈ dualCancelSubmodule D := by
  intro D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [D]
  · ext i; fin_cases i <;> simp [D]
  · intro h0
    have h1 := congrArg (fun f : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ f ![![1, 0, 0], ![0, 0, 1]]) h0
    simp [e0e2Wedge] at h1
  · intro hmem
    have h := (mem_dualCancelSubmodule D e0e2Wedge).mp hmem ![0, 1, 0] ![0, 0, 1]
    simp [e0e2Wedge, D] at h
  · intro h0
    have h1 := congrArg (fun f : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ f ![![0, 1, 0], ![0, 0, 1]]) h0
    simp [e1e2Wedge] at h1
  · rw [mem_dualCancelSubmodule]
    intro v₁ v₂
    change (v₁ 1 * v₂ 2 - (-v₁ 2) * v₂ 1) + (v₁ 1 * (-v₂ 2) - v₁ 2 * v₂ 1) = 0
    ring

end Erratum5

section Erratum6

/-- **Erratum 6a**: over `ℝ`, `C41 2 3` is not isomorphic to `C41 (1/3) (3/2)` (refuting the
printed fifth equivalence `(1/μ, μ/λ)` in Table 3), while it is isomorphic to `C41 (1/3) (2/3)`
(`(1/μ, λ/μ)`). -/
theorem erratum6_not_equiv_c41_table3_fifth :
    IsEmpty (C41 (2 : ℝ) 3 ≃ₗ⁅ℝ⁆ C41 (1 / 3 : ℝ) (3 / 2 : ℝ)) ∧
      Nonempty (C41 (2 : ℝ) 3 ≃ₗ⁅ℝ⁆ C41 (1 / 3 : ℝ) (2 / 3 : ℝ)) := by
  refine ⟨⟨fun e ↦ ?_⟩, ?_⟩
  · have h : Nonempty (C41 (2 : ℝ) 3 ≃ₗ⁅ℝ⁆ C41 (1 / 3 : ℝ) (3 / 2 : ℝ)) := ⟨e⟩
    rw [c41_equiv_iff_orbit] at h
    norm_num at h
  · rw [one_div]
    exact ⟨c41_equiv_inv_right_div (2 : ℝ) (by norm_num : (3 : ℝ) ≠ 0)⟩

/-- **Erratum 6b**: `R43 1 2 ≃ R43 (-1) (-2)` (refuting Table 3's claim that omitting `≡` implies
distinct `(λ, μ)` yield non-isomorphic Lie algebras). -/
theorem erratum6_equiv_r43_neg :
    Nonempty (R43 (1 : ℝ) 2 ≃ₗ⁅ℝ⁆ R43 (-1 : ℝ) (-2 : ℝ)) :=
  ⟨r43_equiv_neg 1 2⟩

/-- **Erratum 6c (Remark 4.15)**: for `M = 2 • I` and `N = I`, `PropSimilar M N` holds via
`α = 2` (`2 • N = M`), so `M` and `α • N` share the same eigenvalues whereas `α • M = 4 • I` and
`N = I` do not. -/
theorem erratum6_rmk4_15_jordan_scaling :
    let M : Module.End ℝ (Fin 2 → ℝ) := (2 : ℝ) • 1
    let N : Module.End ℝ (Fin 2 → ℝ) := 1
    PropSimilar M N ∧
      ((2 : ℝ) • M).HasEigenvalue 4 ∧ ¬ N.HasEigenvalue 4 := by
  intro M N
  refine ⟨?_, ?_, ?_⟩
  · rw [propSimilar_def]
    refine ⟨Units.mk0 2 two_ne_zero, LinearEquiv.refl ℝ (Fin 2 → ℝ), ?_⟩
    ext v i; simp [M, N]
  · rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ Module.End.eigenspace ((2 : ℝ) • M) 4 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [M]; norm_num
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · rw [Module.End.hasEigenvalue_iff]
    intro hne
    apply hne
    rw [eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [Submodule.mem_bot]
    ext i
    have hi := congrFun hv i
    simp only [N, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith

end Erratum6

end Papers.arxiv_2511_12531
