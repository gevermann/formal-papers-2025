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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.AlmostAbelianClassification
public import Papers.arxiv_2511_12531.AlmostAbelianExamples
public import TauCeti.Algebra.Lie.AffineLine

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.StdBasis

/-!
# Classification Exhaustiveness in Dimensions 2 and 3 (`arXiv:2511.12531`, Ex. 4.18 & Table 3)

This module formalizes the exhaustiveness half of the low-dimensional classification in
Example 4.18 and Table 3 of `arXiv:2511.12531` in dimensions `2` and `3`:

1. **Dimension 2 (`aff`)**: every 2-dimensional almost abelian (and every 2-dimensional non-abelian)
   Lie algebra over any field `K` is isomorphic to `TauCeti.LieAlgebra.AffineLine K`
   (`almostAbelianLie_one_equiv_affineLine`, `lieEquiv_affineLine_of_isAlmostAbelian`,
   `lieEquiv_affineLine_of_finrank_two`).
2. **Dimension 3 (`Example 4.18`)**: every element of `GL0 ℂ (Fin 2 → ℂ)` is proportionally
   similar to `c31Op a` (`a ≠ 0, -1`) or `c32Op ℂ`, and every element of `GL0 ℝ (Fin 2 → ℝ)` is
   proportionally similar to `c31Op a` (`a ≠ 0, -1`), `c32Op ℝ`, or `r33Op a` (`a ≠ 0`);
   correspondingly every 3-dimensional complex or real cocomplete almost abelian Lie algebra is
   isomorphic to `C31 a`, `C32`, or (over `ℝ`) `R33 a` (`exists_propSimilar_dim2_complex`,
   `exists_lieEquiv_dim3_complex`, `exists_propSimilar_dim2_real`, `exists_lieEquiv_dim3_real`).

## Main declarations

* `Papers.arxiv_2511_12531.almostAbelianLie_one_equiv_affineLine`,
  `Papers.arxiv_2511_12531.propSimilar_one_of_fin_one_ne_zero`,
  `Papers.arxiv_2511_12531.lieEquiv_affineLine_of_isAlmostAbelian`,
  `Papers.arxiv_2511_12531.lieEquiv_affineLine_of_finrank_two`
* `Papers.arxiv_2511_12531.exists_propSimilar_dim2_of_split_quadratic`,
  `Papers.arxiv_2511_12531.exists_propSimilar_dim2_complex`,
  `Papers.arxiv_2511_12531.exists_lieEquiv_dim3_complex`,
  `Papers.arxiv_2511_12531.exists_propSimilar_dim2_real`,
  `Papers.arxiv_2511_12531.exists_lieEquiv_dim3_real`

## Source correspondence

* `ArXiv_Version.tex`: Example 4.18 (lines 1033–1094) and Table 3 rows `aff`, `C_{3.1}^\lambda`,
  `C_{3.2}`, and `R_{3.3}^\lambda` (lines 1105–1109).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module
open scoped TensorProduct

section SharedExhaustivenessHelpers

private lemma propSimilar_of_basis_eq {K : Type*} [Field K] {n : ℕ}
    {D D' : Module.End K (Fin n → K)} (α : Kˣ) (Φ : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (h : ∀ i : Fin n, D (Φ (Pi.single i 1)) = Φ (α.1 • D' (Pi.single i 1))) :
    PropSimilar D D' := by
  rw [propSimilar_def]
  refine ⟨α, Φ, (Pi.basisFun K (Fin n)).ext fun i ↦ ?_⟩
  rw [Pi.basisFun_apply]
  exact Φ.eq_symm_apply.mpr (h i).symm

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  fun i ↦ match i with | 0 => h0 | 1 => h1

private lemma basis_equivFun_symm_single {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (B : Module.Basis (Fin n) K V) (i : Fin n) :
    B.equivFun.symm (Pi.single i 1) = B i := by
  apply B.equivFun.injective
  rw [B.equivFun.apply_symm_apply]
  ext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

private lemma basis_equivFun_symm_single_vec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} [Nonempty (Fin n)] {v : Fin n → V} (hv : LinearIndependent K v)
    (hn : Fintype.card (Fin n) = Module.finrank K V) (i : Fin n) :
    (basisOfLinearIndependentOfCardEqFinrank hv hn).equivFun.symm (Pi.single i 1) = v i := by
  rw [basis_equivFun_symm_single, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma ne_zero_of_hasEigenvalue_of_isUnit {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {D : Module.End K V} (hunit : IsUnit D)
    {μ : K} (hμ : D.HasEigenvalue μ) : μ ≠ 0 := by
  rintro rfl
  obtain ⟨v, hvmem, hv0⟩ := hμ.exists_hasEigenvector
  have hv : D v = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hvmem
  have hker : v ∈ LinearMap.ker D := LinearMap.mem_ker.mpr hv
  rw [(LinearMap.isUnit_iff_ker_eq_bot D).mp hunit, Submodule.mem_bot] at hker
  exact hv0 hker

private lemma two_ne_zero_of_sum_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D : Module.End K V}
    (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0)
    {μ : K} (hμ : D.HasEigenvalue μ) : (2 : K) ≠ 0 := by
  intro h2
  apply hsum μ μ hμ hμ
  rw [← two_mul, h2, zero_mul]

private lemma hasEigenvalue_baseChange_of_hasEigenvalue
    {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D : Module.End K V) {μ : K} (hμ : D.HasEigenvalue μ) :
    Module.End.HasEigenvalue (D.baseChange L) (algebraMap K L μ) := by
  obtain ⟨v, hvmem, hv0⟩ := hμ.exists_hasEigenvector
  have hv : D v = μ • v := Module.End.mem_eigenspace_iff.mp hvmem
  let hb := Module.finBasis K V
  let hbc := hb.baseChange L
  have htmul0 : (1 : L) ⊗ₜ[K] v ≠ 0 := by
    intro h0
    apply hv0
    apply hb.ext_elem
    intro i
    have hi : hbc.repr ((1 : L) ⊗ₜ[K] v) i = 0 := by rw [h0, map_zero, Finsupp.zero_apply]
    simp only [hbc, Module.Basis.baseChange_repr_tmul, mul_one, Algebra.smul_def] at hi
    rw [map_zero]
    exact (RingHom.injective (algebraMap K L)) (by simpa using hi)
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, htmul0⟩
  rw [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]

private lemma monic_deg_two_eq {K : Type*} [Field K] {p : Polynomial K}
    (hm : p.Monic) (hd : p.natDegree = 2) :
    p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | k
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · have hl : p.leadingCoeff = 1 := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hl
    simp [Polynomial.coeff_X_pow, hl]
  · have hlt : p.natDegree < k + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    have hdeg1 : (Polynomial.C (p.coeff 1) * Polynomial.X).natDegree ≤ 1 := by
      calc (Polynomial.C (p.coeff 1) * Polynomial.X).natDegree
          ≤ (Polynomial.C (p.coeff 1)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < k + 3),
      Polynomial.coeff_C_of_ne_zero (by omega)]
    simp [show k + 3 ≠ 2 by omega]

private lemma real_no_root_deg_two_complete_square {q : Polynomial ℝ}
    (hm : q.Monic) (hd : q.natDegree = 2) (hno : ∀ t : ℝ, ¬ q.IsRoot t) :
    let b := -(q.coeff 1) / 2
    let β := Real.sqrt (q.coeff 0 - (q.coeff 1) ^ 2 / 4)
    0 < q.coeff 0 - (q.coeff 1) ^ 2 / 4 ∧ β ≠ 0 ∧
      q = (Polynomial.X - Polynomial.C b) ^ 2 + Polynomial.C (β ^ 2) := by
  intro b β
  have hq : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 0) :=
    monic_deg_two_eq hm hd
  have hpos : 0 < q.coeff 0 - (q.coeff 1) ^ 2 / 4 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · apply hno b
      rw [Polynomial.IsRoot, hq]
      simp [b]
      linarith
    · let s := Real.sqrt (-((q.coeff 0) - (q.coeff 1) ^ 2 / 4))
      have hs2 : s ^ 2 = -((q.coeff 0) - (q.coeff 1) ^ 2 / 4) :=
        Real.sq_sqrt (by linarith)
      apply hno (b + s)
      rw [Polynomial.IsRoot, hq]
      simp [b]
      linear_combination hs2
  have hβ0 : β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hβ2 : β ^ 2 = q.coeff 0 - (q.coeff 1) ^ 2 / 4 := Real.sq_sqrt hpos.le
  refine ⟨hpos, hβ0, ?_⟩
  rw [hq]
  have hc1 : Polynomial.C (q.coeff 1) = Polynomial.C (-2 * b) := by
    congr 1; simp [b]; ring
  have hc0 : Polynomial.C (q.coeff 0) = Polynomial.C (b ^ 2 + β ^ 2) := by
    congr 1; simp only [b, hβ2]; ring
  rw [hc1, hc0, map_mul, map_neg, map_ofNat, map_add, map_pow]
  ring

private lemma rot2_linearIndependent {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : Module.End ℝ W) (β : ℝ) (hβ : β ≠ 0) (w₀ w₁ : W) (hw₀ : w₀ ≠ 0)
    (hw₀_step : T w₀ = (-β) • w₁) (hw₁_step : T w₁ = β • w₀) :
    LinearIndependent ℝ ![w₀, w₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • w₀ + c 1 • w₁ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hTc : T (c 0 • w₀ + c 1 • w₁) = 0 := by rw [hc', map_zero]
  rw [map_add T, map_smul T (c 0) w₀, map_smul T (c 1) w₁, hw₀_step, hw₁_step,
    smul_smul, smul_smul] at hTc
  have hcomb : (β * c 0) • (c 0 • w₀ + c 1 • w₁) +
      c 1 • ((c 0 * (-β)) • w₁ + (c 1 * β) • w₀) = 0 := by
    rw [hc', hTc, smul_zero, smul_zero, add_zero]
  have hscal : (β * (c 0 ^ 2 + c 1 ^ 2)) • w₀ = 0 := by
    calc (β * (c 0 ^ 2 + c 1 ^ 2)) • w₀
        = (β * c 0) • (c 0 • w₀ + c 1 • w₁) +
            c 1 • ((c 0 * (-β)) • w₁ + (c 1 * β) • w₀) := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            have h1 : β * c 0 * c 1 + c 1 * (c 0 * (-β)) = 0 := by ring
            have h2 : β * c 0 * c 0 + c 1 * (c 1 * β) = β * (c 0 ^ 2 + c 1 ^ 2) := by ring
            rw [add_comm ((c 1 * (c 0 * (-β))) • w₁), add_add_add_comm, ← add_smul, ← add_smul,
              h2, h1, zero_smul, add_zero]
      _ = 0 := hcomb
  rcases smul_eq_zero.mp hscal with hcoeff | h0
  · have hsum0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (mul_eq_zero.mp hcoeff).resolve_left hβ
    have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  · exact absurd h0 hw₀

private lemma rot2_pair_spec {W : Type*} [AddCommGroup W] [Module ℝ W]
    (D : Module.End ℝ W) (b β : ℝ) (hβ : β ≠ 0) (w₀ : W) (hw₀ : w₀ ≠ 0)
    (hsq : ((D - b • (1 : Module.End ℝ W)) ^ 2) w₀ = -(β ^ 2) • w₀) :
    let w₁ : W := (-β⁻¹) • (D - b • (1 : Module.End ℝ W)) w₀
    D w₀ = b • w₀ - β • w₁ ∧ D w₁ = β • w₀ + b • w₁ ∧ LinearIndependent ℝ ![w₀, w₁] := by
  intro w₁
  have hw₀_step : (D - b • (1 : Module.End ℝ W)) w₀ = (-β) • w₁ := by
    simp only [w₁, smul_smul]
    rw [show (-β) * (-β⁻¹) = 1 from by field_simp, one_smul]
  have hDw₀ : D w₀ = b • w₀ - β • w₁ := by
    have hsub : D w₀ - b • w₀ = (-β) • w₁ := hw₀_step
    rw [eq_add_of_sub_eq hsub, neg_smul, sub_eq_add_neg, add_comm]
  have hw₁_step : (D - b • (1 : Module.End ℝ W)) w₁ = β • w₀ := by
    calc (D - b • (1 : Module.End ℝ W)) w₁
        = (-β⁻¹) • (((D - b • (1 : Module.End ℝ W)) ^ 2) w₀) := by
            simp only [w₁, map_smul, pow_two, mul_apply_eq_comp]
      _ = (-β⁻¹) • (-(β ^ 2) • w₀) := by rw [hsq]
      _ = β • w₀ := by
            rw [smul_smul]
            congr 1
            field_simp
  have hDw₁ : D w₁ = β • w₀ + b • w₁ := by
    have hsub : D w₁ - b • w₁ = β • w₀ := hw₁_step
    exact eq_add_of_sub_eq hsub
  have hind : LinearIndependent ℝ ![w₀, w₁] :=
    rot2_linearIndependent (D - b • (1 : Module.End ℝ W)) β hβ w₀ w₁ hw₀ hw₀_step hw₁_step
  exact ⟨hDw₀, hDw₁, hind⟩

end SharedExhaustivenessHelpers

section Dim2Exhaustiveness

/-- Over any commutative ring `K`, the 2-dimensional almost abelian Lie algebra defined by
`1 : Module.End K (Fin 1 → K)` is isomorphic to `TauCeti.LieAlgebra.AffineLine K`. -/
def almostAbelianLie_one_equiv_affineLine (K : Type*) [CommRing K] :
    almostAbelianLie (1 : Module.End K (Fin 1 → K)) ≃ₗ⁅K⁆ TauCeti.LieAlgebra.AffineLine K where
  toFun z := (z.right.val, z.left.val 0)
  invFun u := ⟨⟨fun _ ↦ u.2⟩, ⟨u.1⟩⟩
  left_inv z := by
    rcases z with ⟨⟨v⟩, ⟨t⟩⟩
    apply SemiDirectSum.ext
    · apply AbelianLie.ext
      ext i
      rw [Fin.eq_zero i]
    · rfl
  right_inv u := by
    apply TauCeti.LieAlgebra.AffineLine.ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {z₁ z₂} := by
    rcases z₁ with ⟨⟨v₁⟩, ⟨t₁⟩⟩
    rcases z₂ with ⟨⟨v₂⟩, ⟨t₂⟩⟩
    rw [almostAbelianLie_lie_mk]
    apply TauCeti.LieAlgebra.AffineLine.ext
    · simp [TauCeti.LieAlgebra.AffineLine.fst_lie]
    · simp [TauCeti.LieAlgebra.AffineLine.snd_lie]
      ring

/-- Every nonzero endomorphism `D : Module.End K (Fin 1 → K)` is proportionally similar to `1`. -/
theorem propSimilar_one_of_fin_one_ne_zero {K : Type*} [Field K]
    {D : Module.End K (Fin 1 → K)} (hD : D ≠ 0) :
    PropSimilar D (1 : Module.End K (Fin 1 → K)) := by
  let e₀ : Fin 1 → K := fun _ ↦ 1
  let c : K := D e₀ 0
  have hv_eq (v : Fin 1 → K) : v = v 0 • e₀ := by
    ext i; rw [Fin.eq_zero i]; simp [e₀]
  have hDv_eq (v : Fin 1 → K) : D v = c • v := by
    conv_lhs => rw [hv_eq v, map_smul]
    ext i
    rw [Fin.eq_zero i]
    simp [c, e₀, mul_comm]
  have hc0 : c ≠ 0 := by
    intro hc
    apply hD
    refine LinearMap.ext fun v ↦ ?_
    rw [hDv_eq v, hc, zero_smul, LinearMap.zero_apply]
  rw [propSimilar_def]
  refine ⟨Units.mk0 c hc0, LinearEquiv.refl K (Fin 1 → K), LinearMap.ext fun v ↦ ?_⟩
  simp [hDv_eq v]

/-- **Table 3 (`aff`)**: every 2-dimensional almost abelian Lie algebra over any field `K` is
isomorphic to `TauCeti.LieAlgebra.AffineLine K`. -/
theorem lieEquiv_affineLine_of_isAlmostAbelian
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hdim : Module.finrank K C = 2) (hAA : IsAlmostAbelian K C) :
    Nonempty (C ≃ₗ⁅K⁆ TauCeti.LieAlgebra.AffineLine K) := by
  obtain ⟨m, D, hm, hD, ⟨e₁⟩⟩ := lieEquiv_almostAbelianLie_of_isAlmostAbelian hAA
  have hm1 : m = 1 := by omega
  subst hm1
  have hsim := propSimilar_one_of_fin_one_ne_zero hD
  rw [propSimilar_def] at hsim
  rcases hsim with ⟨α, Φ, hsim⟩
  exact ⟨e₁.trans ((almostAbelianLie_equiv_of_propSimilar α Φ hsim).trans
    (almostAbelianLie_one_equiv_affineLine K))⟩

/-- Every 2-dimensional non-abelian Lie algebra over a field `K` is almost abelian. -/
theorem isAlmostAbelian_of_finrank_two
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hdim : Module.finrank K C = 2) (hnab : ¬ IsLieAbelian C) :
    IsAlmostAbelian K C := by
  have hpos : 0 < Module.finrank K C := by omega
  have _ : Nontrivial C := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  let S : LieSubalgebra K C :=
    { toSubmodule := Submodule.span K {x}
      lie_mem' := fun {a b} ha hb ↦ by
        rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨s, rfl⟩
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  have hSab : IsLieAbelian S :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
      rcases Submodule.mem_span_singleton.mp hb with ⟨s, rfl⟩
      change ⁅r • x, s • x⁆ = 0
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]⟩
  have hSdim : Module.finrank K S = 1 := finrank_span_singleton hx
  rw [isAlmostAbelian_def]
  exact ⟨hnab, S, hSab, by omega⟩

/-- **Table 3 (`aff`)**: every 2-dimensional non-abelian Lie algebra over any field `K` is
isomorphic to `TauCeti.LieAlgebra.AffineLine K`. -/
theorem lieEquiv_affineLine_of_finrank_two
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hdim : Module.finrank K C = 2) (hnab : ¬ IsLieAbelian C) :
    Nonempty (C ≃ₗ⁅K⁆ TauCeti.LieAlgebra.AffineLine K) :=
  lieEquiv_affineLine_of_isAlmostAbelian hdim (isAlmostAbelian_of_finrank_two hdim hnab)

end Dim2Exhaustiveness

section Dim3Exhaustiveness

/-- **Example 4.18 (split quadratic case over any field `K`)**: if `D : Module.End K (Fin 2 → K)`
is invertible, has a split characteristic polynomial, and has no two eigenvalues summing to `0`,
then `D` is proportionally similar to `c31Op a` (`a ≠ 0, -1`) or `c32Op K`. -/
theorem exists_propSimilar_dim2_of_split_quadratic
    {K : Type*} [Field K] {D : Module.End K (Fin 2 → K)}
    (hunit : IsUnit D) (hsplits : D.charpoly.Splits)
    (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0) :
    (∃ a : K, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c31Op a)) ∨ PropSimilar D (c32Op K) := by
  have hdeg : D.charpoly.natDegree = 2 := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hcard : D.charpoly.roots.card = 2 :=
    (Polynomial.splits_iff_card_roots.mp hsplits).trans hdeg
  obtain ⟨μ₀, μ₁, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hcp : D.charpoly =
      (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) := by
    rw [hsplits.eq_prod_roots_of_monic D.charpoly_monic, hroots]
    simp
  have hμ₀ : D.HasEigenvalue μ₀ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₀).mpr (by simp [Polynomial.IsRoot, hcp])
  have hμ₁ : D.HasEigenvalue μ₁ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₁).mpr (by simp [Polynomial.IsRoot, hcp])
  have hμ₀0 : μ₀ ≠ 0 := ne_zero_of_hasEigenvalue_of_isUnit hunit hμ₀
  have hμ₁0 : μ₁ ≠ 0 := ne_zero_of_hasEigenvalue_of_isUnit hunit hμ₁
  have hμ₀₁ : μ₀ + μ₁ ≠ 0 := hsum μ₀ μ₁ hμ₀ hμ₁
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_sum_ne_zero hsum hμ₀
  by_cases hne : μ₀ = μ₁
  · subst hne
    have hch : (D - μ₀ • (1 : Module.End K (Fin 2 → K))) ^ 2 = 0 := by
      have ha := LinearMap.aeval_self_charpoly D
      rw [hcp] at ha
      simpa [pow_two, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] using ha
    by_cases hT0 : D - μ₀ • (1 : Module.End K (Fin 2 → K)) = 0
    · left
      refine ⟨1, one_ne_zero, fun h1 ↦ h2 (by linear_combination h1), ?_⟩
      rw [propSimilar_def]
      refine ⟨Units.mk0 μ₀ hμ₀0, LinearEquiv.refl K (Fin 2 → K), LinearMap.ext fun v ↦ ?_⟩
      have hDv : D v = μ₀ • v := sub_eq_zero.mp (LinearMap.congr_fun hT0 v)
      ext i
      fin_cases i <;> simp [hDv]
    · right
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 2 → K, (D - μ₀ • (1 : Module.End K (Fin 2 → K))) v₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hT0 (LinearMap.ext hall)
      let T : Module.End K (Fin 2 → K) := D - μ₀ • (1 : Module.End K (Fin 2 → K))
      let v₀ : Fin 2 → K := μ₀⁻¹ • T v₁
      have hv₀0 : v₀ ≠ 0 := smul_ne_zero (inv_ne_zero hμ₀0) hv₁
      have hTv₀ : T v₀ = 0 := by
        calc T v₀ = μ₀⁻¹ • ((T ^ 2) v₁) := by
              rw [show v₀ = μ₀⁻¹ • T v₁ from rfl, map_smul T, pow_two, mul_apply_eq_comp]
          _ = 0 := by rw [hch, LinearMap.zero_apply, smul_zero]
      have hDv₀ : D v₀ = μ₀ • v₀ := sub_eq_zero.mp hTv₀
      have hDv₁ : D v₁ = μ₀ • v₀ + μ₀ • v₁ := by
        have h1 : T v₁ = μ₀ • v₀ := by
          simp only [v₀, smul_smul, mul_inv_cancel₀ hμ₀0, one_smul]
        have h2' : D v₁ - μ₀ • v₁ = μ₀ • v₀ := h1
        exact eq_add_of_sub_eq h2'
      have hind : LinearIndependent K ![v₀, v₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
        have hTc : T (c 0 • v₀ + c 1 • v₁) = 0 := by rw [hc', map_zero]
        rw [map_add T, map_smul T (c 0) v₀, map_smul T (c 1) v₁, hTv₀, smul_zero, zero_add] at hTc
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hTc).resolve_right hv₁
        rw [hc1, zero_smul, add_zero] at hc'
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc').resolve_right hv₀0
        intro i; fin_cases i
        · exact hc0
        · exact hc1
      let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
      let Φ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := B.equivFun.symm
      refine propSimilar_of_basis_eq (Units.mk0 μ₀ hμ₀0) Φ (forall_fin_two ?_ ?_)
      · have e0 : μ₀ • c32Op K (Pi.single 0 1) = μ₀ • Pi.single 0 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e0, map_smul]
        simp only [Φ, B, basis_equivFun_symm_single_vec]
        exact hDv₀
      · have e1 : μ₀ • c32Op K (Pi.single 1 1) = μ₀ • Pi.single 0 1 + μ₀ • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e1, map_add, map_smul, map_smul]
        simp only [Φ, B, basis_equivFun_symm_single_vec]
        exact hDv₁
  · left
    obtain ⟨v₀, hv₀mem, hv₀0⟩ := hμ₀.exists_hasEigenvector
    obtain ⟨v₁, hv₁mem, hv₁0⟩ := hμ₁.exists_hasEigenvector
    have hDv₀ : D v₀ = μ₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀mem
    have hDv₁ : D v₁ = μ₁ • v₁ := Module.End.mem_eigenspace_iff.mp hv₁mem
    have hind : LinearIndependent K ![v₀, v₁] :=
      D.eigenvectors_linearIndependent' ![μ₀, μ₁]
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) ![v₀, v₁]
        (fun i ↦ by
          fin_cases i
          · exact ⟨hv₀mem, hv₀0⟩
          · exact ⟨hv₁mem, hv₁0⟩)
    let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
    let Φ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := B.equivFun.symm
    refine ⟨μ₁ / μ₀, div_ne_zero hμ₁0 hμ₀0, fun h ↦ hμ₀₁ (by
        have h' := congrArg (fun x ↦ μ₀ * x) h
        rw [mul_div_cancel₀ _ hμ₀0] at h'
        linear_combination h'),
      propSimilar_of_basis_eq (Units.mk0 μ₀ hμ₀0) Φ (forall_fin_two ?_ ?_)⟩
    · have e0 : μ₀ • c31Op (μ₁ / μ₀) (Pi.single 0 1) = μ₀ • Pi.single 0 1 := by
        ext j; fin_cases j <;> simp
      rw [Units.val_mk0, e0, map_smul]
      simp only [Φ, B, basis_equivFun_symm_single_vec]
      exact hDv₀
    · have e1 : μ₀ • c31Op (μ₁ / μ₀) (Pi.single 1 1) = μ₁ • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hμ₀0]
      rw [Units.val_mk0, e1, map_smul]
      simp only [Φ, B, basis_equivFun_symm_single_vec]
      exact hDv₁

/-- **Example 4.18 (over `ℂ`, matrix level)**: every `D ∈ GL0 ℂ (Fin 2 → ℂ)` is proportionally
similar to `c31Op a` (`a ≠ 0, -1`) or `c32Op ℂ`. -/
theorem exists_propSimilar_dim2_complex
    {D : Module.End ℂ (Fin 2 → ℂ)} (hD : D ∈ GL0 ℂ (Fin 2 → ℂ)) :
    (∃ a : ℂ, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c31Op a)) ∨ PropSimilar D (c32Op ℂ) := by
  have hcoc : IsCocomplete ℂ (almostAbelianLie D) := (mem_GL0_iff_isCocomplete_complex D).mp hD
  rw [isCocomplete_almostAbelianLie_iff_complex] at hcoc
  exact exists_propSimilar_dim2_of_split_quadratic hcoc.1 (IsAlgClosed.splits _) hcoc.2

/-- **Example 4.18 (over `ℂ`, Lie algebra level)**: every 3-dimensional complex cocomplete almost
abelian Lie algebra is isomorphic to `C31 a` (`a ≠ 0, -1`) or `C32 ℂ`. -/
theorem exists_lieEquiv_dim3_complex
    {C : Type*} [LieRing C] [LieAlgebra ℂ C] [FiniteDimensional ℂ C]
    (hdim : Module.finrank ℂ C = 3) (hAA : IsAlmostAbelian ℂ C) (hCoc : IsCocomplete ℂ C) :
    (∃ a : ℂ, a ≠ 0 ∧ a ≠ -1 ∧ Nonempty (C ≃ₗ⁅ℂ⁆ C31 a)) ∨ Nonempty (C ≃ₗ⁅ℂ⁆ C32 ℂ) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_complex
    (n := 2) hdim hAA hCoc
  rcases exists_propSimilar_dim2_complex hD with ⟨a, ha0, ha1, hsim⟩ | hsim
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inl ⟨a, ha0, ha1, ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩

/-- **Example 4.18 (over `ℝ`, matrix level)**: every `D ∈ GL0 ℝ (Fin 2 → ℝ)` is proportionally
similar to `c31Op a` (`a ≠ 0, -1`), `c32Op ℝ`, or `r33Op a` (`a ≠ 0`). -/
theorem exists_propSimilar_dim2_real
    {D : Module.End ℝ (Fin 2 → ℝ)} (hD : D ∈ GL0 ℝ (Fin 2 → ℝ)) :
    (∃ a : ℝ, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c31Op a)) ∨
      PropSimilar D (c32Op ℝ) ∨
      (∃ a : ℝ, a ≠ 0 ∧ PropSimilar D (r33Op a)) := by
  have hunit : IsUnit D := ((mem_GL0_iff D).mp hD).1
  have hnoC := ((mem_GL0_iff D).mp hD).2
  have hnoR : ∀ μ ν : ℝ, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0 := by
    intro μ ν hμ hν hsum
    apply hnoC (μ : ℂ) (ν : ℂ) (hasEigenvalue_baseChange_of_hasEigenvalue D hμ)
      (hasEigenvalue_baseChange_of_hasEigenvalue D hν)
    exact_mod_cast hsum
  by_cases hroot : ∃ μ : ℝ, D.charpoly.IsRoot μ
  · obtain ⟨μ₀, hμ₀⟩ := hroot
    have hdeg : D.charpoly.natDegree = 2 := by
      rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
    have hsplits : D.charpoly.Splits :=
      Polynomial.Splits.of_natDegree_eq_two hdeg hμ₀
    rcases exists_propSimilar_dim2_of_split_quadratic hunit hsplits hnoR with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · right; right
    push Not at hroot
    have hdeg : D.charpoly.natDegree = 2 := by
      rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
    obtain ⟨hpos, hβ0, hq⟩ := real_no_root_deg_two_complete_square D.charpoly_monic hdeg hroot
    set b := -(D.charpoly.coeff 1) / 2
    set β := Real.sqrt (D.charpoly.coeff 0 - (D.charpoly.coeff 1) ^ 2 / 4)
    have haeval : ((D - b • (1 : Module.End ℝ (Fin 2 → ℝ))) ^ 2) + β ^ 2 • 1 = 0 := by
      have ha := LinearMap.aeval_self_charpoly D
      rw [hq] at ha
      simpa [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_pow] using ha
    let w₀ : Fin 2 → ℝ := ![1, 0]
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hsq : ((D - b • (1 : Module.End ℝ (Fin 2 → ℝ))) ^ 2) w₀ = -(β ^ 2) • w₀ := by
      have h0 := LinearMap.congr_fun haeval w₀
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        LinearMap.zero_apply] at h0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    obtain ⟨hDw₀, hDw₁, hind⟩ := rot2_pair_spec D b β hβ0 w₀ hw₀ hsq
    let w₁ : Fin 2 → ℝ := (-β⁻¹) • (D - b • (1 : Module.End ℝ (Fin 2 → ℝ))) w₀
    let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
    let Φ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := B.equivFun.symm
    have hsim : PropSimilar D (r33Op (b / β)) := by
      refine propSimilar_of_basis_eq (Units.mk0 β hβ0) Φ (forall_fin_two ?_ ?_)
      · have e0 : β • r33Op (b / β) (Pi.single 0 1) =
            b • Pi.single 0 1 - β • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp [r33Op_apply, mul_div_cancel₀ _ hβ0]
        rw [Units.val_mk0, e0, map_sub, map_smul, map_smul]
        simp only [Φ, B, basis_equivFun_symm_single_vec]
        exact hDw₀
      · have e1 : β • r33Op (b / β) (Pi.single 1 1) =
            β • Pi.single 0 1 + b • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp [r33Op_apply, mul_div_cancel₀ _ hβ0]
        rw [Units.val_mk0, e1, map_add, map_smul, map_smul]
        simp only [Φ, B, basis_equivFun_symm_single_vec]
        exact hDw₁
    refine ⟨b / β, ?_, hsim⟩
    rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Ψ, hrel⟩
    have hcocD : IsCocomplete ℝ (almostAbelianLie D) := (mem_GL0_iff_isCocomplete_real D).mp hD
    have hcocR : IsCocomplete ℝ (R33 (b / β)) :=
      (isCocomplete_congr (almostAbelianLie_equiv_of_propSimilar α Ψ hrel)).mp hcocD
    exact (isCocomplete_r33_iff (b / β)).mp hcocR

/-- **Example 4.18 (over `ℝ`, Lie algebra level)**: every 3-dimensional real cocomplete almost
abelian Lie algebra is isomorphic to `C31 a` (`a ≠ 0, -1`), `C32 ℝ`, or `R33 a` (`a ≠ 0`). -/
theorem exists_lieEquiv_dim3_real
    {C : Type*} [LieRing C] [LieAlgebra ℝ C] [FiniteDimensional ℝ C]
    (hdim : Module.finrank ℝ C = 3) (hAA : IsAlmostAbelian ℝ C) (hCoc : IsCocomplete ℝ C) :
    (∃ a : ℝ, a ≠ 0 ∧ a ≠ -1 ∧ Nonempty (C ≃ₗ⁅ℝ⁆ C31 a)) ∨
      Nonempty (C ≃ₗ⁅ℝ⁆ C32 ℝ) ∨
      (∃ a : ℝ, a ≠ 0 ∧ Nonempty (C ≃ₗ⁅ℝ⁆ R33 a)) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_real
    (n := 2) hdim hAA hCoc
  rcases exists_propSimilar_dim2_real hD with
      ⟨a, ha0, ha1, hsim⟩ | hsim | ⟨a, ha0, hsim⟩
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inl ⟨a, ha0, ha1, ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr (Or.inl ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩)
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr (Or.inr ⟨a, ha0, ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩)

end Dim3Exhaustiveness

end Papers.arxiv_2511_12531
