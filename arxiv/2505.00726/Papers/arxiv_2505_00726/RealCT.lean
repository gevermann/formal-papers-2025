module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
public import Papers.arxiv_2505_00726.Defs

import PaperLib.Algebra.Lie.Sl2Abelian
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Papers.arxiv_2505_00726.Basic
import Papers.arxiv_2505_00726.ComplexCT
import Papers.arxiv_2505_00726.Isomorphism
import Papers.arxiv_2505_00726.RealCTCartan
import Papers.arxiv_2505_00726.RealCTModels
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Geometry.Lie.Adjoint.Compact

/-!
# Classification of Real Semisimple CT Lie Algebras and Corollary 3.10

Formalization of Gorbatsevich (2017) Lemmas 1--2 classifying finite-dimensional non-abelian real
semisimple commutative transitive (CT) Lie algebras ($\mathfrak{su}(2)$,
$\mathfrak{sl}_2(\mathbb{R})$, and $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$), together with
Corollary 3.10 characterizing real semisimple Lie algebras whose non-commuting graph matches one
of these three models.

## Main declarations

- `Papers.arxiv_2505_00726.real_semisimple_ct_classification`: Gorbatsevich (2017) Lemmas 1--2.
- `Papers.arxiv_2505_00726.lieEquiv_su_fin_two_of_compact_killingForm_of_iso`,
  `Papers.arxiv_2505_00726.lieEquiv_su_fin_two_of_compactLieGroup_of_iso`,
  `Papers.arxiv_2505_00726.lieEquiv_sl_fin_two_of_noncompact_of_iso`,
  `Papers.arxiv_2505_00726.lieEquiv_sl_fin_two_real_of_noncompact_of_iso`,
  `Papers.arxiv_2505_00726.lieEquiv_restrictScalars_sl_fin_two_complex_of_iso`:
  Corollary 3.10 of `main.tex`.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}`:
  Corollary 3.10 (lines 550--563), invoking Gorbatsevich (2017), Lemmas 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

open scoped TensorProduct

section RankOneRealCT

private noncomputable def lieEquivSlFinTwoOfTriple {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = 3) {h e f : L} (t : IsSl2Triple h e f) :
    L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  have hlin := TauCeti.linearIndependent_isSl2Triple (K := ℝ) t
  have htop : t.toLieSubalgebra ℝ = ⊤ := LieSubalgebra.toSubmodule_injective <|
    Submodule.eq_top_of_finrank_eq <| by
      have hle : Submodule.span ℝ (Set.range ![e, f, h]) ≤ (t.toLieSubalgebra ℝ).toSubmodule := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i <;> [exact t.e_mem_toLieSubalgebra; exact t.f_mem_toLieSubalgebra;
          exact t.h_mem_toLieSubalgebra]
      have := Submodule.finrank_mono hle
      have := Submodule.finrank_le (t.toLieSubalgebra ℝ).toSubmodule
      rw [finrank_span_eq_card hlin, Fintype.card_fin] at *; omega
  let b := TauCeti.basisOfIsSl2Triple t htop; let sb := TauCeti.slFinTwoBasis ℝ
  have hb01 : ⁅b 0, b 1⁆ = b 2 := by simpa [b] using t.lie_e_f
  have hb20 : ⁅b 2, b 0⁆ = (2 : ℝ) • b 0 := by simpa [b] using t.lie_h_e_smul ℝ
  have hb21 : ⁅b 2, b 1⁆ = -((2 : ℝ) • b 1) := by simpa [b] using t.lie_lie_smul_f ℝ
  have s01 := TauCeti.lie_slFinTwoBasis_zero_one ℝ; have s20 := TauCeti.lie_slFinTwoBasis_two_zero ℝ
  have s21 := TauCeti.lie_slFinTwoBasis_two_one ℝ
  let φ := TauCeti.lieHomOfSl2Basis b hb01 hb20 hb21 (sb 0) (sb 1) (sb 2) s01 s20 s21
  let ψ := TauCeti.lieHomOfSl2Basis sb s01 s20 s21 (b 0) (b 1) (b 2) hb01 hb20 hb21
  have hφ := TauCeti.lieHomOfSl2Basis_apply b hb01 hb20 hb21 (sb 0) (sb 1) (sb 2) s01 s20 s21
  have hψ := TauCeti.lieHomOfSl2Basis_apply sb s01 s20 s21 (b 0) (b 1) (b 2) hb01 hb20 hb21
  have h1 : ψ.toLinearMap.comp φ.toLinearMap = LinearMap.id :=
    b.ext fun i ↦ by change ψ (φ (b i)) = b i; rw [hφ i]; fin_cases i <;> exact hψ _
  have h2 : φ.toLinearMap.comp ψ.toLinearMap = LinearMap.id :=
    sb.ext fun i ↦ by change φ (ψ (sb i)) = sb i; rw [hψ i]; fin_cases i <;> exact hφ _
  { φ with invFun := ψ, left_inv := LinearMap.congr_fun h1, right_inv := LinearMap.congr_fun h2 }

private noncomputable def lieEquivSuFinTwoOfBasis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 3) ℝ L) (hb20 : ⁅b 2, b 0⁆ = -b 1)
    (hb21 : ⁅b 2, b 1⁆ = b 0) (hb01 : ⁅b 0, b 1⁆ = -b 2) :
    L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2) :=
  let le := b.equiv suFinTwoBasis (Equiv.refl (Fin 3))
  { le with
    map_lie' {x y} := by
      have hx := (b.sum_repr x).symm.trans (Fin.sum_univ_three _)
      have hy := (b.sum_repr y).symm.trans (Fin.sum_univ_three _)
      have hle : ∀ k : Fin 3, le (b k) = suFinTwoBasis k := fun k ↦ by simp [le]
      have hsw : ∀ {i j}, le ⁅b i, b j⁆ = ⁅le (b i), le (b j)⁆ →
          le ⁅b j, b i⁆ = ⁅le (b j), le (b i)⁆ :=
        fun h ↦ by rw [← lie_skew (b _), map_neg, h, lie_skew]
      have h01 : le ⁅b 0, b 1⁆ = ⁅le (b 0), le (b 1)⁆ := by
        simp [hle, hb01, lie_suFinTwoBasis_zero_one]
      have h20 : le ⁅b 2, b 0⁆ = ⁅le (b 2), le (b 0)⁆ := by
        simp [hle, hb20, lie_suFinTwoBasis_two_zero]
      have h21 : le ⁅b 2, b 1⁆ = ⁅le (b 2), le (b 1)⁆ := by
        simp [hle, hb21, lie_suFinTwoBasis_two_one]
      have hpair : ∀ i j : Fin 3, le ⁅b i, b j⁆ = ⁅le (b i), le (b j)⁆ := fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          first
          | rw [lie_self, lie_self, map_zero] | exact h01 | exact h20 | exact h21
          | exact hsw h01 | exact hsw h20 | exact hsw h21
      change le ⁅x, y⁆ = ⁅le x, le y⁆; (conv_lhs => rw [hx, hy]); conv_rhs => rw [hx, hy]
      simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, hpair] }

private noncomputable def basisOfThree {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (hL_dim : Module.finrank ℝ L = 3) {u v h' : L}
    (hlin : LinearIndependent ℝ ![u, v, h']) : Module.Basis (Fin 3) ℝ L :=
  Module.Basis.mk hlin (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hlin, Fintype.card_fin, hL_dim])).ge

private lemma basisOfThree_apply {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (hL_dim : Module.finrank ℝ L = 3) {u v h' : L} (hlin : LinearIndependent ℝ ![u, v, h'])
    (i : Fin 3) : basisOfThree hL_dim hlin i = ![u, v, h'] i := by simp [basisOfThree]

private lemma cartan_root_pair_finrank_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℝ L}
    [(baseChangeCartan H).IsCartanSubalgebra] (hdimH : Module.finrank ℝ H = 1)
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (hα_nz : α.IsNonZero) :
    Module.finrank ℂ (baseChangeCartan H) = 1 ∧
      (∀ χ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L),
        χ ∈ (baseChangeCartan H).root ↔ χ = α ∨ χ = -α) ∧
      α ≠ -α ∧ Module.finrank ℝ L = 3 := by
  classical
  have hH_C_dim : Module.finrank ℂ (baseChangeCartan H) = 1 := by
    simpa [hdimH] using finrank_baseChangeCartan H
  have hroot_eq : (baseChangeCartan H).root = {α, -α} := by
    have htop : Submodule.span ℂ ({(α : baseChangeCartan H →ₗ[ℂ] ℂ)} :
        Set (Module.Dual ℂ (baseChangeCartan H))) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton (LieModule.Weight.coe_toLinear_ne_zero_iff.mpr hα_nz),
        Subspace.dual_finrank_eq, hH_C_dim])
    ext β; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hβ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simpa [LieSubalgebra.root]⟩
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
      (show (β : baseChangeCartan H →ₗ[ℂ] ℂ) ∈ _ by rw [htop]; trivial)
    exact (LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α β
      ((baseChangeCartan H).isNonZero_coe_root ⟨β, hβ⟩) k
      (by ext x; simpa using (DFunLike.congr_fun hk x).symm)).symm
  have hne_neg : α ≠ -α := fun h ↦ hα_nz (funext fun z ↦ by
    have hz : α z = -α z := congrArg (fun w : LieModule.Weight ℂ _ _ ↦ w z) h
    change α z = 0; linear_combination hz / 2)
  exact ⟨hH_C_dim, fun χ ↦ by simp [hroot_eq], hne_neg, by
    rw [← finrank_complexification, TauCeti.finrank_eq_finrank_cartan_add_card_root
      (baseChangeCartan H), hH_C_dim, hroot_eq, Finset.card_pair hne_neg]⟩

private lemma killingForm_h0_and_ad_sq_on_ker {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℝ L}
    [(baseChangeCartan H).IsCartanSubalgebra] (hH_C_dim : Module.finrank ℂ (baseChangeCartan H) = 1)
    {α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)} (hα_nz : α.IsNonZero)
    (hroot_iff : ∀ χ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L),
      χ ∈ (baseChangeCartan H).root ↔ χ = α ∨ χ = -α)
    (hne_neg : α ≠ -α) (hL_dim : Module.finrank ℝ L = 3) (h₀ : H) (hh₀_ne : (h₀ : L) ≠ 0) :
    killingForm ℝ L (h₀ : L) (h₀ : L) ≠ 0 ∧
      Module.finrank ℝ (LinearMap.ker (killingForm ℝ L (h₀ : L))) = 2 ∧
      (∀ w ∈ LinearMap.ker (killingForm ℝ L (h₀ : L)),
        ⁅(h₀ : L), w⁆ ∈ LinearMap.ker (killingForm ℝ L (h₀ : L))) ∧
      (∀ w ∈ LinearMap.ker (killingForm ℝ L (h₀ : L)),
        ⁅(h₀ : L), ⁅(h₀ : L), w⁆⁆ = (killingForm ℝ L (h₀ : L) (h₀ : L) / 2) • w) := by
  classical
  have hroot_eq : (baseChangeCartan H).root = {α, -α} := Finset.ext fun χ ↦ by simp [hroot_iff]
  let h₀C := toCartan H h₀; let lam : ℂ := α h₀C
  have hh₀C_ne : h₀C ≠ 0 := fun h0 ↦ hh₀_ne (tmul_injective (by
    simpa [h₀C, coe_toCartan] using congrArg Subtype.val h0))
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hα_nz (funext fun z ↦ by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' h₀C hh₀C_ne).mp hH_C_dim z
    change (α : baseChangeCartan H →ₗ[ℂ] ℂ) z = 0
    rw [← hc, map_smul, smul_eq_mul]; change c * lam = 0; rw [h0, mul_zero])
  have hkf_h0C : killingForm ℂ (ℂ ⊗[ℝ] L) h₀C.1 h₀C.1 = 2 * lam ^ 2 := by
    have hval := congrArg (fun B ↦ B h₀C h₀C) (LieAlgebra.IsKilling.restrict_killingForm_eq_sum
      (K := ℂ) (L := ℂ ⊗[ℝ] L) (H := baseChangeCartan H))
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smulRight_apply] at hval
    change killingForm ℂ (ℂ ⊗[ℝ] L) h₀C.1 h₀C.1 = ∑ χ ∈ (baseChangeCartan H).root, χ h₀C * χ h₀C
      at hval
    rw [hval, hroot_eq, Finset.sum_pair hne_neg]; change lam * lam + (-lam) * (-lam) = _; ring
  have hkf_h0 : (killingForm ℝ L (h₀ : L) (h₀ : L) : ℂ) = 2 * lam ^ 2 := by
    rw [← hkf_h0C]; symm
    rw [show (h₀C : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (h₀ : L) from coe_toCartan H h₀]
    change LieModule.traceForm ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L)
      ((1 : ℂ) ⊗ₜ[ℝ] (h₀ : L)) ((1 : ℂ) ⊗ₜ[ℝ] (h₀ : L)) = _
    rw [LieModule.traceForm_baseChange ℝ L L ℂ]; simp [LinearMap.BilinForm.baseChange_tmul]
  have hkf_h0_ne : killingForm ℝ L (h₀ : L) (h₀ : L) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.ofReal_zero] at hkf_h0
    exact absurd hkf_h0.symm (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam_ne))
  have hW_dim : Module.finrank ℝ (LinearMap.ker (killingForm ℝ L (h₀ : L))) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker (killingForm ℝ L (h₀ : L))
    have := (Submodule.finrank_le (LinearMap.range (killingForm ℝ L (h₀ : L)))).trans
      (Module.finrank_self ℝ).le
    have hpos : 0 < Module.finrank ℝ (LinearMap.range (killingForm ℝ L (h₀ : L))) :=
      Module.finrank_pos_iff.mpr ⟨⟨killingForm ℝ L (h₀ : L) (h₀ : L),
        LinearMap.mem_range_self _ (h₀ : L)⟩, 0, fun h ↦ hkf_h0_ne (congrArg Subtype.val h)⟩
    omega
  refine ⟨hkf_h0_ne, hW_dim, fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · change killingForm ℝ L (h₀ : L) ⁅(h₀ : L), w⁆ = 0
    rw [← LieModule.traceForm_apply_lie_apply ℝ L L (h₀ : L) (h₀ : L) w, lie_self, map_zero,
      LinearMap.zero_apply]
  have hsup_top : LieAlgebra.rootSpace (baseChangeCartan H) (0 : baseChangeCartan H → ℂ) ⊔
      LieAlgebra.rootSpace (baseChangeCartan H) (α : baseChangeCartan H → ℂ) ⊔
      LieAlgebra.rootSpace (baseChangeCartan H) (-(α : baseChangeCartan H → ℂ)) = ⊤ :=
    eq_top_iff.mpr <| (LieModule.iSup_genWeightSpace_eq_top' ℂ (baseChangeCartan H)
        (ℂ ⊗[ℝ] L)).symm.trans_le <| iSup_le fun χ ↦ by
      by_cases hχ0 : χ.IsZero
      · rw [LieAlgebra.rootSpace, (hχ0 : (χ : _ → ℂ) = 0)]; exact le_sup_of_le_left le_sup_left
      · rcases (hroot_iff χ).mp (by simpa [LieSubalgebra.root] using hχ0) with rfl | rfl
        · exact le_sup_of_le_left le_sup_right
        · rw [LieAlgebra.rootSpace, LieModule.Weight.coe_neg]; exact le_sup_right
  have hw_top : (1 : ℂ) ⊗ₜ[ℝ] w ∈ (⊤ : LieSubmodule ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) := trivial
  rw [← hsup_top, LieSubmodule.mem_sup] at hw_top; obtain ⟨z01, hz01, zneg, hzneg, hz_eq⟩ := hw_top
  rw [LieSubmodule.mem_sup] at hz01; obtain ⟨z0, hz0, zpos, hzpos, hz01_eq⟩ := hz01
  have hz0_H : z0 ∈ baseChangeCartan H := by
    rwa [← LieSubalgebra.mem_toLieSubmodule,
      ← LieAlgebra.rootSpace_zero_eq ℂ (ℂ ⊗[ℝ] L) (baseChangeCartan H)]
  have hkf_rt : ∀ {χ : baseChangeCartan H → ℂ} {z},
      z ∈ LieAlgebra.rootSpace (baseChangeCartan H) χ → χ ≠ 0 →
      killingForm ℂ (ℂ ⊗[ℝ] L) h₀C.1 z = 0 := fun hz hχ ↦
    LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ (ℂ ⊗[ℝ] L)
      (baseChangeCartan H) (LieAlgebra.le_zeroRootSubalgebra ℂ _ _ h₀C.2) hz (by rwa [zero_add])
  have hkf_w : killingForm ℂ (ℂ ⊗[ℝ] L) h₀C.1 ((1 : ℂ) ⊗ₜ[ℝ] w) = 0 := by
    rw [show (h₀C : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (h₀ : L) from coe_toCartan H h₀]
    change LieModule.traceForm ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] h₀.1) _ = 0
    have hw0 : killingForm ℝ L (h₀ : L) w = 0 := hw
    rw [LieModule.traceForm_baseChange ℝ L L ℂ]; simp [LinearMap.BilinForm.baseChange_tmul, hw0]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' h₀C hh₀C_ne).mp hH_C_dim ⟨z0, hz0_H⟩
  have hce : c • h₀C.1 = z0 := congrArg Subtype.val hc
  have hkf_z0 : killingForm ℂ (ℂ ⊗[ℝ] L) h₀C.1 z0 = 0 := by
    rwa [← hz_eq, ← hz01_eq, map_add, map_add, hkf_rt hzpos (hα_nz : (α : _ → ℂ) ≠ 0),
      hkf_rt hzneg (neg_ne_zero.mpr hα_nz), add_zero, add_zero] at hkf_w
  rw [← hce, map_smul, smul_eq_mul, hkf_h0C] at hkf_z0
  have hw_decomp : (1 : ℂ) ⊗ₜ[ℝ] w = zpos + zneg := by
    rw [← hz_eq, ← hz01_eq, ← hce, (mul_eq_zero.mp hkf_z0).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam_ne)), zero_smul, zero_add]
  have had_pos : ⁅h₀C.1, zpos⁆ = lam • zpos := by
    simpa [lam, h₀C, LieSubalgebra.coe_bracket_of_module] using
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hzpos h₀C
  have had_neg : ⁅h₀C.1, zneg⁆ = (-lam) • zneg := by
    simpa [lam, h₀C, LieSubalgebra.coe_bracket_of_module] using
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hzneg h₀C
  have hr_complex : ((killingForm ℝ L (h₀ : L) (h₀ : L) / 2 : ℝ) : ℂ) = lam ^ 2 := by
    push_cast; linear_combination hkf_h0 / 2
  exact tmul_injective (by
    dsimp only; rw [show (1 : ℂ) ⊗ₜ[ℝ] ⁅(h₀ : L), ⁅(h₀ : L), w⁆⁆ =
        ⁅h₀C.1, ⁅h₀C.1, (1 : ℂ) ⊗ₜ[ℝ] w⁆⁆ by simp [h₀C, coe_toCartan],
      hw_decomp, lie_add, had_pos, had_neg, lie_add, lie_smul, lie_smul, had_pos, had_neg,
      smul_smul, smul_smul, neg_mul_neg, ← sq, ← hr_complex, ← smul_add, ← hw_decomp]
    rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul, TensorProduct.smul_tmul'])

private lemma linIndep_three_of_ker {L : Type*} [LieRing L] [LieAlgebra ℝ L] {h₀ : L}
    (hkf : killingForm ℝ L h₀ h₀ ≠ 0) {u v : L}
    (hu : u ∈ LinearMap.ker (killingForm ℝ L h₀)) (hv : v ∈ LinearMap.ker (killingForm ℝ L h₀))
    (huv : LinearIndependent ℝ ![u, v]) {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ ![u, v, a • h₀] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • u + c 1 • v + c 2 • (a • h₀) = 0 := by simpa [Fin.sum_univ_three] using hc
  have hkf2 := congrArg (killingForm ℝ L h₀) hsum
  simp only [map_add, map_smul, smul_eq_mul, map_zero, show killingForm ℝ L h₀ u = 0 from hu,
    show killingForm ℝ L h₀ v = 0 from hv, mul_zero, zero_add] at hkf2
  have hc2 := (mul_eq_zero.mp hkf2).resolve_right (mul_ne_zero ha hkf)
  rw [hc2, zero_smul, add_zero] at hsum
  have hc01 := Fintype.linearIndependent_iff.mp huv ![c 0, c 1]
    (by simpa [Fin.sum_univ_two] using hsum)
  fin_cases i <;> first | exact hc01 0 | exact hc01 1 | exact hc2

private lemma ker_not_abelian {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsKilling ℝ L] {h₀ u v : L}
    (hL_dim : Module.finrank ℝ L = 3) (hh₀_ne : h₀ ≠ 0) (hkf : killingForm ℝ L h₀ h₀ ≠ 0)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (killingForm ℝ L h₀)) = 2)
    (hker_inv : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, w⁆ ∈ LinearMap.ker (killingForm ℝ L h₀))
    (huW : u ∈ LinearMap.ker (killingForm ℝ L h₀))
    (hvW : v ∈ LinearMap.ker (killingForm ℝ L h₀))
    (huv_li : LinearIndependent ℝ ![u, v]) (huv : ⁅u, v⁆ = 0) : False := by
  let W := LinearMap.ker (killingForm ℝ L h₀)
  have hSeq : Submodule.span ℝ (Set.range ![u, v]) = W := Submodule.eq_of_le_of_finrank_eq
    (by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
    (by rw [finrank_span_eq_card huv_li, Fintype.card_fin, hker_dim])
  have hW_ab : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ = 0 := fun x hx y hy ↦ by
    rw [← hSeq, Submodule.mem_span_range_iff_exists_fun] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_lie, lie_add,
      smul_lie, lie_smul, lie_self, huv, show ⁅v, u⁆ = 0 from by rw [← lie_skew, huv, neg_zero],
      smul_zero, add_zero]
  have hsupL : Submodule.span ℝ ({h₀} : Set L) ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have hdisj : Disjoint (Submodule.span ℝ ({h₀} : Set L)) W :=
      (Submodule.disjoint_span_singleton.2 fun (h : h₀ ∈ W) ↦ False.elim (hkf h)).symm
    have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ ({h₀} : Set L)) W
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hh₀_ne, hker_dim] at this
    exact this.trans hL_dim.symm)
  let WI : LieIdeal ℝ L :=
    { __ := W, lie_mem {z w} hw := by
        obtain ⟨a, ha, w', hw', rfl⟩ := Submodule.mem_sup.mp
          (show z ∈ Submodule.span ℝ ({h₀} : Set L) ⊔ W by rw [hsupL]; trivial)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
        rw [add_lie, smul_lie, hW_ab w' hw' w hw, add_zero]; exact W.smul_mem c (hker_inv w hw) }
  have : IsLieAbelian WI := ⟨fun a b ↦ Subtype.ext (hW_ab a.1 a.2 b.1 b.2)⟩
  have hWbot : W = ⊥ :=
    congrArg LieSubmodule.toSubmodule (LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian WI)
  change Module.finrank ℝ W = 2 at hker_dim; rw [hWbot, finrank_bot] at hker_dim; omega

private lemma triple_coeff_of_ker {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsKilling ℝ L] {h₀ h' u v : L}
    (hL_dim : Module.finrank ℝ L = 3) (hh₀_ne : h₀ ≠ 0) (hkf : killingForm ℝ L h₀ h₀ ≠ 0)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (killingForm ℝ L h₀)) = 2)
    (hker_inv : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, w⁆ ∈ LinearMap.ker (killingForm ℝ L h₀))
    (huW : u ∈ LinearMap.ker (killingForm ℝ L h₀))
    (hvW : v ∈ LinearMap.ker (killingForm ℝ L h₀)) (huv_li : LinearIndependent ℝ ![u, v])
    {s : ℝ} (hs : s ≠ 0) (hh' : h' = s • h₀)
    (hrel : ∀ c₀ c₁ : ℝ, c₀ • ⁅h', u⁆ + c₁ • ⁅h', v⁆ = 0 → c₀ = 0 ∧ c₁ = 0)
    (hcomm : ⁅h', ⁅u, v⁆⁆ = 0) :
    LinearIndependent ℝ ![u, v, h'] ∧ ∃ c : ℝ, c ≠ 0 ∧ ⁅u, v⁆ = c • h' := by
  subst hh'; have hlin3 := linIndep_three_of_ker hkf huW hvW huv_li hs
  let b3 := basisOfThree hL_dim hlin3; let c := b3.repr ⁅u, v⁆ 2
  have hrepr : ⁅u, v⁆ = b3.repr ⁅u, v⁆ 0 • u + b3.repr ⁅u, v⁆ 1 • v + c • (s • h₀) := by
    have h := (b3.sum_repr ⁅u, v⁆).symm
    rwa [Fin.sum_univ_three, basisOfThree_apply, basisOfThree_apply, basisOfThree_apply] at h
  have hbr : b3.repr ⁅u, v⁆ 0 • ⁅s • h₀, u⁆ + b3.repr ⁅u, v⁆ 1 • ⁅s • h₀, v⁆ = 0 := by
    have h := congrArg (fun w ↦ ⁅s • h₀, w⁆) hrepr
    rwa [hcomm, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, add_zero,
      eq_comm] at h
  obtain ⟨hc0, hc1⟩ := hrel _ _ hbr
  have hc : ⁅u, v⁆ = c • (s • h₀) := by
    conv_lhs => rw [hrepr, hc0, hc1, zero_smul, zero_smul, zero_add, zero_add]
  exact ⟨hlin3, c, fun hc0 ↦
    ker_not_abelian hL_dim hh₀_ne hkf hker_dim hker_inv huW hvW huv_li
      (by rw [hc, hc0, zero_smul]), hc⟩

private lemma su2_or_sl2_of_ad_sq_neg {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℝ L] {h₀ : L}
    (hL_dim : Module.finrank ℝ L = 3) (hh₀_ne : h₀ ≠ 0) (hkf : killingForm ℝ L h₀ h₀ ≠ 0)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (killingForm ℝ L h₀)) = 2)
    (hker_inv : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, w⁆ ∈ LinearMap.ker (killingForm ℝ L h₀))
    (hker_sq : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, ⁅h₀, w⁆⁆ = (killingForm ℝ L h₀ h₀ / 2) • w)
    (hr_neg : killingForm ℝ L h₀ h₀ / 2 < 0) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2)) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  let W := LinearMap.ker (killingForm ℝ L h₀); let r := killingForm ℝ L h₀ h₀ / 2
  let s := Real.sqrt (-r); have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hr_neg)
  let h' := s⁻¹ • h₀
  have hh'_sq : ∀ w ∈ W, ⁅h', ⁅h', w⁆⁆ = -w := fun w hw ↦ by
    have hs2 : s ^ 2 = -r := Real.sq_sqrt (neg_pos.mpr hr_neg).le
    change ⁅s⁻¹ • h₀, ⁅s⁻¹ • h₀, w⁆⁆ = -w; rw [smul_lie, smul_lie, lie_smul, hker_sq w hw,
      smul_smul, smul_smul, show s⁻¹ * s⁻¹ * r = -1 by field_simp [hs_pos.ne']; rw [hs2]; ring,
      neg_one_smul]
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W ≠ ⊥ from fun h ↦ by
    change Module.finrank ℝ W = 2 at hker_dim; rw [h, finrank_bot] at hker_dim; omega)
  let v := -⁅h', u⁆
  have hvW : v ∈ W := W.neg_mem (by
    change ⁅s⁻¹ • h₀, u⁆ ∈ W; rw [smul_lie]; exact W.smul_mem _ (hker_inv u huW))
  have hhu : ⁅h', u⁆ = -v := (neg_neg _).symm
  have hhv : ⁅h', v⁆ = u := by change ⁅h', -⁅h', u⁆⁆ = u; rw [lie_neg, hh'_sq u huW, neg_neg]
  have huv_li : LinearIndependent ℝ ![u, v] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    have h0 : f 0 • u + f 1 • v = 0 := by simpa [Fin.sum_univ_two] using hf
    have h1 : f 0 • (-v) + f 1 • u = 0 := by
      simpa [lie_add, lie_smul, hhu, hhv] using congrArg (fun x ↦ ⁅h', x⁆) h0
    have hsq : f 0 ^ 2 + f 1 ^ 2 = 0 := (smul_eq_zero.mp (by
      rw [show (f 0 ^ 2 + f 1 ^ 2) • u = f 0 • (f 0 • u + f 1 • v) + f 1 • (f 0 • (-v) + f 1 • u)
          by simp only [smul_add, smul_smul, smul_neg, sq]; module,
        h0, h1, smul_zero, smul_zero, add_zero])).resolve_right hu0
    have hf0 : f 0 = 0 := (by nlinarith); have hf1 : f 1 = 0 := (by nlinarith)
    fin_cases i <;> assumption
  obtain ⟨hlin3, c, hc_ne, hc⟩ := triple_coeff_of_ker hL_dim hh₀_ne hkf hker_dim hker_inv huW hvW
    huv_li (inv_ne_zero hs_pos.ne') rfl (fun c₀ c₁ hbr ↦ by
      rw [hhu, hhv, smul_neg, ← neg_smul, add_comm] at hbr
      have hl := Fintype.linearIndependent_iff.mp huv_li ![c₁, -c₀]
        (by simpa [Fin.sum_univ_two] using hbr)
      exact ⟨neg_eq_zero.mp (by simpa using hl 1), hl 0⟩)
    (by rw [leibniz_lie, hhu, hhv, neg_lie, lie_self, neg_zero, lie_self, add_zero])
  let t := (Real.sqrt |c|)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc_ne))
  have htsq : t * t * |c| = 1 := by
    have := Real.mul_self_sqrt (abs_nonneg c)
    dsimp [t]; field_simp [(Real.sqrt_pos.mpr (abs_pos.mpr hc_ne)).ne']; linarith
  let u' := t • u; let v' := t • v
  have hhu' : ⁅h', u'⁆ = -v' := by dsimp [u', v']; rw [lie_smul, hhu, smul_neg]
  have hhv' : ⁅h', v'⁆ = u' := by dsimp [u', v']; rw [lie_smul, hhv]
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have huv' : ⁅u', v'⁆ = -h' := by
      rw [abs_of_neg hc_neg] at htsq; dsimp [u', v']
      rw [smul_lie, lie_smul, hc, smul_smul, smul_smul, show t * t * c = -1 by linarith,
        neg_one_smul]
    have hlinL : LinearIndependent ℝ ![u', v', h'] := Fintype.linearIndependent_iff.mpr fun f hf i ↦
      have h0 := Fintype.linearIndependent_iff.mp hlin3 ![f 0 * t, f 1 * t, f 2] (by
        rw [Fin.sum_univ_three] at hf ⊢
        change f 0 • (t • u) + f 1 • (t • v) + f 2 • h' = 0 at hf
        change (f 0 * t) • u + (f 1 * t) • v + f 2 • h' = 0
        rwa [smul_smul, smul_smul] at hf)
      by fin_cases i <;> [exact (mul_eq_zero.mp (h0 0)).resolve_right ht_pos.ne';
        exact (mul_eq_zero.mp (h0 1)).resolve_right ht_pos.ne'; exact h0 2]
    let bL := basisOfThree hL_dim hlinL
    exact Or.inl ⟨lieEquivSuFinTwoOfBasis bL (by simpa [bL, basisOfThree_apply] using hhu')
      (by simpa [bL, basisOfThree_apply] using hhv')
      (by simpa [bL, basisOfThree_apply] using huv')⟩
  · have huv' : ⁅u', v'⁆ = h' := by
      rw [abs_of_pos hc_pos] at htsq; dsimp [u', v']
      rw [smul_lie, lie_smul, hc, smul_smul, smul_smul, show t * t * c = 1 by linarith, one_smul]
    have hu'h' : ⁅u', h'⁆ = v' := by rw [← lie_skew, hhu', neg_neg]
    have hv'h' : ⁅v', h'⁆ = -u' := by rw [← lie_skew, hhv']
    exact Or.inr ⟨lieEquivSlFinTwoOfTriple hL_dim
      ({ h_ne_zero := smul_ne_zero (by norm_num) (smul_ne_zero ht_pos.ne' hu0)
         lie_e_f := by
           simp only [add_lie, lie_add, lie_neg, lie_self, zero_add, add_zero, hhv', hv'h', neg_neg]
           rw [← two_smul ℝ u']
         lie_h_e_nsmul := by
           rw [smul_lie, lie_add, hu'h', huv', add_comm v', ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
         lie_h_f_nsmul := by
           rw [smul_lie, lie_add, lie_neg, hu'h', huv', ← Nat.cast_smul_eq_nsmul ℝ]; norm_num } :
        IsSl2Triple ((2 : ℝ) • u') (h' + v') (-h' + v'))⟩

private lemma sl2_of_ad_sq_pos {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℝ L] {h₀ : L}
    (hL_dim : Module.finrank ℝ L = 3) (hh₀_ne : h₀ ≠ 0) (hkf : killingForm ℝ L h₀ h₀ ≠ 0)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (killingForm ℝ L h₀)) = 2)
    (hker_inv : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, w⁆ ∈ LinearMap.ker (killingForm ℝ L h₀))
    (hker_sq : ∀ w ∈ LinearMap.ker (killingForm ℝ L h₀),
      ⁅h₀, ⁅h₀, w⁆⁆ = (killingForm ℝ L h₀ h₀ / 2) • w)
    (hr_pos : 0 < killingForm ℝ L h₀ h₀ / 2) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  let W := LinearMap.ker (killingForm ℝ L h₀); let r := killingForm ℝ L h₀ h₀ / 2
  let s := Real.sqrt r; have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have h2s : 2 / s ≠ 0 := div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs_pos.ne'
  let h' := (2 / s) • h₀
  have hh'_sq : ∀ w ∈ W, ⁅h', ⁅h', w⁆⁆ = (4 : ℝ) • w := fun w hw ↦ by
    have hs2 : s ^ 2 = r := Real.sq_sqrt hr_pos.le
    change ⁅(2 / s) • h₀, ⁅(2 / s) • h₀, w⁆⁆ = (4 : ℝ) • w; rw [smul_lie, smul_lie, lie_smul,
      hker_sq w hw, smul_smul, smul_smul,
      show (2 / s) * (2 / s) * r = 4 by field_simp [hs_pos.ne']; rw [← hs2]; ring]
  have hadW : ∀ w ∈ W, ⁅h', w⁆ ∈ W := fun w hw ↦ by
    change ⁅(2 / s) • h₀, w⁆ ∈ W; rw [smul_lie]; exact W.smul_mem _ (hker_inv w hw)
  have hnot_all : ∀ c : ℝ, c ≠ 0 → ¬ (∀ w : W, ⁅h', (w : L)⁆ = c • (w : L)) := fun c hc hall ↦ by
    let bW := Module.finBasisOfFinrankEq ℝ W hker_dim
    have hbW_li : LinearIndependent ℝ ![(bW 0 : L), (bW 1 : L)] := by
      convert bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W) using 1
      ext i; fin_cases i <;> rfl
    let b3 := basisOfThree hL_dim (linIndep_three_of_ker hkf (bW 0).2 (bW 1).2 hbW_li h2s)
    have hdiag : ∀ k : Fin 3, (LieAlgebra.ad ℝ L h') (b3 k) = (![c, c, (0 : ℝ)] k) • b3 k :=
      fun k ↦ by
        rw [LieAlgebra.ad_apply]; fin_cases k <;>
          [simp [b3, basisOfThree_apply, hall]; simp [b3, basisOfThree_apply, hall];
            simp [b3, basisOfThree_apply, h']]
    have htr : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L h') = 2 * c := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b3, Matrix.trace, Fin.sum_univ_three]
      simp [LinearMap.toMatrix_apply, hdiag]; ring
    have htz : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L h') = 0 :=
      LieModule.trace_toEnd_eq_zero_of_mem_lcs ℝ L L (le_refl 1) (by
        change h' ∈ LieAlgebra.derivedSeries ℝ L 1
        rw [TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ L]; trivial)
    exact hc ((mul_eq_zero.mp (htr ▸ htz)).resolve_left (by norm_num))
  have hex_e := hnot_all (-2) (by norm_num); push Not at hex_e; obtain ⟨w₁, hw₁⟩ := hex_e
  have hex_f := hnot_all 2 (by norm_num); push Not at hex_f; obtain ⟨w₂, hw₂⟩ := hex_f
  let e : L := ⁅h', (w₁ : L)⁆ + (2 : ℝ) • (w₁ : L)
  let f : L := ⁅h', (w₂ : L)⁆ - (2 : ℝ) • (w₂ : L)
  have he_ne : e ≠ 0 := fun h0 ↦ hw₁ (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0)
  have hf_ne : f ≠ 0 := fun h0 ↦ hw₂ (sub_eq_zero.mp h0)
  have hhe : ⁅h', e⁆ = (2 : ℝ) • e := by
    dsimp [e]; rw [lie_add, hh'_sq w₁ w₁.2, lie_smul, smul_add, smul_smul]; norm_num; rw [add_comm]
  have hhf : ⁅h', f⁆ = -((2 : ℝ) • f) := by
    dsimp [f]; rw [lie_sub, hh'_sq w₂ w₂.2, lie_smul, smul_sub, smul_smul]; norm_num
  have hef_li : LinearIndependent ℝ ![e, f] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hsum : g 0 • e + g 1 • f = 0 := by simpa [Fin.sum_univ_two] using hg
    have hsum2 : (g 0 * 2) • e - (g 1 * 2) • f = 0 := by
      simpa [lie_add, lie_smul, hhe, hhf, smul_neg, smul_smul, ← sub_eq_add_neg] using
        congrArg (fun x ↦ ⁅h', x⁆) hsum
    have h4 : (4 * g 0) • e = 0 := by
      rw [show (4 * g 0) • e = (2 : ℝ) • (g 0 • e + g 1 • f) + ((g 0 * 2) • e - (g 1 * 2) • f) by
        simp only [smul_add, smul_smul]; module, hsum, hsum2, smul_zero, add_zero]
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right he_ne)).resolve_left (by norm_num)
    rw [hg0, zero_smul, zero_add] at hsum
    have hg1 := (smul_eq_zero.mp hsum).resolve_right hf_ne; fin_cases i <;> assumption
  obtain ⟨_, c, hc_ne, hc⟩ := triple_coeff_of_ker hL_dim hh₀_ne hkf hker_dim hker_inv
    (W.add_mem (hadW _ w₁.2) (W.smul_mem _ w₁.2)) (W.sub_mem (hadW _ w₂.2) (W.smul_mem _ w₂.2))
    hef_li h2s rfl (fun c₀ c₁ hbr ↦ by
      rw [hhe, hhf, smul_neg, smul_smul, smul_smul, ← neg_smul] at hbr
      have hl := Fintype.linearIndependent_iff.mp hef_li ![c₀ * 2, -(c₁ * 2)]
        (by simpa [Fin.sum_univ_two] using hbr)
      exact ⟨(mul_eq_zero.mp (hl 0)).resolve_right (by norm_num), by simpa using hl 1⟩)
    (by rw [leibniz_lie, hhe, hhf, smul_lie, lie_neg, lie_smul]; module)
  exact ⟨lieEquivSlFinTwoOfTriple hL_dim
    ({ h_ne_zero := smul_ne_zero h2s hh₀_ne
       lie_e_f := by rw [lie_smul, hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
       lie_h_e_nsmul := by rw [hhe, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
       lie_h_f_nsmul := by
         rw [lie_smul, hhf, smul_neg, smul_comm, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num } :
      IsSl2Triple h' e (c⁻¹ • f))⟩

private lemma sl2_or_su2_of_finrank_cartan_eq_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℝ L] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)]
    {H : LieSubalgebra ℝ L} [(baseChangeCartan H).IsCartanSubalgebra]
    (hdimH : Module.finrank ℝ H = 1) (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L))
    (hα_nz : α.IsNonZero) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2)) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  obtain ⟨hH_C_dim, hroot_iff, hne_neg, hL_dim⟩ := cartan_root_pair_finrank_three hdimH α hα_nz
  obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (H : Submodule ℝ L) ≠ ⊥ from fun h0 ↦ by
      have h0d : Module.finrank ℝ (H : Submodule ℝ L) = 0 := by rw [h0, finrank_bot]
      change Module.finrank ℝ H = 0 at h0d; omega)
  obtain ⟨hkf, hker_dim, hker_inv, hker_sq⟩ := killingForm_h0_and_ad_sq_on_ker hH_C_dim hα_nz
    hroot_iff hne_neg hL_dim ⟨h₀, hh₀_mem⟩ hh₀_ne
  exact (lt_or_gt_of_ne (div_ne_zero hkf (by norm_num : (2 : ℝ) ≠ 0))).elim
    (su2_or_sl2_of_ad_sq_neg hL_dim hh₀_ne hkf hker_dim hker_inv hker_sq)
    (fun hr_pos ↦ Or.inr (sl2_of_ad_sq_pos hL_dim hh₀_ne hkf hker_dim hker_inv hker_sq hr_pos))

end RankOneRealCT

/-- Gorbatsevich (2017), Lemmas 1--2: every finite-dimensional non-abelian real semisimple
commutative transitive (CT) Lie algebra is isomorphic to $\mathfrak{su}(2)$,
$\mathfrak{sl}_2(\mathbb{R})$, or $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$. -/
theorem real_semisimple_ct_classification {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (hna : ¬ IsLieAbelian L) (hCT : IsCTLieAlgebra L) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2)) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  have hSimpleL := isSimple_of_isSemisimple_of_isCT hna hCT
  have _ : LieAlgebra.HasTrivialRadical ℝ L := LieAlgebra.IsSemisimple.instHasTrivialRadical
  have _ : LieAlgebra.IsKilling ℝ L := LieAlgebra.HasTrivialRadical.instIsKilling ℝ L
  have _ : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) :=
    (TauCeti.isKilling_baseChange_iff ℝ ℂ L).mpr inferInstance
  by_cases hSimpleC : LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L)
  · obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℝ L
    let H := LieSubalgebra.engel ℝ x₀; have : H.IsCartanSubalgebra := hx₀
    have hCartan : (baseChangeCartan H).IsCartanSubalgebra := isCartan_baseChangeCartan H
    have : (baseChangeCartan H).IsCartanSubalgebra := hCartan
    obtain ⟨α, hα_mem⟩ : (baseChangeCartan H).root.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdim := TauCeti.finrank_eq_finrank_cartan_add_card_root (baseChangeCartan H)
      rw [hempty, Finset.card_empty, add_zero] at hdim
      have htop : (baseChangeCartan H).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hdim.symm
      exact hSimpleC.non_abelian ⟨fun _ _ ↦ LieSubalgebra.lie_eq_zero_of_mem (R := ℂ)
        (by rw [← LieSubalgebra.mem_toSubmodule, htop]; trivial)
        (by rw [← LieSubalgebra.mem_toSubmodule, htop]; trivial)⟩
    have hα_nz := (baseChangeCartan H).isNonZero_coe_root ⟨α, hα_mem⟩
    have hH_le : Module.finrank ℝ H ≤ 2 := by
      simpa [Complex.finrank_real_complex] using
        LinearMap.finrank_le_finrank_of_injective (evalRoot_injective hCartan hCT α hα_nz)
    have hH_pos : 0 < Module.finrank ℝ H :=
      let _ : Nontrivial L := not_subsingleton_iff_nontrivial.mp fun _ ↦ hna inferInstance
      Module.finrank_pos
    have hH_ne2 : Module.finrank ℝ H ≠ 2 :=
      fun h2 ↦ finrank_cartan_ne_two_of_isSimple_baseChange hCartan hCT α hα_nz h2
    exact (sl2_or_su2_of_finrank_cartan_eq_one (by omega) α hα_nz).imp id Or.inl
  · exact Or.inr (Or.inr
      (exists_lieEquiv_restrictScalars_sl_fin_two_of_not_isSimple hSimpleL hCT hSimpleC))

section Corollary310

private lemma ct_and_not_abelian_of_semisimple_iso {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (hnaM : ¬ IsLieAbelian M) (hCTM : IsCTLieAlgebra M)
    (e : nonCommutingGraph ℝ L ≃g nonCommutingGraph ℝ M) :
    IsCTLieAlgebra L ∧ ¬ IsLieAbelian L :=
  ⟨(isCTLieAlgebra_and_directlyIndecomposable_of_iso.{0, _, 0, _, 0, 0} ℝ L
      (eq_bot_iff.mpr ((LieAlgebra.center_le_radical ℝ L).trans
        (LieAlgebra.IsSemisimple.instHasTrivialRadical (R := ℝ) (L := L)).radical_eq_bot.le))
      hnaM hCTM e).1,
    fun hab ↦ let ⟨_, _, huv⟩ := (not_isLieAbelian_iff_exists_adj ℝ M).mp hnaM
      (not_isLieAbelian_iff_exists_adj ℝ L).mpr ⟨_, _, e.symm.map_rel_iff.mpr huv⟩ hab⟩

private noncomputable def nonCommutingGraphIsoOfLieEquiv {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    nonCommutingGraph K L ≃g nonCommutingGraph K L' := by
  have heZ : ∀ x : L, x ∈ LieAlgebra.center K L ↔ e x ∈ LieAlgebra.center K L' := fun x ↦ by
    simp only [mem_center_iff]
    exact ⟨fun h y' ↦ by rw [← e.apply_symm_apply y', ← LieEquiv.map_lie, h, lieEquiv_map_zero],
      fun h y ↦ e.injective (by rw [LieHom.map_lie, map_zero]; exact h (e y))⟩
  let fQ := (LieAlgebra.center K L).toSubmodule.liftQ ((centerQuotMk K L').comp e.toLinearMap)
    fun x hx ↦ by simp [(heZ x).mp hx]
  let gQ := (LieAlgebra.center K L').toSubmodule.liftQ ((centerQuotMk K L).comp e.symm.toLinearMap)
    fun y hy ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, centerQuotMk_eq_zero_iff, heZ]
      change e (e.symm y) ∈ _; rwa [e.apply_symm_apply]
  have hgf : gQ.comp fQ = LinearMap.id := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    change centerQuotMk K L (e.symm (e x)) = centerQuotMk K L x; rw [e.symm_apply_apply]
  have hfg : fQ.comp gQ = LinearMap.id := Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
    change centerQuotMk K L' (e (e.symm y)) = centerQuotMk K L' y; rw [e.apply_symm_apply]
  have hfinj : Function.Injective fQ := Function.LeftInverse.injective (LinearMap.congr_fun hgf)
  have hginj : Function.Injective gQ := Function.LeftInverse.injective (LinearMap.congr_fun hfg)
  let eqP : Projectivization K (L ⧸ LieAlgebra.center K L) ≃
      Projectivization K (L' ⧸ LieAlgebra.center K L') :=
    { toFun := Projectivization.map fQ hfinj, invFun := Projectivization.map gQ hginj
      left_inv u := by
        change (Projectivization.map gQ hginj ∘ Projectivization.map fQ hfinj) u = u
        rw [← Projectivization.map_comp]; simp [hgf]
      right_inv w := by
        change (Projectivization.map fQ hfinj ∘ Projectivization.map gQ hginj) w = w
        rw [← Projectivization.map_comp]; simp [hfg] }
  refine ⟨eqP, fun {u v} ↦ ?_⟩
  have hmap : ∀ w, eqP w = nonCommutingVertex K L' (e (liftQuotVertex K L w))
      ((heZ _).not.mp (liftQuotVertex_notMem_center K L w)) := fun w ↦ by
    conv_lhs => rw [← nonCommutingVertex_liftQuotVertex K L w, nonCommutingVertex_def]
    change Projectivization.map fQ hfinj (Projectivization.mk K _ _) = _
    rw [Projectivization.map_mk, nonCommutingVertex_def, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul]; rfl⟩
  rw [hmap u, hmap v, nonCommutingGraph_adj_vertex, nonCommutingGraph_adj, ← LieEquiv.map_lie]
  exact ⟨fun h h0 ↦ h (by rw [h0, lieEquiv_map_zero e]),
    fun h h0 ↦ h (e.injective (h0.trans (lieEquiv_map_zero e).symm))⟩

private lemma false_of_top_iso_sl2c {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (htop : nonCommutingGraph ℝ L = ⊤)
    (e : nonCommutingGraph ℝ L ≃g
      nonCommutingGraph ℝ (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))) :
    False := nonCommutingGraph_restrictScalars_sl_fin_two_complex_ne_top <| by
  ext u v; refine ⟨fun h ↦ (nonCommutingGraph ℝ _).ne_of_adj h, fun huv ↦ ?_⟩
  have hadj : (⊤ : SimpleGraph _).Adj (e.symm u) (e.symm v) := fun h ↦ huv (e.symm.injective h)
  rw [← htop] at hadj; exact e.symm.map_rel_iff.mp hadj

private lemma not_killingForm_neg_of_equiv_nonneg {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (hcomp : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0)
    (φ : L ≃ₗ⁅ℝ⁆ M) (hex : ∃ x : M, x ≠ 0 ∧ 0 ≤ killingForm ℝ M x x) : False := by
  obtain ⟨x, hx0, hxnn⟩ := hex
  have hlt := hcomp (φ.symm x)
    fun h ↦ hx0 (φ.symm.injective (h.trans (lieEquiv_map_zero φ.symm).symm))
  rw [← LieAlgebra.killingForm_of_equiv_apply φ, φ.apply_symm_apply] at hlt
  exact not_lt_of_ge hxnn hlt

/-- Corollary 3.10 (1) of `main.tex`: a finite-dimensional real
semisimple Lie algebra with negative-definite Killing form whose non-commuting graph is isomorphic
to $\Gamma_{\mathfrak{su}(2)}$ is isomorphic to $\mathfrak{su}(2)$. -/
theorem lieEquiv_su_fin_two_of_compact_killingForm_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (hcomp : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0)
    (e : nonCommutingGraph ℝ L ≃g nonCommutingGraph ℝ (LieAlgebra.Unitary.su (Fin 2))) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2)) := by
  obtain ⟨hCTL, hna⟩ := ct_and_not_abelian_of_semisimple_iso
    LieAlgebra.Unitary.not_isLieAbelian_su_fin_two isCTLieAlgebra_su_fin_two e
  rcases real_semisimple_ct_classification hna hCTL with hsu | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact hsu
  · exact (not_killingForm_neg_of_equiv_nonneg
      hcomp φ exists_killingForm_nonneg_sl_fin_two_real).elim
  · exact (not_killingForm_neg_of_equiv_nonneg hcomp φ
      exists_killingForm_nonneg_restrictScalars_sl_fin_two_complex).elim

open scoped ContDiff Manifold in
/-- Corollary 3.10 (1) of `main.tex` (compact Lie group form):
a finite-dimensional real semisimple Lie algebra realized as the Lie algebra of a compact Lie
group $G$ whose non-commuting graph is isomorphic to $\Gamma_{\mathfrak{su}(2)}$ is isomorphic to
$\mathfrak{su}(2)$. -/
theorem lieEquiv_su_fin_two_of_compactLieGroup_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] (e_alg : L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G)
    (e : nonCommutingGraph ℝ L ≃g nonCommutingGraph ℝ (LieAlgebra.Unitary.su (Fin 2))) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 2)) :=
  lieEquiv_su_fin_two_of_compact_killingForm_of_iso (fun x hx ↦ by
    have hZ : LieAlgebra.center ℝ L = ⊥ := eq_bot_iff.mpr ((LieAlgebra.center_le_radical ℝ L).trans
      (LieAlgebra.IsSemisimple.instHasTrivialRadical (R := ℝ) (L := L)).radical_eq_bot.le)
    have hnp := LeftInvariantDerivation.killingForm_self_nonpos (e_alg x)
    rw [LieAlgebra.killingForm_of_equiv_apply] at hnp
    refine lt_of_le_of_ne hnp fun h0 ↦ hx ?_
    rw [← LieAlgebra.killingForm_of_equiv_apply e_alg,
      LeftInvariantDerivation.killingForm_self_eq_zero_iff] at h0
    have hxZ : x ∈ LieAlgebra.center ℝ L := (mem_center_iff ℝ L).mpr fun y ↦ e_alg.injective
      (by rw [LieHom.map_lie, map_zero]
          exact (mem_center_iff ℝ (LeftInvariantDerivation I G)).mp h0 (e_alg y))
    rwa [hZ, LieSubmodule.mem_bot] at hxZ) e

/-- Corollary 3.10 (2a) of `main.tex` ($\mathfrak{sl}_2(\mathbb{R})$
branch): a noncompact finite-dimensional real semisimple Lie algebra whose non-commuting graph is
isomorphic to $\Gamma_{\mathfrak{sl}_2(\mathbb{R})}$ is isomorphic to
$\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lieEquiv_sl_fin_two_real_of_noncompact_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (hnc : ¬ ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0)
    (e : nonCommutingGraph ℝ L ≃g
      nonCommutingGraph ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  obtain ⟨hCTL, hna⟩ := ct_and_not_abelian_of_semisimple_iso
    (not_isLieAbelian_sl_fin_two ℝ) (isCTLieAlgebra_sl_fin_two ℝ (by norm_num)) e
  rcases real_semisimple_ct_classification hna hCTL with ⟨⟨φ⟩⟩ | hsl | ⟨⟨φ⟩⟩
  · refine (hnc fun x hx ↦ ?_).elim; rw [← LieAlgebra.killingForm_of_equiv_apply φ]
    exact killingForm_su_fin_two_neg fun h0 ↦ hx (φ.injective (h0.trans (lieEquiv_map_zero φ).symm))
  · exact hsl
  · exact (false_of_top_iso_sl2c nonCommutingGraph_sl_fin_two_real_eq_top
      (e.symm.trans (nonCommutingGraphIsoOfLieEquiv φ))).elim

/-- Corollary 3.10 (2b) of `main.tex`
($\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ branch): any finite-dimensional real semisimple Lie
algebra whose non-commuting graph is isomorphic to
$\Gamma_{\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}}$ is isomorphic to
$\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$. -/
theorem lieEquiv_restrictScalars_sl_fin_two_complex_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (e : nonCommutingGraph ℝ L ≃g
      nonCommutingGraph ℝ (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))) :
    Nonempty (L ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  obtain ⟨hCTL, hna⟩ := ct_and_not_abelian_of_semisimple_iso
    not_isLieAbelian_restrictScalars_sl_fin_two_complex
    isCTLieAlgebra_restrictScalars_sl_fin_two_complex e
  rcases real_semisimple_ct_classification hna hCTL with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | hC
  · exact (false_of_top_iso_sl2c nonCommutingGraph_su_fin_two_eq_top
      ((nonCommutingGraphIsoOfLieEquiv φ).symm.trans e)).elim
  · exact (false_of_top_iso_sl2c nonCommutingGraph_sl_fin_two_real_eq_top
      ((nonCommutingGraphIsoOfLieEquiv φ).symm.trans e)).elim
  · exact hC

/-- Corollary 3.10 (2) of `main.tex`: a noncompact finite-dimensional
real semisimple Lie algebra whose non-commuting graph is isomorphic to
$\Gamma_{\mathfrak{sl}_2(\mathbb{R})}$ or $\Gamma_{\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}}$ is
isomorphic to $\mathfrak{sl}_2(\mathbb{R})$ or $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$. -/
theorem lieEquiv_sl_fin_two_of_noncompact_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (hnc : ¬ ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0)
    (he : Nonempty (nonCommutingGraph ℝ L ≃g
        nonCommutingGraph ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) ∨
      Nonempty (nonCommutingGraph ℝ L ≃g
        nonCommutingGraph ℝ (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)))) :
    Nonempty (L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :=
  he.elim (fun ⟨e⟩ ↦ Or.inl (lieEquiv_sl_fin_two_real_of_noncompact_of_iso hnc e))
    (fun ⟨e⟩ ↦ Or.inr (lieEquiv_restrictScalars_sl_fin_two_complex_of_iso e))

end Corollary310

end Papers.arxiv_2505_00726
