module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Prime
public import Papers.arxiv_2511_15086.Defs

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Commutativity from Equivalence of Strong and Quasi-Strong Birkhoff–James Orthogonality

Formalization of Section 3, Theorem 3.1 (`\label{SQC}`) of Daptari, Igarashi, Nakamura, and
Tanaka (`arXiv:2511.15086`):

- **Theorem 3.1 (`\label{SQC}`)**: In a full right Hilbert `A`-module `M` over a nontrivial
  complex $C^*$-algebra `A`, strong and quasi-strong Birkhoff–James orthogonality coincide
  (`BJEquivStrongQuasiStrong A M`) if and only if `A` is commutative (`IsMulCommutative A`).

Lemmas 3.3–3.4, Theorem 3.5 (`\label{th3.7}`), and Corollary 3.6 are formalized in
`Papers.«arxiv-2511.15086».Prime`.

## Main declarations

- `Papers.«arxiv-2511.15086».bjEquivStrongQuasiStrong_iff_isMulCommutative`

## Source correspondence

- `main.tex` (`arXiv:2511.15086`, Section 3):
  - Theorem 3.1 (`\label{SQC}`):
    `bjEquivStrongQuasiStrong_iff_isMulCommutative`.
-/

@[expose] public section

open Filter MulOpposite Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace Pointwise

namespace Papers.arxiv_2511_15086

private lemma cstarModule_op_smul_op_smul {A M : Type*} [NonUnitalCStarAlgebra A]
    [AddCommGroup M] [Module ℂ M] [PartialOrder A] [SMul Aᵐᵒᵖ M]
    [Norm M] [CStarModule Aᵐᵒᵖ M] (a b : A) (x : M) :
    op b • op a • x = op (a * b) • x := by
  rw [← sub_eq_zero, ← CStarModule.inner_self (A := Aᵐᵒᵖ)]
  simp [CStarModule.inner_sub_left, CStarModule.inner_sub_right,
    CStarModule.inner_op_smul_right, mul_assoc]

/-! ### Helper Lemmas: Pullbacks of Pure States, Fullness, and Two-Vector Kadison Transitivity -/

section Helpers

private lemma pullback_unitization_pure {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₁ : WeakDual ℂ A⁺¹}
    (hφ₁ : φ₁ ∈ extremePoints ℝ (TauCeti.stateSpace A⁺¹))
    {u : A} (hu_norm : ‖u‖ = 1) (hu_val : φ₁ (u : A⁺¹) = 1) :
    TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ∈
      extremePoints ℝ (TauCeti.stateSpace A) := by
  let inrH := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ρ : WeakDual ℂ A := TauCeti.pullbackFunctional A inrH φ₁
  have hρ_pos : ∀ a : A, 0 ≤ a → 0 ≤ ρ a := fun a ha ↦ by
    rw [TauCeti.pullbackFunctional_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1 (Unitization.inr_nonneg_iff.mpr ha)
  have hρ_norm_le : ‖WeakDual.toStrongDual ρ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]
      simpa [inrH, Unitization.norm_inr] using
        TauCeti.norm_apply_le_of_mem_stateSpace hφ₁.1 (a : A⁺¹)
  have hρ_u : ρ u = 1 := by rw [TauCeti.pullbackFunctional_apply]; exact hu_val
  have hρ_mem : ρ ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff.mpr ⟨hρ_pos, le_antisymm hρ_norm_le
      (by simpa [hρ_u, hu_norm] using (WeakDual.toStrongDual ρ).le_opNorm u)⟩
  refine ⟨hρ_mem, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  have hcomb_ext : s • CStarAlgebra.unitizationExtend ψ₁ +
      t • CStarAlgebra.unitizationExtend ψ₂ = CStarAlgebra.unitizationExtend ρ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hwA : (s : ℂ) * ψ₁ w.snd + (t : ℂ) * ψ₂ w.snd = ρ w.snd := by
      have h0 := DFunLike.congr_fun hcomb w.snd
      change (s • WeakDual.toStrongDual ψ₁ + t • WeakDual.toStrongDual ψ₂) w.snd = ρ w.snd at h0
      rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, Complex.real_smul, Complex.real_smul] at h0
      exact h0
    have hst_c : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    change (s • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₁) +
      t • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₂)) w =
      (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ρ)) w
    rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
      WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      CStarAlgebra.unitizationExtend_apply, CStarAlgebra.unitizationExtend_apply,
      CStarAlgebra.unitizationExtend_apply, Complex.real_smul, Complex.real_smul]
    linear_combination hwA + w.fst * hst_c
  have h_ext_eq : CStarAlgebra.unitizationExtend ρ = φ₁ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hw : w = w.fst • (1 : A⁺¹) + (w.snd : A⁺¹) := Unitization.ext (by simp) (by simp)
    rw [CStarAlgebra.unitizationExtend_apply]
    dsimp [ρ]
    rw [TauCeti.pullbackFunctional_apply]
    conv_rhs => rw [hw]
    change w.fst + (WeakDual.toStrongDual φ₁) (w.snd : A⁺¹) =
      (WeakDual.toStrongDual φ₁) (w.fst • (1 : A⁺¹) + (w.snd : A⁺¹))
    rw [map_add, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace hφ₁.1, smul_eq_mul, mul_one]
  have h1 := hφ₁.2 (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₁)
    (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₂)
    ⟨s, t, hs, ht, hst, h_ext_eq ▸ hcomb_ext⟩
  refine DFunLike.ext _ _ fun a ↦ ?_
  have ha := DFunLike.congr_fun h1 (a : A⁺¹)
  simpa [CStarAlgebra.unitizationExtend_inr] using ha

private lemma exists_op_smul_ne_zero_of_isFull {A M : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] (hfull : IsFullCStarModule A M) {a : A} (ha : a ≠ 0) :
    ∃ m : M, op a • m ≠ 0 := by
  by_contra! hall
  let S := Submodule.span ℂ (Set.range fun p : M × M ↦ cstarInner A p.1 p.2)
  have hS_ann : ∀ b ∈ S, b * a = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨⟨m₁, m₂⟩, rfl⟩
      rw [← cstarInner_op_smul_right, hall m₂, cstarInner_zero_right]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, hx, smul_zero]
  have hcl_ann : ∀ b : A, b * a = 0 := by
    intro b
    have hb_mem : b ∈ (S.topologicalClosure : Set A) := by rw [hfull]; trivial
    have hclosed : IsClosed {x : A | x * a = 0} :=
      isClosed_eq (continuous_mul_const a) continuous_const
    exact hclosed.mem_of_tendsto (mem_closure_iff_seq_limit.mp hb_mem).choose_spec.2
      (Eventually.of_forall fun n ↦
        hS_ann _ ((mem_closure_iff_seq_limit.mp hb_mem).choose_spec.1 n))
  have hstar : star a * a = 0 := hcl_ann (star a)
  have hnorm : ‖a‖ ^ 2 = 0 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hstar, norm_zero]
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private noncomputable def rankAtMostTwoSelfAdjointCLM₂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ξ₀ ξ w₁ w₂ : H) : H →L[ℂ] H :=
  let r₁ : H := w₁ - ⟪ξ₀, w₁⟫_ℂ • ξ₀ - ⟪ξ, w₁⟫_ℂ • ξ
  let r₂ : H := w₂ - ⟪ξ₀, w₂⟫_ℂ • ξ₀ - ⟪ξ, w₂⟫_ℂ • ξ
  { toFun := fun v ↦
      ⟪ξ₀, v⟫_ℂ • w₁ + ⟪ξ, v⟫_ℂ • w₂ + ⟪r₁, v⟫_ℂ • ξ₀ + ⟪r₂, v⟫_ℂ • ξ
    map_add' := fun u v ↦ by
      simp only [inner_add_right, add_smul]; abel
    map_smul' := fun c v ↦ by
      simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
    cont := by fun_prop }

private lemma rankAtMostTwoSelfAdjointCLM₂_apply_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ξ₀ ξ : H} (hξ₀ : ‖ξ₀‖ = 1)
    (horth : ⟪ξ₀, ξ⟫_ℂ = 0) (w₁ w₂ : H) :
    rankAtMostTwoSelfAdjointCLM₂ ξ₀ ξ w₁ w₂ ξ₀ = w₁ := by
  have h11 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀]; norm_num
  have h21 : ⟪ξ, ξ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hr₁ : ⟪w₁ - ⟪ξ₀, w₁⟫_ℂ • ξ₀ - ⟪ξ, w₁⟫_ℂ • ξ, ξ₀⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, h11, h21,
      mul_one, mul_zero, sub_zero, ← inner_conj_symm w₁ ξ₀, sub_self]
  have hr₂ : ⟪w₂ - ⟪ξ₀, w₂⟫_ℂ • ξ₀ - ⟪ξ, w₂⟫_ℂ • ξ, ξ₀⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, h11, h21,
      mul_one, mul_zero, sub_zero, ← inner_conj_symm w₂ ξ₀, sub_self]
  dsimp only [rankAtMostTwoSelfAdjointCLM₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [h11, h21, hr₁, hr₂, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

private lemma rankAtMostTwoSelfAdjointCLM₂_apply_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ξ₀ ξ : H} (hξ : ‖ξ‖ = 1)
    (horth : ⟪ξ₀, ξ⟫_ℂ = 0) (w₁ w₂ : H) :
    rankAtMostTwoSelfAdjointCLM₂ ξ₀ ξ w₁ w₂ ξ = w₂ := by
  have h22 : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]; norm_num
  have hr₁ : ⟪w₁ - ⟪ξ₀, w₁⟫_ℂ • ξ₀ - ⟪ξ, w₁⟫_ℂ • ξ, ξ⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, h22, horth,
      mul_one, mul_zero, sub_zero, ← inner_conj_symm w₁ ξ, sub_self]
  have hr₂ : ⟪w₂ - ⟪ξ₀, w₂⟫_ℂ • ξ₀ - ⟪ξ, w₂⟫_ℂ • ξ, ξ⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, h22, horth,
      mul_one, mul_zero, sub_zero, ← inner_conj_symm w₂ ξ, sub_self]
  dsimp only [rankAtMostTwoSelfAdjointCLM₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [h22, horth, hr₁, hr₂, one_smul, zero_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero]

private lemma isSelfAdjoint_rankAtMostTwoSelfAdjointCLM₂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ξ₀ ξ w₁ w₂ : H}
    (hw₁ : (⟪ξ₀, w₁⟫_ℂ).im = 0) (hw₂ : (⟪ξ, w₂⟫_ℂ).im = 0)
    (hcross : ⟪ξ₀, w₂⟫_ℂ = star ⟪ξ, w₁⟫_ℂ) :
    IsSelfAdjoint (rankAtMostTwoSelfAdjointCLM₂ ξ₀ ξ w₁ w₂) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [rankAtMostTwoSelfAdjointCLM₂, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, inner_add_left, inner_sub_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm u w₁, ← inner_conj_symm u ξ₀, ← inner_conj_symm u w₂,
    ← inner_conj_symm u ξ, hcross]
  simp only [map_sub, map_mul,
    Complex.conj_eq_iff_im.mpr hw₁, Complex.conj_eq_iff_im.mpr hw₂, ← Complex.star_def, star_star]
  ring

private lemma inner_selfAdjoint_apply_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {ξ₀ y : H} (hTξ : T ξ₀ = ξ₀) (hy : ⟪ξ₀, y⟫_ℂ = 0) :
    ⟪ξ₀, T y⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hT.star_eq, hTξ, hy]

private lemma norm_rankAtMostTwoSelfAdjointCLM₂_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ξ₀ ξ : H} (hξ₀ : ‖ξ₀‖ = 1) (hξ : ‖ξ‖ = 1) (w₁ w₂ : H) :
    ‖rankAtMostTwoSelfAdjointCLM₂ ξ₀ ξ w₁ w₂‖ ≤ 4 * (‖w₁‖ + ‖w₂‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let r₁ : H := w₁ - ⟪ξ₀, w₁⟫_ℂ • ξ₀ - ⟪ξ, w₁⟫_ℂ • ξ
  let r₂ : H := w₂ - ⟪ξ₀, w₂⟫_ℂ • ξ₀ - ⟪ξ, w₂⟫_ℂ • ξ
  have hr_bound (w : H) : ‖w - ⟪ξ₀, w⟫_ℂ • ξ₀ - ⟪ξ, w⟫_ℂ • ξ‖ ≤ 3 * ‖w‖ := by
    have h1 : ‖⟪ξ₀, w⟫_ℂ • ξ₀‖ ≤ ‖w‖ := by
      rw [norm_smul, hξ₀, mul_one]; simpa [hξ₀] using norm_inner_le_norm ξ₀ w
    have h2 : ‖⟪ξ, w⟫_ℂ • ξ‖ ≤ ‖w‖ := by
      rw [norm_smul, hξ, mul_one]; simpa [hξ] using norm_inner_le_norm ξ w
    calc ‖w - ⟪ξ₀, w⟫_ℂ • ξ₀ - ⟪ξ, w⟫_ℂ • ξ‖
      _ ≤ ‖w - ⟪ξ₀, w⟫_ℂ • ξ₀‖ + ‖⟪ξ, w⟫_ℂ • ξ‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + ‖⟪ξ₀, w⟫_ℂ • ξ₀‖ + ‖⟪ξ, w⟫_ℂ • ξ‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 3 * ‖w‖ := by linarith
  have ht1 : ‖⟪ξ₀, v⟫_ℂ • w₁‖ ≤ ‖w₁‖ * ‖v‖ := by
    rw [norm_smul]; calc ‖⟪ξ₀, v⟫_ℂ‖ * ‖w₁‖ ≤ (‖ξ₀‖ * ‖v‖) * ‖w₁‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm ξ₀ v) (norm_nonneg w₁)
    _ = ‖w₁‖ * ‖v‖ := by rw [hξ₀, one_mul, mul_comm]
  have ht2 : ‖⟪ξ, v⟫_ℂ • w₂‖ ≤ ‖w₂‖ * ‖v‖ := by
    rw [norm_smul]; calc ‖⟪ξ, v⟫_ℂ‖ * ‖w₂‖ ≤ (‖ξ‖ * ‖v‖) * ‖w₂‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm ξ v) (norm_nonneg w₂)
    _ = ‖w₂‖ * ‖v‖ := by rw [hξ, one_mul, mul_comm]
  have ht3 : ‖⟪r₁, v⟫_ℂ • ξ₀‖ ≤ 3 * ‖w₁‖ * ‖v‖ := by
    rw [norm_smul, hξ₀, mul_one]
    exact (norm_inner_le_norm r₁ v).trans (mul_le_mul_of_nonneg_right (hr_bound w₁) (norm_nonneg v))
  have ht4 : ‖⟪r₂, v⟫_ℂ • ξ‖ ≤ 3 * ‖w₂‖ * ‖v‖ := by
    rw [norm_smul, hξ, mul_one]
    exact (norm_inner_le_norm r₂ v).trans (mul_le_mul_of_nonneg_right (hr_bound w₂) (norm_nonneg v))
  change ‖⟪ξ₀, v⟫_ℂ • w₁ + ⟪ξ, v⟫_ℂ • w₂ + ⟪r₁, v⟫_ℂ • ξ₀ + ⟪r₂, v⟫_ℂ • ξ‖ ≤ _
  calc ‖⟪ξ₀, v⟫_ℂ • w₁ + ⟪ξ, v⟫_ℂ • w₂ + ⟪r₁, v⟫_ℂ • ξ₀ + ⟪r₂, v⟫_ℂ • ξ‖
    _ ≤ ‖⟪ξ₀, v⟫_ℂ • w₁ + ⟪ξ, v⟫_ℂ • w₂ + ⟪r₁, v⟫_ℂ • ξ₀‖ + ‖⟪r₂, v⟫_ℂ • ξ‖ := norm_add_le _ _
    _ ≤ ‖⟪ξ₀, v⟫_ℂ • w₁ + ⟪ξ, v⟫_ℂ • w₂‖ + ‖⟪r₁, v⟫_ℂ • ξ₀‖ + ‖⟪r₂, v⟫_ℂ • ξ‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖⟪ξ₀, v⟫_ℂ • w₁‖ + ‖⟪ξ, v⟫_ℂ • w₂‖ + ‖⟪r₁, v⟫_ℂ • ξ₀‖ + ‖⟪r₂, v⟫_ℂ • ξ‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖w₁‖ * ‖v‖ + ‖w₂‖ * ‖v‖ + 3 * ‖w₁‖ * ‖v‖ + 3 * ‖w₂‖ * ‖v‖ := by gcongr
    _ = 4 * (‖w₁‖ + ‖w₂‖) * ‖v‖ := by ring

private lemma exists_isSelfAdjoint_norm_le_one_norm_sub_lt_two_of_isIrreducible {A H : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π₁ : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : (π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)).IsIrreducible)
    {T : H →L[ℂ] H} (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (η₁ η₂ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ ‖π₁ (b : A⁺¹) η₁ - T η₁‖ < ε ∧
      ‖π₁ (b : A⁺¹) η₂ - T η₂‖ < ε := by
  let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hnondeg : π.IsNondegenerate :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hirr).2.1
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := π₁.range
  have hS_coe : (S : Set (H →L[ℂ] H)) = Set.range π₁ := rfl
  have hstar_range : star (Set.range π₁) = Set.range π₁ := by
    rw [← hS_coe]; exact StarMemClass.star_coe_eq S
  have hirr₁ : π₁.IsIrreducible := by
    rw [StarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isIrreducible_iff]
    rw [NonUnitalStarAlgHom.isIrreducible_iff] at hirr
    refine ⟨fun h0 ↦ hirr.1 (NonUnitalStarAlgHom.ext fun a ↦ DFunLike.congr_fun h0 (a : A⁺¹)),
      fun K hK_cl hK_inv ↦ hirr.2 K hK_cl fun a v hv ↦ hK_inv (a : A⁺¹) v hv⟩
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top] at hirr₁
  have hadj : (VonNeumannAlgebra.adjoin (Set.range π₁) : Set (H →L[ℂ] H)) =
      (Set.range π₁).centralizer.centralizer :=
    VonNeumannAlgebra.coe_adjoin_of_star_subset hstar_range.subset
  have hrange_eq : Set.range π₁.toNonUnitalStarAlgHom = Set.range π₁ := rfl
  rw [← hrange_eq, ← NonUnitalStarAlgHom.vonNeumannAlgebra_def, hirr₁.2,
    VonNeumannAlgebra.coe_top] at hadj
  rw [hrange_eq] at hadj
  have hcc : (S : Set (H →L[ℂ] H)).centralizer.centralizer = Set.univ := by rw [hS_coe, ← hadj]
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hT_mem_closure : q T ∈ closure (q '' ((S : Set (H →L[ℂ] H)) ∩
      selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall, hcc]
    refine ⟨T, ⟨⟨trivial, hT_sa⟩, ?_⟩, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hne := hl.neBot
  have hev_u : ∀ᶠ u : A in CStarAlgebra.approximateUnit A,
      0 ≤ u ∧ ‖u‖ ≤ 1 ∧ ‖π u η₁ - η₁‖ < ε / 3 ∧ ‖π u (T η₁) - T η₁‖ < ε / 3 ∧
      ‖π u η₂ - η₂‖ < ε / 3 ∧ ‖π u (T η₂) - T η₂‖ < ε / 3 := by
    refine hl.eventually_nonneg.and (hl.eventually_norm.and ?_)
    have h1 := Metric.tendsto_nhds.mp
      ((NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
        hl.tendsto_mul_right).mp hnondeg η₁)
      (ε / 3) (by positivity)
    have h2 := Metric.tendsto_nhds.mp
      ((NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
        hl.tendsto_mul_right).mp hnondeg (T η₁))
      (ε / 3) (by positivity)
    have h3 := Metric.tendsto_nhds.mp
      ((NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
        hl.tendsto_mul_right).mp hnondeg η₂)
      (ε / 3) (by positivity)
    have h4 := Metric.tendsto_nhds.mp
      ((NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
        hl.tendsto_mul_right).mp hnondeg (T η₂))
      (ε / 3) (by positivity)
    filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
    exact ⟨by simpa [dist_eq_norm] using hu1, by simpa [dist_eq_norm] using hu2,
      by simpa [dist_eq_norm] using hu3, by simpa [dist_eq_norm] using hu4⟩
  obtain ⟨u, hu0, hu1, huη₁, huTη₁, huη₂, huTη₂⟩ := hev_u.exists
  have hu_sa : IsSelfAdjoint u := hu0.isSelfAdjoint
  let U : Set (H →Lₚₜ[ℂ] H) :=
    ((fun P : H →Lₚₜ[ℂ] H ↦ P (π u η₁)) ⁻¹' Metric.ball (T (π u η₁)) (ε / 3)) ∩
      ((fun P : H →Lₚₜ[ℂ] H ↦ P (π u η₂)) ⁻¹' Metric.ball (T (π u η₂)) (ε / 3))
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage (continuous_eval_const (π u η₁))).inter
      (Metric.isOpen_ball.preimage (continuous_eval_const (π u η₂)))
  have hTU : q T ∈ U := ⟨Metric.mem_ball_self (by positivity : 0 < ε / 3),
    Metric.mem_ball_self (by positivity : 0 < ε / 3)⟩
  obtain ⟨P, hPU, ⟨R, ⟨⟨hRS, hRsa⟩, hRball⟩, hPR⟩⟩ :=
    mem_closure_iff.mp hT_mem_closure U hU_open hTU
  obtain ⟨x₀, hx₀⟩ := hRS
  have hR_sa' : IsSelfAdjoint (π₁ x₀) := hx₀ ▸ hRsa
  have hR_norm : ‖π₁ x₀‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hRball; exact hx₀ ▸ hRball
  have hR_app₁ : ‖π₁ x₀ (π u η₁) - T (π u η₁)‖ < ε / 3 := by
    have h := hPU.1; change dist (P (π u η₁)) (T (π u η₁)) < ε / 3 at h; rw [← hPR] at h
    change dist (R (π u η₁)) (T (π u η₁)) < ε / 3 at h; rwa [← hx₀, dist_eq_norm] at h
  have hR_app₂ : ‖π₁ x₀ (π u η₂) - T (π u η₂)‖ < ε / 3 := by
    have h := hPU.2; change dist (P (π u η₂)) (T (π u η₂)) < ε / 3 at h; rw [← hPR] at h
    change dist (R (π u η₂)) (T (π u η₂)) < ε / 3 at h; rwa [← hx₀, dist_eq_norm] at h
  let x₁ : Unitization ℂ A := (2⁻¹ : ℂ) • (x₀ + star x₀)
  have hx₁_sa : IsSelfAdjoint x₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [x₁]
  have hπx₁ : π₁ x₁ = π₁ x₀ := by
    rw [map_smul, map_add, map_star, hR_sa'.star_eq, ← two_smul ℂ (π₁ x₀), smul_smul]; norm_num
  let yU : Unitization ℂ A := (u : Unitization ℂ A) * x₁ * (u : Unitization ℂ A)
  have hyU_fst : yU.fst = 0 := by simp [yU, Unitization.fst_mul]
  let a₁ : A := yU.snd
  have ha₁_inr : (a₁ : Unitization ℂ A) = yU :=
    Unitization.ext (by simp [hyU_fst]) (by simp [a₁])
  have hyU_sa : IsSelfAdjoint yU := by
    change star ((u : A⁺¹) * x₁ * (u : A⁺¹)) = (u : A⁺¹) * x₁ * (u : A⁺¹)
    rw [star_mul, star_mul, ← Unitization.inr_star, hu_sa.star_eq, hx₁_sa.star_eq, mul_assoc]
  have ha₁_sa : IsSelfAdjoint a₁ := Unitization.isSelfAdjoint_inr.mp (ha₁_inr.symm ▸ hyU_sa)
  have hπa₁ : π a₁ = π u * π₁ x₀ * π u := by
    change π₁ (a₁ : Unitization ℂ A) = _; rw [ha₁_inr]
    change π₁ ((u : Unitization ℂ A) * x₁ * (u : Unitization ℂ A)) = _
    rw [map_mul, map_mul, hπx₁]; rfl
  have hπu_norm : ‖π u‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π u).trans hu1
  have hπa₁_norm : ‖π a₁‖ ≤ 1 := by
    rw [hπa₁]
    calc ‖π u * π₁ x₀ * π u‖ ≤ ‖π u‖ * ‖π₁ x₀‖ * ‖π u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  let τ : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hτ_cont : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_abs : ∀ t : ℝ, |τ t| ≤ 1 := fun t ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let b : A := cfcₙ τ a₁
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.cfcₙ
  have hb_norm : ‖b‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by rw [Real.norm_eq_abs]; exact hτ_abs t
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le π x
  have hπa₁_sa : IsSelfAdjoint (π a₁) := ha₁_sa.map π
  have hπb : π b = π a₁ := by
    have hmap : π (cfcₙ τ a₁) = cfcₙ τ (π a₁) :=
      π.map_cfcₙ τ a₁ hτ_cont.continuousOn hτ0 hπ_cont ha₁_sa hπa₁_sa
    have h_unital : cfcₙ τ (π a₁) = cfc τ (π a₁) :=
      cfcₙ_eq_cfc (a := π a₁) hτ_cont.continuousOn hτ0
    have h_eqOn : Set.EqOn τ id (spectrum ℝ (π a₁)) := fun t ht ↦ by
      have hle : |t| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using
          (IsometricContinuousFunctionalCalculus.norm_spectrum_le (π a₁) ht hπa₁_sa).trans hπa₁_norm
      simp only [τ, id_eq, min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
    rw [show b = cfcₙ τ a₁ from rfl, hmap, h_unital, cfc_congr h_eqOn, cfc_id ℝ (π a₁) hπa₁_sa]
  have hbound (η : H) (hR_app : ‖π₁ x₀ (π u η) - T (π u η)‖ < ε / 3)
      (huη : ‖π u η - η‖ < ε / 3) (huTη : ‖π u (T η) - T η‖ < ε / 3) :
      ‖π b η - T η‖ < ε := by
    rw [hπb, hπa₁]
    have hdecomp : (π u * π₁ x₀ * π u) η - T η =
        π u (π₁ x₀ (π u η) - T (π u η)) + π u (T (π u η) - T η) + (π u (T η) - T η) := by
      simp only [mul_apply_eq_comp, map_sub]; abel
    rw [hdecomp]
    have ht1 : ‖π u (π₁ x₀ (π u η) - T (π u η))‖ < ε / 3 :=
      ((π u).le_of_opNorm_le hπu_norm _).trans_lt (by simpa [one_mul] using hR_app)
    have ht2 : ‖π u (T (π u η) - T η)‖ < ε / 3 := by
      calc ‖π u (T (π u η) - T η)‖
        _ ≤ ‖π u‖ * ‖T (π u η - η)‖ := by rw [← map_sub]; exact (π u).le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖π u η - η‖) :=
            mul_le_mul hπu_norm (T.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖π u η - η‖) := by gcongr
        _ = ‖π u η - η‖ := by ring
        _ < ε / 3 := huη
    exact norm_add₃_le.trans_lt (by linarith)
  exact ⟨b, hb_sa, hb_norm, hbound η₁ hR_app₁ huη₁ huTη₁, hbound η₂ hR_app₂ huη₂ huTη₂⟩

private lemma exists_isSelfAdjoint_apply_eq_two_of_isIrreducible {A H : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π₁ : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : (π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)).IsIrreducible)
    {ξ₀ ξ : H} (hξ₀ : ‖ξ₀‖ = 1) (hξ : ‖ξ‖ = 1) (horth : ⟪ξ₀, ξ⟫_ℂ = 0)
    (η₁ η₂ : H) (hη₁ : (⟪ξ₀, η₁⟫_ℂ).im = 0) (hη₂ : (⟪ξ, η₂⟫_ℂ).im = 0)
    (hcross : ⟪ξ₀, η₂⟫_ℂ = star ⟪ξ, η₁⟫_ℂ) :
    ∃ a : A, IsSelfAdjoint a ∧ π₁ (a : A⁺¹) ξ₀ = η₁ ∧ π₁ (a : A⁺¹) ξ = η₂ := by
  have happrox (w₁ w₂ : H) (hw₁ : (⟪ξ₀, w₁⟫_ℂ).im = 0) (hw₂ : (⟪ξ, w₂⟫_ℂ).im = 0)
      (hcr : ⟪ξ₀, w₂⟫_ℂ = star ⟪ξ, w₁⟫_ℂ) {ε : ℝ} (hε : 0 < ε) :
      ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 4 * (‖w₁‖ + ‖w₂‖) ∧
        ‖π₁ (a : A⁺¹) ξ₀ - w₁‖ < ε ∧ ‖π₁ (a : A⁺¹) ξ - w₂‖ < ε := by
    by_cases hw0 : w₁ = 0 ∧ w₂ = 0
    · refine ⟨0, IsSelfAdjoint.zero A, by simp [hw0.1, hw0.2], ?_, ?_⟩
      · simpa [hw0.1] using hε
      · simpa [hw0.2] using hε
    · let T := rankAtMostTwoSelfAdjointCLM₂ ξ₀ ξ w₁ w₂
      have hT_sa : IsSelfAdjoint T := isSelfAdjoint_rankAtMostTwoSelfAdjointCLM₂ hw₁ hw₂ hcr
      have hT_norm : ‖T‖ ≤ 4 * (‖w₁‖ + ‖w₂‖) := norm_rankAtMostTwoSelfAdjointCLM₂_le hξ₀ hξ w₁ w₂
      have hTξ₀ : T ξ₀ = w₁ := rankAtMostTwoSelfAdjointCLM₂_apply_left hξ₀ horth w₁ w₂
      have hTξ : T ξ = w₂ := rankAtMostTwoSelfAdjointCLM₂_apply_right hξ horth w₁ w₂
      let r : ℝ := 4 * (‖w₁‖ + ‖w₂‖)
      have hr_pos : 0 < r := by
        have hpos : 0 < ‖w₁‖ + ‖w₂‖ := by
          by_contra! hle
          exact hw0 ⟨norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg w₂]) (norm_nonneg w₁)),
            norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg w₁]) (norm_nonneg w₂))⟩
        dsimp [r]; positivity
      let S : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • T
      have hS_sa : IsSelfAdjoint S := by
        rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hT_sa.star_eq]
      have hS_norm : ‖S‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact (inv_mul_le_one₀ hr_pos).mpr hT_norm
      obtain ⟨b, hb_sa, hb_norm, hb_lt₁, hb_lt₂⟩ :=
        exists_isSelfAdjoint_norm_le_one_norm_sub_lt_two_of_isIrreducible π₁ hirr hS_sa hS_norm
          ξ₀ ξ (div_pos hε hr_pos)
      let a : A := (r : ℂ) • b
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hb_sa.star_eq]
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le hb_norm
      · have hSξ₀ : S ξ₀ = ((r : ℂ)⁻¹) • w₁ := by
          change ((r⁻¹ : ℝ) : ℂ) • (T ξ₀) = _; rw [hTξ₀, Complex.ofReal_inv]
        have hdiff : π₁ (a : A⁺¹) ξ₀ - w₁ = (r : ℂ) • (π₁ (b : A⁺¹) ξ₀ - S ξ₀) := by
          rw [smul_sub, hSξ₀, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
            one_smul]
          simp only [a, Unitization.inr_smul, map_smul, smul_apply]
        rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (mul_lt_mul_of_pos_left hb_lt₁ hr_pos).trans_eq (mul_div_cancel₀ ε hr_pos.ne')
      · have hSξ : S ξ = ((r : ℂ)⁻¹) • w₂ := by
          change ((r⁻¹ : ℝ) : ℂ) • (T ξ) = _; rw [hTξ, Complex.ofReal_inv]
        have hdiff : π₁ (a : A⁺¹) ξ - w₂ = (r : ℂ) • (π₁ (b : A⁺¹) ξ - S ξ) := by
          rw [smul_sub, hSξ, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
            one_smul]
          simp only [a, Unitization.inr_smul, map_smul, smul_apply]
        rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (mul_lt_mul_of_pos_left hb_lt₂ hr_pos).trans_eq (mul_div_cancel₀ ε hr_pos.ne')
  have him_rem (s : A) (hs : IsSelfAdjoint s) :
      (⟪ξ₀, η₁ - π₁ (s : A⁺¹) ξ₀⟫_ℂ).im = 0 ∧
      (⟪ξ, η₂ - π₁ (s : A⁺¹) ξ⟫_ℂ).im = 0 ∧
      ⟪ξ₀, η₂ - π₁ (s : A⁺¹) ξ⟫_ℂ = star ⟪ξ, η₁ - π₁ (s : A⁺¹) ξ₀⟫_ℂ := by
    have hπs : IsSelfAdjoint (π₁ (s : A⁺¹)) := (Unitization.isSelfAdjoint_inr.mpr hs).map π₁
    have h1 : (⟪ξ₀, π₁ (s : A⁺¹) ξ₀⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hπs.star_eq]
    have h2 : (⟪ξ, π₁ (s : A⁺¹) ξ⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hπs.star_eq]
    have h3 : ⟪ξ₀, π₁ (s : A⁺¹) ξ⟫_ℂ = star ⟪ξ, π₁ (s : A⁺¹) ξ₀⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hπs.star_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_sub_right, Complex.sub_im, hη₁, h1, sub_zero]
    · rw [inner_sub_right, Complex.sub_im, hη₂, h2, sub_zero]
    · rw [inner_sub_right, inner_sub_right, star_sub, hcross, h3]
  have hstep0 : ∃ p : A × A, IsSelfAdjoint p.1 ∧ IsSelfAdjoint p.2 ∧
      ‖η₁ - π₁ (p.1 : A⁺¹) ξ₀‖ < (8 : ℝ)⁻¹ ∧ ‖η₂ - π₁ (p.1 : A⁺¹) ξ‖ < (8 : ℝ)⁻¹ ∧ p.1 = p.2 := by
    obtain ⟨d₀, hd₀_sa, _, hd₀_lt₁, hd₀_lt₂⟩ :=
      happrox η₁ η₂ hη₁ hη₂ hcross (by norm_num : (0 : ℝ) < (8 : ℝ)⁻¹)
    refine ⟨(d₀, d₀), hd₀_sa, hd₀_sa, ?_, ?_, rfl⟩
    · rwa [norm_sub_rev]
    · rwa [norm_sub_rev]
  have hstep : ∀ n : ℕ, ∀ s : A, IsSelfAdjoint s →
      ‖η₁ - π₁ (s : A⁺¹) ξ₀‖ < (8 : ℝ)⁻¹ ^ (n + 1) →
      ‖η₂ - π₁ (s : A⁺¹) ξ‖ < (8 : ℝ)⁻¹ ^ (n + 1) →
      ∃ d : A, IsSelfAdjoint d ∧ ‖d‖ ≤ 8 * (8 : ℝ)⁻¹ ^ (n + 1) ∧
        ‖η₁ - π₁ ((s + d : A) : A⁺¹) ξ₀‖ < (8 : ℝ)⁻¹ ^ (n + 2) ∧
        ‖η₂ - π₁ ((s + d : A) : A⁺¹) ξ‖ < (8 : ℝ)⁻¹ ^ (n + 2) := by
    intro n s hs hlt₁ hlt₂
    let w₁ := η₁ - π₁ (s : A⁺¹) ξ₀
    let w₂ := η₂ - π₁ (s : A⁺¹) ξ
    obtain ⟨hw₁_im, hw₂_im, hcr⟩ := him_rem s hs
    obtain ⟨d, hd_sa, hd_norm, hd_lt₁, hd_lt₂⟩ :=
      happrox w₁ w₂ hw₁_im hw₂_im hcr (by positivity : (0 : ℝ) < (8 : ℝ)⁻¹ ^ (n + 2))
    refine ⟨d, hd_sa, ?_, ?_, ?_⟩
    · calc ‖d‖ ≤ 4 * (‖w₁‖ + ‖w₂‖) := hd_norm
        _ ≤ 4 * ((8 : ℝ)⁻¹ ^ (n + 1) + (8 : ℝ)⁻¹ ^ (n + 1)) := by gcongr
        _ = 8 * (8 : ℝ)⁻¹ ^ (n + 1) := by ring
    · have heq : η₁ - π₁ ((s + d : A) : A⁺¹) ξ₀ = w₁ - π₁ (d : A⁺¹) ξ₀ := by
        simp only [w₁, Unitization.inr_add, map_add, add_apply]; abel
      rw [heq, norm_sub_rev]; exact hd_lt₁
    · have heq : η₂ - π₁ ((s + d : A) : A⁺¹) ξ = w₂ - π₁ (d : A⁺¹) ξ := by
        simp only [w₂, Unitization.inr_add, map_add, add_apply]; abel
      rw [heq, norm_sub_rev]; exact hd_lt₂
  let P (n : ℕ) := {p : A × A // IsSelfAdjoint p.1 ∧ IsSelfAdjoint p.2 ∧
    ‖η₁ - π₁ (p.1 : A⁺¹) ξ₀‖ < (8 : ℝ)⁻¹ ^ (n + 1) ∧
    ‖η₂ - π₁ (p.1 : A⁺¹) ξ‖ < (8 : ℝ)⁻¹ ^ (n + 1) ∧
    (n ≠ 0 → ‖p.2‖ ≤ 8 * (8 : ℝ)⁻¹ ^ n)}
  let seq : ∀ n : ℕ, P n := Nat.rec
    (⟨hstep0.choose, hstep0.choose_spec.1, hstep0.choose_spec.2.1,
      by simpa using hstep0.choose_spec.2.2.1,
      by simpa using hstep0.choose_spec.2.2.2.1, fun hn ↦ False.elim (hn rfl)⟩)
    (fun n prev ↦
      let h_ex := hstep n prev.1.1 prev.2.1 prev.2.2.2.1 prev.2.2.2.2.1
      ⟨(prev.1.1 + h_ex.choose, h_ex.choose),
        prev.2.1.add h_ex.choose_spec.1, h_ex.choose_spec.1,
        h_ex.choose_spec.2.2.1, h_ex.choose_spec.2.2.2, fun _ ↦ h_ex.choose_spec.2.1⟩)
  let d : ℕ → A := fun n ↦ (seq n).1.2
  have hd_sa : ∀ n : ℕ, IsSelfAdjoint (d n) := fun n ↦ (seq n).2.2.1
  have hd_norm : ∀ n : ℕ, n ≠ 0 → ‖d n‖ ≤ 8 * (8 : ℝ)⁻¹ ^ n := fun n hn ↦ (seq n).2.2.2.2.2 hn
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), d k = (seq n).1.1 := by
    intro n; induction n with
    | zero => simp [d, seq, hstep0.choose_spec.2.2.2.2]
    | succ k ih => rw [Finset.sum_range_succ, ih]
  have hgeom : Summable (fun n : ℕ ↦ 8 * ((8 : ℝ)⁻¹ ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  have hd_summable : Summable d := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ 8 * ((8 : ℝ)⁻¹ ^ n)) hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hd_norm n (Nat.pos_iff_ne_zero.mp hn)
  let a : A := ∑' n : ℕ, d n
  have htend_sum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), d k) atTop (𝓝 a) :=
    hd_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ha_sa : IsSelfAdjoint a := by
    change star a = a
    refine (isClosed_eq continuous_star continuous_id).mem_of_tendsto htend_sum
      (Eventually.of_forall fun n ↦ ?_)
    change star (∑ k ∈ Finset.range (n + 1), d k) = ∑ k ∈ Finset.range (n + 1), d k
    rw [star_sum]; exact Finset.sum_congr rfl fun k _ ↦ (hd_sa k).star_eq
  let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hπ_cont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun x ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le π x
  have hconv (v η : H) (hbound : ∀ n : ℕ, ‖η - π₁ ((seq n).1.1 : A⁺¹) v‖ ≤ (8 : ℝ)⁻¹ ^ (n + 1)) :
      π₁ (a : A⁺¹) v = η := by
    have hcont : Continuous fun x : A ↦ π₁ (x : A⁺¹) v :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp hπ_cont
    have h1 : Tendsto (fun n : ℕ ↦ π₁ ((∑ k ∈ Finset.range (n + 1), d k : A) : A⁺¹) v)
        atTop (𝓝 (π₁ (a : A⁺¹) v)) := (hcont.tendsto a).comp htend_sum
    have h2 : Tendsto (fun n : ℕ ↦ π₁ ((∑ k ∈ Finset.range (n + 1), d k : A) : A⁺¹) v)
        atTop (𝓝 η) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun n : ℕ ↦ (8 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
      rw [hsum_eq n, norm_sub_rev]; exact hbound n
    exact tendsto_nhds_unique h1 h2
  exact ⟨a, ha_sa, hconv ξ₀ η₁ fun n ↦ (seq n).2.2.2.1.le,
    hconv ξ η₂ fun n ↦ (seq n).2.2.2.2.1.le⟩

private lemma exists_pos_norm_one_and_unitary_of_isIrreducible {A H : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π₁ : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : (π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)).IsIrreducible)
    {ξ₀ ξ : H} (hξ₀ : ‖ξ₀‖ = 1) (hξ : ‖ξ‖ = 1) (horth : ⟪ξ₀, ξ⟫_ℂ = 0) :
    ∃ (a : A) (u : unitary A⁺¹),
      0 ≤ a ∧ ‖a‖ = 1 ∧ π₁ (a : A⁺¹) ξ₀ = ξ₀ ∧ π₁ (a : A⁺¹) ξ = ξ ∧
      π₁ (u : A⁺¹) ξ₀ = Complex.I • ξ := by
  have h11 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀]; norm_num
  have h22 : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]; norm_num
  have h21 : ⟪ξ, ξ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  obtain ⟨a₀, ha₀_sa, ha₀_ξ₀, ha₀_ξ⟩ :=
    exists_isSelfAdjoint_apply_eq_two_of_isIrreducible π₁ hirr hξ₀ hξ horth ξ₀ ξ
      (by rw [h11]; simp) (by rw [h22]; simp) (by rw [horth, h21, star_zero])
  let g : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g]
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ le_max_left 0 _
  have hg_le_one : ∀ t : ℝ, g t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_left 1 (2 * t))
  let a : A := cfcₙ g a₀
  have ha_nonneg : 0 ≤ a := cfcₙ_nonneg fun t _ ↦ hg_nonneg t
  have ha_norm_le : ‖a‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (hg_nonneg t)]; exact hg_le_one t
  let q : ℝ → ℝ := fun t ↦ (g t - g 1) / (t - 1)
  have hq_cont_all : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_or_ge t 1 with ht1 | ht1
    · exact ((hg_cont.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht1.ne))
    · have hev : ∀ᶠ s in 𝓝 t, q s = 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < t)] with s hs
        have hs' : (1 / 2 : ℝ) < s := hs
        have hgs : g s = 1 := by
          simp only [g, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * s),
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        simp [q, hgs, hg1]
      exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
  have hfix (v : H) (hv : π₁ (a₀ : A⁺¹) v = v) : π₁ (a : A⁺¹) v = v := by
    have hspec_eq : EqOn (fun t : ℝ ↦ g t - g 1) (fun t : ℝ ↦ q t * (t - 1))
        (spectrum ℝ (a₀ : A⁺¹)) := by
      intro t _
      by_cases ht1 : t = 1
      · simp [ht1]
      · dsimp [q]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ht1)).symm
    have hcfc_sub : cfc (fun t : ℝ ↦ g t - g 1) (a₀ : A⁺¹) =
        cfc g (a₀ : A⁺¹) - cfc (fun _ : ℝ ↦ g 1) (a₀ : A⁺¹) :=
      cfc_sub g (fun _ : ℝ ↦ g 1) (a₀ : A⁺¹) hg_cont.continuousOn continuousOn_const
    have hcfc_mul : cfc (fun t : ℝ ↦ q t * (t - 1)) (a₀ : A⁺¹) =
        cfc q (a₀ : A⁺¹) * cfc (fun t : ℝ ↦ t - 1) (a₀ : A⁺¹) :=
      cfc_mul q (fun t : ℝ ↦ t - 1) (a₀ : A⁺¹) hq_cont_all.continuousOn
        (continuousOn_id.sub continuousOn_const)
    have hcfc_lin : cfc (fun t : ℝ ↦ t - 1) (a₀ : A⁺¹) = (a₀ : A⁺¹) - 1 := by
      rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 : ℝ)) (a₀ : A⁺¹)
          continuousOn_id continuousOn_const, cfc_id' ℝ (a₀ : A⁺¹),
        cfc_const (1 : ℝ) (a₀ : A⁺¹), map_one]
    have hcfc_const1 : cfc (fun _ : ℝ ↦ g 1) (a₀ : A⁺¹) = 1 := by
      rw [cfc_const (g 1) (a₀ : A⁺¹), hg1, map_one]
    have ha_eq_poly : cfc g (a₀ : A⁺¹) - 1 = cfc q (a₀ : A⁺¹) * ((a₀ : A⁺¹) - 1) := by
      calc cfc g (a₀ : A⁺¹) - 1
        _ = cfc g (a₀ : A⁺¹) - cfc (fun _ : ℝ ↦ g 1) (a₀ : A⁺¹) := by rw [hcfc_const1]
        _ = cfc (fun t : ℝ ↦ g t - g 1) (a₀ : A⁺¹) := hcfc_sub.symm
        _ = cfc (fun t : ℝ ↦ q t * (t - 1)) (a₀ : A⁺¹) := cfc_congr hspec_eq
        _ = cfc q (a₀ : A⁺¹) * ((a₀ : A⁺¹) - 1) := by rw [hcfc_mul, hcfc_lin]
    have ha_inr : (a : A⁺¹) = cfc g (a₀ : A⁺¹) := Unitization.real_cfcₙ_eq_cfc_inr a₀ g hg0
    have h1v : π₁ 1 v = v :=
      (congrArg (fun T : H →L[ℂ] H ↦ T v) (map_one π₁)).trans (one_apply_eq_self v)
    have hdiff0 : π₁ (cfc g (a₀ : A⁺¹) - 1) v = 0 := by
      rw [ha_eq_poly, map_mul]
      change π₁ (cfc q (a₀ : A⁺¹)) (π₁ ((a₀ : A⁺¹) - 1) v) = 0
      rw [map_sub, sub_apply, hv, h1v, sub_self, map_zero]
    rw [ha_inr, ← sub_eq_zero]
    calc π₁ (cfc g (a₀ : A⁺¹)) v - v = π₁ (cfc g (a₀ : A⁺¹)) v - π₁ 1 v := by rw [h1v]
      _ = π₁ (cfc g (a₀ : A⁺¹) - 1) v := by rw [map_sub, sub_apply]
      _ = 0 := hdiff0
  have ha_ξ₀ : π₁ (a : A⁺¹) ξ₀ = ξ₀ := hfix ξ₀ ha₀_ξ₀
  have ha_ξ : π₁ (a : A⁺¹) ξ = ξ := hfix ξ ha₀_ξ
  have ha_norm_ge : 1 ≤ ‖a‖ := by
    let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
    have h1 : ‖π a ξ₀‖ = 1 := by change ‖π₁ (a : A⁺¹) ξ₀‖ = 1; rw [ha_ξ₀, hξ₀]
    calc (1 : ℝ) = ‖π a ξ₀‖ := h1.symm
      _ ≤ ‖π a‖ * ‖ξ₀‖ := (π a).le_opNorm ξ₀
      _ ≤ ‖a‖ * ‖ξ₀‖ := mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a)
          (norm_nonneg ξ₀)
      _ = ‖a‖ := by rw [hξ₀, mul_one]
  obtain ⟨b₁, hb₁_sa, hb₁_ξ₀, hb₁_ξ⟩ :=
    exists_isSelfAdjoint_apply_eq_two_of_isIrreducible π₁ hirr hξ₀ hξ horth ξ ξ₀
      (by rw [horth]; simp) (by rw [h21]; simp) (by rw [h11, h22, star_one])
  let _ : NormedAlgebra ℚ A⁺¹ := NormedAlgebra.restrictScalars ℚ ℂ A⁺¹
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let z : A⁺¹ := (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • (b₁ : A⁺¹)
  have hz_skew : z ∈ skewAdjoint A⁺¹ := by
    rw [skewAdjoint.mem_iff]; dsimp [z]
    rw [star_smul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      (Unitization.isSelfAdjoint_inr.mpr hb₁_sa).star_eq]
    ring_nf; simp
  let u : unitary A⁺¹ :=
    ⟨NormedSpace.exp z, NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hz_skew⟩
  have hu_ξ₀ : π₁ (u : A⁺¹) ξ₀ = Complex.I • ξ := by
    change π₁ (NormedSpace.exp z) ξ₀ = Complex.I • ξ
    rw [NormedSpace.map_exp π₁ (map_continuous π₁) z]
    let T : H →L[ℂ] H := π₁ z
    have hT_ξ₀ : T ξ₀ = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • ξ := by
      dsimp [T, z]; rw [map_smul, smul_apply, hb₁_ξ₀]
    have hT_ξ : T ξ = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • ξ₀ := by
      dsimp [T, z]; rw [map_smul, smul_apply, hb₁_ξ]
    let Φ : ℂ →L[ℝ] H :=
      { toFun := fun w ↦ (w.re : ℂ) • ξ₀ + (w.im : ℂ) • (Complex.I • ξ)
        map_add' := fun w₁ w₂ ↦ by simp [add_smul]; abel
        map_smul' := fun r w ↦ by
          simp only [RingHom.id_apply, Complex.real_smul, Complex.re_ofReal_mul,
            Complex.im_ofReal_mul, Complex.ofReal_mul, mul_smul, smul_add]
          rw [← algebraMap_smul ℂ r, ← algebraMap_smul ℂ r]
          simp only [Complex.coe_algebraMap]
        cont := ((Complex.continuous_ofReal.comp Complex.continuous_re).smul continuous_const).add
          ((Complex.continuous_ofReal.comp Complex.continuous_im).smul continuous_const) }
    let α : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hT_Φ : ∀ w : ℂ, T (Φ w) = Φ (α * w) := by
      intro w
      have hα_re : (α * w).re = -((Real.pi / 2) * w.im) := by
        simp [α, Complex.mul_re]
      have hα_im : (α * w).im = (Real.pi / 2) * w.re := by
        simp [α, Complex.mul_im]
      dsimp [Φ]
      rw [map_add, T.map_smul_of_tower, T.map_smul_of_tower, T.map_smul_of_tower,
        hT_ξ₀, hT_ξ, ← algebraMap_smul ℂ w.re, ← algebraMap_smul ℂ w.im]
      simp only [Complex.coe_algebraMap]
      rw [smul_smul, smul_smul, smul_smul, hα_re, hα_im]
      have hI2 : Complex.I * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          -((Real.pi / 2 : ℝ) : ℂ) := by
        calc Complex.I * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
          _ = ((Real.pi / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -((Real.pi / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [mul_assoc (w.im : ℂ), hI2, add_comm]
      have hterm1 : ((w.im : ℂ) * -((Real.pi / 2 : ℝ) : ℂ)) • ξ₀ =
          ((-(Real.pi / 2 * w.im) : ℝ) : ℂ) • ξ₀ := by
        congr 1
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      have hterm2 : (↑w.re * (↑(Real.pi / 2) * Complex.I)) • ξ =
          (((Real.pi / 2 * w.re : ℝ) : ℂ)) • Complex.I • ξ := by
        rw [smul_smul]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      exact congrArg₂ (· + ·) hterm1 hterm2
    have hpow : ∀ n : ℕ, (T ^ n) ξ₀ = Φ (α ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_apply_eq_self]
        dsimp [Φ]; simp
      | succ n ih =>
        rw [pow_succ', pow_succ, mul_comm (α ^ n) α]
        change T ((T ^ n) ξ₀) = Φ (α * α ^ n)
        rw [ih, hT_Φ]
    have hsumm : Summable fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹ : ℚ) • (α ^ n) :=
      NormedSpace.expSeries_summable' α
    have hexp_eq : NormedSpace.exp α = Complex.exp α :=
      (congr_fun Complex.exp_eq_exp_ℂ α).symm
    have hΦ_exp : NormedSpace.exp T ξ₀ = Φ (NormedSpace.exp α) := by
      have h1 : Φ (NormedSpace.exp α) =
          ∑' n : ℕ, Φ (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (α ^ n)) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ), Φ.map_tsum hsumm]
      let evR : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H ξ₀).restrictScalars ℝ
      have h2 : NormedSpace.exp T ξ₀ =
          ∑' n : ℕ, evR (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (T ^ n)) := by
        change evR (NormedSpace.exp T) = _
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ), evR.map_tsum (NormedSpace.expSeries_summable' T)]
      rw [h2, h1]
      congr 1 with n
      have hq_T : (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (T ^ n)) =
          (((Nat.factorial n : ℚ)⁻¹ : ℚ) : ℝ) • (T ^ n) := by
        ext v
        rfl
      have hq_α : (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (α ^ n)) =
          (((Nat.factorial n : ℚ)⁻¹ : ℚ) : ℝ) • (α ^ n) := by
        rw [Rat.smul_def, Complex.real_smul]
        congr 1
      change (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (T ^ n)) ξ₀ =
        Φ (((Nat.factorial n : ℚ)⁻¹ : ℚ) • (α ^ n))
      rw [hq_T, hq_α, smul_apply, map_smul, hpow n]
    have hα_exp : Complex.exp α = Complex.I := by
      dsimp [α]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hΦ_exp, hexp_eq, hα_exp]
    dsimp [Φ]; simp
  exact ⟨a, u, ha_nonneg, le_antisymm ha_norm_le ha_norm_ge, ha_ξ₀, ha_ξ, hu_ξ₀⟩

private lemma norm_sub_sq_le_quarter_of_nonneg_of_norm_eq_one {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A}
    (ha0 : 0 ≤ a) (ha1 : ‖a‖ = 1) : ‖a - a * a‖ ≤ 1 / 4 := by
  let g : ℝ → ℝ := fun t ↦ t - t * t
  have heq : a - a * a = cfcₙ g a := by
    rw [cfcₙ_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t * t) a,
      cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) a]
    have hid : cfcₙ (fun t : ℝ ↦ t) a = a := cfcₙ_id ℝ a
    rw [hid]
  rw [heq]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht' : t ∈ spectrum ℝ (a : A⁺¹) := by
    simpa [Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ a] using ht
  have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg_iff.mpr ha0) ht'
  have ht_le : t ≤ 1 := by
    have hle := IsometricContinuousFunctionalCalculus.norm_spectrum_le (a : A⁺¹) ht'
      (Unitization.isSelfAdjoint_inr.mpr ha0.isSelfAdjoint)
    rwa [Real.norm_of_nonneg ht_nn, Unitization.norm_inr, ha1] at hle
  have hg_nn : 0 ≤ g t := by dsimp [g]; nlinarith
  have hg_le : g t ≤ 1 / 4 := by dsimp [g]; nlinarith [sq_nonneg (t - 1 / 2)]
  rw [Real.norm_of_nonneg hg_nn]; exact hg_le

private lemma bjEquivStrongQuasiStrong_of_isMulCommutative (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hcomm : IsMulCommutative A) :
    BJEquivStrongQuasiStrong A M := by
  let _ : NonUnitalCommCStarAlgebra A := { mul_comm := hcomm.is_comm.comm }
  intro x y
  refine ⟨strongBirkhoffJamesOrthogonal_imp_quasiStrong, fun hq a ↦ ?_⟩
  refine quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames (A := A) ?_
  obtain ⟨ρ, hρ, hρxx, hρxy⟩ := hq
  refine ⟨ρ, hρ, hρxx, ?_⟩
  rw [cstarInner_op_smul_right]
  let φ₁ := CStarAlgebra.unitizationExtend ρ
  have hφ₁_char : φ₁ ∈ WeakDual.characterSpace ℂ A⁺¹ :=
    TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mp
      (CStarAlgebra.unitizationExtend_mem_extremePoints_stateSpace hρ)
  let χ : WeakDual.characterSpace ℂ A⁺¹ := ⟨φ₁, hφ₁_char⟩
  have hmul : ρ (cstarInner A x y * a) = ρ (cstarInner A x y) * ρ a := by
    have h1 : χ (((cstarInner A x y * a : A) : A⁺¹)) =
        χ (cstarInner A x y : A⁺¹) * χ (a : A⁺¹) := by rw [Unitization.inr_mul, map_mul]
    change φ₁ (((cstarInner A x y * a : A) : A⁺¹)) =
      φ₁ (cstarInner A x y : A⁺¹) * φ₁ (a : A⁺¹) at h1
    dsimp [φ₁] at h1
    simpa using h1
  rw [hmul, hρxy, zero_mul]

end Helpers

/-! ### Theorem 3.1: Equivalence of Strong and Quasi-Strong Birkhoff–James Orthogonality -/

section Theorem3_1

private lemma exists_unit_pureState_not_multiplicative (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hfull : IsFullCStarModule A M) (hnc : ¬ IsMulCommutative A) :
    ∃ (x₀ : M) (ρ : WeakDual ℂ A),
      ‖x₀‖ = 1 ∧ ρ ∈ extremePoints ℝ (TauCeti.stateSpace A) ∧
      ρ (cstarInner A x₀ x₀) = 1 ∧
      ¬ (∀ a b : A, ρ (a * b) = ρ a * ρ b) := by
  let S_mult : Set (WeakDual ℂ A) :=
    {ρ ∈ extremePoints ℝ (TauCeti.stateSpace A) | ∀ a b : A, ρ (a * b) = ρ a * ρ b}
  by_cases hS : S_mult = ∅
  · have hM_nt : Nontrivial M := by
      by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv
      have hsp : Submodule.span ℂ (Set.range fun p : M × M ↦ cstarInner A p.1 p.2) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
        dsimp only; rw [Subsingleton.elim p₁ 0, cstarInner_zero_left]
      rw [isFullCStarModule_def] at hfull
      exact bot_ne_top ((Submodule.eq_bot_iff (⊤ : Submodule ℂ A)).mpr fun x _ ↦ by
        have hx_top : x ∈ (⊤ : Submodule ℂ A) := trivial
        rw [← hfull, hsp] at hx_top
        change x ∈ closure ({0} : Set A) at hx_top
        rw [isClosed_singleton.closure_eq] at hx_top
        exact hx_top).symm
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    let x₀ : M := ‖m‖⁻¹ • m
    have hx₀_norm : ‖x₀‖ = 1 := by
      dsimp [x₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
    have : Nontrivial A⁺¹ := ⟨(1 : A⁺¹), 0, one_ne_zero⟩
    obtain ⟨φ₁, hφ₁, hφ₁_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm
      (Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A x₀))
    rw [Unitization.norm_inr, norm_cstarInner_self A x₀, hx₀_norm, one_pow,
      Complex.ofReal_one] at hφ₁_val
    have hu_norm : ‖cstarInner A x₀ x₀‖ = 1 := by
      rw [norm_cstarInner_self A x₀, hx₀_norm, one_pow]
    let ρ := TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
    refine ⟨x₀, ρ, hx₀_norm, pullback_unitization_pure hφ₁ hu_norm hφ₁_val, ?_, ?_⟩
    · rw [TauCeti.pullbackFunctional_apply]; exact hφ₁_val
    · intro hmult
      have hmem : ρ ∈ S_mult := ⟨pullback_unitization_pure hφ₁ hu_norm hφ₁_val, hmult⟩
      rw [hS] at hmem; exact Set.notMem_empty ρ hmem
  · obtain ⟨a, ha0, ha_ann⟩ : ∃ a : A, a ≠ 0 ∧ ∀ ρ ∈ S_mult, ρ a = 0 := by
      by_contra! hall; apply hnc; refine ⟨⟨fun b c ↦ ?_⟩⟩
      rw [← sub_eq_zero]; by_contra hbc
      obtain ⟨ρ, hρS, hρ_ne⟩ := hall (b * c - c * b) hbc; apply hρ_ne
      change (WeakDual.toStrongDual ρ) (b * c - c * b) = 0
      rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        hρS.2 b c, hρS.2 c b, mul_comm, sub_self]
    obtain ⟨m, hm⟩ := exists_op_smul_ne_zero_of_isFull hfull ha0
    let x₀ : M := ‖op a • m‖⁻¹ • (op a • m)
    have hx₀_norm : ‖x₀‖ = 1 := by
      dsimp [x₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
    have : Nontrivial A⁺¹ := ⟨(1 : A⁺¹), 0, one_ne_zero⟩
    obtain ⟨φ₁, hφ₁, hφ₁_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm
      (Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A x₀))
    rw [Unitization.norm_inr, norm_cstarInner_self A x₀, hx₀_norm, one_pow,
      Complex.ofReal_one] at hφ₁_val
    have hu_norm : ‖cstarInner A x₀ x₀‖ = 1 := by
      rw [norm_cstarInner_self A x₀, hx₀_norm, one_pow]
    let ρ := TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
    have hρ_xx : ρ (cstarInner A x₀ x₀) = 1 := by
      rw [TauCeti.pullbackFunctional_apply]; exact hφ₁_val
    refine ⟨x₀, ρ, hx₀_norm, pullback_unitization_pure hφ₁ hu_norm hφ₁_val, hρ_xx, fun hmult ↦ ?_⟩
    have hρS : ρ ∈ S_mult := ⟨pullback_unitization_pure hφ₁ hu_norm hφ₁_val, hmult⟩
    have h1 : ρ (cstarInner A x₀ x₀) = 0 := by
      have hstep1 : cstarInner A x₀ x₀ =
          ((‖op a • m‖⁻¹ : ℝ) : ℂ) • cstarInner A x₀ (op a • m) := by
        conv_lhs => rhs; dsimp [x₀]
        rw [← algebraMap_smul ℂ (‖op a • m‖⁻¹), cstarInner_smul_right]; rfl
      rw [hstep1, cstarInner_op_smul_right]
      change (WeakDual.toStrongDual ρ) _ = 0
      rw [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, hρS.2 _ a, ha_ann ρ hρS,
        mul_zero, mul_zero]
    exact one_ne_zero (hρ_xx.symm.trans h1)

private lemma starAlgHom_inr_mul_unitary_apply {A H : Type*}
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π₁ : A⁺¹ →⋆ₐ[ℂ] (H →L[ℂ] H))
    {a b : A} {u : unitary A⁺¹} (hb : (b : A⁺¹) = (a : A⁺¹) * (u : A⁺¹))
    (ξ₀ : H) :
    π₁ (b : A⁺¹) ξ₀ = π₁ (a : A⁺¹) (π₁ (u : A⁺¹) ξ₀) := by
  rw [hb, map_mul π₁, mul_apply_eq_comp]

private lemma inner_starAlgHom_mul_eq_zero {A H : Type*}
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π₁ : A⁺¹ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hπ : ∀ z : A, π z = π₁ (z : A⁺¹))
    {a p₀ b : A} {u : unitary A⁺¹} {ξ₀ ξ : H}
    (ha_sa : IsSelfAdjoint (π a)) (ha_ξ₀ : π a ξ₀ = ξ₀) (ha_ξ : π a ξ = ξ)
    (hu_ξ₀ : π₁ (u : A⁺¹) ξ₀ = Complex.I • ξ)
    (hb_inr : (b : A⁺¹) = (a : A⁺¹) * (u : A⁺¹))
    (hπp₀_orth : ⟪ξ₀, π p₀ ξ⟫_ℂ = 0) :
    ⟪ξ₀, π (a * p₀ * b) ξ₀⟫_ℂ = 0 := by
  rw [map_mul π, map_mul π, mul_apply_eq_comp, mul_apply_eq_comp]
  have hb_apply : π b ξ₀ = π a (π₁ (u : A⁺¹) ξ₀) := by
    rw [hπ b, hπ a]
    exact starAlgHom_inr_mul_unitary_apply π₁ hb_inr ξ₀
  rw [hb_apply]
  have h1 : ⟪ξ₀, π a (π p₀ ξ)⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ha_sa.star_eq, ha_ξ₀]
    exact hπp₀_orth
  calc ⟪ξ₀, π a (π p₀ (π a (π₁ (u : A⁺¹) ξ₀)))⟫_ℂ
    _ = ⟪ξ₀, π a (π p₀ (π a (Complex.I • ξ)))⟫_ℂ :=
        congrArg (inner ℂ ξ₀) (congrArg (π a) (congrArg (π p₀) (congrArg (π a) hu_ξ₀)))
    _ = ⟪ξ₀, π a (π p₀ (Complex.I • ξ))⟫_ℂ := by
        refine congrArg (inner ℂ ξ₀) (congrArg (π a) (congrArg (π p₀) ?_))
        rw [map_smul, ha_ξ]
    _ = ⟪ξ₀, π a (Complex.I • π p₀ ξ)⟫_ℂ :=
        congrArg (inner ℂ ξ₀) (congrArg (π a) (map_smul (π p₀) Complex.I ξ))
    _ = ⟪ξ₀, Complex.I • π a (π p₀ ξ)⟫_ℂ :=
        congrArg (inner ℂ ξ₀) (map_smul (π a) Complex.I (π p₀ ξ))
    _ = Complex.I * ⟪ξ₀, π a (π p₀ ξ)⟫_ℂ :=
        inner_smul_right ξ₀ (π a (π p₀ ξ)) Complex.I
    _ = 0 := by rw [h1, mul_zero]

private lemma inner_starAlgHom_mul_self_eq_one {A H : Type*}
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {a p₀ : A} {ξ₀ : H}
    (h11 : ⟪ξ₀, ξ₀⟫_ℂ = 1) (ha_ξ₀ : π a ξ₀ = ξ₀) (hp₀_ξ₀ : π p₀ ξ₀ = ξ₀) :
    ⟪ξ₀, π (a * p₀ * a) ξ₀⟫_ℂ = 1 := by
  rw [map_mul π, map_mul π, mul_apply_eq_comp, mul_apply_eq_comp]
  calc ⟪ξ₀, π a (π p₀ (π a ξ₀))⟫_ℂ
    _ = ⟪ξ₀, π a (π p₀ ξ₀)⟫_ℂ :=
        congrArg (inner ℂ ξ₀) (congrArg (π a) (congrArg (π p₀) ha_ξ₀))
    _ = ⟪ξ₀, π a ξ₀⟫_ℂ :=
        congrArg (inner ℂ ξ₀) (congrArg (π a) hp₀_ξ₀)
    _ = ⟪ξ₀, ξ₀⟫_ℂ :=
        congrArg (inner ℂ ξ₀) ha_ξ₀
    _ = 1 := h11

private lemma starAlgHom_apply_eq_self_of_inner_eq_one {A H : Type*}
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {p₀ : A} {ξ₀ : H}
    (hp₀_norm : ‖p₀‖ = 1) (hξ₀_norm : ‖ξ₀‖ = 1) (h1 : ⟪ξ₀, π p₀ ξ₀⟫_ℂ = 1) :
    π p₀ ξ₀ = ξ₀ := by
  have hnorm_le : ‖π p₀ ξ₀‖ ≤ 1 := by
    calc ‖π p₀ ξ₀‖ ≤ ‖π p₀‖ * ‖ξ₀‖ := (π p₀).le_opNorm ξ₀
      _ ≤ ‖p₀‖ * ‖ξ₀‖ := mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π p₀)
          (norm_nonneg ξ₀)
      _ = 1 := by rw [hp₀_norm, hξ₀_norm, mul_one]
  have hsq : ‖π p₀ ξ₀ - ξ₀‖ ^ 2 ≤ 0 := by
    have hre : RCLike.re ⟪π p₀ ξ₀, ξ₀⟫_ℂ = 1 := by
      rw [← inner_conj_symm, h1, map_one, RCLike.one_re]
    have hnorm_sq : ‖π p₀ ξ₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (π p₀ ξ₀)]
    rw [@norm_sub_sq ℂ _ _ _ _ (π p₀ ξ₀) ξ₀, hre, hξ₀_norm]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private lemma cstarModule_op_sub_smul {A M : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] (a b : A) (x : M) :
    op (a - b) • x = op a • x - op b • x := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← norm_cstarInner_self A]
  simp only [cstarInner_sub_left, cstarInner_sub_right, cstarInner_op_smul_left,
    cstarInner_op_smul_right, star_sub, sub_mul, mul_sub, sub_self, norm_zero]

private lemma unitization_snd_mul_unitary_mul {A : Type*}
    [NonUnitalCStarAlgebra A]
    (a : A) (u : unitary A⁺¹) :
    ((a : A⁺¹) * (u : A⁺¹)).snd * (star (u : A⁺¹) * (a : A⁺¹)).snd = a * a := by
  have hb_inr : (((a : A⁺¹) * (u : A⁺¹)).snd : A⁺¹) = (a : A⁺¹) * (u : A⁺¹) :=
    Unitization.ext (by simp [Unitization.fst_mul]) rfl
  have hd_inr : ((star (u : A⁺¹) * (a : A⁺¹)).snd : A⁺¹) = star (u : A⁺¹) * (a : A⁺¹) :=
    Unitization.ext (by simp [Unitization.fst_mul]) rfl
  apply Unitization.inr_injective (R := ℂ)
  rw [Unitization.inr_mul, Unitization.inr_mul, hb_inr, hd_inr,
    mul_assoc (a : A⁺¹), ← mul_assoc (u : A⁺¹), ← Unitary.coe_star,
    Unitary.coe_mul_star_self u, one_mul]

/-- **Theorem 3.1 (`\label{SQC}`)**: In a full right Hilbert `A`-module `M` over a nontrivial
complex $C^*$-algebra `A`, strong Birkhoff–James orthogonality and quasi-strong Birkhoff–James
orthogonality are equivalent if and only if `A` is commutative. -/
theorem bjEquivStrongQuasiStrong_iff_isMulCommutative (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hfull : IsFullCStarModule A M) :
    BJEquivStrongQuasiStrong A M ↔ IsMulCommutative A := by
  refine ⟨fun heq ↦ ?_, bjEquivStrongQuasiStrong_of_isMulCommutative A M⟩
  by_contra hnc
  obtain ⟨x₀, ρ, hx₀_norm, hρ, hρ_xx, hρ_not_mult⟩ :=
    exists_unit_pureState_not_multiplicative A M hfull hnc
  set ω := CStarAlgebra.unitizationGNS hρ.1
  set ξ₀ := ω.gnsVector
  set π₁ := ω.gnsStarAlgHom
  let π := π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hω1 : ω 1 = 1 := by simp [ω]
  have hξ₀_norm : ‖ξ₀‖ = 1 := ω.norm_gnsVector hω1
  have h11 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀_norm]; norm_num
  have hρ_inner (z : A) : ρ z = ⟪ξ₀, π z ξ₀⟫_ℂ := by
    have h1 : ω (z : A⁺¹) = ρ z := CStarAlgebra.unitizationExtend_inr ρ z
    rw [← h1, ← PositiveLinearMap.inner_gnsVector_coe, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector]
    rfl
  have hex_orth : ∃ ξ : ω.GNS, ‖ξ‖ = 1 ∧ ⟪ξ₀, ξ⟫_ℂ = 0 := by
    have hnot_span : ¬ ∀ v : ω.GNS, ∃ c : ℂ, v = c • ξ₀ := by
      intro hall; apply hρ_not_mult; intro b c
      obtain ⟨cb, hcb⟩ := hall (π b ξ₀)
      have hcb_val : ρ b = cb := by rw [hρ_inner, hcb, inner_smul_right, h11, mul_one]
      obtain ⟨cc, hcc⟩ := hall (π c ξ₀)
      have hcc_val : ρ c = cc := by rw [hρ_inner, hcc, inner_smul_right, h11, mul_one]
      rw [hρ_inner (b * c), map_mul π]
      change ⟪ξ₀, π b (π c ξ₀)⟫_ℂ = _
      rw [hcc, ← hcc_val, map_smul, hcb, ← hcb_val, smul_smul, inner_smul_right, h11,
        mul_one, mul_comm]
    push Not at hnot_span; obtain ⟨v, hv⟩ := hnot_span
    let w : ω.GNS := v - ⟪ξ₀, v⟫_ℂ • ξ₀
    have hw_ne : w ≠ 0 := fun h0 ↦ hv ⟪ξ₀, v⟫_ℂ (sub_eq_zero.mp h0)
    have hw_orth : ⟪ξ₀, w⟫_ℂ = 0 := by
      dsimp [w]; rw [inner_sub_right, inner_smul_right, h11, mul_one, sub_self]
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    · rw [← algebraMap_smul ℂ (‖w‖⁻¹), inner_smul_right, hw_orth, mul_zero]
  obtain ⟨ξ, hξ_norm, horth⟩ := hex_orth
  let p₀ : A := cstarInner A x₀ x₀
  have hp₀_nn : 0 ≤ p₀ := cstarInner_self_nonneg A x₀
  have hp₀_norm : ‖p₀‖ = 1 := by dsimp [p₀]; rw [norm_cstarInner_self A x₀, hx₀_norm, one_pow]
  have hπp₀_ξ₀ : π p₀ ξ₀ = ξ₀ :=
    starAlgHom_apply_eq_self_of_inner_eq_one π hp₀_norm hξ₀_norm ((hρ_inner p₀).symm.trans hρ_xx)
  have hπp₀_orth : ⟪ξ₀, π p₀ ξ⟫_ℂ = 0 := by
    have hπp₀_sa : IsSelfAdjoint (π p₀) := by
      rw [IsSelfAdjoint, ← map_star π p₀, hp₀_nn.isSelfAdjoint.star_eq]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hπp₀_sa.star_eq, hπp₀_ξ₀, horth]
  obtain ⟨a, u, ha_nn, ha_norm, ha_ξ₀, ha_ξ, hu_ξ₀⟩ :=
    exists_pos_norm_one_and_unitary_of_isIrreducible π₁
      (CStarAlgebra.isIrreducible_gnsStarAlgHom_comp_inr hρ) hξ₀_norm hξ_norm horth
  let b : A := ((a : A⁺¹) * (u : A⁺¹)).snd
  have hb_inr : (b : A⁺¹) = (a : A⁺¹) * (u : A⁺¹) :=
    Unitization.ext (by simp [b, Unitization.fst_mul]) (by simp [b])
  let y₁ : M := op a • x₀
  let y₂ : M := op b • x₀
  have hy₁_inner : cstarInner A y₁ y₁ = a * p₀ * a := by
    dsimp [y₁, p₀]
    rw [cstarInner_op_smul_left, cstarInner_op_smul_right, ha_nn.isSelfAdjoint.star_eq, mul_assoc]
  have ha_ξ₀_π : π a ξ₀ = ξ₀ := ha_ξ₀
  have ha_ξ_π : π a ξ = ξ := ha_ξ
  have hρ_y₁ : ρ (cstarInner A y₁ y₁) = 1 := by
    rw [hy₁_inner, hρ_inner]
    exact inner_starAlgHom_mul_self_eq_one π h11 ha_ξ₀_π hπp₀_ξ₀
  have hy₁_norm : ‖y₁‖ = 1 := by
    have hsq : ‖y₁‖ ^ 2 = 1 := by
      refine le_antisymm ?_ ?_
      · rw [← norm_cstarInner_self A y₁, hy₁_inner]
        calc ‖a * p₀ * a‖ ≤ ‖a‖ * ‖p₀‖ * ‖a‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ = 1 := by rw [ha_norm, hp₀_norm]; norm_num
      · calc (1 : ℝ) = ‖ρ (cstarInner A y₁ y₁)‖ := by rw [hρ_y₁, norm_one]
          _ ≤ ‖WeakDual.toStrongDual ρ‖ * ‖cstarInner A y₁ y₁‖ :=
              (WeakDual.toStrongDual ρ).le_opNorm _
          _ = ‖y₁‖ ^ 2 := by
              rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hρ.1, one_mul,
                norm_cstarInner_self A y₁]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg y₁])
  have hq_orth : QuasiStrongBirkhoffJamesOrthogonal A y₁ y₂ := by
    refine ⟨ρ, hρ, by rw [hρ_y₁, hy₁_norm, one_pow, Complex.ofReal_one], ?_⟩
    have hinner12 : cstarInner A y₁ y₂ = a * p₀ * b := by
      dsimp [y₁, y₂, p₀]
      rw [cstarInner_op_smul_left, cstarInner_op_smul_right, ha_nn.isSelfAdjoint.star_eq, mul_assoc]
    rw [hinner12, hρ_inner]
    have hπa_sa : IsSelfAdjoint (π a) := by
      rw [IsSelfAdjoint, ← map_star π a, ha_nn.isSelfAdjoint.star_eq]
    exact inner_starAlgHom_mul_eq_zero π π₁ (fun _ ↦ rfl) hπa_sa
      ha_ξ₀_π ha_ξ_π hu_ξ₀ hb_inr hπp₀_orth
  have hs_orth : StrongBirkhoffJamesOrthogonal A y₁ y₂ := (heq y₁ y₂).mpr hq_orth
  let d : A := (star (u : A⁺¹) * (a : A⁺¹)).snd
  have hbd : b * d = a * a := unitization_snd_mul_unitary_mul a u
  have hbj := hs_orth d (-1 : ℂ)
  have hdiff_eq : y₁ + (-1 : ℂ) • (op d • y₂) = op (a - a * a) • x₀ := by
    dsimp [y₁, y₂]
    rw [neg_one_smul, cstarModule_op_smul_op_smul b d x₀, hbd, ← sub_eq_add_neg]
    exact (cstarModule_op_sub_smul a (a * a) x₀).symm
  rw [hdiff_eq, hy₁_norm] at hbj
  have hinner_diff : cstarInner A (op (a - a * a) • x₀) (op (a - a * a) • x₀) =
      star (a - a * a) * (p₀ * (a - a * a)) := by
    rw [cstarInner_op_smul_left, cstarInner_op_smul_right]
  have hdiff_le : ‖op (a - a * a) • x₀‖ ≤ 1 / 4 := by
    have hsq : ‖op (a - a * a) • x₀‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← norm_cstarInner_self A (op (a - a * a) • x₀), hinner_diff]
      calc ‖star (a - a * a) * (p₀ * (a - a * a))‖
        _ ≤ ‖star (a - a * a)‖ * (‖p₀‖ * ‖a - a * a‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖a - a * a‖ ^ 2 := by rw [norm_star, hp₀_norm, one_mul, sq]
        _ ≤ (1 / 4 : ℝ) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              exact norm_sub_sq_le_quarter_of_nonneg_of_norm_eq_one ha_nn ha_norm)
    have hle_abs : |‖op (a - a * a) • x₀‖| ≤ |1 / 4| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hle_abs
  exact not_le_of_gt (by norm_num : (1 / 4 : ℝ) < 1) (hbj.trans hdiff_le)

end Theorem3_1

end Papers.arxiv_2511_15086
