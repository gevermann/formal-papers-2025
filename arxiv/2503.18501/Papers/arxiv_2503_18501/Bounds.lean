module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "On complex eigenvalues of a
   real nonsymmetric matrix", arXiv:2503.18501, https://arxiv.org/abs/2503.18501. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.Multiplicity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenvalue Bounds and Inertia Constraints for Real Symmetric Factorizations

This module formalizes Section 1 (*Eigenvalues, Inertia and Bounds*) of Andy Wathen,
"On complex eigenvalues of a real nonsymmetric matrix" (`arXiv:2503.18501`), establishing spectral
bounds on the inertia of real symmetric factors `T` and `W` in an invertible factorization
`B = T * W` over `ℝ`.

## Main declarations

- `homotopyPencil`, `homotopyPencil_apply`, `homotopyPencil_zero`, `homotopyPencil_one`,
  `isSymm_homotopyPencil`, `continuous_homotopyPencil`: the real symmetric matrix pencil
  `θ ↦ θ • W + (1 - θ) • T⁻¹` interpolating between `T⁻¹` and `W`.
- `eigenspace_homotopyPencil_eq`, `inertia_inv_eq_self`: spectral correspondence between
  singular parameters `θ ≠ 0` of `homotopyPencil T W θ` and real eigenvalues `(θ - 1) / θ` of
  `B = T * W`, together with inertia preservation under matrix inversion.
- `exists_neg_eigenvalue_of_inertia_ne`: existence of a negative real eigenvalue of `B = T * W`
  when `T.inertia ≠ W.inertia`.
- `natAbs_sub_eq_of_inertia`, `neg_eigenvalues_geom_le`, `neg_eigenvalues_alg_le`: lower bounds
  `|p - p'|` on the geometric and algebraic multiplicities of negative real eigenvalues of `B`.
- `natAbs_sub_cross_eq_of_inertia`, `pos_eigenvalues_geom_le`, `pos_eigenvalues_alg_le`: lower
  bounds `|n - p'|` on the geometric and algebraic multiplicities of positive real eigenvalues of
  `B`, derived by applying the negative-eigenvalue bounds to `-B = (-T) * W`.
- `inertia_pos_bounds_of_nonreal_eigenvalues`, `nonreal_eigenvalues_eq_two_mul_conjugate_pairs`:
  bounds `(1 / 2 : ℝ) * m - (1 / 2 : ℝ) * s ≤ p ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * s` when `B` has
  `m - s` non-real complex eigenvalues (forming `(m - s) / 2` conjugate pairs).
- `inertia_right_factor_pos_bounds_of_nonreal_eigenvalues`: the corresponding inertia bounds for
  the right symmetric factor `W` via `Bᵀ = W * T`.
- `inertia_eq_half_dim_of_all_nonreal_eigenvalues`: when all `m` complex eigenvalues of `B` are
  non-real, `m` is even and both `T` and `W` have balanced inertia `(m / 2, m / 2, 0)`.
- `inertia_bounds_all_real_and_tightness_witness`: tightness of the `s = m` bounds `0 ≤ p ≤ m`
  witnessed by `1 = A * A⁻¹` for any invertible real symmetric matrix `A`.

## Source correspondence

- Andy Wathen, "On complex eigenvalues of a real nonsymmetric matrix", `arXiv:2503.18501`,
  Section 1 (`complexeigs.tex`, lines 155–346).
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (inertia)
end Matrix

namespace Papers.arxiv_2503_18501

open Matrix Polynomial

/-! ### 1. Pencil and Spectral Preliminaries -/

/-- The real symmetric homotopy pencil `θ ↦ θ • W + (1 - θ) • T⁻¹` interpolating between `T⁻¹`
at `θ = 0` and `W` at `θ = 1`. -/
noncomputable def homotopyPencil {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  θ • W + (1 - θ) • T⁻¹

/-- Entrywise evaluation of `homotopyPencil T W θ`. -/
@[simp]
theorem homotopyPencil_apply {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) (i j : Fin m) :
    homotopyPencil T W θ i j = θ * W i j + (1 - θ) * T⁻¹ i j := by
  simp [homotopyPencil]

/-- Evaluating `homotopyPencil T W` at `θ = 0` yields `T⁻¹`. -/
@[simp]
theorem homotopyPencil_zero {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) :
    homotopyPencil T W 0 = T⁻¹ := by
  simp [homotopyPencil]

/-- Evaluating `homotopyPencil T W` at `θ = 1` yields `W`. -/
@[simp]
theorem homotopyPencil_one {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) :
    homotopyPencil T W 1 = W := by
  simp [homotopyPencil]

/-- Every matrix along `homotopyPencil T W θ` is real symmetric when `T` and `W` are real
symmetric. -/
@[simp]
theorem isSymm_homotopyPencil {m : ℕ} {T W : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsSymm) (hW : W.IsSymm) (θ : ℝ) :
    (homotopyPencil T W θ).IsSymm :=
  (hW.smul θ).add (hT.inv.smul (1 - θ))

/-- The homotopy pencil `θ ↦ homotopyPencil T W θ` is continuous on `ℝ`. -/
@[simp]
theorem continuous_homotopyPencil {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (homotopyPencil T W) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [homotopyPencil_apply]
  exact (continuous_id.mul continuous_const).add
    ((continuous_const.sub continuous_id).mul continuous_const)

/-- For `B = T * W` with `T` invertible and `θ ≠ 0`, the kernel of `homotopyPencil T W θ` equals
the `(θ - 1) / θ`-eigenspace of `B`, and singularity of `homotopyPencil T W θ` is equivalent to
`(θ - 1) / θ` being a real eigenvalue of `B`. -/
theorem eigenspace_homotopyPencil_eq {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hBTW : B = T * W) (hT : IsUnit T) {θ : ℝ} (hθ : θ ≠ 0) :
    LinearMap.ker (homotopyPencil T W θ).mulVecLin =
      Module.End.eigenspace B.mulVecLin ((θ - 1) / θ) ∧
    (¬ IsUnit (homotopyPencil T W θ) ↔
      Module.End.HasEigenvalue B.mulVecLin ((θ - 1) / θ)) := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hker : LinearMap.ker (homotopyPencil T W θ).mulVecLin =
      Module.End.eigenspace B.mulVecLin ((θ - 1) / θ) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Module.End.mem_eigenspace_iff,
      Matrix.mulVecLin_apply]
    constructor
    · intro hx
      have hmul : T *ᵥ (homotopyPencil T W θ *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
      rw [homotopyPencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec x T W, ← hBTW, Matrix.mulVec_mulVec x T T⁻¹,
        Matrix.mul_nonsing_inv T hTdet, Matrix.one_mulVec] at hmul
      ext i
      have hi := congr_fun hmul i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp [hθ]
      linarith
    · intro hx
      have hW : W *ᵥ x = ((θ - 1) / θ) • (T⁻¹ *ᵥ x) := by
        calc W *ᵥ x
            = (T⁻¹ * T) *ᵥ (W *ᵥ x) := by
                rw [Matrix.nonsing_inv_mul T hTdet, Matrix.one_mulVec]
          _ = T⁻¹ *ᵥ (T *ᵥ (W *ᵥ x)) := (Matrix.mulVec_mulVec (W *ᵥ x) T⁻¹ T).symm
          _ = T⁻¹ *ᵥ ((T * W) *ᵥ x) := by rw [Matrix.mulVec_mulVec x T W]
          _ = T⁻¹ *ᵥ (B *ᵥ x) := by rw [← hBTW]
          _ = ((θ - 1) / θ) • (T⁻¹ *ᵥ x) := by rw [hx, Matrix.mulVec_smul]
      rw [homotopyPencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hW, smul_smul]
      have hcoeff : θ * ((θ - 1) / θ) + (1 - θ) = 0 := by
        field_simp [hθ]
        ring
      rw [← add_smul, hcoeff, zero_smul]
  refine ⟨hker, ?_⟩
  rw [Module.End.hasEigenvalue_iff, ← hker, ne_eq, LinearMap.ker_eq_bot]
  change ¬ IsUnit (homotopyPencil T W θ) ↔ ¬ Function.Injective (homotopyPencil T W θ).mulVec
  rw [Matrix.mulVec_injective_iff_isUnit]

/-- Inverting an invertible real symmetric matrix preserves its inertia triple. -/
theorem inertia_inv_eq_self {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsSymm) (hTu : IsUnit T) :
    T⁻¹.inertia = T.inertia :=
  PaperLib.Matrix.inertia_inv_of_isSymm hT ((Matrix.isUnit_iff_isUnit_det T).mp hTu)

/-- For `B = T * W` with `T` invertible and any scalar `lam : ℝ`, `lam` is a real eigenvalue of
`B` if and only if `B - lam • 1` is singular, equivalently `T * W - lam • 1` is singular,
equivalently `W - lam • T⁻¹` is singular. -/
theorem hasEigenvalue_iff_not_isUnit_sub {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hBTW : B = T * W) (hT : IsUnit T) (lam : ℝ) :
    (Module.End.HasEigenvalue B.mulVecLin lam ↔ ¬ IsUnit (B - lam • 1)) ∧
    (¬ IsUnit (B - lam • 1) ↔ ¬ IsUnit (T * W - lam • 1)) ∧
    (¬ IsUnit (T * W - lam • 1) ↔ ¬ IsUnit (W - lam • T⁻¹)) := by
  have hker : Module.End.eigenspace B.mulVecLin lam =
      LinearMap.ker (B - lam • 1).mulVecLin := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  have heig : Module.End.HasEigenvalue B.mulVecLin lam ↔ ¬ IsUnit (B - lam • 1) := by
    rw [Module.End.hasEigenvalue_iff, hker, ne_eq, LinearMap.ker_eq_bot]
    change ¬ Function.Injective (B - lam • 1).mulVec ↔ ¬ IsUnit (B - lam • 1)
    rw [Matrix.mulVec_injective_iff_isUnit]
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hfac : T * W - lam • 1 = T * (W - lam • T⁻¹) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_nonsing_inv T hTdet]
  have hunit_iff : IsUnit (T * W - lam • 1) ↔ IsUnit (W - lam • T⁻¹) := by
    rw [hfac]
    constructor
    · intro h
      have h' := (Matrix.isUnit_iff_isUnit_det T⁻¹).mpr (by
        rw [Matrix.det_nonsing_inv]
        exact hTdet.ringInverse)
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hTdet] using h'.mul h
    · exact hT.mul
  exact ⟨heig, by rw [hBTW], not_congr hunit_iff⟩

private lemma isUnit_factors_of_isUnit_mul {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) :
    IsUnit T ∧ IsUnit W := by
  have hne : T.det * W.det ≠ 0 := by
    rw [← Matrix.det_mul, ← hBTW]
    exact ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  obtain ⟨hT, hW⟩ := mul_ne_zero_iff.mp hne
  exact ⟨(Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit,
    (Matrix.isUnit_iff_isUnit_det W).mpr hW.isUnit⟩

/-! ### 2. Negative-Eigenvalue Existence and Multiplicity Bounds -/

/-- If `B = T * W` is invertible with `T` and `W` real symmetric of distinct inertia, then `B`
has at least one strictly negative real eigenvalue. -/
theorem exists_neg_eigenvalue_of_inertia_ne {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hne : T.inertia ≠ W.inertia) :
    ∃ lam : ℝ, lam < 0 ∧ Module.End.HasEigenvalue B.mulVecLin lam := by
  obtain ⟨hTu, hWu⟩ := isUnit_factors_of_isUnit_mul hB hBTW
  let V : ℝ → Matrix (Fin m) (Fin m) ℝ := homotopyPencil T W
  have hV0 : IsUnit (V 0) := by simp [V, hTu]
  have hV1 : IsUnit (V 1) := by simp [V, hWu]
  have hVne : (V 0).inertia ≠ (V 1).inertia := by
    simpa [V, inertia_inv_eq_self hT hTu] using hne
  obtain ⟨θ, hθ_ioo, hnot_unit⟩ := PaperLib.Matrix.IsSymm.exists_not_isUnit_of_inertia_ne
    (continuous_homotopyPencil T W) (fun θ _ ↦ isSymm_homotopyPencil hT hW θ) hV0 hV1 hVne
  exact ⟨(θ - 1) / θ, div_neg_of_neg_of_pos (sub_neg.mpr hθ_ioo.2) hθ_ioo.1,
    (eigenspace_homotopyPencil_eq hBTW hTu hθ_ioo.1.ne').2.mp hnot_unit⟩

/-- For invertible real symmetric factors `T` and `W` with `B = T * W`, `T.inertia = (p, n, 0)`,
and `W.inertia = (p', n', 0)`, the inertia discrepancies satisfy `|p - p'| = |n - n'|`. -/
theorem natAbs_sub_eq_of_inertia {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    Int.natAbs ((p : ℤ) - p') = Int.natAbs ((n : ℤ) - n') := by
  obtain ⟨hTu, hWu⟩ := isUnit_factors_of_isUnit_mul hB hBTW
  obtain ⟨hTi', hsumT⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hT hTu
  obtain ⟨hWi', hsumW⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hW hWu
  rw [hTi, Prod.mk.injEq, Prod.mk.injEq] at hTi'
  rw [hWi, Prod.mk.injEq, Prod.mk.injEq] at hWi'
  rw [Fintype.card_fin] at hsumT hsumW
  have hsub : (p : ℤ) - p' = -((n : ℤ) - n') := by omega
  rw [hsub, Int.natAbs_neg]

/-- The sum of geometric multiplicities of negative real eigenvalues of `B = T * W` is at least
`|p - p'|`. -/
theorem neg_eigenvalues_geom_le {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    ∃ S : Finset ℝ,
      (∀ lam ∈ S, lam < 0 ∧ Module.End.HasEigenvalue B.mulVecLin lam) ∧
      Int.natAbs ((p : ℤ) - p') ≤
        ∑ lam ∈ S, Module.finrank ℝ (Module.End.eigenspace B.mulVecLin lam) := by
  obtain ⟨hTu, hWu⟩ := isUnit_factors_of_isUnit_mul hB hBTW
  let V : ℝ → Matrix (Fin m) (Fin m) ℝ := homotopyPencil T W
  have hV0 : IsUnit (V 0) := by simp [V, hTu]
  have hV1 : IsUnit (V 1) := by simp [V, hWu]
  obtain ⟨S₀, hS₀_sub, hS₀_not_unit, hS₀_sum⟩ :=
    PaperLib.Matrix.IsSymm.exists_finset_zero_crossing_sum_finrank_ker
      (continuous_homotopyPencil T W) (fun θ _ ↦ isSymm_homotopyPencil hT hW θ) hV0 hV1
  have hp0 : _root_.sigPos (V 0).toQuadraticForm' = p := by
    have hin : (V 0).inertia = (p, n, 0) := by
      dsimp only [V]
      rw [homotopyPencil_zero, inertia_inv_eq_self hT hTu, hTi]
    have hdef : (V 0).inertia.1 = _root_.sigPos (V 0).toQuadraticForm' := by
      rw [PaperLib.Matrix.inertia_def]
    rw [← hdef, hin]
  have hp1 : _root_.sigPos (V 1).toQuadraticForm' = p' := by
    have hin : (V 1).inertia = (p', n', 0) := by
      dsimp only [V]
      rw [homotopyPencil_one, hWi]
    have hdef : (V 1).inertia.1 = _root_.sigPos (V 1).toQuadraticForm' := by
      rw [PaperLib.Matrix.inertia_def]
    rw [← hdef, hin]
  rw [hp0, hp1] at hS₀_sum
  let f : ℝ → ℝ := fun θ ↦ (θ - 1) / θ
  refine ⟨S₀.image f, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨θ, hθS₀, rfl⟩ := Finset.mem_image.mp hlam
    obtain ⟨hθ_pos, hθ_lt⟩ := hS₀_sub hθS₀
    refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr hθ_lt) hθ_pos, ?_⟩
    exact (eigenspace_homotopyPencil_eq hBTW hTu hθ_pos.ne').2.mp (hS₀_not_unit θ hθS₀)
  · have hinj : Set.InjOn f (S₀ : Set ℝ) := by
      intro θ₁ hθ₁ θ₂ hθ₂ hfeq
      have h₁ : θ₁ ≠ 0 := (hS₀_sub hθ₁).1.ne'
      have h₂ : θ₂ ≠ 0 := (hS₀_sub hθ₂).1.ne'
      dsimp only [f] at hfeq
      rw [div_eq_div_iff h₁ h₂] at hfeq
      linarith
    rw [Finset.sum_image hinj]
    refine hS₀_sum.trans_eq (Finset.sum_congr rfl fun θ hθS₀ ↦ ?_)
    have hθ_ne : θ ≠ 0 := (hS₀_sub hθS₀).1.ne'
    rw [(eigenspace_homotopyPencil_eq hBTW hTu hθ_ne).1]

private lemma sum_finrank_eigenspace_le_card_filter_roots
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (P : ℝ → Prop) [DecidablePred P]
    {S : Finset ℝ} (hS : ∀ lam ∈ S, P lam ∧ Module.End.HasEigenvalue B.mulVecLin lam) :
    ∑ lam ∈ S, Module.finrank ℝ (Module.End.eigenspace B.mulVecLin lam) ≤
      (B.charpoly.roots.filter P).card := by
  classical
  set M : Multiset ℝ := B.charpoly.roots.filter P
  have hS_sub : S ⊆ M.toFinset := by
    intro lam hlam
    obtain ⟨hP, heig⟩ := hS lam hlam
    have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace B.mulVecLin lam) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp (Module.End.hasEigenvalue_iff.mp heig))
    have hlt : 0 < B.charpoly.rootMultiplicity lam :=
      lt_of_lt_of_le hpos (PaperLib.Matrix.finrank_eigenspace_le_rootMultiplicity B lam)
    rw [← Polynomial.count_roots] at hlt
    have hmem : lam ∈ B.charpoly.roots := Multiset.count_pos.mp hlt
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hmem, hP⟩)
  calc ∑ lam ∈ S, Module.finrank ℝ (Module.End.eigenspace B.mulVecLin lam)
      ≤ ∑ lam ∈ S, B.charpoly.rootMultiplicity lam :=
        PaperLib.Matrix.sum_finrank_eigenspace_le_sum_rootMultiplicity B S
    _ = ∑ lam ∈ S, M.count lam := by
        refine Finset.sum_congr rfl fun lam hlam ↦ ?_
        rw [← Polynomial.count_roots, Multiset.count_filter]
        split_ifs with hP
        · rfl
        · exact absurd (hS lam hlam).1 hP
    _ ≤ ∑ lam ∈ M.toFinset, M.count lam :=
        Finset.sum_le_sum_of_subset hS_sub
    _ = M.card := Multiset.toFinset_sum_count_eq M

/-- The number of negative real eigenvalues of `B = T * W` counted with algebraic multiplicity is
at least `|p - p'|`. -/
theorem neg_eigenvalues_alg_le {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    Int.natAbs ((p : ℤ) - p') ≤ (B.charpoly.roots.filter fun lam : ℝ ↦ lam < 0).card := by
  classical
  obtain ⟨S, hS, hle⟩ := neg_eigenvalues_geom_le hB hBTW hT hW hTi hWi
  exact hle.trans (sum_finrank_eigenspace_le_card_filter_roots B (fun lam : ℝ ↦ lam < 0) hS)

/-! ### 3. Positive-Eigenvalue Multiplicity Bounds via Negation -/

/-- The real symmetric pencil `φ ↦ φ • W + (1 - φ) • (-T⁻¹)` interpolating between `-T⁻¹` at
`φ = 0` and `W` at `φ = 1`. -/
noncomputable def posHomotopyPencil {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) (φ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  φ • W + (1 - φ) • (-T⁻¹)

private lemma neg_inv_eq_inv_neg {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) :
    (-T)⁻¹ = -T⁻¹ := by
  by_cases hdet : IsUnit T.det
  · have hndet : IsUnit (-T).det := by
      rw [Matrix.det_neg]
      exact ((IsUnit.neg isUnit_one).pow _).mul hdet
    calc (-T)⁻¹ = (-T)⁻¹ * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T hdet, Matrix.mul_one]
      _ = -((-T)⁻¹ * (-T) * T⁻¹) := by simp [Matrix.mul_assoc]
      _ = -T⁻¹ := by rw [Matrix.nonsing_inv_mul (-T) hndet, Matrix.one_mul]
  · have hndet : ¬ IsUnit (-T).det := by
      rw [Matrix.det_neg, Fintype.card_fin, isUnit_iff_ne_zero, mul_ne_zero_iff]
      exact fun ⟨_, h⟩ ↦ hdet h.isUnit
    rw [Matrix.nonsing_inv_apply_not_isUnit (-T) hndet,
      Matrix.nonsing_inv_apply_not_isUnit T hdet, neg_zero]

/-- `posHomotopyPencil T W` coincides with `homotopyPencil (-T) W`. -/
theorem posHomotopyPencil_eq_homotopyPencil_neg {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) (φ : ℝ) :
    posHomotopyPencil T W φ = homotopyPencil (-T) W φ := by
  simp [posHomotopyPencil, homotopyPencil, neg_inv_eq_inv_neg]

/-- Evaluating `posHomotopyPencil T W` at `φ = 0` yields `-T⁻¹`. -/
@[simp]
theorem posHomotopyPencil_zero {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) :
    posHomotopyPencil T W 0 = -T⁻¹ := by
  simp [posHomotopyPencil]

/-- Evaluating `posHomotopyPencil T W` at `φ = 1` yields `W`. -/
@[simp]
theorem posHomotopyPencil_one {m : ℕ} (T W : Matrix (Fin m) (Fin m) ℝ) :
    posHomotopyPencil T W 1 = W := by
  simp [posHomotopyPencil]

/-- Every matrix along `posHomotopyPencil T W φ` is real symmetric when `T` and `W` are real
symmetric. -/
@[simp]
theorem isSymm_posHomotopyPencil {m : ℕ} {T W : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsSymm) (hW : W.IsSymm) (φ : ℝ) :
    (posHomotopyPencil T W φ).IsSymm :=
  (hW.smul φ).add (hT.inv.neg.smul (1 - φ))

/-- For `B = T * W` with `T` invertible and `φ ≠ 0`, singularity of `posHomotopyPencil T W φ` is
equivalent to `(1 - φ) / φ` being a real eigenvalue of `B`. -/
theorem eigenspace_posHomotopyPencil_eq {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hBTW : B = T * W) (hT : IsUnit T) {φ : ℝ} (hφ : φ ≠ 0) :
    ¬ IsUnit (posHomotopyPencil T W φ) ↔
      Module.End.HasEigenvalue B.mulVecLin ((1 - φ) / φ) := by
  rw [posHomotopyPencil_eq_homotopyPencil_neg]
  have hnegB : -B = (-T) * W := by rw [hBTW, neg_mul]
  have heq := (eigenspace_homotopyPencil_eq hnegB hT.neg hφ).2
  have heig_neg : Module.End.HasEigenvalue (-B).mulVecLin ((φ - 1) / φ) ↔
      Module.End.HasEigenvalue B.mulVecLin ((1 - φ) / φ) := by
    have hneg_val : -((φ - 1) / φ) = (1 - φ) / φ := by ring
    have hker_eq : Module.End.eigenspace (-B).mulVecLin ((φ - 1) / φ) =
        Module.End.eigenspace B.mulVecLin ((1 - φ) / φ) := by
      ext x
      rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.neg_mulVec,
        neg_eq_iff_eq_neg, ← neg_smul, hneg_val]
    rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, hker_eq]
  exact heq.trans heig_neg

/-- For invertible real symmetric factors `T` and `W` with `B = T * W`, `T.inertia = (p, n, 0)`,
and `W.inertia = (p', n', 0)`, the cross inertia discrepancies satisfy `|n - p'| = |p - n'|`. -/
theorem natAbs_sub_cross_eq_of_inertia {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    Int.natAbs ((n : ℤ) - p') = Int.natAbs ((p : ℤ) - n') :=
  natAbs_sub_eq_of_inertia hB.neg (by rw [hBTW, neg_mul]) hT.neg hW
    (by rw [PaperLib.Matrix.inertia_neg, hTi]) hWi

/-- The sum of geometric multiplicities of positive real eigenvalues of `B = T * W` is at least
`|n - p'|`. -/
theorem pos_eigenvalues_geom_le {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    ∃ S : Finset ℝ,
      (∀ lam ∈ S, 0 < lam ∧ Module.End.HasEigenvalue B.mulVecLin lam) ∧
      Int.natAbs ((n : ℤ) - p') ≤
        ∑ lam ∈ S, Module.finrank ℝ (Module.End.eigenspace B.mulVecLin lam) := by
  obtain ⟨S₀, hS₀, hsum⟩ := neg_eigenvalues_geom_le hB.neg (by rw [hBTW, neg_mul]) hT.neg hW
    (by rw [PaperLib.Matrix.inertia_neg, hTi]) hWi
  have heig_eq : ∀ μ : ℝ,
      Module.End.eigenspace (-B).mulVecLin μ = Module.End.eigenspace B.mulVecLin (-μ) := by
    intro μ
    ext x
    simp only [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    constructor <;> intro hx
    · calc B *ᵥ x = -(-(B *ᵥ x)) := (neg_neg _).symm
        _ = -(μ • x) := by rw [hx]
        _ = (-μ) • x := (neg_smul μ x).symm
    · calc -(B *ᵥ x) = -((-μ) • x) := by rw [hx]
        _ = μ • x := by rw [neg_smul, neg_neg]
  refine ⟨S₀.image Neg.neg, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨μ, hμS₀, rfl⟩ := Finset.mem_image.mp hlam
    obtain ⟨hμ_neg, hμ_eig⟩ := hS₀ μ hμS₀
    refine ⟨neg_pos.mpr hμ_neg, ?_⟩
    rw [Module.End.hasEigenvalue_iff, ← heig_eq μ, ← Module.End.hasEigenvalue_iff]
    exact hμ_eig
  · rw [Finset.sum_image (fun μ₁ _ μ₂ _ h ↦ neg_inj.mp h)]
    refine hsum.trans_eq (Finset.sum_congr rfl fun μ _ ↦ ?_)
    rw [heig_eq μ]

/-- The number of positive real eigenvalues of `B = T * W` counted with algebraic multiplicity is
at least `|n - p'|`. -/
theorem pos_eigenvalues_alg_le {m p n p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0)) (hWi : W.inertia = (p', n', 0)) :
    Int.natAbs ((n : ℤ) - p') ≤ (B.charpoly.roots.filter fun lam : ℝ ↦ 0 < lam).card := by
  classical
  obtain ⟨S, hS, hle⟩ := pos_eigenvalues_geom_le hB hBTW hT hW hTi hWi
  exact hle.trans (sum_finrank_eigenspace_le_card_filter_roots B (fun lam : ℝ ↦ 0 < lam) hS)

/-! ### 4. Main Inertia Bounds from Non-Real Eigenvalue Counts -/

/-- If `B = T * W` is invertible with `T` and `W` real symmetric, `T.inertia = (p, n, 0)`, and
`B` has `m - s` non-real complex eigenvalues (so `s` real eigenvalues counted with multiplicity),
then `(1 / 2 : ℝ) * m - (1 / 2 : ℝ) * s ≤ p` and `(p : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * s`. -/
theorem inertia_pos_bounds_of_nonreal_eigenvalues {m s p n : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hTi : T.inertia = (p, n, 0))
    (hs : ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card + s =
      m) :
    (1 / 2 : ℝ) * m - (1 / 2 : ℝ) * s ≤ p ∧ (p : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * s := by
  obtain ⟨hTu, hWu⟩ := isUnit_factors_of_isUnit_mul hB hBTW
  obtain ⟨hTi', hsumT⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hT hTu
  obtain ⟨hWi', _⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hW hWu
  rw [hTi, Prod.mk.injEq, Prod.mk.injEq] at hTi'
  rw [Fintype.card_fin] at hsumT
  let p' : ℕ := _root_.sigPos W.toQuadraticForm'
  let n' : ℕ := _root_.sigNeg W.toQuadraticForm'
  have hWi : W.inertia = (p', n', 0) := hWi'
  have hneg_le := neg_eigenvalues_alg_le hB hBTW hT hW hTi hWi
  have hpos_le := pos_eigenvalues_alg_le hB hBTW hT hW hTi hWi
  have hreal_split := PaperLib.Matrix.card_neg_roots_add_pos_roots_charpoly_of_isUnit B hB
  have htot_split := PaperLib.Matrix.card_real_roots_add_nonreal_roots_charpoly B
  have habs_sum : Int.natAbs ((p : ℤ) - p') + Int.natAbs ((n : ℤ) - p') ≤ s := by omega
  have hm_sub : (m : ℤ) - s ≤ 2 * p := by omega
  have hm_add : 2 * (p : ℤ) ≤ m + s := by omega
  have hm_sub_r : (m : ℝ) - s ≤ 2 * p := by exact_mod_cast hm_sub
  have hm_add_r : 2 * (p : ℝ) ≤ m + s := by exact_mod_cast hm_add
  exact ⟨by linarith, by linarith⟩

/-- The number of non-real complex roots of `B.charpoly` counted with multiplicity equals twice
the number of complex roots in the open upper half-plane. -/
theorem nonreal_eigenvalues_eq_two_mul_conjugate_pairs {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card =
      2 * ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ 0 < μ.im).card :=
  PaperLib.Matrix.card_nonreal_roots_charpoly_eq_two_mul B

/-- Under the same hypotheses as `inertia_pos_bounds_of_nonreal_eigenvalues`, the positive inertia
index `p'` of the right symmetric factor `W` satisfies the identical bounds
`(1 / 2 : ℝ) * m - (1 / 2 : ℝ) * s ≤ p'` and `(p' : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * s`. -/
theorem inertia_right_factor_pos_bounds_of_nonreal_eigenvalues
    {m s p' n' : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hWi : W.inertia = (p', n', 0))
    (hs : ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card + s =
      m) :
    (1 / 2 : ℝ) * m - (1 / 2 : ℝ) * s ≤ p' ∧ (p' : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * s := by
  have hBt : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det Bᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hBtWT : Bᵀ = W * T := by rw [hBTW, Matrix.transpose_mul, hW.eq, hT.eq]
  have hs' : (((Bᵀ).map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card +
      s = m := by
    rwa [PaperLib.Matrix.charpoly_map_complex, Matrix.charpoly_transpose,
      ← PaperLib.Matrix.charpoly_map_complex]
  exact inertia_pos_bounds_of_nonreal_eigenvalues hBt hBtWT hW hT hWi hs'

/-- If `B = T * W` is invertible with `T` and `W` real symmetric and all `m` complex eigenvalues
of `B` are non-real, then `m` is even and both `T` and `W` have inertia `(m / 2, m / 2, 0)`. -/
theorem inertia_eq_half_dim_of_all_nonreal_eigenvalues
    {m : ℕ} {B T W : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B) (hBTW : B = T * W) (hT : T.IsSymm) (hW : W.IsSymm)
    (hall : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im ≠ 0) :
    Even m ∧ T.inertia = (m / 2, m / 2, 0) ∧ W.inertia = (m / 2, m / 2, 0) := by
  have hfilter : ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0) =
      (B.map (algebraMap ℝ ℂ)).charpoly.roots := by
    refine Multiset.filter_eq_self.mpr fun μ hμ ↦ hall μ ?_
    exact (Polynomial.mem_roots
      (B.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero).mp hμ
  have hcard : ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card =
      m := by
    rw [hfilter, PaperLib.Matrix.card_roots_charpoly_complex]
  have heven : Even m := by
    rw [← hcard]
    exact PaperLib.Matrix.even_card_nonreal_roots_charpoly B
  have hs : ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter fun μ : ℂ ↦ μ.im ≠ 0).card + 0 =
      m := by
    rw [hcard, add_zero]
  obtain ⟨hTu, hWu⟩ := isUnit_factors_of_isUnit_mul hB hBTW
  obtain ⟨hTi', hsumT⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hT hTu
  obtain ⟨hWi', hsumW⟩ := PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit hW hWu
  rw [Fintype.card_fin] at hsumT hsumW
  obtain ⟨k, rfl⟩ := heven
  have hk2 : (k + k) / 2 = k := by omega
  obtain ⟨hloT, hhiT⟩ := inertia_pos_bounds_of_nonreal_eigenvalues hB hBTW hT hW hTi' hs
  obtain ⟨hloW, hhiW⟩ :=
    inertia_right_factor_pos_bounds_of_nonreal_eigenvalues hB hBTW hT hW hWi' hs
  have hkk : ((k + k : ℕ) : ℝ) = (k : ℝ) + k := Nat.cast_add k k
  rw [hkk] at hloT hhiT hloW hhiW
  have hpT_r : (_root_.sigPos T.toQuadraticForm' : ℝ) = k := by linarith
  have hpW_r : (_root_.sigPos W.toQuadraticForm' : ℝ) = k := by linarith
  have hpT : _root_.sigPos T.toQuadraticForm' = k := Nat.cast_injective hpT_r
  have hpW : _root_.sigPos W.toQuadraticForm' = k := Nat.cast_injective hpW_r
  have hnT : _root_.sigNeg T.toQuadraticForm' = k := by omega
  have hnW : _root_.sigNeg W.toQuadraticForm' = k := by omega
  refine ⟨⟨k, rfl⟩, ?_, ?_⟩
  · rw [hTi', hpT, hnT, hk2]
  · rw [hWi', hpW, hnW, hk2]

/-- Tightness of the `s = m` bounds when all eigenvalues are real: for any invertible real
symmetric matrix `A` with `A.inertia = (p, n, 0)`, the factorization `1 = A * A⁻¹` has real
symmetric factors, `1` has only real eigenvalues (`μ.im = 0`), and `p` satisfies the `s = m`
bounds `(1 / 2 : ℝ) * m - (1 / 2 : ℝ) * m ≤ p` and `(p : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * m`.
-/
theorem inertia_bounds_all_real_and_tightness_witness
    {m p n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (hAs : A.IsSymm) (hAi : A.inertia = (p, n, 0)) :
    (1 : Matrix (Fin m) (Fin m) ℝ) = A * A⁻¹ ∧
    A⁻¹.IsSymm ∧
    (∀ μ : ℂ,
      ((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im = 0) ∧
    (1 / 2 : ℝ) * m - (1 / 2 : ℝ) * m ≤ p ∧
    (p : ℝ) ≤ (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * m := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1_eq : (1 : Matrix (Fin m) (Fin m) ℝ) = A * A⁻¹ :=
    (Matrix.mul_nonsing_inv A hAdet).symm
  have hAinv_sym : A⁻¹.IsSymm := hAs.inv
  have hall_real : ∀ μ : ℂ,
      ((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im = 0 := by
    intro μ hμ
    have hmap1 : (1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ) =
        (1 : Matrix (Fin m) (Fin m) ℂ) :=
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
    rw [hmap1, Matrix.charpoly_one, Fintype.card_fin] at hμ
    rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, pow_eq_zero_iff'] at hμ
    have hμ1 : μ = 1 := sub_eq_zero.mp hμ.1
    rw [hμ1, Complex.one_im]
  have hs : ((((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots.filter
      fun μ : ℂ ↦ μ.im ≠ 0)).card + m = m := by
    have hfilter : (((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots.filter
        fun μ : ℂ ↦ μ.im ≠ 0) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro μ hμ
      have hroot : ((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ :=
        (Polynomial.mem_roots
          ((1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero).mp hμ
      exact not_not.mpr (hall_real μ hroot)
    rw [hfilter, Multiset.card_zero, zero_add]
  obtain ⟨hlo, hhi⟩ := inertia_pos_bounds_of_nonreal_eigenvalues
    (isUnit_one : IsUnit (1 : Matrix (Fin m) (Fin m) ℝ)) h1_eq hAs hAinv_sym hAi hs
  exact ⟨h1_eq, hAinv_sym, hall_real, hlo, hhi⟩

end Papers.arxiv_2503_18501
