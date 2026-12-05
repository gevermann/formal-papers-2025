module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.Modulus

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Approximate Finite-Dimensional Compressions with Controlled Lipschitz Bounds

Approximate finite-dimensional isometric compressions of continuous operator families on `[0, 1]`
with Lipschitz constants and compression moduli controlled purely by the tolerance and the moduli
of continuity of `A` and `D`, for Vladimir Müller and Yuri Tomilov, *On regularity of compressions
and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».opNorm_le_of_unit_inner_le`,
  `Papers.«arxiv-2512.15467».opNorm_isometry_le_one`,
  `Papers.«arxiv-2512.15467».opNorm_compression_le_of_isometry`,
  `Papers.«arxiv-2512.15467».opNorm_compression_sub_compression_le_of_isometry`: sesquilinear
  operator-norm and isometric-compression bounds.
- `Papers.«arxiv-2512.15467».l2GridStep`, `Papers.«arxiv-2512.15467».l2LipBound`,
  `Papers.«arxiv-2512.15467».l2CompModulus`,
  `Papers.«arxiv-2512.15467».isModulusOfContinuity_l2CompModulus`: Skolemized grid-size,
  Lipschitz bound, and operator-norm-free compression modulus depending only on `(ε, δ_A, δ_D)`.
- `Papers.«arxiv-2512.15467».approx_finiteDim_compression_lip_of_modulus`,
  `Papers.«arxiv-2512.15467».approx_finiteDim_compression_lip`: approximate finite-dimensional
  isometric compression theorems on `[0, 1]`.

## Source correspondence

- `continuous_parameter22.tex`, Section 4 (`\label{L2}`,
  `lines 629–747`): `l2LipBound`, `l2CompModulus`, `approx_finiteDim_compression_lip_of_modulus`,
  `approx_finiteDim_compression_lip`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

/-! ### Sesquilinear Operator-Norm, Compression, and Finite-Codimension Helpers -/

section OperatorAndSubspaceHelpers

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (by linarith [norm_add3_le a b c])

/-- Bounding the operator norm of `T : X →L[ℂ] Y` between complex inner product spaces from unit
sesquilinear pairing estimates `‖⟪y, T x⟫_ℂ‖ ≤ C`. -/
theorem opNorm_le_of_unit_inner_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (T : X →L[ℂ] Y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪y, T x⟫_ℂ‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : X := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hTu_le : ‖T u‖ ≤ C := by
      by_cases hTu : T u = 0
      · simp [hTu, hC]
      · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
        let v : Y := ((‖T u‖⁻¹ : ℝ) : ℂ) • T u
        have hinner : ⟪v, T u⟫_ℂ = (‖T u‖ : ℂ) := by
          rw [show v = ((‖T u‖⁻¹ : ℝ) : ℂ) • T u from rfl, inner_smul_left,
            Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
          simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv]
          field_simp [hTu_pos.ne']
        have hbd := h u v hu_norm (by simp [v, norm_smul, inv_mul_cancel₀ hTu_pos.ne'])
        rwa [hinner, Complex.norm_real, Real.norm_of_nonneg hTu_pos.le] at hbd
    rw [show T x = (‖x‖ : ℂ) • T u by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne'],
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hTu_le hx_pos.le

/-- Any linear isometry `V : X →L[ℂ] Y` satisfies `‖V‖ ≤ 1`. -/
theorem opNorm_isometry_le_one {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    {V : X →L[ℂ] Y} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]

/-- Compressing `B : H →L[ℂ] H` along an isometry `V : X →L[ℂ] H` does not increase `‖B‖`. -/
theorem opNorm_compression_le_of_isometry {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : H →L[ℂ] H) {V : X →L[ℂ] H} (hV : Isometry V) : ‖B.compression V‖ ≤ ‖B‖ := by
  refine opNorm_le_of_unit_inner_le (B.compression V) (norm_nonneg B) fun x y hx hy ↦ ?_
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (V y) (B (V x)); have h2 := B.le_opNorm (V x)
  rw [hV.norm_map_of_map_zero (map_zero V), hy, one_mul] at h1
  rw [hV.norm_map_of_map_zero (map_zero V), hx, mul_one] at h2
  rw [B.inner_compression_apply]; exact h1.trans h2

/-- Difference of two isometric compressions of `B` bounded in terms of `‖B‖` and `‖V₁ - V₂‖`. -/
theorem opNorm_compression_sub_compression_le_of_isometry {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : H →L[ℂ] H) {V₁ V₂ : X →L[ℂ] H} (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) :
    ‖B.compression V₁ - B.compression V₂‖ ≤ 2 * ‖B‖ * ‖V₁ - V₂‖ := by
  refine opNorm_le_of_unit_inner_le (B.compression V₁ - B.compression V₂) (by positivity)
    fun x y hx hy ↦ ?_
  have hV₁x : ‖V₁ x‖ = 1 := by rw [hV₁.norm_map_of_map_zero (map_zero V₁), hx]
  have hV₂y : ‖V₂ y‖ = 1 := by rw [hV₂.norm_map_of_map_zero (map_zero V₂), hy]
  rw [show ⟪y, (B.compression V₁ - B.compression V₂) x⟫_ℂ =
      ⟪(V₁ - V₂) y, B (V₁ x)⟫_ℂ + ⟪V₂ y, B ((V₁ - V₂) x)⟫_ℂ by
    rw [sub_apply, inner_sub_right, B.inner_compression_apply, B.inner_compression_apply,
      show (V₁ - V₂) y = V₁ y - V₂ y from rfl,
      show B ((V₁ - V₂) x) = B (V₁ x) - B (V₂ x) by rw [sub_apply, map_sub],
      inner_sub_left, inner_sub_right]; ring]
  have h1 : ‖⟪(V₁ - V₂) y, B (V₁ x)⟫_ℂ‖ ≤ ‖B‖ * ‖V₁ - V₂‖ := by
    have ha := (V₁ - V₂).le_opNorm y; have hb := B.le_opNorm (V₁ x)
    rw [hy, mul_one] at ha; rw [hV₁x, mul_one] at hb
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) ((V₁ - V₂) y) (B (V₁ x)),
      mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)]
  have h2 : ‖⟪V₂ y, B ((V₁ - V₂) x)⟫_ℂ‖ ≤ ‖B‖ * ‖V₁ - V₂‖ := by
    have ha := (B.le_opNorm ((V₁ - V₂) x)).trans
      (mul_le_mul_of_nonneg_left ((V₁ - V₂).le_opNorm x) (norm_nonneg B))
    have hb := norm_inner_le_norm (𝕜 := ℂ) (V₂ y) (B ((V₁ - V₂) x))
    rw [hx, mul_one] at ha; rw [hV₂y, one_mul] at hb; exact hb.trans ha
  linarith [norm_add_le ⟪(V₁ - V₂) y, B (V₁ x)⟫_ℂ ⟪V₂ y, B ((V₁ - V₂) x)⟫_ℂ]

/-- Intersection of two finite-codimension subspaces has finite codimension. -/
theorem finiteDimensional_quotient_inf {H : Type*} [AddCommGroup H] [Module ℂ H]
    {M N : Submodule ℂ H} [FiniteDimensional ℂ (H ⧸ M)] [FiniteDimensional ℂ (H ⧸ N)] :
    FiniteDimensional ℂ (H ⧸ (M ⊓ N)) := by
  let f : H →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := M.mkQ.prod N.mkQ
  have hker : LinearMap.ker f = M ⊓ N := by ext x; simp [f]
  refine FiniteDimensional.of_injective (Submodule.liftQ (M ⊓ N) f (by rw [← hker])) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]

/-- The orthogonal complement of a finite-dimensional subspace has finite codimension. -/
theorem finiteDimensional_quotient_orthogonal_subspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

/-- Iterated finite supremum `F 0 ⊔ ⋯ ⊔ F n` of submodules. -/
def finPrefixSup {H : Type*} [AddCommGroup H] [Module ℂ H] (F : ℕ → Submodule ℂ H) :
    ℕ → Submodule ℂ H
  | 0 => F 0
  | m + 1 => F (m + 1) ⊔ finPrefixSup F m

/-- Every `F m` with `m ≤ n` lies inside `finPrefixSup F n`. -/
theorem le_finPrefixSup {H : Type*} [AddCommGroup H] [Module ℂ H]
    (F : ℕ → Submodule ℂ H) {m n : ℕ} (h : m ≤ n) : F m ≤ finPrefixSup F n := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_sup_left
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans le_sup_right

/-- Finite-dimensionality of `finPrefixSup F n` when each `F i` is finite-dimensional. -/
theorem finiteDimensional_finPrefixSup {H : Type*} [AddCommGroup H] [Module ℂ H]
    (F : ℕ → Submodule ℂ H) (hF : ∀ i, FiniteDimensional ℂ (F i)) (n : ℕ) :
    FiniteDimensional ℂ (finPrefixSup F n) := by
  induction n with
  | zero => exact hF 0
  | succ m ih =>
    dsimp [finPrefixSup]; have := hF (m + 1)
    exact Submodule.finiteDimensional_sup (F (m + 1)) (finPrefixSup F m)

end OperatorAndSubspaceHelpers

/-! ### Skolemized Grid Step, Lipschitz Constant, and Compression Modulus -/

section SkolemBounds

/-- Existence of a positive integer grid size `k ≥ 1` making `δ_A (1 / k) ≤ ε / 8` and
`δ_D (1 / k) ≤ ε / 4`. -/
theorem exists_l2GridStep {ε : ℝ} (hε : 0 < ε) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) :
    ∃ k : ℕ, 1 ≤ k ∧ δ_A (1 / (k : ℝ)) ≤ ε / 8 ∧ δ_D (1 / (k : ℝ)) ≤ ε / 4 := by
  obtain ⟨η₁, hη₁, hA_lt⟩ := hδA.exists_pos_lt (by positivity : 0 < ε / 8)
  obtain ⟨η₂, hη₂, hD_lt⟩ := hδD.exists_pos_lt (by positivity : 0 < ε / 4)
  have hη_pos : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (1 / min η₁ η₂))
  have hk1 : 1 ≤ k := by exact_mod_cast ((le_max_left 1 _).trans_lt hk).le
  have hk_pos : (0 : ℝ) < k := by positivity
  have hinv_lt : 1 / (k : ℝ) < min η₁ η₂ := by
    rw [div_lt_iff₀ hk_pos]
    have hmul := mul_lt_mul_of_pos_right ((le_max_right 1 _).trans_lt hk) hη_pos
    rw [one_div_mul_cancel hη_pos.ne'] at hmul; linarith
  exact ⟨k, hk1, (hA_lt _ (by positivity) (hinv_lt.trans_le (min_le_left _ _))).le,
    (hD_lt _ (by positivity) (hinv_lt.trans_le (min_le_right _ _))).le⟩

/-- Smallest positive integer `k ≥ 1` with `δ_A (1 / k) ≤ ε / 8` and `δ_D (1 / k) ≤ ε / 4` when
`0 < ε` and `δ_A, δ_D` are moduli of continuity, defaulting to `1` otherwise. -/
noncomputable def l2GridStep (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : ℕ := by
  classical
  exact if h : 0 < ε ∧ IsModulusOfContinuity δ_A ∧ IsModulusOfContinuity δ_D then
    Nat.find (exists_l2GridStep h.1 h.2.1 h.2.2) else 1

/-- `l2GridStep ε δ_A δ_D` is always at least `1`. -/
theorem one_le_l2GridStep (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : 1 ≤ l2GridStep ε δ_A δ_D := by
  classical dsimp only [l2GridStep]; split_ifs with h
  · exact (Nat.find_spec (exists_l2GridStep h.1 h.2.1 h.2.2)).1
  · exact le_rfl

/-- Modulus bounds satisfied at mesh `1 / l2GridStep ε δ_A δ_D`. -/
theorem l2GridStep_spec {ε : ℝ} (hε : 0 < ε) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) :
    δ_A (1 / (l2GridStep ε δ_A δ_D : ℝ)) ≤ ε / 8 ∧
      δ_D (1 / (l2GridStep ε δ_A δ_D : ℝ)) ≤ ε / 4 := by
  classical dsimp only [l2GridStep]; split_ifs with h
  · exact (Nat.find_spec (exists_l2GridStep h.1 h.2.1 h.2.2)).2
  · exact False.elim (h ⟨hε, hδA, hδD⟩)

/-- Skolemized Lipschitz constant `k * π` depending only on `ε`, `δ_A`, and `δ_D`. -/
noncomputable def l2LipBound (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : ℝ :=
  (l2GridStep ε δ_A δ_D : ℝ) * Real.pi

/-- Unfolding lemma for `l2LipBound`. -/
theorem l2LipBound_def (ε : ℝ) (δ_A δ_D : ℝ → ℝ) :
    l2LipBound ε δ_A δ_D = (l2GridStep ε δ_A δ_D : ℝ) * Real.pi := rfl

/-- `l2LipBound ε δ_A δ_D` is strictly positive for all inputs. -/
theorem l2LipBound_pos (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : 0 < l2LipBound ε δ_A δ_D :=
  mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (one_le_l2GridStep ε δ_A δ_D))) Real.pi_pos

/-- Explicit operator-norm-free modulus of continuity for `t ↦ (A t).compression (V t)` in the
approximate finite-dimensional compression construction, depending only on `(ε, δ_A, δ_D)`. -/
noncomputable def l2CompModulus (ε : ℝ) (δ_A δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * max ε 0 * l2LipBound ε δ_A δ_D * s + 2 * δ_A s + δ_D s

/-- Pointwise evaluation of `l2CompModulus`. -/
@[simp, grind =]
theorem l2CompModulus_apply (ε : ℝ) (δ_A δ_D : ℝ → ℝ) (s : ℝ) :
    l2CompModulus ε δ_A δ_D s =
      2 * max ε 0 * l2LipBound ε δ_A δ_D * s + 2 * δ_A s + δ_D s := rfl

/-- Whenever `δ_A` and `δ_D` are moduli of continuity, `l2CompModulus ε δ_A δ_D` is a modulus of
continuity. -/
theorem isModulusOfContinuity_l2CompModulus (ε : ℝ) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (l2CompModulus ε δ_A δ_D) := by
  let C : ℝ := 2 * max ε 0 * l2LipBound ε δ_A δ_D
  have hC : 0 ≤ C := by have := l2LipBound_pos ε δ_A δ_D; positivity
  refine ⟨fun s hs ↦ by
      simp only [l2CompModulus_apply]; change 0 ≤ C * s + 2 * δ_A s + δ_D s
      nlinarith [hδA.nonneg hs, hδD.nonneg hs],
    fun s₁ hs₁ s₂ _ hle ↦ by
      simp only [l2CompModulus_apply]
      change C * s₁ + 2 * δ_A s₁ + δ_D s₁ ≤ C * s₂ + 2 * δ_A s₂ + δ_D s₂
      linarith [mul_le_mul_of_nonneg_left hle hC, hδA.mono hs₁ hle, hδD.mono hs₁ hle],
    by simp [l2CompModulus_apply, hδA.map_zero, hδD.map_zero], ?_⟩
  have hlin : Filter.Tendsto (fun s : ℝ ↦ C * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero] using ((continuous_const_mul C).continuousWithinAt (s := Set.Ioi 0)
      (x := (0 : ℝ))).tendsto
  change Filter.Tendsto (fun s ↦ C * s + 2 * δ_A s + δ_D s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  simpa using (hlin.add (by simpa using hδA.tendsto_zero.const_mul 2)).add hδD.tendsto_zero

end SkolemBounds

/-! ### Piecewise Trigonometric Interpolation on Uniform Grids -/

section TrigGridInterpolation

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private noncomputable def gridPoint {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(min (j : ℝ) (k : ℝ)) / (k : ℝ), ⟨by positivity,
    (div_le_one (by positivity : (0 : ℝ) < k)).mpr (min_le_right _ _)⟩⟩

private lemma gridPoint_coe_of_le {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    (gridPoint hk j : ℝ) = (j : ℝ) / (k : ℝ) := by
  dsimp only [gridPoint]; rw [min_eq_left (by exact_mod_cast hj)]

private lemma dist_gridPoint_succ_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k) :
    dist (gridPoint hk m) (gridPoint hk (m + 1)) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [Subtype.dist_eq, Real.dist_eq, gridPoint_coe_of_le hk hm.le, gridPoint_coe_of_le hk hm,
    show (m : ℝ) / (k : ℝ) - ((m + 1 : ℕ) : ℝ) / (k : ℝ) = -(1 / (k : ℝ)) by
      push_cast; field_simp [hk_pos.ne']; ring, abs_neg, abs_of_pos (by positivity)]

private lemma dist_subinterval_gridPoint_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k)
    {t : Set.Icc (0 : ℝ) 1}
    (hlo : (m : ℝ) / (k : ℝ) ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ)) :
    dist (gridPoint hk m) t ≤ 1 / (k : ℝ) ∧ dist (gridPoint hk (m + 1)) t ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlen : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
    push_cast; field_simp [hk_pos.ne']; ring
  exact ⟨by rw [Subtype.dist_eq, Real.dist_eq, gridPoint_coe_of_le hk hm.le, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith,
    by rw [Subtype.dist_eq, Real.dist_eq, gridPoint_coe_of_le hk hm,
      abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith⟩

private noncomputable def gridAngle (k m : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) * Real.pi / 2 * (s - (m : ℝ) / (k : ℝ))

private noncomputable def trigInterp (k : ℕ) (vGrid : ℕ → (X →L[ℂ] H)) (s : ℝ) : X →L[ℂ] H :=
  let u : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  let j : ℕ := min (k - 1) ⌊(k : ℝ) * u⌋₊
  (Real.cos (gridAngle k j u) : ℂ) • vGrid j + (Real.sin (gridAngle k j u) : ℂ) • vGrid (j + 1)

private lemma trigInterp_projIcc (k : ℕ) (vGrid : ℕ → (X →L[ℂ] H)) (s : ℝ) :
    trigInterp k vGrid (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = trigInterp k vGrid s := by
  simp [trigInterp, Set.projIcc_val]

private lemma trigInterp_eq_on_subinterval {k : ℕ} (hk : 1 ≤ k) (vGrid : ℕ → (X →L[ℂ] H))
    {m : ℕ} (hm : m < k) {s : ℝ}
    (hs_lo : (m : ℝ) / (k : ℝ) ≤ s) (hs_hi : s ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ)) :
    trigInterp k vGrid s = (Real.cos (gridAngle k m s) : ℂ) • vGrid m +
      (Real.sin (gridAngle k m s) : ℂ) • vGrid (m + 1) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs0 : 0 ≤ s := le_trans (by positivity) hs_lo
  have hs1 : s ≤ 1 := hs_hi.trans ((div_le_one hk_pos).mpr (by exact_mod_cast hm))
  have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hs0, hs1⟩]
  rcases lt_or_eq_of_le hs_hi with hslt | hseq
  · have hks_lo : (m : ℝ) ≤ (k : ℝ) * s := by
      have hmul := mul_le_mul_of_nonneg_left hs_lo hk_pos.le
      rwa [mul_div_cancel₀ _ hk_pos.ne'] at hmul
    have hks_hi : (k : ℝ) * s < (m : ℝ) + 1 := by
      have hmul := mul_lt_mul_of_pos_left hslt hk_pos
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hmul; exact_mod_cast hmul
    dsimp only [trigInterp]
    rw [hproj, (Nat.floor_eq_iff (mul_nonneg hk_pos.le hs0)).mpr ⟨hks_lo, hks_hi⟩,
      Nat.min_eq_right (Nat.le_sub_one_of_lt hm)]
  · have hfl : ⌊(k : ℝ) * s⌋₊ = m + 1 := by
      rw [hseq, mul_div_cancel₀ _ hk_pos.ne', Nat.floor_natCast]
    by_cases hm1 : m + 1 < k
    · dsimp only [trigInterp]
      rw [hproj, hfl, Nat.min_eq_right (Nat.le_sub_one_of_lt hm1),
        show gridAngle k (m + 1) s = 0 by simp [gridAngle, hseq],
        show gridAngle k m s = Real.pi / 2 by
          rw [hseq]; dsimp only [gridAngle]; push_cast; field_simp [hk_pos.ne']; ring,
        Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    · dsimp only [trigInterp]; rw [hproj, hfl, show min (k - 1) (m + 1) = m by omega]

private lemma exists_subinterval_of_mem_Icc {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m < k, (m : ℝ) / (k : ℝ) ≤ s ∧ s ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  let m : ℕ := min (k - 1) ⌊(k : ℝ) * s⌋₊
  refine ⟨m, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk zero_lt_one), ?_, ?_⟩
  · rw [div_le_iff₀ hk_pos, mul_comm]
    exact le_trans (by exact_mod_cast min_le_right (k - 1) _)
      (Nat.floor_le (mul_nonneg hk_pos.le hs.1))
  · by_cases hlt : ⌊(k : ℝ) * s⌋₊ ≤ k - 1
    · rw [le_div_iff₀ hk_pos, mul_comm, show m = ⌊(k : ℝ) * s⌋₊ from Nat.min_eq_right hlt]
      exact (Nat.lt_floor_add_one ((k : ℝ) * s)).le.trans_eq (by push_cast; rfl)
    · rw [show m + 1 = k by dsimp [m]; omega, div_self hk_pos.ne']; exact hs.2

private lemma hasLipBoundOn_of_grid_subintervals {E : Type*} [SeminormedAddCommGroup E]
    {k : ℕ} (hk : 1 ≤ k) {g : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ m < k, ∀ u v, (m : ℝ) / (k : ℝ) ≤ u → u ≤ v → v ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) →
      ‖g v - g u‖ ≤ C * (v - u)) : HasLipBoundOn g (Set.Icc 0 1) C := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hprefix : ∀ (n : ℕ), n ≤ k → ∀ u v, 0 ≤ u → u ≤ v → v ≤ (n : ℝ) / (k : ℝ) →
      ‖g v - g u‖ ≤ C * (v - u) := fun n ↦ by
    induction n with
    | zero =>
      intro _ u v hu huv hv0; simp only [Nat.cast_zero, zero_div] at hv0
      simp [le_antisymm (huv.trans hv0) hu, le_antisymm hv0 (hu.trans huv)]
    | succ n ih =>
      intro hnk u v hu huv hv
      have hn_lt : n < k := Nat.lt_of_succ_le hnk
      let mid : ℝ := (n : ℝ) / (k : ℝ)
      by_cases hv_le : v ≤ mid
      · exact ih hn_lt.le u v hu huv hv_le
      · by_cases hmid_le : mid ≤ u
        · exact hsub n hn_lt u v hmid_le huv hv
        · rw [show g v - g u = (g v - g mid) + (g mid - g u) by abel]
          linarith [norm_add_le (g v - g mid) (g mid - g u),
            ih hn_lt.le u mid hu (le_of_not_ge hmid_le) le_rfl,
            hsub n hn_lt mid v le_rfl (le_of_not_ge hv_le) hv]
  refine ⟨hC, fun t ht t' ht' ↦ (le_total t t').elim
    (fun h ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hprefix k le_rfl t t' ht.1 h (ht'.2.trans_eq (div_self hk_pos.ne').symm))
    (fun h ↦ by
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hprefix k le_rfl t' t ht'.1 h (ht.2.trans_eq (div_self hk_pos.ne').symm))⟩

private lemma hasLipBoundOn_trigInterp {k : ℕ} (hk : 1 ≤ k) {vGrid : ℕ → (X →L[ℂ] H)}
    (hiso : ∀ j, Isometry (vGrid j)) :
    HasLipBoundOn (trigInterp k vGrid) (Set.Icc 0 1) ((k : ℝ) * Real.pi) := by
  refine hasLipBoundOn_of_grid_subintervals hk (by positivity) fun m hm u v hu huv hv ↦ ?_
  rw [trigInterp_eq_on_subinterval hk vGrid hm hu (huv.trans hv),
    trigInterp_eq_on_subinterval hk vGrid hm (hu.trans huv) hv]
  let dc : ℝ := Real.cos (gridAngle k m v) - Real.cos (gridAngle k m u)
  let ds : ℝ := Real.sin (gridAngle k m v) - Real.sin (gridAngle k m u)
  rw [show ((Real.cos (gridAngle k m v) : ℂ) • vGrid m +
      (Real.sin (gridAngle k m v) : ℂ) • vGrid (m + 1)) -
      ((Real.cos (gridAngle k m u) : ℂ) • vGrid m +
      (Real.sin (gridAngle k m u) : ℂ) • vGrid (m + 1)) =
      (dc : ℂ) • vGrid m + (ds : ℂ) • vGrid (m + 1) by dsimp only [dc, ds]; push_cast; module]
  have hang_sub : |gridAngle k m v - gridAngle k m u| = ((k : ℝ) * Real.pi / 2) * (v - u) := by
    rw [show gridAngle k m v - gridAngle k m u = ((k : ℝ) * Real.pi / 2) * (v - u) by
      dsimp only [gridAngle]; ring,
      abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr huv))]
  have hc : ‖(dc : ℂ) • vGrid m‖ ≤ ((k : ℝ) * Real.pi / 2) * (v - u) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (opNorm_isometry_le_one (hiso m)) (abs_nonneg dc),
      Real.abs_cos_sub_cos_le (gridAngle k m v) (gridAngle k m u)]
  have hs : ‖(ds : ℂ) • vGrid (m + 1)‖ ≤ ((k : ℝ) * Real.pi / 2) * (v - u) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (opNorm_isometry_le_one (hiso (m + 1))) (abs_nonneg ds),
      Real.abs_sin_sub_sin_le (gridAngle k m v) (gridAngle k m u)]
  linarith [norm_add_le ((dc : ℂ) • vGrid m) ((ds : ℂ) • vGrid (m + 1))]

private lemma isometry_trigInterp_of_ortho {k : ℕ} (hk : 1 ≤ k) {vGrid : ℕ → (X →L[ℂ] H)}
    (hiso : ∀ j, Isometry (vGrid j)) (horth : ∀ j x y, ⟪vGrid j x, vGrid (j + 1) y⟫_ℂ = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Isometry (trigInterp k vGrid s) := by
  obtain ⟨m, hm, hlo, hhi⟩ := exists_subinterval_of_mem_Icc hk hs
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  rw [trigInterp_eq_on_subinterval hk vGrid hm hlo hhi]
  let c : ℝ := Real.cos (gridAngle k m s); let σ : ℝ := Real.sin (gridAngle k m s)
  have horth_smul : ⟪(c : ℂ) • vGrid m x, (σ : ℂ) • vGrid (m + 1) x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth m x x, mul_zero, mul_zero]
  have hsq : ‖((c : ℂ) • vGrid m + (σ : ℂ) • vGrid (m + 1)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [add_apply, smul_apply]
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_smul
    rw [show ‖(c : ℂ) • vGrid m x + (σ : ℂ) • vGrid (m + 1) x‖ ^ 2 =
      ‖(c : ℂ) • vGrid m x‖ ^ 2 + ‖(σ : ℂ) • vGrid (m + 1) x‖ ^ 2 by nlinarith,
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, (hiso m).norm_map_of_map_zero (map_zero _) x,
      (hiso (m + 1)).norm_map_of_map_zero (map_zero _) x, mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq (gridAngle k m s)]
  nlinarith [norm_nonneg (((c : ℂ) • vGrid m + (σ : ℂ) • vGrid (m + 1)) x), norm_nonneg x]

private lemma compression_trigInterp_subinterval_eq [CompleteSpace H] [CompleteSpace X]
    {k : ℕ} (hk : 1 ≤ k) (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {vGrid : ℕ → (X →L[ℂ] H)}
    (hcomp : ∀ j, (A (gridPoint hk j)).compression (vGrid j) = D (gridPoint hk j))
    (horthA1 : ∀ j x y, ⟪A (gridPoint hk j) (vGrid j x), vGrid (j + 1) y⟫_ℂ = 0)
    (horthA2 : ∀ j x y, ⟪vGrid j x, A (gridPoint hk j) (vGrid (j + 1) y)⟫_ℂ = 0)
    {m : ℕ} (hm : m < k) {t : Set.Icc (0 : ℝ) 1}
    (hlo : (m : ℝ) / (k : ℝ) ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ)) :
    (A t).compression (trigInterp k vGrid t) = D (gridPoint hk m) +
      ((Real.sin (gridAngle k m t) ^ 2 : ℝ) : ℂ) •
        (D (gridPoint hk (m + 1)) - D (gridPoint hk m)) +
      ((Real.sin (gridAngle k m t) ^ 2 : ℝ) : ℂ) •
        (A (gridPoint hk m) - A (gridPoint hk (m + 1))).compression (vGrid (m + 1)) +
      (A t - A (gridPoint hk m)).compression (trigInterp k vGrid t) := by
  let W : X →L[ℂ] H := trigInterp k vGrid t
  let c : ℝ := Real.cos (gridAngle k m t); let σ : ℝ := Real.sin (gridAngle k m t)
  have hAtm : (A (gridPoint hk m)).compression W =
      ((c ^ 2 : ℝ) : ℂ) • (A (gridPoint hk m)).compression (vGrid m) +
        ((σ ^ 2 : ℝ) : ℂ) • (A (gridPoint hk m)).compression (vGrid (m + 1)) := by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    have hc1 : ⟪vGrid (m + 1) y, A (gridPoint hk m) (vGrid m x)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horthA1 m x y, map_zero]
    rw [ContinuousLinearMap.inner_compression_apply,
      show W = (c : ℂ) • vGrid m + (σ : ℂ) • vGrid (m + 1) from
        trigInterp_eq_on_subinterval hk vGrid hm hlo hhi]
    simp only [add_apply, smul_apply, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ContinuousLinearMap.inner_compression_apply, hc1, horthA2 m y x, mul_zero, add_zero,
      zero_add]
    push_cast; ring
  change (A t).compression W = D (gridPoint hk m) +
    ((σ ^ 2 : ℝ) : ℂ) • (D (gridPoint hk (m + 1)) - D (gridPoint hk m)) +
    ((σ ^ 2 : ℝ) : ℂ) •
      (A (gridPoint hk m) - A (gridPoint hk (m + 1))).compression (vGrid (m + 1)) +
    (A t - A (gridPoint hk m)).compression W
  rw [show (A t).compression W =
      (A (gridPoint hk m)).compression W + (A t - A (gridPoint hk m)).compression W by
    conv_lhs => rw [show A t = A (gridPoint hk m) + (A t - A (gridPoint hk m)) by abel]
    rw [ContinuousLinearMap.compression_add], hAtm,
    show (A (gridPoint hk m)).compression (vGrid (m + 1)) = D (gridPoint hk (m + 1)) +
      (A (gridPoint hk m) - A (gridPoint hk (m + 1))).compression (vGrid (m + 1)) by
      rw [ContinuousLinearMap.compression_sub, hcomp (m + 1), add_sub_cancel],
    hcomp m, show ((c ^ 2 : ℝ) : ℂ) = 1 - ((σ ^ 2 : ℝ) : ℂ) by
      rw [show c ^ 2 = 1 - σ ^ 2 by linarith [Real.cos_sq_add_sin_sq (gridAngle k m t)]]
      push_cast; ring]; module

end TrigGridInterpolation

/-! ### Approximate Finite-Dimensional Isometric Compression Theorem -/

section ApproxCompressionTheorem

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

private noncomputable def l2BaseGridOp
    (A : H →L[ℂ] H) (hA : (0 : ℂ) ∈ interior A.essentialNumericalRange) (D : X →L[ℂ] X)
    (hD : ‖D‖ < Metric.infDist (0 : ℂ) (frontier A.essentialNumericalRange))
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    { W : X →L[ℂ] H // Isometry W ∧ (∀ x, W x ∈ L) ∧ A.compression W = D } := by
  have : ProperSpace X := FiniteDimensional.proper_rclike ℂ X
  let hex := isometry_compression_ball_subset_essentialNumericalRange A
    ((norm_nonneg D).trans_lt hD)
    (Convex.ball_subset_of_le_infDist_frontier A.isCompact_essentialNumericalRange hA le_rfl)
    D hD L hL
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def l2NextGridOp
    (A_prev A_curr : H →L[ℂ] H) (hA_curr : (0 : ℂ) ∈ interior A_curr.essentialNumericalRange)
    (D_curr : X →L[ℂ] X)
    (hD_curr : ‖D_curr‖ < Metric.infDist (0 : ℂ) (frontier A_curr.essentialNumericalRange))
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (W_prev : X →L[ℂ] H) :
    { W : X →L[ℂ] H // Isometry W ∧ (∀ x, W x ∈ L) ∧ A_curr.compression W = D_curr ∧
      (∀ x y, ⟪W_prev x, W y⟫_ℂ = 0) ∧ (∀ x y, ⟪A_prev (W_prev x), W y⟫_ℂ = 0) ∧
      (∀ x y, ⟪W_prev x, A_prev (W y)⟫_ℂ = 0) } := by
  have : ProperSpace X := FiniteDimensional.proper_rclike ℂ X
  let F : Submodule ℂ H := LinearMap.range W_prev.toLinearMap ⊔
    LinearMap.range (A_prev.comp W_prev).toLinearMap ⊔
    LinearMap.range ((ContinuousLinearMap.adjoint A_prev).comp W_prev).toLinearMap
  have : FiniteDimensional ℂ F := by
    have : FiniteDimensional ℂ (LinearMap.range W_prev.toLinearMap) :=
      LinearMap.finiteDimensional_range _
    have : FiniteDimensional ℂ (LinearMap.range (A_prev.comp W_prev).toLinearMap) :=
      LinearMap.finiteDimensional_range _
    have : FiniteDimensional ℂ
        (LinearMap.range ((ContinuousLinearMap.adjoint A_prev).comp W_prev).toLinearMap) :=
      LinearMap.finiteDimensional_range _
    infer_instance
  have : FiniteDimensional ℂ (H ⧸ Fᗮ) := finiteDimensional_quotient_orthogonal_subspace F
  have : FiniteDimensional ℂ (H ⧸ (L ⊓ Fᗮ)) := finiteDimensional_quotient_inf
  let hex := isometry_compression_ball_subset_essentialNumericalRange A_curr
    ((norm_nonneg D_curr).trans_lt hD_curr)
    (Convex.ball_subset_of_le_infDist_frontier A_curr.isCompact_essentialNumericalRange
      hA_curr le_rfl) D_curr hD_curr (L ⊓ Fᗮ) (hL.inter F.isClosed_orthogonal)
  let hW := Classical.choose_spec hex
  refine ⟨Classical.choose hex, hW.1, fun x ↦ (hW.2.1 x).1, hW.2.2,
    fun x y ↦ (hW.2.1 y).2 (W_prev x) (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, rfl⟩)),
    fun x y ↦ (hW.2.1 y).2 (A_prev (W_prev x))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨x, rfl⟩)), fun x y ↦ ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (hW.2.1 y).2 _ (Submodule.mem_sup_right ⟨x, rfl⟩)

private lemma norm_sub_le_of_modulus_mesh {E : Type*} [SeminormedAddCommGroup E]
    {G : C(Set.Icc (0 : ℝ) 1, E)} {δ : ℝ → ℝ} (hδ : HasModulusOfContinuity G δ)
    {η B : ℝ} (hmesh : δ η ≤ B) {t₁ t₂ : Set.Icc (0 : ℝ) 1} (hdist : dist t₁ t₂ ≤ η) :
    ‖G t₁ - G t₂‖ ≤ B :=
  dist_eq_norm (G t₁) (G t₂) ▸
    (hδ.dist_le t₁ t₂).trans ((hδ.1.mono dist_nonneg hdist).trans hmesh)

/-- Approximate finite-dimensional isometric compression theorem on `[0, 1]` tracking arbitrary
moduli of continuity `δ_A` and `δ_D` for `A` and `D` with Lipschitz bound `l2LipBound ε δ_A δ_D`
and operator-norm-free compression modulus `l2CompModulus ε δ_A δ_D`. -/
theorem approx_finiteDim_compression_lip_of_modulus
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD : ∀ t, ‖D t‖ < Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange))
    {ε : ℝ} (hε : 0 < ε) (L : Submodule ℂ H) (hL : IsClosed (L : Set H))
    [FiniteDimensional ℂ (H ⧸ L)] {δ_A δ_D : ℝ → ℝ}
    (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V t)) ∧
      HasLipBoundOn (fun s ↦ V (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1)
        (l2LipBound ε δ_A δ_D) ∧
      (closedSpanOpRange V ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V)) ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) ∧
      HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) (l2CompModulus ε δ_A δ_D) := by
  let k : ℕ := l2GridStep ε δ_A δ_D; have hk : 1 ≤ k := one_le_l2GridStep ε δ_A δ_D
  have hk_pos : (0 : ℝ) < k := by positivity
  obtain ⟨hA_mesh, hD_mesh⟩ := l2GridStep_spec hε hδA.1 hδD.1
  let baseStep := l2BaseGridOp (A (gridPoint hk 0)) (hA _) (D (gridPoint hk 0)) (hD _) L hL
  let nextStep (n : ℕ) (prev : X →L[ℂ] H) := l2NextGridOp (A (gridPoint hk n))
    (A (gridPoint hk (n + 1))) (hA _) (D (gridPoint hk (n + 1))) (hD _) L hL prev
  let vGrid : ℕ → (X →L[ℂ] H) := fun j ↦ Nat.rec baseStep.1 (fun n prev ↦ (nextStep n prev).1) j
  have hGrid : ∀ j, Isometry (vGrid j) ∧ (∀ x, vGrid j x ∈ L) ∧
      (A (gridPoint hk j)).compression (vGrid j) = D (gridPoint hk j) := fun j ↦ by
    cases j with
    | zero => exact baseStep.2
    | succ n => have hs := (nextStep n (vGrid n)).2; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hiso : ∀ j, Isometry (vGrid j) := fun j ↦ (hGrid j).1
  have hcomp : ∀ j, (A (gridPoint hk j)).compression (vGrid j) = D (gridPoint hk j) :=
    fun j ↦ (hGrid j).2.2
  have horth : ∀ j x y, ⟪vGrid j x, vGrid (j + 1) y⟫_ℂ = 0 :=
    fun j ↦ (nextStep j (vGrid j)).2.2.2.2.1
  have horthA1 : ∀ j x y, ⟪A (gridPoint hk j) (vGrid j x), vGrid (j + 1) y⟫_ℂ = 0 :=
    fun j ↦ (nextStep j (vGrid j)).2.2.2.2.2.1
  have horthA2 : ∀ j x y, ⟪vGrid j x, A (gridPoint hk j) (vGrid (j + 1) y)⟫_ℂ = 0 :=
    fun j ↦ (nextStep j (vGrid j)).2.2.2.2.2.2
  have hlip_raw : HasLipBoundOn (trigInterp k vGrid) (Set.Icc 0 1) (l2LipBound ε δ_A δ_D) :=
    hasLipBoundOn_trigInterp hk hiso
  let V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) :=
    ⟨fun t ↦ trigInterp k vGrid t.1, hlip_raw.continuousOn.domRestrict⟩
  have hV_apply : ∀ t, V t = trigInterp k vGrid t.1 := fun _ ↦ rfl
  have hV_proj : (fun s ↦ V (Set.projIcc 0 1 zero_le_one s)) = trigInterp k vGrid := by
    ext s x; exact DFunLike.congr_fun (trigInterp_projIcc k vGrid s) x
  have hV_iso : ∀ t, Isometry (V t) := fun t ↦ isometry_trigInterp_of_ortho hk hiso horth t.2
  let F_span : Submodule ℂ H := finPrefixSup (fun i ↦ LinearMap.range (vGrid i).toLinearMap) k
  have : FiniteDimensional ℂ F_span :=
    finiteDimensional_finPrefixSup _ (fun _ ↦ LinearMap.finiteDimensional_range _) k
  have hV_in : ∀ t x, V t x ∈ L ∧ V t x ∈ F_span := fun t x ↦ by
    obtain ⟨m, hm, hlo, hhi⟩ := exists_subinterval_of_mem_Icc hk t.2
    rw [hV_apply, trigInterp_eq_on_subinterval hk vGrid hm hlo hhi]; simp only [add_apply,
      smul_apply]
    exact ⟨L.add_mem (L.smul_mem _ ((hGrid m).2.1 x)) (L.smul_mem _ ((hGrid (m + 1)).2.1 x)),
      F_span.add_mem (F_span.smul_mem _ (le_finPrefixSup _ hm.le ⟨x, rfl⟩))
        (F_span.smul_mem _ (le_finPrefixSup _ hm ⟨x, rfl⟩))⟩
  have hsub_diff : ∀ {m : ℕ} (hm : m < k) {t t' : Set.Icc (0 : ℝ) 1},
      (m : ℝ) / (k : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) →
      (m : ℝ) / (k : ℝ) ≤ (t' : ℝ) → (t' : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) →
      ‖(A t').compression (V t') - (A t).compression (V t)‖ ≤
        ε * ((k : ℝ) * Real.pi) * |(t' : ℝ) - (t : ℝ)| + δ_A |(t' : ℝ) - (t : ℝ)| := by
    intro m hm t t' ht_lo ht_hi ht'_lo ht'_hi
    let tm := gridPoint hk m; let tm1 := gridPoint hk (m + 1)
    have hAtm_tm1 := norm_sub_le_of_modulus_mesh hδA hA_mesh (dist_gridPoint_succ_le hk hm)
    have hDtm1_tm := norm_sub_le_of_modulus_mesh hδD hD_mesh
      (by rw [dist_comm]; exact dist_gridPoint_succ_le hk hm)
    have hAt_tm := norm_sub_le_of_modulus_mesh hδA hA_mesh
      (by rw [dist_comm]; exact (dist_subinterval_gridPoint_le hk hm ht_lo ht_hi).1)
    rw [hV_apply t', hV_apply t,
      compression_trigInterp_subinterval_eq hk A D hcomp horthA1 horthA2 hm ht'_lo ht'_hi,
      compression_trigInterp_subinterval_eq hk A D hcomp horthA1 horthA2 hm ht_lo ht_hi]
    let σ := Real.sin (gridAngle k m t); let σ' := Real.sin (gridAngle k m t')
    let Wt := trigInterp k vGrid t; let Wt' := trigInterp k vGrid t'
    let d : ℝ := |(t' : ℝ) - (t : ℝ)|
    have hsin_sq : |σ' ^ 2 - σ ^ 2| ≤ ((k : ℝ) * Real.pi) * d := by
      have hsum2 : |σ' + σ| ≤ 2 := by
        linarith [abs_add_le σ' σ, Real.abs_sin_le_one (gridAngle k m t'),
          Real.abs_sin_le_one (gridAngle k m t)]
      have hsub_sin : |σ' - σ| ≤ ((k : ℝ) * Real.pi / 2) * d :=
        (Real.abs_sin_sub_sin_le _ _).trans_eq (by
          rw [show gridAngle k m t' - gridAngle k m t =
            ((k : ℝ) * Real.pi / 2) * ((t' : ℝ) - (t : ℝ)) by dsimp only [gridAngle]; ring,
            abs_mul, abs_of_pos (by positivity)])
      rw [show |σ' ^ 2 - σ ^ 2| = |σ' + σ| * |σ' - σ| by rw [← abs_mul]; congr 1; ring]
      nlinarith [mul_le_mul hsum2 hsub_sin (abs_nonneg _) zero_le_two]
    let term₁ := ((σ' ^ 2 - σ ^ 2 : ℝ) : ℂ) • (D tm1 - D tm)
    let term₂ := ((σ' ^ 2 - σ ^ 2 : ℝ) : ℂ) • (A tm - A tm1).compression (vGrid (m + 1))
    let term₃ := (A t' - A t).compression Wt'
    let term₄ := (A t - A tm).compression Wt' - (A t - A tm).compression Wt
    rw [show (D tm + ((σ' ^ 2 : ℝ) : ℂ) • (D tm1 - D tm) +
        ((σ' ^ 2 : ℝ) : ℂ) • (A tm - A tm1).compression (vGrid (m + 1)) +
        (A t' - A tm).compression Wt') - (D tm + ((σ ^ 2 : ℝ) : ℂ) • (D tm1 - D tm) +
        ((σ ^ 2 : ℝ) : ℂ) • (A tm - A tm1).compression (vGrid (m + 1)) +
        (A t - A tm).compression Wt) = term₁ + term₂ + term₃ + term₄ by
      dsimp only [term₁, term₂, term₃, term₄]
      rw [show (A t' - A tm).compression Wt' = (A t - A tm).compression Wt +
        (A t' - A t).compression Wt' +
        ((A t - A tm).compression Wt' - (A t - A tm).compression Wt) by
        rw [show A t' - A tm = (A t' - A t) + (A t - A tm) by abel,
          ContinuousLinearMap.compression_add]; abel]; push_cast; module]
    have hkp_nn : (0 : ℝ) ≤ (k : ℝ) * Real.pi * d := by positivity
    have hb1 : ‖term₁‖ ≤ (ε / 4) * ((k : ℝ) * Real.pi) * d := by
      dsimp only [term₁]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul hsin_sq hDtm1_tm (norm_nonneg _) hkp_nn]
    have hb2 : ‖term₂‖ ≤ (ε / 8) * ((k : ℝ) * Real.pi) * d := by
      dsimp only [term₂]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hc := (opNorm_compression_le_of_isometry (A tm - A tm1) (hiso (m + 1))).trans hAtm_tm1
      nlinarith [mul_le_mul hsin_sq hc (norm_nonneg _) hkp_nn]
    have hb3 : ‖term₃‖ ≤ δ_A d := (opNorm_compression_le_of_isometry _ (hV_iso t')).trans
      (by rw [← dist_eq_norm]; simpa [Subtype.dist_eq, Real.dist_eq, d] using hδA.dist_le t' t)
    have hb4 : ‖term₄‖ ≤ (2 * (ε / 8)) * ((k : ℝ) * Real.pi) * d := by
      have hlip : ‖Wt' - Wt‖ ≤ ((k : ℝ) * Real.pi) * d := hlip_raw.norm_sub_le t.2 t'.2
      have hc : ‖term₄‖ ≤ 2 * ‖A t - A tm‖ * ‖Wt' - Wt‖ :=
        opNorm_compression_sub_compression_le_of_isometry (A t - A tm)
          (isometry_trigInterp_of_ortho hk hiso horth t'.2)
          (isometry_trigInterp_of_ortho hk hiso horth t.2)
      nlinarith [mul_le_mul (show 2 * ‖A t - A tm‖ ≤ 2 * (ε / 8) by linarith) hlip
        (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * (ε / 8))]
    change ‖term₁ + term₂ + term₃ + term₄‖ ≤ ε * ((k : ℝ) * Real.pi) * d + δ_A d
    nlinarith [norm_add4_le term₁ term₂ term₃ term₄]
  have hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε := fun t ↦ by
    obtain ⟨m, hm, hlo, hhi⟩ := exists_subinterval_of_mem_Icc hk t.2
    obtain ⟨hd_m, hd_m1⟩ := dist_subinterval_gridPoint_le hk hm hlo hhi
    rw [hV_apply, compression_trigInterp_subinterval_eq hk A D hcomp horthA1 horthA2 hm hlo hhi]
    let tm := gridPoint hk m; let tm1 := gridPoint hk (m + 1)
    let c := Real.cos (gridAngle k m t.1); let σ := Real.sin (gridAngle k m t.1)
    let q₁ := ((c ^ 2 : ℝ) : ℂ) • (D tm - D t); let q₂ := ((σ ^ 2 : ℝ) : ℂ) • (D tm1 - D t)
    let q₃ := ((σ ^ 2 : ℝ) : ℂ) • (A tm - A tm1).compression (vGrid (m + 1))
    let q₄ := (A t - A tm).compression (trigInterp k vGrid t.1)
    have hcs : 1 - ((σ ^ 2 : ℝ) : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        show 1 - σ ^ 2 = c ^ 2 by linarith [Real.cos_sq_add_sin_sq (gridAngle k m t.1)]]
    rw [show (D tm + ((σ ^ 2 : ℝ) : ℂ) • (D tm1 - D tm) + q₃ + q₄) - D t =
      q₁ + q₂ + q₃ + q₄ by dsimp only [q₁, q₂]; rw [← hcs]; module]
    have hA1 := (opNorm_compression_le_of_isometry _ (hiso (m + 1))).trans
      (norm_sub_le_of_modulus_mesh hδA hA_mesh (dist_gridPoint_succ_le hk hm))
    have hA2 : ‖q₄‖ ≤ ε / 8 := (opNorm_compression_le_of_isometry _ (hV_iso t)).trans
      (norm_sub_le_of_modulus_mesh hδA hA_mesh (by rw [dist_comm]; exact hd_m))
    have hb1 : ‖q₁‖ ≤ c ^ 2 * (ε / 4) := by
      dsimp only [q₁]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_of_modulus_mesh hδD hD_mesh hd_m) (sq_nonneg c)
    have hb2 : ‖q₂‖ ≤ σ ^ 2 * (ε / 4) := by
      dsimp only [q₂]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg σ)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_of_modulus_mesh hδD hD_mesh hd_m1)
        (sq_nonneg σ)
    have hb3 : ‖q₃‖ ≤ ε / 8 := by
      dsimp only [q₃]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg σ)]
      nlinarith [sq_nonneg c, Real.cos_sq_add_sin_sq (gridAngle k m t.1),
        norm_nonneg ((A tm - A tm1).compression (vGrid (m + 1)))]
    nlinarith [Real.cos_sq_add_sin_sq (gridAngle k m t.1), norm_add4_le q₁ q₂ q₃ q₄]
  refine ⟨V, hV_iso, hV_proj ▸ hlip_raw, ⟨(closedSpanOpRange_le_iff V hL).mpr fun t x ↦
      (hV_in t x).1, finiteDimensional_closedSpanOpRange_of_le V
      ((closedSpanOpRange_le_iff V F_span.isClosed_of_finiteDimensional).mpr fun t x ↦
        (hV_in t x).2)⟩, hV_err, isModulusOfContinuity_l2CompModulus ε hδA.1 hδD.1,
    fun t₁ t₂ ↦ ?_⟩
  have hord : ∀ u v : Set.Icc (0 : ℝ) 1, (u : ℝ) ≤ (v : ℝ) →
      dist ((A v).compression (V v)) ((A u).compression (V u)) ≤
        l2CompModulus ε δ_A δ_D (dist v u) := fun u v huv ↦ by
    let r : ℝ := (v : ℝ) - (u : ℝ); have hr0 : 0 ≤ r := sub_nonneg.mpr huv
    have hdist_uv : dist v u = r := by rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hr0]
    rw [hdist_uv, dist_eq_norm, l2CompModulus_apply, max_eq_left hε.le]
    have hA_r := hδA.1.nonneg hr0; have hD_r := hδD.1.nonneg hr0
    by_cases hr_le : r ≤ 1 / (k : ℝ)
    · obtain ⟨m, hm, hu_lo, hu_hi⟩ := exists_subinterval_of_mem_Icc hk u.2
      by_cases hv_in : (v : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ)
      · have hsub := hsub_diff hm hu_lo hu_hi (hu_lo.trans huv) hv_in
        rw [abs_of_nonneg hr0] at hsub; rw [l2LipBound_def]
        linarith [show 0 ≤ ε * ((k : ℝ) * Real.pi) * r by positivity]
      · push Not at hv_in
        have hm1_lt : m + 1 < k := by
          by_contra hge
          rw [show m + 1 = k by omega, div_self hk_pos.ne'] at hv_in; linarith [v.2.2]
        let mid : Set.Icc (0 : ℝ) 1 := gridPoint hk (m + 1)
        have hmid_coe : (mid : ℝ) = ((m + 1 : ℕ) : ℝ) / (k : ℝ) := gridPoint_coe_of_le hk hm
        have hv_hi2 : (v : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / (k : ℝ) :=
          (show (v : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) by
            dsimp [r] at hr_le; linarith).trans_eq (by push_cast; field_simp [hk_pos.ne']; ring)
        have hsub1 := hsub_diff hm hu_lo hu_hi
          (by rw [hmid_coe]; exact hu_lo.trans hu_hi) (by rw [hmid_coe])
        have hsub2 := hsub_diff hm1_lt
          (by rw [hmid_coe]) (by rw [hmid_coe]; exact hv_in.le.trans hv_hi2) hv_in.le hv_hi2
        have hd1_nn : 0 ≤ (mid : ℝ) - (u : ℝ) := by rw [hmid_coe]; exact sub_nonneg.mpr hu_hi
        have hd2_nn : 0 ≤ (v : ℝ) - (mid : ℝ) := by rw [hmid_coe]; linarith
        rw [abs_of_nonneg hd1_nn] at hsub1; rw [abs_of_nonneg hd2_nn] at hsub2
        rw [l2LipBound_def]
        have htri : ‖(A v).compression (V v) - (A u).compression (V u)‖ ≤
            ‖(A v).compression (V v) - (A mid).compression (V mid)‖ +
              ‖(A mid).compression (V mid) - (A u).compression (V u)‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            ((A v).compression (V v) - (A mid).compression (V mid))
            ((A mid).compression (V mid) - (A u).compression (V u))
        linarith [hδA.1.mono hd1_nn (show (mid : ℝ) - (u : ℝ) ≤ r by dsimp [r]; linarith),
          hδA.1.mono hd2_nn (show (v : ℝ) - (mid : ℝ) ≤ r by dsimp [r]; linarith),
          show ε * ((k : ℝ) * Real.pi) * ((v : ℝ) - (mid : ℝ)) +
            ε * ((k : ℝ) * Real.pi) * ((mid : ℝ) - (u : ℝ)) =
            ε * ((k : ℝ) * Real.pi) * r by dsimp [r]; ring,
          show 0 ≤ ε * ((k : ℝ) * Real.pi) * r by positivity]
    · push Not at hr_le
      have hLr : 1 ≤ l2LipBound ε δ_A δ_D * r := (show 1 < (k : ℝ) * r by
        have hmul := mul_lt_mul_of_pos_left hr_le hk_pos
        rwa [mul_one_div_cancel hk_pos.ne'] at hmul).le.trans (by
          rw [l2LipBound_def, mul_assoc]; exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hr0 (by linarith [Real.two_le_pi])) hk_pos.le)
      have htri : ‖(A v).compression (V v) - (A u).compression (V u)‖ ≤
          ‖(A v).compression (V v) - D v‖ + ‖D v - D u‖ + ‖D u - (A u).compression (V u)‖ := by
        rw [show (A v).compression (V v) - (A u).compression (V u) =
          ((A v).compression (V v) - D v) + (D v - D u) + (D u - (A u).compression (V u)) by abel]
        exact norm_add3_le _ _ _
      linarith [hV_err v, (show ‖D u - (A u).compression (V u)‖ ≤ ε by
          rw [norm_sub_rev]; exact hV_err u),
        (show ‖D v - D u‖ ≤ δ_D r by
          rw [← dist_eq_norm]; simpa [hdist_uv] using hδD.dist_le v u),
        (show 2 * ε ≤ 2 * ε * l2LipBound ε δ_A δ_D * r by
          rw [mul_assoc (2 * ε)]; exact le_mul_of_one_le_right (by positivity) hLr)]
  exact (le_total (t₂ : ℝ) (t₁ : ℝ)).elim (hord t₂ t₁) fun h12 ↦ by
    rw [dist_comm ((A t₁).compression (V t₁)), dist_comm t₁ t₂]; exact hord t₁ t₂ h12

/-- Approximate finite-dimensional isometric compression theorem on `[0, 1]` with Lipschitz bound
`l2LipBound ε A.modulusOfContinuity D.modulusOfContinuity` and compression error at most `ε`. -/
theorem approx_finiteDim_compression_lip
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD : ∀ t, ‖D t‖ < Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange))
    {ε : ℝ} (hε : 0 < ε) (L : Submodule ℂ H) (hL : IsClosed (L : Set H))
    [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V t)) ∧
      HasLipBoundOn (fun s ↦ V (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1)
        (l2LipBound ε A.modulusOfContinuity D.modulusOfContinuity) ∧
      (closedSpanOpRange V ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V)) ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) := by
  obtain ⟨V, h1, h2, h3, h4, -⟩ := approx_finiteDim_compression_lip_of_modulus A hA D hD hε L hL
    (hasModulusOfContinuity_modulusOfContinuity A) (hasModulusOfContinuity_modulusOfContinuity D)
  exact ⟨V, h1, h2, h3, h4⟩

end ApproxCompressionTheorem

end Papers.arxiv_2512_15467
