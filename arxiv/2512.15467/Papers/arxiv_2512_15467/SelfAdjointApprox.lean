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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Approximate Finite-Dimensional Compressions of Self-Adjoint Operator Functions

Formalization of stationary continuous compressions and Lipschitz approximate finite-dimensional
compressions for operator-valued functions with self-adjoint values from Vladimir Müller and Yuri
Tomilov, *On regularity of compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».selfAdjoint_const_continuous_compression`: continuous isometric
  compression of a fixed self-adjoint operator `A` onto any continuous self-adjoint family `D(t)`
  on a separable Hilbert space with `spectrum ℝ (D t) ⊆ [a, b]` inside the real interior of
  `convexHull ℝ (realEssentialSpectrum A)`.
- `Papers.«arxiv-2512.15467».selfAdjoint_single_compression_finiteCodim`: single-operator
  finite-codimension isometric compression for self-adjoint operators.
- `Papers.«arxiv-2512.15467».saL2LipBound`, `Papers.«arxiv-2512.15467».saL2CompModulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_approx_finiteDim_compression_lip_of_modulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_approx_finiteDim_compression_lip`: Lipschitz approximate
  finite-dimensional compression with Lipschitz constant (and `‖A‖`-free compression modulus)
  controlled solely by `ε`, `δ_A`, and `δ_D`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 7 (`\label{selfdd}`, `lines 2039–2050`):
    `selfAdjoint_const_continuous_compression`, `selfAdjoint_single_compression_finiteCodim`.
  - Section 7 (`lines 1977–1991`): `saL2LipBound`, `saL2CompModulus`,
    `selfAdjoint_approx_finiteDim_compression_lip_of_modulus`,
    `selfAdjoint_approx_finiteDim_compression_lip`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace Papers.arxiv_2512_15467

/-! ### Stationary Continuous Compressions and Finite-Codimension Single-Point Compression -/

section StationarySelfAdjointCompression

private lemma not_finiteDimensional_of_nonempty_interior_realEssentialSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {x : ℝ}
    (hx : x ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A))) :
    ¬ FiniteDimensional ℂ H := by
  intro hfin
  have hempty : ContinuousLinearMap.realEssentialSpectrum A = ∅ := by
    ext r
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
    simp
  rw [hempty, convexHull_empty, interior_empty] at hx
  exact Set.notMem_empty x hx

private lemma isSelfAdjoint_compression {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (V : X →L[ℂ] H) :
    IsSelfAdjoint (A.compression V) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_compression, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

/-- If `A` is a bounded self-adjoint operator on a complex Hilbert space `H` with `a < b` and
`[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum A))`, then every continuous family
`D : C([0, 1], Z →L[ℂ] Z)` of self-adjoint operators on a separable Hilbert space `Z` with
`spectrum ℝ (D t) ⊆ [a, b]` admits a continuous family of isometries `W : C([0, 1], Z →L[ℂ] H)`
satisfying `A.compression (W t) = D t` for all `t ∈ [0, 1]`. -/
theorem selfAdjoint_const_continuous_compression
    {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {a b : ℝ} (hab : a < b)
    (hIcc : Set.Icc a b ⊆ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A)))
    (D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z))
    (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b) :
    ∃ W : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H),
      (∀ t, Isometry (W t)) ∧ ∀ t, A.compression (W t) = D t := by
  have hinf : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_nonempty_interior_realEssentialSpectrum (hIcc ⟨le_rfl, hab.le⟩)
  obtain ⟨H_a, H_b, hHa_cl, hHb_cl, hortho, hHa_inf, hHb_inf, hAa, hAb, hAab⟩ :=
    hA.exists_twoScalarBlock_of_Icc_subset_interior hinf hab hIcc
  obtain ⟨W, hW_iso, -, hW_comp⟩ :=
    ContinuousLinearMap.exists_continuous_isometry_compression_twoScalarBlock
      A hab H_a H_b hHa_cl hHb_cl hortho hHa_inf hHb_inf hAa hAb hAab D hD_sa hD_spec
  exact ⟨W, hW_iso, hW_comp⟩

/-- Single-operator finite-codimension compression for self-adjoint operators: if `A` is
self-adjoint with `a < b` and `[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum A))`, `X` is
a separable Hilbert space, `D₀ : X →L[ℂ] X` is self-adjoint with `spectrum ℝ D₀ ⊆ [a, b]`, and
`L ≤ H` is closed of finite codimension, then there exists an isometry `V₀ : X →L[ℂ] H` into `L`
with `A.compression V₀ = D₀`. -/
theorem selfAdjoint_single_compression_finiteCodim
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {a b : ℝ} (hab : a < b)
    (hIcc : Set.Icc a b ⊆ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A)))
    (D₀ : X →L[ℂ] X) (hD₀_sa : IsSelfAdjoint D₀) (hD₀_spec : spectrum ℝ D₀ ⊆ Set.Icc a b)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V₀ : X →L[ℂ] H, Isometry V₀ ∧ (∀ x, V₀ x ∈ L) ∧ A.compression V₀ = D₀ := by
  have : CompleteSpace L := hL.completeSpace_coe
  have hinf : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_nonempty_interior_realEssentialSpectrum (hIcc ⟨le_rfl, hab.le⟩)
  let AL : L →L[ℂ] L := A.compression L.subtypeL
  have hAL_sa : IsSelfAdjoint AL := isSelfAdjoint_compression hA L.subtypeL
  have hWe_eq : AL.essentialNumericalRange = A.essentialNumericalRange :=
    codim_a_compression A hL
  have hL_inf : ¬ FiniteDimensional ℂ L := by
    intro hfinL
    have hempty : A.essentialNumericalRange = ∅ := by
      rw [← hWe_eq]
      exact AL.essentialNumericalRange_eq_empty_of_finiteDimensional
    obtain ⟨z, hz⟩ := A.essentialNumericalRange_nonempty hinf
    rw [hempty] at hz
    exact Set.notMem_empty z hz
  have hconv_eq : convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum AL) =
      convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A) := by
    rw [hAL_sa.convexHull_realEssentialSpectrum_eq_Icc hL_inf,
      ← hAL_sa.ofReal_preimage_essentialNumericalRange_eq_Icc hL_inf, hWe_eq,
      hA.ofReal_preimage_essentialNumericalRange_eq_Icc hinf,
      ← hA.convexHull_realEssentialSpectrum_eq_Icc hinf]
  have hIcc_L : Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum AL)) := by
    rwa [hconv_eq]
  obtain ⟨W, hW_iso, hW_comp⟩ := selfAdjoint_const_continuous_compression hAL_sa hab hIcc_L
    (ContinuousMap.const (Set.Icc (0 : ℝ) 1) D₀) (fun _ ↦ hD₀_sa) (fun _ ↦ hD₀_spec)
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  refine ⟨L.subtypeL ∘L W t₀, L.subtypeₗᵢ.isometry.comp (hW_iso t₀), fun x ↦ (W t₀ x).2, ?_⟩
  rw [ContinuousLinearMap.compression_comp]
  exact hW_comp t₀

end StationarySelfAdjointCompression

/-! ### Lipschitz Approximate Finite-Dimensional Compressions -/

section LipschitzApproxCompression

private lemma finiteDimensional_quotient_inf {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M N : Submodule ℂ H}
    [FiniteDimensional ℂ (H ⧸ M)] [FiniteDimensional ℂ (H ⧸ N)] :
    FiniteDimensional ℂ (H ⧸ (M ⊓ N)) := by
  let f : H →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := M.mkQ.prod N.mkQ
  have hker : LinearMap.ker f = M ⊓ N := by ext x; simp [f]
  let g : (H ⧸ (M ⊓ N)) →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := Submodule.liftQ (M ⊓ N) f (by rw [← hker])
  exact FiniteDimensional.of_injective g <| by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]

private lemma finiteDimensional_quotient_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

private lemma opNorm_le_one_of_isometry {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : X →L[ℂ] H} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, (AddMonoidHomClass.isometry_iff_norm V).mp hV x]

private lemma opNorm_adjoint_comp_comp_le {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V W : X →L[ℂ] H} (hV : Isometry V) (hW : Isometry W) (B : H →L[ℂ] H) :
    ‖ContinuousLinearMap.adjoint V ∘L B ∘L W‖ ≤ ‖B‖ := by
  have hVa : ‖ContinuousLinearMap.adjoint V‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact opNorm_le_one_of_isometry hV
  have hWb : ‖W‖ ≤ 1 := opNorm_le_one_of_isometry hW
  calc ‖ContinuousLinearMap.adjoint V ∘L B ∘L W‖
      ≤ ‖ContinuousLinearMap.adjoint V‖ * ‖B ∘L W‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * ‖W‖) := mul_le_mul hVa (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖B‖ * 1) := by gcongr
    _ = ‖B‖ := by ring

private lemma opNorm_compression_le {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : X →L[ℂ] H} (hV : Isometry V) (B : H →L[ℂ] H) :
    ‖B.compression V‖ ≤ ‖B‖ := by
  rw [ContinuousLinearMap.compression_def]
  exact opNorm_adjoint_comp_comp_le hV hV B

private lemma isModulusOfContinuity_add {δ₁ δ₂ : ℝ → ℝ}
    (h₁ : IsModulusOfContinuity δ₁) (h₂ : IsModulusOfContinuity δ₂) :
    IsModulusOfContinuity (fun r ↦ δ₁ r + δ₂ r) :=
  ⟨fun s hs ↦ add_nonneg (h₁.nonneg hs) (h₂.nonneg hs),
    fun _ hs₁ _ _ h ↦ add_le_add (h₁.mono hs₁ h) (h₂.mono hs₁ h),
    by simp [h₁.map_zero, h₂.map_zero],
    by simpa using h₁.tendsto_zero.add h₂.tendsto_zero⟩

private lemma isModulusOfContinuity_const_mul {c : ℝ} (hc : 0 ≤ c) {δ : ℝ → ℝ}
    (hδ : IsModulusOfContinuity δ) : IsModulusOfContinuity (fun r ↦ c * δ r) :=
  ⟨fun s hs ↦ mul_nonneg hc (hδ.nonneg hs),
    fun _ hs₁ _ _ h ↦ mul_le_mul_of_nonneg_left (hδ.mono hs₁ h) hc,
    by simp [hδ.map_zero],
    by simpa using hδ.tendsto_zero.const_mul c⟩

/-- Subdivision step count `k ≥ 1` determined solely by `ε` and moduli `δ_A, δ_D` so that
`δ_A (1 / k) ≤ ε / 4` and `δ_D (1 / k) ≤ ε / 2`. -/
noncomputable def saL2StepCount (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 0 < k ∧ δ_A (1 / (k : ℝ)) ≤ ε / 4 ∧ δ_D (1 / (k : ℝ)) ≤ ε / 2
    then Nat.find h else 1

private lemma saL2StepCount_pos (ε : ℝ) (δ_A δ_D : ℝ → ℝ) :
    0 < saL2StepCount ε δ_A δ_D := by
  classical
  dsimp only [saL2StepCount]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.one_pos

private lemma saL2StepCount_spec {ε : ℝ} (hε : 0 < ε) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) :
    δ_A (1 / (saL2StepCount ε δ_A δ_D : ℝ)) ≤ ε / 4 ∧
      δ_D (1 / (saL2StepCount ε δ_A δ_D : ℝ)) ≤ ε / 2 := by
  classical
  obtain ⟨η₁, hη₁, hlt₁⟩ := hδA.exists_pos_lt (by positivity : 0 < ε / 4)
  obtain ⟨η₂, hη₂, hlt₂⟩ := hδD.exists_pos_lt (by positivity : 0 < ε / 2)
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk_pos_real : (0 : ℝ) < k := (by positivity : 0 < 1 / η).trans hk
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_pos_real
  have hinv_lt : 1 / (k : ℝ) < η := by
    rw [div_lt_iff₀ hk_pos_real]
    have hmul := mul_lt_mul_of_pos_right hk hη
    rwa [div_mul_cancel₀ _ hη.ne', mul_comm] at hmul
  have hex : ∃ m : ℕ, 0 < m ∧ δ_A (1 / (m : ℝ)) ≤ ε / 4 ∧ δ_D (1 / (m : ℝ)) ≤ ε / 2 :=
    ⟨k, hk_pos, (hlt₁ _ (by positivity) (hinv_lt.trans_le (min_le_left _ _))).le,
      (hlt₂ _ (by positivity) (hinv_lt.trans_le (min_le_right _ _))).le⟩
  dsimp only [saL2StepCount]
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exact absurd hex h

/-- Explicit Lipschitz constant `k * π` depending solely on `ε`, `δ_A`, and `δ_D` for the
approximate finite-dimensional compression in the self-adjoint setting. -/
noncomputable def saL2LipBound (ε : ℝ) (δ_A δ_D : ℝ → ℝ) : ℝ :=
  (saL2StepCount ε δ_A δ_D : ℝ) * Real.pi

/-- `saL2LipBound ε δ_A δ_D` is always strictly positive. -/
theorem saL2LipBound_pos (ε : ℝ) (δ_A δ_D : ℝ → ℝ) :
    0 < saL2LipBound ε δ_A δ_D :=
  mul_pos (Nat.cast_pos.mpr (saL2StepCount_pos ε δ_A δ_D)) Real.pi_pos

/-- Explicit `‖A‖`-free modulus of continuity of `t ↦ (A t).compression (V t)` produced by the
piecewise trigonometric compression construction, depending solely on `ε`, `δ_A`, and `δ_D`. -/
noncomputable def saL2CompModulus (ε : ℝ) (δ_A δ_D : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * saL2LipBound ε δ_A δ_D * max ε 0) * r + 8 * δ_A r + δ_D r

/-- Whenever `δ_A` and `δ_D` are moduli of continuity, `saL2CompModulus ε δ_A δ_D` is a modulus of
continuity. -/
theorem isModulusOfContinuity_saL2CompModulus (ε : ℝ) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (saL2CompModulus ε δ_A δ_D) := by
  have hC : 0 ≤ 2 * saL2LipBound ε δ_A δ_D * max ε 0 := by
    have := (saL2LipBound_pos ε δ_A δ_D).le; positivity
  exact isModulusOfContinuity_add
    (isModulusOfContinuity_add (isModulusOfContinuity_mul_left hC)
      (isModulusOfContinuity_const_mul (by norm_num) hδA)) hδD

private noncomputable def uSeg (k j : ℕ) (t : ℝ) : ℝ :=
  min (((j + 1 : ℕ) : ℝ) / (k : ℝ)) (max ((j : ℝ) / (k : ℝ)) t)

private noncomputable def θSeg (k j : ℕ) (t : ℝ) : ℝ :=
  (Real.pi / 2) * (k : ℝ) * (uSeg k j t - (j : ℝ) / (k : ℝ))

private lemma sum_uSeg_sub (k : ℕ) (hk : 0 < k) (t : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (uSeg k j t - (j : ℝ) / (k : ℝ)) =
      min ((m : ℝ) / (k : ℝ)) (max 0 t) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [uSeg]
    have ha : (0 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    have hab : (m : ℝ) / (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ m
    set a := (m : ℝ) / (k : ℝ); set b := ((m + 1 : ℕ) : ℝ) / (k : ℝ)
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_right h0]
      rcases le_total a t with ha' | ha' <;> rcases le_total b t with hb' | hb' <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, *] <;> linarith
    · rw [max_eq_left h0, max_eq_left (h0.trans ha), min_eq_right ha, min_eq_right hb,
        min_eq_right hab]; ring

private lemma θSeg_mono {k j : ℕ} {s t : ℝ} (hst : s ≤ t) :
    θSeg k j s ≤ θSeg k j t := by
  dsimp only [θSeg, uSeg]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (min_le_min_left _ (max_le_max_left _ hst)) _) (by positivity)

private lemma sum_abs_θSeg_sub (k : ℕ) (hk : 0 < k) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin k, |θSeg k j.1 t - θSeg k j.1 s| =
      (Real.pi / 2) * (k : ℝ) * |t - s| := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hval : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ j : Fin k, θSeg k j.1 x = (Real.pi / 2) * (k : ℝ) * x := fun x hx ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ θSeg k j x) k]
    dsimp only [θSeg]
    rw [← Finset.mul_sum, sum_uSeg_sub k hk x k, div_self hk_ne,
      max_eq_right hx.1, min_eq_right hx.2]
  rcases le_total s t with hst | hts
  · have hpos : ∀ j : Fin k, |θSeg k j.1 t - θSeg k j.1 s| = θSeg k j.1 t - θSeg k j.1 s :=
      fun j ↦ abs_of_nonneg (sub_nonneg.mpr (θSeg_mono hst))
    simp_rw [hpos, Finset.sum_sub_distrib, hval t ht, hval s hs,
      abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  · have hneg : ∀ j : Fin k, |θSeg k j.1 t - θSeg k j.1 s| = θSeg k j.1 s - θSeg k j.1 t :=
      fun j ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (θSeg_mono hts))]
    simp_rw [hneg, Finset.sum_sub_distrib, hval t ht, hval s hs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)]; ring

private lemma θSeg_of_le_left {k j : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ≤ (j : ℝ) / (k : ℝ)) :
    θSeg k j t = 0 := by
  have hle : (j : ℝ) / (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; gcongr; exact_mod_cast Nat.le_succ j
  dsimp only [θSeg, uSeg]; rw [max_eq_left ht, min_eq_right hle, sub_self, mul_zero]

private lemma θSeg_of_ge_right {k j : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ t) :
    θSeg k j t = Real.pi / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : (j : ℝ) / (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
    gcongr; exact_mod_cast Nat.le_succ j
  dsimp only [θSeg, uSeg]; rw [max_eq_right (hle.trans ht), min_eq_left ht]
  push_cast; field_simp [hk_pos.ne']; ring

private noncomputable def trigInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (v : ℕ → E) (t : ℝ) : E :=
  v 0 + ∑ j : Fin k,
    (((Real.cos (θSeg k j.1 t) - 1 : ℝ) : ℂ) • v j.1 +
      ((Real.sin (θSeg k j.1 t) : ℝ) : ℂ) • v (j.1 + 1))

private lemma trigInterp_eq_on_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} (hk : 0 < k) (v : ℕ → E) {m : ℕ} (hm : m < k) {t : ℝ}
    (ht_lo : (m : ℝ) / (k : ℝ) ≤ t) (ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ)) :
    trigInterp k v t =
      ((Real.cos (θSeg k m t) : ℝ) : ℂ) • v m +
        ((Real.sin (θSeg k m t) : ℝ) : ℂ) • v (m + 1) := by
  dsimp only [trigInterp]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    ((Real.cos (θSeg k j t) - 1 : ℝ) : ℂ) • v j +
      ((Real.sin (θSeg k j t) : ℝ) : ℂ) • v (j + 1)) k]
  have hsplit1 : Finset.range k = Finset.range ((m + 1) + (k - (m + 1))) := by
    congr 1; omega
  rw [hsplit1, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (k - (m + 1)),
      (((Real.cos (θSeg k (m + 1 + x) t) - 1 : ℝ) : ℂ) • v (m + 1 + x) +
        ((Real.sin (θSeg k (m + 1 + x) t) : ℝ) : ℂ) • v (m + 1 + x + 1)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hle : t ≤ ((m + 1 + x : ℕ) : ℝ) / (k : ℝ) := ht_hi.trans <| by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (m + 1) x) this.le
    rw [θSeg_of_le_left hk hle, Real.cos_zero, sub_self, Real.sin_zero]
    simp
  rw [htail, add_zero, Finset.sum_range_succ]
  have hhead : v 0 + ∑ j ∈ Finset.range m,
      (((Real.cos (θSeg k j t) - 1 : ℝ) : ℂ) • v j +
        ((Real.sin (θSeg k j t) : ℝ) : ℂ) • v (j + 1)) = v m := by
    have hterm : ∀ j ∈ Finset.range m,
        (((Real.cos (θSeg k j t) - 1 : ℝ) : ℂ) • v j +
          ((Real.sin (θSeg k j t) : ℝ) : ℂ) • v (j + 1)) = v (j + 1) - v j := by
      intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hge : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ t := by
        refine le_trans ?_ ht_lo
        have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        gcongr; exact_mod_cast Nat.succ_le_of_lt hj_lt
      rw [θSeg_of_ge_right hk hge, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [sub_eq_add_neg, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ v j) m]
    abel
  rw [← add_assoc, hhead]
  have h1 : v m + (((Real.cos (θSeg k m t) - 1 : ℝ) : ℂ) • v m +
      ((Real.sin (θSeg k m t) : ℝ) : ℂ) • v (m + 1)) =
      ((1 : ℂ) + ((Real.cos (θSeg k m t) - 1 : ℝ) : ℂ)) • v m +
        ((Real.sin (θSeg k m t) : ℝ) : ℂ) • v (m + 1) := by
    rw [add_smul, one_smul, add_assoc]
  rw [h1]
  congr 2
  push_cast
  ring

private lemma exists_subinterval_index {k : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let m := min (Nat.floor ((k : ℝ) * t)) (k - 1)
    m < k ∧ (m : ℝ) / (k : ℝ) ≤ t ∧ t ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
  intro m
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.one_pos), ?_, ?_⟩
  · rw [div_le_iff₀ hk_pos, mul_comm]
    calc (m : ℝ) ≤ (Nat.floor ((k : ℝ) * t) : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      _ ≤ (k : ℝ) * t := Nat.floor_le (mul_nonneg hk_pos.le ht.1)
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hfl : Nat.floor ((k : ℝ) * 1) = k := by rw [mul_one, Nat.floor_natCast]
      have hm_eq : m = k - 1 := by dsimp only [m]; rw [hfl]; exact Nat.min_eq_right (Nat.sub_le k 1)
      have hm1 : m + 1 = k := by omega
      rw [hm1, div_self hk_pos.ne']
    · have hkt_lt : (k : ℝ) * t < k := by simpa using mul_lt_mul_of_pos_left ht_lt hk_pos
      have hfl_lt : Nat.floor ((k : ℝ) * t) < k :=
        (Nat.floor_lt (mul_nonneg hk_pos.le ht.1)).mpr hkt_lt
      have hm_eq : m = Nat.floor ((k : ℝ) * t) := Nat.min_eq_left (by omega)
      rw [le_div_iff₀ hk_pos, mul_comm, hm_eq]
      exact_mod_cast (Nat.lt_floor_add_one ((k : ℝ) * t)).le

private noncomputable def saL2VertexSeq
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (tNode : ℕ → Set.Icc (0 : ℝ) 1) :
    (n : ℕ) → { Vn : X →L[ℂ] H //
      Isometry Vn ∧ (∀ x, Vn x ∈ L) ∧ (A (tNode n)).compression Vn = D (tNode n) }
  | 0 =>
    have : ProperSpace X := FiniteDimensional.proper ℂ X
    let hch := selfAdjoint_single_compression_finiteCodim (hA (tNode 0)) hab (hIcc (tNode 0))
      (D (tNode 0)) (hD_sa (tNode 0)) (hD_spec (tNode 0)) L hL
    ⟨Classical.choose hch, Classical.choose_spec hch⟩
  | n + 1 =>
    have : ProperSpace X := FiniteDimensional.proper ℂ X
    let prev := (saL2VertexSeq hA hab hIcc D hD_sa hD_spec L hL tNode n).1
    let F : Submodule ℂ H :=
      LinearMap.range (prev : X →ₗ[ℂ] H) ⊔
        LinearMap.range ((A (tNode n) ∘L prev) : X →ₗ[ℂ] H) ⊔
        LinearMap.range ((A (tNode (n + 1)) ∘L prev) : X →ₗ[ℂ] H)
    have : FiniteDimensional ℂ F := inferInstance
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) := finiteDimensional_quotient_orthogonal F
    have : FiniteDimensional ℂ (H ⧸ (L ⊓ Fᗮ)) := finiteDimensional_quotient_inf
    let hch := selfAdjoint_single_compression_finiteCodim (hA (tNode (n + 1))) hab
      (hIcc (tNode (n + 1))) (D (tNode (n + 1))) (hD_sa (tNode (n + 1)))
      (hD_spec (tNode (n + 1))) (L ⊓ Fᗮ) (hL.inter F.isClosed_orthogonal)
    let Vnext := Classical.choose hch
    have hspec := Classical.choose_spec hch
    ⟨Vnext, hspec.1, fun x ↦ (hspec.2.1 x).1, hspec.2.2⟩

private lemma saL2VertexSeq_ortho
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (tNode : ℕ → Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let v := fun m ↦ (saL2VertexSeq hA hab hIcc D hD_sa hD_spec L hL tNode m).1
    (∀ x y : X, ⟪v n x, v (n + 1) y⟫_ℂ = 0) ∧
      ContinuousLinearMap.adjoint (v (n + 1)) ∘L A (tNode n) ∘L v n = 0 ∧
      ContinuousLinearMap.adjoint (v n) ∘L A (tNode n) ∘L v (n + 1) = 0 ∧
      ContinuousLinearMap.adjoint (v (n + 1)) ∘L A (tNode (n + 1)) ∘L v n = 0 ∧
      ContinuousLinearMap.adjoint (v n) ∘L A (tNode (n + 1)) ∘L v (n + 1) = 0 := by
  have : ProperSpace X := FiniteDimensional.proper ℂ X
  intro v
  let prev := v n
  let F : Submodule ℂ H :=
    LinearMap.range (prev : X →ₗ[ℂ] H) ⊔
      LinearMap.range ((A (tNode n) ∘L prev) : X →ₗ[ℂ] H) ⊔
      LinearMap.range ((A (tNode (n + 1)) ∘L prev) : X →ₗ[ℂ] H)
  have hmemF : ∀ y : X, v (n + 1) y ∈ Fᗮ := by
    have : FiniteDimensional ℂ F := inferInstance
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) := finiteDimensional_quotient_orthogonal F
    have : FiniteDimensional ℂ (H ⧸ (L ⊓ Fᗮ)) := finiteDimensional_quotient_inf
    let hch := selfAdjoint_single_compression_finiteCodim (hA (tNode (n + 1))) hab
      (hIcc (tNode (n + 1))) (D (tNode (n + 1))) (hD_sa (tNode (n + 1)))
      (hD_spec (tNode (n + 1))) (L ⊓ Fᗮ) (hL.inter F.isClosed_orthogonal)
    exact fun y ↦ ((Classical.choose_spec hch).2.1 y).2
  have h1 : ∀ x y : X, ⟪v n x, v (n + 1) y⟫_ℂ = 0 := fun x y ↦
    (hmemF y) (v n x) (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, rfl⟩))
  have h2 : ∀ x y : X, ⟪v (n + 1) y, A (tNode n) (v n x)⟫_ℂ = 0 := fun x y ↦ by
    rw [← inner_conj_symm,
      (hmemF y) (A (tNode n) (v n x))
        (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨x, rfl⟩)),
      map_zero]
  have h3 : ∀ x y : X, ⟪v (n + 1) y, A (tNode (n + 1)) (v n x)⟫_ℂ = 0 := fun x y ↦ by
    rw [← inner_conj_symm,
      (hmemF y) (A (tNode (n + 1)) (v n x)) (Submodule.mem_sup_right ⟨x, rfl⟩), map_zero]
  have hzero_op : ∀ (T : H →L[ℂ] H), IsSelfAdjoint T →
      (∀ x y : X, ⟪v (n + 1) y, T (v n x)⟫_ℂ = 0) →
      ContinuousLinearMap.adjoint (v (n + 1)) ∘L T ∘L v n = 0 ∧
        ContinuousLinearMap.adjoint (v n) ∘L T ∘L v (n + 1) = 0 := by
    intro T hT hinner
    have ha : ContinuousLinearMap.adjoint (v (n + 1)) ∘L T ∘L v n = 0 := by
      ext x
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, hinner x y, zero_apply, inner_zero_right]
    refine ⟨ha, ?_⟩
    have hb : ContinuousLinearMap.adjoint
        (ContinuousLinearMap.adjoint (v (n + 1)) ∘L T ∘L v n) =
        ContinuousLinearMap.adjoint (v n) ∘L T ∘L v (n + 1) := by
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        hT.adjoint_eq, ContinuousLinearMap.comp_assoc]
    rw [← hb, ha, map_zero]
  obtain ⟨h2a, h2b⟩ := hzero_op (A (tNode n)) (hA (tNode n)) h2
  obtain ⟨h3a, h3b⟩ := hzero_op (A (tNode (n + 1))) (hA (tNode (n + 1))) h3
  exact ⟨h1, h2a, h2b, h3a, h3b⟩

private lemma compression_linear_comb_ortho {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (V₁ V₂ : X →L[ℂ] H) (c s : ℝ) :
    B.compression ((c : ℂ) • V₁ + (s : ℂ) • V₂) =
      ((c ^ 2 : ℝ) : ℂ) • B.compression V₁ +
        ((s ^ 2 : ℝ) : ℂ) • B.compression V₂ +
        ((c * s : ℝ) : ℂ) • (ContinuousLinearMap.adjoint V₁ ∘L B ∘L V₂) +
        ((s * c : ℝ) : ℂ) • (ContinuousLinearMap.adjoint V₂ ∘L B ∘L V₁) := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  simp only [ContinuousLinearMap.inner_compression_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

private lemma subinterval_compression_expansion {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (At Atj Atj1 : H →L[ℂ] H) (Dtj Dtj1 : X →L[ℂ] X) (Vj Vj1 : X →L[ℂ] H) (c s : ℝ)
    (hcomp0 : Atj.compression Vj = Dtj) (hcomp1 : Atj1.compression Vj1 = Dtj1)
    (ho1 : ContinuousLinearMap.adjoint Vj1 ∘L Atj ∘L Vj = 0)
    (ho2 : ContinuousLinearMap.adjoint Vj ∘L Atj1 ∘L Vj1 = 0) :
    At.compression ((c : ℂ) • Vj + (s : ℂ) • Vj1) =
      ((c ^ 2 : ℝ) : ℂ) • Dtj + ((s ^ 2 : ℝ) : ℂ) • Dtj1 +
        ((c ^ 2 : ℝ) : ℂ) • (At - Atj).compression Vj +
        ((s ^ 2 : ℝ) : ℂ) • (At - Atj1).compression Vj1 +
        ((c * s : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (At - Atj1) ∘L Vj1) +
        ((s * c : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (At - Atj) ∘L Vj) := by
  rw [compression_linear_comb_ortho]
  have h00 : At.compression Vj = Dtj + (At - Atj).compression Vj := by
    rw [ContinuousLinearMap.compression_sub, hcomp0, add_sub_cancel]
  have h11 : At.compression Vj1 = Dtj1 + (At - Atj1).compression Vj1 := by
    rw [ContinuousLinearMap.compression_sub, hcomp1, add_sub_cancel]
  have h01 : ContinuousLinearMap.adjoint Vj ∘L At ∘L Vj1 =
      ContinuousLinearMap.adjoint Vj ∘L (At - Atj1) ∘L Vj1 := by
    ext x; simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    have hx := DFunLike.congr_fun ho2 x
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hx
    rw [hx, sub_zero]
  have h10 : ContinuousLinearMap.adjoint Vj1 ∘L At ∘L Vj =
      ContinuousLinearMap.adjoint Vj1 ∘L (At - Atj) ∘L Vj := by
    ext x; simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    have hx := DFunLike.congr_fun ho1 x
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hx
    rw [hx, sub_zero]
  rw [h00, h11, h01, h10, smul_add, smul_add]
  abel

private lemma norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g₁ g₂ : ℝ) (B₁ B₂ : E) {M K δ : ℝ} (hg₁ : |g₁| ≤ 1)
    (hg_diff : |g₂ - g₁| ≤ M) (hB₂ : ‖B₂‖ ≤ K) (hB_diff : ‖B₂ - B₁‖ ≤ δ) :
    ‖(g₂ : ℂ) • B₂ - (g₁ : ℂ) • B₁‖ ≤ M * K + δ := by
  have hsplit : (g₂ : ℂ) • B₂ - (g₁ : ℂ) • B₁ =
      ((g₂ - g₁ : ℝ) : ℂ) • B₂ + (g₁ : ℂ) • (B₂ - B₁) := by
    push_cast; rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  calc ‖((g₂ - g₁ : ℝ) : ℂ) • B₂ + (g₁ : ℂ) • (B₂ - B₁)‖
      ≤ ‖((g₂ - g₁ : ℝ) : ℂ) • B₂‖ + ‖(g₁ : ℂ) • (B₂ - B₁)‖ := norm_add_le _ _
    _ = |g₂ - g₁| * ‖B₂‖ + |g₁| * ‖B₂ - B₁‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ M * K + 1 * δ := add_le_add
        (mul_le_mul hg_diff hB₂ (norm_nonneg _) ((abs_nonneg _).trans hg_diff))
        (mul_le_mul hg₁ hB_diff (norm_nonneg _) zero_le_one)
    _ = M * K + δ := by ring

private lemma subinterval_compression_err_bound {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {At Atj Atj1 : H →L[ℂ] H} {Dt Dtj Dtj1 : X →L[ℂ] X} {Vj Vj1 : X →L[ℂ] H}
    (hVj : Isometry Vj) (hVj1 : Isometry Vj1) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hcomp0 : Atj.compression Vj = Dtj) (hcomp1 : Atj1.compression Vj1 = Dtj1)
    (ho1 : ContinuousLinearMap.adjoint Vj1 ∘L Atj ∘L Vj = 0)
    (ho2 : ContinuousLinearMap.adjoint Vj ∘L Atj1 ∘L Vj1 = 0)
    {ε : ℝ} (hA0 : ‖At - Atj‖ ≤ ε / 4) (hA1 : ‖At - Atj1‖ ≤ ε / 4)
    (hD0 : ‖Dtj - Dt‖ ≤ ε / 2) (hD1 : ‖Dtj1 - Dt‖ ≤ ε / 2) :
    ‖At.compression ((c : ℂ) • Vj + (s : ℂ) • Vj1) - Dt‖ ≤ ε := by
  have hexp := subinterval_compression_expansion At Atj Atj1 Dtj Dtj1 Vj Vj1 c s
    hcomp0 hcomp1 ho1 ho2
  have hDcomb : ((c ^ 2 : ℝ) : ℂ) • Dtj + ((s ^ 2 : ℝ) : ℂ) • Dtj1 - Dt =
      ((c ^ 2 : ℝ) : ℂ) • (Dtj - Dt) + ((s ^ 2 : ℝ) : ℂ) • (Dtj1 - Dt) := by
    have h1 : (1 : ℂ) = ((c ^ 2 : ℝ) : ℂ) + ((s ^ 2 : ℝ) : ℂ) := by exact_mod_cast hcs.symm
    conv_lhs => rw [← one_smul ℂ Dt, h1, add_smul]
    simp only [smul_sub]; abel
  set P := ((c ^ 2 : ℝ) : ℂ) • (Dtj - Dt) + ((s ^ 2 : ℝ) : ℂ) • (Dtj1 - Dt)
  set Q1 := ((c ^ 2 : ℝ) : ℂ) • (At - Atj).compression Vj
  set Q2 := ((s ^ 2 : ℝ) : ℂ) • (At - Atj1).compression Vj1
  set Q3 := ((c * s : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (At - Atj1) ∘L Vj1)
  set Q4 := ((s * c : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (At - Atj) ∘L Vj)
  have hsplit : At.compression ((c : ℂ) • Vj + (s : ℂ) • Vj1) - Dt =
      P + (Q1 + Q2 + Q3 + Q4) := by
    rw [hexp, ← hDcomb]; abel
  rw [hsplit]
  have hP : ‖P‖ ≤ ε / 2 := by
    calc ‖P‖ ≤ ‖((c ^ 2 : ℝ) : ℂ) • (Dtj - Dt)‖ + ‖((s ^ 2 : ℝ) : ℂ) • (Dtj1 - Dt)‖ :=
          norm_add_le _ _
      _ = c ^ 2 * ‖Dtj - Dt‖ + s ^ 2 * ‖Dtj1 - Dt‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg c), Real.norm_of_nonneg (sq_nonneg s)]
      _ ≤ c ^ 2 * (ε / 2) + s ^ 2 * (ε / 2) := by gcongr
      _ = ε / 2 := by linear_combination (ε / 2) * hcs
  have hQ1 : ‖Q1‖ ≤ c ^ 2 * (ε / 4) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left ((opNorm_compression_le hVj _).trans hA0) (sq_nonneg c)
  have hQ2 : ‖Q2‖ ≤ s ^ 2 * (ε / 4) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left ((opNorm_compression_le hVj1 _).trans hA1) (sq_nonneg s)
  have hQ3 : ‖Q3‖ ≤ (|c| * |s|) * (ε / 4) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((opNorm_adjoint_comp_comp_le hVj hVj1 _).trans hA1) (by positivity)
  have hQ4 : ‖Q4‖ ≤ (|s| * |c|) * (ε / 4) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((opNorm_adjoint_comp_comp_le hVj1 hVj _).trans hA0) (by positivity)
  have h2cs : 2 * (|c| * |s|) ≤ 1 := by
    have hsq : 0 ≤ (|c| - |s|) ^ 2 := sq_nonneg _
    have habs_sq : |c| ^ 2 + |s| ^ 2 = 1 := by simpa [sq_abs] using hcs
    nlinarith
  have hε0 : 0 ≤ ε := by linarith [norm_nonneg (At - Atj)]
  have hQ : ‖Q1 + Q2 + Q3 + Q4‖ ≤ ε / 2 := by
    have htri : ‖Q1 + Q2 + Q3 + Q4‖ ≤ ‖Q1‖ + ‖Q2‖ + ‖Q3‖ + ‖Q4‖ :=
      (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
        (norm_add_le _ _) le_rfl) le_rfl
    nlinarith
  exact (norm_add_le _ _).trans (by linarith)

private lemma subinterval_compression_diff_bound {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ap Aq Atj Atj1 : H →L[ℂ] H} {Dtj Dtj1 : X →L[ℂ] X} {Vj Vj1 : X →L[ℂ] H}
    (hVj : Isometry Vj) (hVj1 : Isometry Vj1) (θp θq : ℝ)
    (hcomp0 : Atj.compression Vj = Dtj) (hcomp1 : Atj1.compression Vj1 = Dtj1)
    (ho1 : ContinuousLinearMap.adjoint Vj1 ∘L Atj ∘L Vj = 0)
    (ho2 : ContinuousLinearMap.adjoint Vj ∘L Atj1 ∘L Vj1 = 0)
    {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hθ : |θq - θp| ≤ M / 2)
    (hD_step : ‖Dtj1 - Dtj‖ ≤ ε / 2)
    (hAq0 : ‖Aq - Atj‖ ≤ ε / 4) (hAq1 : ‖Aq - Atj1‖ ≤ ε / 4)
    (hApq : ‖Aq - Ap‖ ≤ δ) :
    ‖Aq.compression (((Real.cos θq : ℝ) : ℂ) • Vj + ((Real.sin θq : ℝ) : ℂ) • Vj1) -
      Ap.compression (((Real.cos θp : ℝ) : ℂ) • Vj + ((Real.sin θp : ℝ) : ℂ) • Vj1)‖ ≤
      2 * M * ε + 4 * δ := by
  set cp := Real.cos θp; set sp := Real.sin θp
  set cq := Real.cos θq; set sq' := Real.sin θq
  have hcsq_diff : |cq ^ 2 - cp ^ 2| ≤ M := by
    have h1 : cq ^ 2 - cp ^ 2 = (cq + cp) * (cq - cp) := by ring
    rw [h1, abs_mul]
    have hsum : |cq + cp| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one θq, Real.abs_cos_le_one θp])
    have hdif : |cq - cp| ≤ M / 2 := (Real.abs_cos_sub_cos_le θq θp).trans hθ
    nlinarith [abs_nonneg (cq - cp)]
  have hssq_diff : |sq' ^ 2 - sp ^ 2| ≤ M := by
    have h : sq' ^ 2 - sp ^ 2 = -(cq ^ 2 - cp ^ 2) := by
      linear_combination Real.cos_sq_add_sin_sq θq - Real.cos_sq_add_sin_sq θp
    rwa [h, abs_neg]
  have hprod_diff : |cq * sq' - cp * sp| ≤ M := by
    have h1 : cq * sq' - cp * sp = (1 / 2) * (Real.sin (2 * θq) - Real.sin (2 * θp)) := by
      rw [Real.sin_two_mul, Real.sin_two_mul]; ring
    rw [h1, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have h2 : |Real.sin (2 * θq) - Real.sin (2 * θp)| ≤ 2 * |θq - θp| := by
      simpa [← mul_sub, abs_mul] using Real.abs_sin_sub_sin_le (2 * θq) (2 * θp)
    linarith
  have hexp_p := subinterval_compression_expansion Ap Atj Atj1 Dtj Dtj1 Vj Vj1 cp sp
    hcomp0 hcomp1 ho1 ho2
  have hexp_q := subinterval_compression_expansion Aq Atj Atj1 Dtj Dtj1 Vj Vj1 cq sq'
    hcomp0 hcomp1 ho1 ho2
  have hD_main : (((cq ^ 2 : ℝ) : ℂ) • Dtj + ((sq' ^ 2 : ℝ) : ℂ) • Dtj1) -
      (((cp ^ 2 : ℝ) : ℂ) • Dtj + ((sp ^ 2 : ℝ) : ℂ) • Dtj1) =
      ((sq' ^ 2 - sp ^ 2 : ℝ) : ℂ) • (Dtj1 - Dtj) := by
    have hc_eq : cq ^ 2 - cp ^ 2 = -(sq' ^ 2 - sp ^ 2) := by
      linear_combination Real.cos_sq_add_sin_sq θq - Real.cos_sq_add_sin_sq θp
    have h1 : (((cq ^ 2 : ℝ) : ℂ) • Dtj + ((sq' ^ 2 : ℝ) : ℂ) • Dtj1) -
        (((cp ^ 2 : ℝ) : ℂ) • Dtj + ((sp ^ 2 : ℝ) : ℂ) • Dtj1) =
        ((cq ^ 2 - cp ^ 2 : ℝ) : ℂ) • Dtj + ((sq' ^ 2 - sp ^ 2 : ℝ) : ℂ) • Dtj1 := by
      push_cast; simp only [sub_smul]; abel
    rw [h1, hc_eq]; push_cast; simp only [neg_smul, smul_sub]; abel
  have ht0 : ‖((sq' ^ 2 - sp ^ 2 : ℝ) : ℂ) • (Dtj1 - Dtj)‖ ≤ M * (ε / 2) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hssq_diff hD_step (norm_nonneg _) hM
  have hcp_le : |cp ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.cos_sq_add_sin_sq θp, sq_nonneg sp]
  have hsp_le : |sp ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.cos_sq_add_sin_sq θp, sq_nonneg cp]
  have hcsp_le : |cp * sp| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one θp, Real.abs_sin_le_one θp, abs_nonneg cp, abs_nonneg sp]
  have ht1 : ‖((cq ^ 2 : ℝ) : ℂ) • (Aq - Atj).compression Vj -
      ((cp ^ 2 : ℝ) : ℂ) • (Ap - Atj).compression Vj‖ ≤ M * (ε / 4) + δ :=
    norm_smul_sub_smul_le (cp ^ 2) (cq ^ 2) _ _ hcp_le hcsq_diff
      ((opNorm_compression_le hVj _).trans hAq0)
      (by rw [← ContinuousLinearMap.compression_sub, sub_sub_sub_cancel_right]
          exact (opNorm_compression_le hVj _).trans hApq)
  have ht2 : ‖((sq' ^ 2 : ℝ) : ℂ) • (Aq - Atj1).compression Vj1 -
      ((sp ^ 2 : ℝ) : ℂ) • (Ap - Atj1).compression Vj1‖ ≤ M * (ε / 4) + δ :=
    norm_smul_sub_smul_le (sp ^ 2) (sq' ^ 2) _ _ hsp_le hssq_diff
      ((opNorm_compression_le hVj1 _).trans hAq1)
      (by rw [← ContinuousLinearMap.compression_sub, sub_sub_sub_cancel_right]
          exact (opNorm_compression_le hVj1 _).trans hApq)
  have ht3 : ‖((cq * sq' : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Aq - Atj1) ∘L Vj1) -
      ((cp * sp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Ap - Atj1) ∘L Vj1)‖ ≤
      M * (ε / 4) + δ := by
    refine norm_smul_sub_smul_le (cp * sp) (cq * sq') _ _ hcsp_le hprod_diff
      ((opNorm_adjoint_comp_comp_le hVj hVj1 _).trans hAq1) ?_
    have hdiff_op : ContinuousLinearMap.adjoint Vj ∘L (Aq - Atj1) ∘L Vj1 -
        ContinuousLinearMap.adjoint Vj ∘L (Ap - Atj1) ∘L Vj1 =
        ContinuousLinearMap.adjoint Vj ∘L (Aq - Ap) ∘L Vj1 := by
      ext x; simp [sub_sub_sub_cancel_right]
    rw [hdiff_op]; exact (opNorm_adjoint_comp_comp_le hVj hVj1 _).trans hApq
  have ht4 : ‖((sq' * cq : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Aq - Atj) ∘L Vj) -
      ((sp * cp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Ap - Atj) ∘L Vj)‖ ≤
      M * (ε / 4) + δ := by
    refine norm_smul_sub_smul_le (sp * cp) (sq' * cq) _ _ (by rwa [mul_comm])
      (by rwa [mul_comm sq', mul_comm sp])
      ((opNorm_adjoint_comp_comp_le hVj1 hVj _).trans hAq0) ?_
    have hdiff_op : ContinuousLinearMap.adjoint Vj1 ∘L (Aq - Atj) ∘L Vj -
        ContinuousLinearMap.adjoint Vj1 ∘L (Ap - Atj) ∘L Vj =
        ContinuousLinearMap.adjoint Vj1 ∘L (Aq - Ap) ∘L Vj := by
      ext x; simp [sub_sub_sub_cancel_right]
    rw [hdiff_op]; exact (opNorm_adjoint_comp_comp_le hVj1 hVj _).trans hApq
  rw [hexp_p, hexp_q]
  set M0 := ((sq' ^ 2 - sp ^ 2 : ℝ) : ℂ) • (Dtj1 - Dtj)
  set M1 := ((cq ^ 2 : ℝ) : ℂ) • (Aq - Atj).compression Vj -
    ((cp ^ 2 : ℝ) : ℂ) • (Ap - Atj).compression Vj
  set M2 := ((sq' ^ 2 : ℝ) : ℂ) • (Aq - Atj1).compression Vj1 -
    ((sp ^ 2 : ℝ) : ℂ) • (Ap - Atj1).compression Vj1
  set M3 := ((cq * sq' : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Aq - Atj1) ∘L Vj1) -
    ((cp * sp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Ap - Atj1) ∘L Vj1)
  set M4 := ((sq' * cq : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Aq - Atj) ∘L Vj) -
    ((sp * cp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Ap - Atj) ∘L Vj)
  have hrearr : (((cq ^ 2 : ℝ) : ℂ) • Dtj + ((sq' ^ 2 : ℝ) : ℂ) • Dtj1 +
        ((cq ^ 2 : ℝ) : ℂ) • (Aq - Atj).compression Vj +
        ((sq' ^ 2 : ℝ) : ℂ) • (Aq - Atj1).compression Vj1 +
        ((cq * sq' : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Aq - Atj1) ∘L Vj1) +
        ((sq' * cq : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Aq - Atj) ∘L Vj)) -
      (((cp ^ 2 : ℝ) : ℂ) • Dtj + ((sp ^ 2 : ℝ) : ℂ) • Dtj1 +
        ((cp ^ 2 : ℝ) : ℂ) • (Ap - Atj).compression Vj +
        ((sp ^ 2 : ℝ) : ℂ) • (Ap - Atj1).compression Vj1 +
        ((cp * sp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj ∘L (Ap - Atj1) ∘L Vj1) +
        ((sp * cp : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Vj1 ∘L (Ap - Atj) ∘L Vj)) =
      M0 + M1 + M2 + M3 + M4 := by
    rw [← hD_main]; simp only [M1, M2, M3, M4]; abel
  rw [hrearr]
  have hsum_norm : ‖M0 + M1 + M2 + M3 + M4‖ ≤ ‖M0‖ + ‖M1‖ + ‖M2‖ + ‖M3‖ + ‖M4‖ :=
    (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  nlinarith

/-- Modulus-parameterized self-adjoint Lipschitz approximate finite-dimensional compression,
additionally recording the `‖A‖`-free compression modulus `saL2CompModulus ε δ_A δ_D` of
`t ↦ (A t).compression (V t)`. -/
theorem selfAdjoint_approx_finiteDim_compression_lip_of_modulus
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    {δ_A δ_D : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A)
    (hδD : HasModulusOfContinuity D δ_D)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧
      FiniteDimensional ℂ (closedSpanOpRange V) ∧
      closedSpanOpRange V ≤ L ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1)
        (saL2LipBound ε δ_A δ_D) ∧
      HasModulusOfContinuity (fun t ↦ (A t).compression (V t))
        (saL2CompModulus ε δ_A δ_D) := by
  let k : ℕ := saL2StepCount ε δ_A δ_D
  have hk : 0 < k := saL2StepCount_pos ε δ_A δ_D
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨hδA_step, hδD_step⟩ := saL2StepCount_spec hε hδA.1 hδD.1
  let tNode : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨((min n k : ℕ) : ℝ) / (k : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.min_le_right n k) hk_pos.le⟩
  let vSeq := saL2VertexSeq hA hab hIcc D hD_sa hD_spec L hL tNode
  let v : ℕ → (X →L[ℂ] H) := fun n ↦ (vSeq n).1
  have hv_iso : ∀ n, Isometry (v n) := fun n ↦ (vSeq n).2.1
  have hv_memL : ∀ n x, v n x ∈ L := fun n ↦ (vSeq n).2.2.1
  have hv_comp : ∀ n, (A (tNode n)).compression (v n) = D (tNode n) := fun n ↦ (vSeq n).2.2.2
  have hv_ortho := saL2VertexSeq_ortho hA hab hIcc D hD_sa hD_spec L hL tNode
  have hVfun_cont : Continuous (trigInterp k v) := by
    unfold trigInterp θSeg uSeg
    fun_prop
  let V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) :=
    ⟨fun t ↦ trigInterp k v t.1, hVfun_cont.comp continuous_subtype_val⟩
  have hA_grid : ∀ {s t : Set.Icc (0 : ℝ) 1}, |(s : ℝ) - (t : ℝ)| ≤ 1 / (k : ℝ) →
      ‖A s - A t‖ ≤ ε / 4 := fun {s t} hst ↦ by
    have hd := hδA.dist_le s t
    rw [dist_eq_norm] at hd
    have hdist : dist s t ≤ 1 / (saL2StepCount ε δ_A δ_D : ℝ) := by
      change |(s : ℝ) - (t : ℝ)| ≤ 1 / (k : ℝ); exact hst
    exact hd.trans ((hδA.1.mono dist_nonneg hdist).trans hδA_step)
  have hD_grid : ∀ {s t : Set.Icc (0 : ℝ) 1}, |(s : ℝ) - (t : ℝ)| ≤ 1 / (k : ℝ) →
      ‖D s - D t‖ ≤ ε / 2 := fun {s t} hst ↦ by
    have hd := hδD.dist_le s t
    rw [dist_eq_norm] at hd
    have hdist : dist s t ≤ 1 / (saL2StepCount ε δ_A δ_D : ℝ) := by
      change |(s : ℝ) - (t : ℝ)| ≤ 1 / (k : ℝ); exact hst
    exact hd.trans ((hδD.1.mono dist_nonneg hdist).trans hδD_step)
  have htNode_val : ∀ {m : ℕ}, m ≤ k → (tNode m : ℝ) = (m : ℝ) / (k : ℝ) := fun {m} hm ↦ by
    change ((min m k : ℕ) : ℝ) / (k : ℝ) = (m : ℝ) / (k : ℝ)
    rw [Nat.min_eq_left hm]
  have hV_iso : ∀ t : Set.Icc (0 : ℝ) 1, Isometry (V t) := fun t ↦ by
    obtain ⟨hm_lt, ht_lo, ht_hi⟩ := exists_subinterval_index hk t.2
    set m := min (Nat.floor ((k : ℝ) * t.1)) (k - 1)
    have hVm : V t = ((Real.cos (θSeg k m t.1) : ℝ) : ℂ) • v m +
        ((Real.sin (θSeg k m t.1) : ℝ) : ℂ) • v (m + 1) :=
      trigInterp_eq_on_subinterval hk v hm_lt ht_lo ht_hi
    refine (AddMonoidHomClass.isometry_iff_norm (V t)).mpr fun x ↦ ?_
    rw [hVm, add_apply, smul_apply, smul_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
        rw [inner_smul_left, inner_smul_right, (hv_ortho m).1 x x, mul_zero, mul_zero]),
      ← sq, ← sq]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      (AddMonoidHomClass.isometry_iff_norm (v m)).mp (hv_iso m) x,
      (AddMonoidHomClass.isometry_iff_norm (v (m + 1))).mp (hv_iso (m + 1)) x]
    linear_combination (‖x‖ ^ 2) * Real.cos_sq_add_sin_sq (θSeg k m t.1)
  have hZ_le_L : closedSpanOpRange V ≤ L := by
    rw [closedSpanOpRange_le_iff V hL]
    intro t x
    obtain ⟨hm_lt, ht_lo, ht_hi⟩ := exists_subinterval_index hk t.2
    have hVm := trigInterp_eq_on_subinterval hk v hm_lt ht_lo ht_hi
    change trigInterp k v t.1 x ∈ L
    rw [hVm, add_apply, smul_apply, smul_apply]
    exact L.add_mem (L.smul_mem _ (hv_memL _ x)) (L.smul_mem _ (hv_memL _ x))
  have hZ_fin : FiniteDimensional ℂ (closedSpanOpRange V) := by
    let φ : (Fin (k + 1) → X) →ₗ[ℂ] H :=
      ∑ i : Fin (k + 1), (v i.1 : X →ₗ[ℂ] H).comp (LinearMap.proj i)
    let F_all : Submodule ℂ H := LinearMap.range φ
    have : FiniteDimensional ℂ F_all := LinearMap.finiteDimensional_range φ
    have hF_cl : IsClosed (F_all : Set H) := F_all.isClosed_of_finiteDimensional
    refine finiteDimensional_closedSpanOpRange_of_le V (F := F_all) ?_
    rw [closedSpanOpRange_le_iff V hF_cl]
    intro t x
    obtain ⟨hm_lt, ht_lo, ht_hi⟩ := exists_subinterval_index hk t.2
    set m := min (Nat.floor ((k : ℝ) * t.1)) (k - 1)
    have hVm := trigInterp_eq_on_subinterval hk v hm_lt ht_lo ht_hi
    change trigInterp k v t.1 x ∈ F_all
    rw [hVm, add_apply, smul_apply, smul_apply]
    have hv_in : ∀ i : Fin (k + 1), v i.1 x ∈ F_all := fun i ↦ by
      refine ⟨Pi.single i x, ?_⟩
      simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact F_all.add_mem (F_all.smul_mem _ (hv_in ⟨m, by omega⟩))
      (F_all.smul_mem _ (hv_in ⟨m + 1, by omega⟩))
  have hV_err : ∀ t : Set.Icc (0 : ℝ) 1, ‖(A t).compression (V t) - D t‖ ≤ ε := fun t ↦ by
    obtain ⟨hm_lt, ht_lo, ht_hi⟩ := exists_subinterval_index hk t.2
    set m := min (Nat.floor ((k : ℝ) * t.1)) (k - 1)
    have hVm : V t = ((Real.cos (θSeg k m t.1) : ℝ) : ℂ) • v m +
        ((Real.sin (θSeg k m t.1) : ℝ) : ℂ) • v (m + 1) :=
      trigInterp_eq_on_subinterval hk v hm_lt ht_lo ht_hi
    have hdt0 : |(t : ℝ) - (tNode m : ℝ)| ≤ 1 / (k : ℝ) := by
      rw [htNode_val hm_lt.le, abs_of_nonneg (sub_nonneg.mpr ht_lo)]
      have : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hdt1 : |(t : ℝ) - (tNode (m + 1) : ℝ)| ≤ 1 / (k : ℝ) := by
      rw [htNode_val hm_lt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_hi)]
      have : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    obtain ⟨-, ho1, -, -, ho4⟩ := hv_ortho m
    rw [hVm]
    exact subinterval_compression_err_bound (hv_iso m) (hv_iso (m + 1)) _ _
      (Real.cos_sq_add_sin_sq _) (hv_comp m) (hv_comp (m + 1)) ho1 ho4
      (hA_grid hdt0) (hA_grid hdt1)
      (by rw [norm_sub_rev]; exact hD_grid hdt0) (by rw [norm_sub_rev]; exact hD_grid hdt1)
  have hV_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1)
      (saL2LipBound ε δ_A δ_D) := by
    refine ⟨(saL2LipBound_pos ε δ_A δ_D).le, fun s hs t ht ↦ ?_⟩
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) V ht, Set.IccExtend_of_mem (zero_le_one' ℝ) V hs]
    change ‖trigInterp k v t - trigInterp k v s‖ ≤ (k : ℝ) * Real.pi * |t - s|
    have hdiff : trigInterp k v t - trigInterp k v s =
        ∑ j : Fin k,
          (((Real.cos (θSeg k j.1 t) - Real.cos (θSeg k j.1 s) : ℝ) : ℂ) • v j.1 +
            ((Real.sin (θSeg k j.1 t) - Real.sin (θSeg k j.1 s) : ℝ) : ℂ) • v (j.1 + 1)) := by
      dsimp only [trigInterp]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; simp only [sub_smul]; abel
    rw [hdiff]
    calc ‖∑ j : Fin k,
          (((Real.cos (θSeg k j.1 t) - Real.cos (θSeg k j.1 s) : ℝ) : ℂ) • v j.1 +
            ((Real.sin (θSeg k j.1 t) - Real.sin (θSeg k j.1 s) : ℝ) : ℂ) • v (j.1 + 1))‖
        ≤ ∑ j : Fin k,
            (|Real.cos (θSeg k j.1 t) - Real.cos (θSeg k j.1 s)| * ‖v j.1‖ +
              |Real.sin (θSeg k j.1 t) - Real.sin (θSeg k j.1 s)| * ‖v (j.1 + 1)‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin k,
            (|θSeg k j.1 t - θSeg k j.1 s| * 1 + |θSeg k j.1 t - θSeg k j.1 s| * 1) := by
            refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
            · exact mul_le_mul (Real.abs_cos_sub_cos_le _ _)
                (opNorm_le_one_of_isometry (hv_iso j.1)) (norm_nonneg _) (abs_nonneg _)
            · exact mul_le_mul (Real.abs_sin_sub_sin_le _ _)
                (opNorm_le_one_of_isometry (hv_iso (j.1 + 1))) (norm_nonneg _) (abs_nonneg _)
      _ = 2 * ∑ j : Fin k, |θSeg k j.1 t - θSeg k j.1 s| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (k : ℝ) * Real.pi * |t - s| := by
            rw [sum_abs_θSeg_sub k hk hs ht]; ring
  have hsub_comp : ∀ (m : ℕ) (hm_lt : m < k) (p q : Set.Icc (0 : ℝ) 1),
      (m : ℝ) / (k : ℝ) ≤ p.1 → p.1 ≤ q.1 → q.1 ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) →
      ‖(A q).compression (V q) - (A p).compression (V p)‖ ≤
        (2 * saL2LipBound ε δ_A δ_D * ε) * (q.1 - p.1) + 4 * δ_A (q.1 - p.1) := by
    intro m hm_lt p q hp_lo hpq hq_hi
    have hVp := trigInterp_eq_on_subinterval hk v hm_lt hp_lo (hpq.trans hq_hi)
    have hVq := trigInterp_eq_on_subinterval hk v hm_lt (hp_lo.trans hpq) hq_hi
    obtain ⟨-, ho1, -, -, ho4⟩ := hv_ortho m
    have hθ : |θSeg k m q.1 - θSeg k m p.1| ≤
        (saL2LipBound ε δ_A δ_D * (q.1 - p.1)) / 2 := by
      have hup : uSeg k m p.1 = p.1 := by
        dsimp only [uSeg]; rw [max_eq_right hp_lo, min_eq_right (hpq.trans hq_hi)]
      have huq : uSeg k m q.1 = q.1 := by
        dsimp only [uSeg]; rw [max_eq_right (hp_lo.trans hpq), min_eq_right hq_hi]
      have hsub : θSeg k m q.1 - θSeg k m p.1 = (Real.pi / 2) * (k : ℝ) * (q.1 - p.1) := by
        dsimp only [θSeg]; rw [hup, huq]; ring
      rw [hsub, abs_of_nonneg (by have := sub_nonneg.mpr hpq; positivity)]
      dsimp only [saL2LipBound, k]; linarith
    have hD_step : ‖D (tNode (m + 1)) - D (tNode m)‖ ≤ ε / 2 := hD_grid <| by
      rw [htNode_val hm_lt, htNode_val hm_lt.le]
      have : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      rw [this, abs_of_pos (by positivity)]
    have hDq : |(q : ℝ) - (tNode m : ℝ)| ≤ 1 / (k : ℝ) := by
      rw [htNode_val hm_lt.le, abs_of_nonneg (sub_nonneg.mpr (hp_lo.trans hpq))]
      have : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hDq1 : |(q : ℝ) - (tNode (m + 1) : ℝ)| ≤ 1 / (k : ℝ) := by
      rw [htNode_val hm_lt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_hi)]
      have : ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hApq : ‖A q - A p‖ ≤ δ_A (q.1 - p.1) := by
      have hd := hδA.dist_le q p
      have hdist : dist q p = q.1 - p.1 := by
        change |q.1 - p.1| = q.1 - p.1; exact abs_of_nonneg (sub_nonneg.mpr hpq)
      rwa [dist_eq_norm, hdist] at hd
    change ‖(A q).compression (trigInterp k v q.1) - (A p).compression (trigInterp k v p.1)‖ ≤ _
    rw [hVp, hVq]
    have hb := subinterval_compression_diff_bound (hv_iso m) (hv_iso (m + 1))
      (θSeg k m p.1) (θSeg k m q.1) (hv_comp m) (hv_comp (m + 1)) ho1 ho4
      (mul_nonneg (saL2LipBound_pos ε δ_A δ_D).le (sub_nonneg.mpr hpq)) hε.le hθ
      hD_step (hA_grid hDq) (hA_grid hDq1) hApq
    linarith
  have hcomp_mod : HasModulusOfContinuity (fun t ↦ (A t).compression (V t))
      (saL2CompModulus ε δ_A δ_D) := by
    refine ⟨isModulusOfContinuity_saL2CompModulus ε hδA.1 hδD.1, ?_⟩
    have hord : ∀ p q : Set.Icc (0 : ℝ) 1, p.1 ≤ q.1 →
        ‖(A q).compression (V q) - (A p).compression (V p)‖ ≤
          saL2CompModulus ε δ_A δ_D (q.1 - p.1) := by
      intro p q hpq
      have hr0 : 0 ≤ q.1 - p.1 := sub_nonneg.mpr hpq
      dsimp only [saL2CompModulus]
      rw [max_eq_left hε.le]
      have hδA0 : 0 ≤ δ_A (q.1 - p.1) := hδA.1.nonneg hr0
      have hδD0 : 0 ≤ δ_D (q.1 - p.1) := hδD.1.nonneg hr0
      by_cases hbig : 1 / (k : ℝ) ≤ q.1 - p.1
      · have hk1 : 1 ≤ (k : ℝ) * (q.1 - p.1) := by
          rw [mul_comm]; exact (div_le_iff₀ hk_pos).mp hbig
        have hL_ge : (k : ℝ) ≤ saL2LipBound ε δ_A δ_D := by
          dsimp only [saL2LipBound]; nlinarith [Real.two_le_pi]
        have h1 : 2 * ε ≤ (2 * saL2LipBound ε δ_A δ_D * ε) * (q.1 - p.1) := by
          have : 1 ≤ saL2LipBound ε δ_A δ_D * (q.1 - p.1) :=
            hk1.trans (mul_le_mul_of_nonneg_right hL_ge hr0)
          nlinarith
        have hDp : ‖D q - D p‖ ≤ δ_D (q.1 - p.1) := by
          have hd := hδD.dist_le q p
          have hdist : dist q p = q.1 - p.1 := by
            change |q.1 - p.1| = q.1 - p.1; exact abs_of_nonneg hr0
          rwa [dist_eq_norm, hdist] at hd
        have htri : ‖(A q).compression (V q) - (A p).compression (V p)‖ ≤
            ‖(A q).compression (V q) - D q‖ + ‖D q - D p‖ +
              ‖D p - (A p).compression (V p)‖ := by
          calc ‖(A q).compression (V q) - (A p).compression (V p)‖
              = ‖((A q).compression (V q) - D q) + (D q - D p) +
                  (D p - (A p).compression (V p))‖ := by congr 1; abel
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have herr_p : ‖D p - (A p).compression (V p)‖ ≤ ε := by
          rw [norm_sub_rev]; exact hV_err p
        linarith [hV_err q]
      · push Not at hbig
        obtain ⟨hm₁_lt, hp_lo, hp_hi⟩ := exists_subinterval_index hk p.2
        obtain ⟨hm₂_lt, hq_lo, hq_hi⟩ := exists_subinterval_index hk q.2
        set m₁ := min (Nat.floor ((k : ℝ) * p.1)) (k - 1)
        set m₂ := min (Nat.floor ((k : ℝ) * q.1)) (k - 1)
        have hm_le : m₁ ≤ m₂ := min_le_min (Nat.floor_mono (by gcongr)) le_rfl
        have hm_adj : m₂ ≤ m₁ + 1 := by
          by_contra hgt
          have h2 : ((m₁ + 2 : ℕ) : ℝ) ≤ (m₂ : ℝ) := by
            exact_mod_cast (show m₁ + 2 ≤ m₂ by omega)
          have hmid : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ (m₂ : ℝ) / (k : ℝ) := by
            have : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) =
                ((m₁ + 2 : ℕ) : ℝ) / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
            rw [this]; exact div_le_div_of_nonneg_right h2 hk_pos.le
          linarith
        rcases eq_or_lt_of_le hm_le with hmeq | hmlt
        · rw [← hmeq] at hq_hi
          have hb := hsub_comp m₁ hm₁_lt p q hp_lo hpq hq_hi
          linarith
        · have hm2_eq : m₂ = m₁ + 1 := by omega
          let mid : Set.Icc (0 : ℝ) 1 := tNode m₂
          have hmid_val : mid.1 = (m₂ : ℝ) / (k : ℝ) := htNode_val hm₂_lt.le
          have hmid_val' : mid.1 = ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) := by rw [hmid_val, hm2_eq]
          have hp_mid : p.1 ≤ mid.1 := by rwa [hmid_val']
          have hmid_q : mid.1 ≤ q.1 := by rwa [hmid_val]
          have hb1 := hsub_comp m₁ hm₁_lt p mid hp_lo hp_mid (by rw [hmid_val'])
          have hb2 := hsub_comp m₂ hm₂_lt mid q (by rw [hmid_val]) hmid_q hq_hi
          have hd1 : δ_A (mid.1 - p.1) ≤ δ_A (q.1 - p.1) :=
            hδA.1.mono (sub_nonneg.mpr hp_mid) (by linarith)
          have hd2 : δ_A (q.1 - mid.1) ≤ δ_A (q.1 - p.1) :=
            hδA.1.mono (sub_nonneg.mpr hmid_q) (by linarith)
          have htri : ‖(A q).compression (V q) - (A p).compression (V p)‖ ≤
              ‖(A q).compression (V q) - (A mid).compression (V mid)‖ +
                ‖(A mid).compression (V mid) - (A p).compression (V p)‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub ((A q).compression (V q))
              ((A mid).compression (V mid)) ((A p).compression (V p))
          linarith
    intro p q
    rcases le_total p.1 q.1 with hpq | hqp
    · rw [dist_comm, dist_eq_norm]
      have hd : dist p q = q.1 - p.1 := by
        change |p.1 - q.1| = q.1 - p.1
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)]
      rw [hd]
      exact hord p q hpq
    · rw [dist_eq_norm]
      have hd : dist p q = p.1 - q.1 := by
        change |p.1 - q.1| = p.1 - q.1
        rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
      rw [hd]
      exact hord q p hqp
  exact ⟨V, hV_iso, hZ_fin, hZ_le_L, hV_err, hV_lip, hcomp_mod⟩

/-- Self-adjoint Lipschitz approximate finite-dimensional compression: given a continuous
self-adjoint family `A(t)` with `[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))`
(`a < b`), a finite-dimensional Hilbert space `X`, a continuous self-adjoint family `D(t)` on `X`
with `spectrum ℝ (D t) ⊆ [a, b]`, a closed finite-codimension subspace `L ≤ H`, and `ε > 0`, there
exists an isometry-valued `V : C([0, 1], X →L[ℂ] H)` with `closedSpanOpRange V` finite-dimensional
and contained in `L`, `‖(A t).compression (V t) - D t‖ ≤ ε`, and Lipschitz constant bounded by
`saL2LipBound ε A.modulusOfContinuity D.modulusOfContinuity`. -/
theorem selfAdjoint_approx_finiteDim_compression_lip
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧
      FiniteDimensional ℂ (closedSpanOpRange V) ∧
      closedSpanOpRange V ≤ L ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1)
        (saL2LipBound ε A.modulusOfContinuity D.modulusOfContinuity) := by
  obtain ⟨V, hV_iso, hZ_fin, hZ_le, hV_err, hV_lip, -⟩ :=
    selfAdjoint_approx_finiteDim_compression_lip_of_modulus hA hab hIcc D hD_sa hD_spec
      (hasModulusOfContinuity_modulusOfContinuity A)
      (hasModulusOfContinuity_modulusOfContinuity D) L hL hε
  exact ⟨V, hV_iso, hZ_fin, hZ_le, hV_err, hV_lip⟩

end LipschitzApproxCompression

end Papers.arxiv_2512_15467
