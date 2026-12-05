module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Kelvin Transformation", arXiv:2511.02858,
   https://arxiv.org/abs/2511.02858. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02858.VladimirovAndSobolev
public import PaperLib.Analysis.Sobolev.LocalField.UnramifiedReduction
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

/-!
# Non-Archimedean Kelvin Transformation: Section 2 Eq. (2-1) and Section 4

This module formalizes Eq. (2-1) in Section 2 and all definitions, theorems, corollaries, errata
counterexamples, and sharp repairs in Section 4 (including the real/complex claim of the Abstract)
of Antoniouk and Kochubei, *Non-Archimedean Kelvin Transformation* (`arXiv:2511.02858`):

1. **Section 2 Eq. (2-1) (`fieldVladimirovConst`, `fieldVladimirovOp`,
   `vladimirovOp_eq_fieldVladimirovOp`)**: reduces `vladimirovOp K n α u x` on $K^n$ to the
   one-dimensional field operator `fieldVladimirovOp L (α / n)` along canonical unramified
   coordinates `coordIsom B` with the exact Eq. (2-1) prefactor
   $(1 - q^{n\gamma}) / (1 - q^{-n(\gamma+1)})$.
2. **Section 4 definitions (`kelvinInversion`, `kelvinTransform`, `rieszPotentialConst`,
   `rieszPotential`, `IsAlphaHarmonic`, `IsAlphaHarmonicPointwise`)**: formalizes the conformal
   inversion Eq. (4-1), the non-Archimedean Kelvin transform, the Riesz potential $D^{-\gamma}$,
   and $\alpha$-harmonicity on subsets $G \subseteq K^n$.
3. **Eq. (29-2a) and Riesz-potential integrability erratum**: disproves unconditional application
   of Eq. (29-2a) to $f \in \mathcal{D}(L) \subset \mathcal{H}_\infty(L)$ via
   $f = \mathbf{1}_{\mathcal{O}_L}$, and proves sharp Eq. (29-2a) under weighted integrability
   as well as unconditionally on $\mathcal{D}(L \setminus \{0\})$.
4. **Main Kelvin invariance theorem and Eq. (4-1a) erratum**: proves the sharp repaired theorem
   (`kelvin_transform_theorem`, `kelvin_transform_theorem_mul`, `kelvin_transform_theorem_real`)
   with evaluation at $\mathcal{J}(x)$ for all $x \ne 0$, and disproves the literal Theorem / Eq.
   (4-1a) on $\mathbb{Q}_2^2$ at both $x = 0$ and $x = (2, 0)$.
5. **Harmonicity corollaries and errata**: disproves the literal Corollary at $G \ni 0$ and shows
   $\mathcal{K} u \notin L^2(K^n)$ (hence $\mathcal{K} u \notin \mathcal{H}_\infty(K^n)$) when
   $0 \notin G$ for $\alpha \ge n / 2$; establishes the sharp repaired pointwise and Sobolev
   corollaries for $G \subseteq K^n \setminus \{0\}$.
6. **Non-vacuity joint witness**: verifies all identities, nonvanishing values, real-valuedness,
   and harmonicity corollaries jointly on $\mathbb{Q}_2^2$ and $\mathbb{Q}_2(\zeta_3)$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_02858

open Filter LocalFieldAnalysis LocalFieldAnalysis.Unramified MeasureTheory Measure Set TauCeti
  Topology ValuativeRel
open scoped ENNReal NNRat NNReal ZeroAtInfty

/-! ### Private Helpers -/

section PrivateHelpers

private lemma toC0_ofLocalSchwartz_eq {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) :
    (smoothSobolevToC0 K n χ hχ
      (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨φ, hφ⟩) : (Fin n → K) → ℂ) = φ := by
  symm; rw [smoothSobolevToC0_apply]
  refine (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ
    ⟨φ, hφ⟩).eq_toC0_of_continuous_of_ae_eq hφ.1.continuous ?_
  rw [LocalVecSmoothSobolev.toL2_ofLocalSchwartz, localSchwartzToLp_apply]
  exact (localSchwartz_memLp _ hφ).coeFn_toLp.symm

private lemma add_mem_integerBox_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {x z : Fin n → K} (hx : x ∈ integerBox K (Fin n)) :
    z + x ∈ integerBox K (Fin n) ↔ z ∈ integerBox K (Fin n) := by
  rw [mem_integerBox_iff_localVecNorm_le_one] at hx
  simp only [mem_integerBox_iff_localVecNorm_le_one]
  refine ⟨fun h ↦ ?_, fun h ↦ (isNonarchimedean_localVecNorm z x).trans (max_le h hx)⟩
  rw [show z = (z + x) + (-x) by abel]
  exact (isNonarchimedean_localVecNorm (z + x) (-x)).trans
    (max_le h (by simpa [localVecNorm_neg] using hx))

private lemma normalizedAbsoluteValue_neg_local {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (z : L) :
    normalizedAbsoluteValue L (-z) = normalizedAbsoluteValue L z := by
  rw [← neg_one_mul, map_mul, (normalizedAbsoluteValue_eq_one_iff (-1 : L)).mpr (by simp),
    one_mul]

private lemma normalizedAbsoluteValue_sub_one_of_mem_valuationBall_one {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] {t : L}
    (ht : t ∈ valuationBall L 1) : normalizedAbsoluteValue L (t - 1) = 1 := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hlt : normalizedAbsoluteValue L t < 1 :=
    (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp ht).trans_lt
      (by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hq1)
  have hne : normalizedAbsoluteValue L t ≠ normalizedAbsoluteValue L (-1 : L) := by
    rw [normalizedAbsoluteValue_neg_local, map_one]; exact hlt.ne
  have heq := IsNonarchimedean.add_eq_max_of_ne normalizedAbsoluteValue_neg_local
    isNonarchimedean_normalizedAbsoluteValue hne
  rwa [← sub_eq_add_neg, normalizedAbsoluteValue_neg_local, map_one, max_eq_right hlt.le] at heq

private lemma valuationSphere_isOpen_isCompact {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (k : ℤ) :
    IsOpen (valuationSphere L k) ∧ IsCompact (valuationSphere L k) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  have hball (r : ℤ) : IsOpen (valuationBall L r) ∧ IsCompact (valuationBall L r) := by
    have h1 := valuationBall_eq_smul_integer hϖ r
    exact ⟨h1 ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ r : Lˣ).ne_zero),
      h1 ▸ (IsNonarchimedeanLocalField.isCompact_closedBall L 1).image
        (continuous_const_smul _)⟩
  rw [valuationSphere_eq_sdiff]
  exact ⟨(hball k).1.sdiff (hball (k + 1)).2.isClosed, (hball k).2.diff (hball (k + 1)).1⟩

private lemma padicTwo_two_abs : normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) = 2⁻¹ := by
  apply (NNRat.cast_strictMono (K := ℝ)).injective
  have h1 : (‖((2 : ℕ) : ℚ_[2])‖₊ : ℝ) = ((2⁻¹ : ℚ≥0) : ℝ) := by
    change ‖((2 : ℕ) : ℚ_[2])‖ = _; rw [Padic.norm_p]; norm_num
  exact_mod_cast (congrArg NNReal.toReal (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm 2 2)).trans
    h1

private lemma compl_localLatticeBox_padic_two_one_eq_iUnion :
    (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ =
      ⋃ m : ℕ, localVecSphere ℚ_[2] 2 (-(m : ℤ)) := by
  have hq1 : (1 : ℚ≥0) < 2 := by norm_num
  ext y
  simp only [mem_compl_iff, SetLike.mem_coe, mem_localLatticeBox_iff_localVecNorm_le, not_le,
    mem_iUnion, mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2, neg_neg]
  refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, localVecNorm_zero] at hlt; exact not_lt_of_gt hlt (by norm_num)
    have hmem : y ∈ ({0} : Set (Fin 2 → ℚ_[2]))ᶜ := hy0
    rw [compl_singleton_zero_eq_iUnion_localVecSphere, mem_iUnion] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2] at hk
    have hlt' : (2 : ℚ≥0) ^ (-1 : ℤ) < (2 : ℚ≥0) ^ (-k) := by
      rw [← show localVecNorm ℚ_[2] y = (2 : ℚ≥0) ^ (-k) from hk]; exact hlt
    rw [zpow_lt_zpow_iff_right₀ hq1] at hlt'
    exact ⟨(-k).toNat, by rw [hk]; congr 1; omega⟩
  · rw [hm]; exact zpow_lt_zpow_right₀ hq1 (by omega)

private lemma mem_localLatticeBox_padic_two_one_iff_lt_one (y : Fin 2 → ℚ_[2]) :
    y ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])) ↔ localVecNorm ℚ_[2] y < 1 := by
  constructor
  · intro hy; rw [SetLike.mem_coe, mem_localLatticeBox_iff_localVecNorm_le,
      _root_.Padic.natCard_residueField 2, zpow_neg_one] at hy; exact hy.trans_lt (by norm_num)
  · intro hlt; by_contra hnot
    have hmem : y ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ := hnot
    rw [compl_localLatticeBox_padic_two_one_eq_iUnion, mem_iUnion] at hmem
    obtain ⟨m, hm⟩ := hmem
    rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2, neg_neg] at hm
    exact not_lt_of_ge (hm ▸ one_le_zpow₀ (by norm_num : (1 : ℚ≥0) ≤ 2) (by omega)) hlt

private lemma integrableOn_and_integral_compl_localLatticeBox_padic_two :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    IntegrableOn (fun y : Fin 2 → ℚ_[2] ↦ (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ))
        (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ (localVecHaar ℚ_[2] 2) ∧
      ∫ y in (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ,
          (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ) ∂(localVecHaar ℚ_[2] 2) = 1 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let μ := localVecHaar ℚ_[2] 2
  let S : ℕ → Set (Fin 2 → ℚ_[2]) := fun m ↦ localVecSphere ℚ_[2] 2 (-(m : ℤ))
  have hS_meas (m : ℕ) : MeasurableSet (S m) := measurableSet_localVecSphere 2 _
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    pairwiseDisjoint_localVecSphere 2 (by omega)
  have hS_vol (m : ℕ) : μ.real (S m) = (3 / 4 : ℝ) * (4 : ℝ) ^ m := by
    dsimp only [S]; rw [localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2]
    norm_num; rw [zpow_mul, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, zpow_natCast]
  have hconst (m : ℕ) : Set.EqOn (fun y : Fin 2 → ℚ_[2] ↦ (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ))
      (fun _ ↦ ((4 : ℝ)⁻¹ ^ (2 : ℕ)) ^ m) (S m) := fun y hy ↦ by
    have hyn : (localVecNorm ℚ_[2] y : ℝ) = (2 : ℝ) ^ (m : ℤ) := by
      have h1 := mem_localVecSphere_iff.mp hy
      rw [_root_.Padic.natCard_residueField 2, neg_neg] at h1
      simpa using congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) h1
    dsimp only
    rw [hyn, ← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
      show ((m : ℤ) : ℝ) * (-4 : ℝ) = (m : ℝ) * (-4 : ℝ) by rfl,
      ← Real.rpow_natCast ((4 : ℝ)⁻¹ ^ (2 : ℕ)) m,
      show (4 : ℝ)⁻¹ ^ (2 : ℕ) = (2 : ℝ) ^ (-4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) (-4 : ℝ)]
  have hterm (m : ℕ) :
      ∫ y in S m, (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ) ∂μ = (3 / 4 : ℝ) * (4⁻¹ : ℝ) ^ m := by
    rw [setIntegral_congr_fun (hS_meas m) (hconst m), setIntegral_const, hS_vol m, smul_eq_mul,
      mul_assoc, ← mul_pow]
    norm_num
  have hint : IntegrableOn (fun y : Fin 2 → ℚ_[2] ↦ (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ))
      (⋃ m : ℕ, S m) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun m ↦ (integrableOn_const (isCompact_localVecSphere 2 _).measure_ne_top).congr_fun
        (fun y hy ↦ (hconst m hy).symm) (hS_meas m)) ?_
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _), hterm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : ∫ y in ⋃ m : ℕ, S m, (localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ) ∂μ = 1 := by
    rw [integral_iUnion hS_meas hS_disj hint]; simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← compl_localLatticeBox_padic_two_one_eq_iUnion] at hint hval
  exact ⟨hint, hval⟩

end PrivateHelpers

/-! ### Section 2 Eq. (2-1): Unramified Reduction of $D^{\alpha,n}$ to $D_L^{\alpha/n}$ -/

section Section2Reduction

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

variable (L) in
/-- The intrinsic one-dimensional Vladimirov--Taibleson normalizing constant
$c_{L,\gamma} = (q_L^\gamma - 1) / (1 - q_L^{-(1+\gamma)})$ on a local field $L$. -/
noncomputable def fieldVladimirovConst (γ : ℝ) : ℝ :=
  LocalFieldAnalysis.vladimirovFieldConst L γ

/-- Defining identity for `fieldVladimirovConst`. -/
theorem fieldVladimirovConst_def (γ : ℝ) :
    fieldVladimirovConst L γ = LocalFieldAnalysis.vladimirovFieldConst L γ := by rfl

/-- Identification of `fieldVladimirovConst L (α / n)` with `vladimirovConst K n α` for a
degree-$n$ unramified extension $L / K$. -/
theorem fieldVladimirovConst_unramified_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] {n : ℕ} (hn : Module.finrank K L = n) (α : ℝ) :
    fieldVladimirovConst L (α / n) = vladimirovConst K n α := by
  rw [fieldVladimirovConst_def, vladimirovConst_def,
    LocalFieldAnalysis.vladimirovFieldConst_unramified_eq hn α]

variable (L) in
/-- The intrinsic one-dimensional Vladimirov--Taibleson operator $D_L^\gamma$ on $L$. -/
noncomputable def fieldVladimirovOp [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    (x : L) : ℂ :=
  LocalFieldAnalysis.vladimirovFieldOp L γ f x

/-- Function-level defining identity for `fieldVladimirovOp`. -/
theorem fieldVladimirovOp_def [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) :
    fieldVladimirovOp L γ f = LocalFieldAnalysis.vladimirovFieldOp L γ f := by rfl

/-- Pointwise evaluation formula for `fieldVladimirovOp`. -/
@[simp, grind =]
theorem fieldVladimirovOp_apply [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    (x : L) :
    fieldVladimirovOp L γ f x = LocalFieldAnalysis.vladimirovFieldOp L γ f x := by rfl

/-- Exact Eq. (2-1) integral representation of `fieldVladimirovOp L γ` in canonical unramified
coordinates `coordIsom B x`. -/
theorem fieldVladimirovOp_eq_paper_integral {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] [MeasurableSpace L] [BorelSpace L] {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (γ : ℝ) (u : L → ℂ) (x : Fin n → K) :
    fieldVladimirovOp L γ u (coordIsom B x) =
      (((1 - (Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * γ)) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℝ) * (γ + 1)))) : ℝ) : ℂ) *
        ∫ z : L, (u z - u (coordIsom B x)) /
          (((normalizedAbsoluteValue L (z - coordIsom B x) : ℝ) ^ (γ + 1) : ℝ) : ℂ)
          ∂(localAddHaar L) := by
  have hconst : -vladimirovFieldConst L γ =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * γ)) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℝ) * (γ + 1)))) := by
    rw [vladimirovFieldConst_neg_mul_eq, residueCard_unramified (finrank_eq_of_integerBasis B),
      Nat.cast_pow, ← Real.rpow_natCast (Nat.card 𝓀[K] : ℝ) n,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show (n : ℝ) * (-(1 : ℝ) - γ) = -((n : ℝ) * (γ + 1)) by ring]
  have hint :
      (fun z : L ↦ (u z - u (coordIsom B x)) /
        (((normalizedAbsoluteValue L (z - coordIsom B x) : ℝ) ^ (γ + 1) : ℝ) : ℂ)) =
        fun z : L ↦ -(((normalizedAbsoluteValue L (coordIsom B x - z) : ℝ) ^ (-(1 + γ))) •
          (u (coordIsom B x) - u z)) := by
    ext z
    rw [show normalizedAbsoluteValue L (z - coordIsom B x) =
        normalizedAbsoluteValue L (coordIsom B x - z) by
      rw [← neg_sub (coordIsom B x) z, normalizedAbsoluteValue_neg_local], add_comm γ 1]
    conv_rhs => rw [Real.rpow_neg (NNRat.cast_nonneg _)]
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, neg_mul_eq_mul_neg, neg_sub]
    ring
  rw [fieldVladimirovOp_apply, vladimirovFieldOp_apply, hint, integral_neg, Complex.real_smul,
    ← hconst, Complex.ofReal_neg, neg_mul_neg]

/-- **Section 2 Eq. (2-1) Operator Reduction:** for any integral $\mathcal{O}_K$-basis `B` of
$\mathcal{O}_L$ in a degree-$n$ unramified extension $L / K$,
$(D^{\alpha,n} u)(x) = (D_L^{\alpha/n}(u \circ \mathcal{U}_B^{-1}))(\mathcal{U}_B x)$. -/
theorem vladimirovOp_eq_fieldVladimirovOp {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (u : (Fin n → K) → ℂ) (x : Fin n → K) (α : ℝ) :
    vladimirovOp K n α u x =
      fieldVladimirovOp L (α / n) (fun w ↦ u ((coordIsom B).symm w)) (coordIsom B x) := by
  have hsymm : (fun w ↦ u ((coordIsom B).symm w)) = fun w ↦ u ((coordEquiv B).symm w) :=
    funext fun w ↦ by rw [coordIsom_symm_apply, coordContinuousLinearEquiv_symm_apply]
  have hx : coordIsom B x = coordEquiv B x := by
    rw [coordIsom_apply, coordContinuousLinearEquiv_apply]
  rw [vladimirovOp_apply, vladimirovSingularOp_eq_vladimirovFieldOp B u x α,
    fieldVladimirovOp_apply, hsymm, hx]

end Section2Reduction

/-! ### Section 4 Definitions: Inversion, Kelvin Transform, Riesz Potential, $\alpha$-Harmonicity
-/

section Section4Definitions

section InversionAndTransform

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Eq. (4-1) conformal inversion $\mathcal{J} = \mathcal{U}^{-1} \Delta \mathcal{U}$ on $K^n$
induced by an integral basis `B` of $\mathcal{O}_L / \mathcal{O}_K$. -/
noncomputable def kelvinInversion {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (x : Fin n → K) : Fin n → K :=
  LocalFieldAnalysis.Unramified.kelvinInversion B x

/-- Function-level defining identity for `kelvinInversion`. -/
theorem kelvinInversion_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    kelvinInversion B = LocalFieldAnalysis.Unramified.kelvinInversion B := by rfl

/-- Pointwise evaluation formula for `kelvinInversion`. -/
@[simp, grind =]
theorem kelvinInversion_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    kelvinInversion B x = LocalFieldAnalysis.Unramified.kelvinInversion B x := by rfl

/-- Explicit Eq. (4-1) conjugation formula
$\mathcal{J}(x) = \mathcal{U}_B^{-1}((\mathcal{U}_B x)^{-1})$. -/
theorem kelvinInversion_eq_conj [IsUnramified K L] {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    kelvinInversion B x = (coordIsom B).symm ((coordIsom B x)⁻¹) := by
  rw [kelvinInversion_apply, LocalFieldAnalysis.Unramified.kelvinInversion_apply,
    coordIsom_apply, coordIsom_symm_apply, coordContinuousLinearEquiv_apply,
    coordContinuousLinearEquiv_symm_apply]

/-- `kelvinInversion` fixes $0$. -/
theorem kelvinInversion_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    kelvinInversion B (0 : Fin n → K) = 0 :=
  LocalFieldAnalysis.Unramified.kelvinInversion_zero B

/-- `kelvinInversion` is an involution on $K^n$. -/
theorem kelvinInversion_invol {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    kelvinInversion B (kelvinInversion B x) = x :=
  LocalFieldAnalysis.Unramified.kelvinInversion_kelvinInversion B x

/-- Norm inversion identity $\|\mathcal{J}(x)\|_K = \|x\|_K^{-1}$ for unramified extensions. -/
theorem localVecNorm_kelvinInversion [IsUnramified K L] {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    localVecNorm K (kelvinInversion B x) = (localVecNorm K x)⁻¹ :=
  LocalFieldAnalysis.Unramified.localVecNorm_kelvinInversion B x

/-- The non-Archimedean Kelvin transformation
$(\mathcal{K} u)(x) = \|x\|_K^{\alpha - n} u(\mathcal{J} x)$ for $x \ne 0$, and $0$ at $0$. -/
noncomputable def kelvinTransform {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  LocalFieldAnalysis.Unramified.kelvinTransform B α u x

/-- Function-level defining identity for `kelvinTransform`. -/
theorem kelvinTransform_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) :
    kelvinTransform B α u = LocalFieldAnalysis.Unramified.kelvinTransform B α u := by rfl

/-- Pointwise evaluation formula for `kelvinTransform`. -/
@[simp, grind =]
theorem kelvinTransform_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    kelvinTransform B α u x = LocalFieldAnalysis.Unramified.kelvinTransform B α u x := by rfl

/-- `kelvinTransform` vanishes at $0$. -/
theorem kelvinTransform_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) : kelvinTransform B α u 0 = 0 :=
  LocalFieldAnalysis.Unramified.kelvinTransform_zero B α u

/-- Evaluation of `kelvinTransform` at a nonzero vector $x \ne 0$. -/
theorem kelvinTransform_of_ne_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    (u : (Fin n → K) → ℂ) {x : Fin n → K} (hx : x ≠ 0) :
    kelvinTransform B α u x =
      ((localVecNorm K x : ℝ) ^ (α - (n : ℝ))) • u (kelvinInversion B x) :=
  LocalFieldAnalysis.Unramified.kelvinTransform_of_ne_zero B α u hx

/-- Involutivity of `kelvinTransform` away from $0$. -/
theorem kelvinTransform_invol_of_ne_zero [IsUnramified K L] {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : (Fin n → K) → ℂ) {x : Fin n → K}
    (hx : x ≠ 0) :
    kelvinTransform B α (kelvinTransform B α u) x = u x :=
  LocalFieldAnalysis.Unramified.kelvinTransform_kelvinTransform_of_ne_zero B α u hx

end InversionAndTransform

section RieszPotentialDefs

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

variable (L) in
/-- The Riesz potential normalizing constant $d_{n,\gamma} = (1 - q_L^{-\gamma}) /
(1 - q_L^{\gamma - 1})$ on $L$. -/
noncomputable def rieszPotentialConst (γ : ℝ) : ℝ :=
  LocalFieldAnalysis.rieszPotentialConst L γ

/-- Defining formula for `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (γ : ℝ) :
    rieszPotentialConst L γ = LocalFieldAnalysis.rieszPotentialConst L γ := by rfl

/-- Unramified form $d_{n,\gamma} = (1 - q^{-n\gamma}) / (1 - q^{n(\gamma - 1)})$ when
$L / K$ is unramified of degree $n$. -/
theorem rieszPotentialConst_unramified_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] {n : ℕ} (hn : Module.finrank K L = n) (γ : ℝ) :
    rieszPotentialConst L γ =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℝ) * γ))) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) * (γ - 1))) :=
  LocalFieldAnalysis.rieszPotentialConst_unramified_eq hn γ

variable (L) in
/-- The Riesz potential operator $D^{-\gamma}$ on a local field $L$. -/
noncomputable def rieszPotential [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    (x : L) : ℂ :=
  LocalFieldAnalysis.rieszPotential L γ f x

/-- Function-level defining identity for `rieszPotential`. -/
theorem rieszPotential_def [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) :
    rieszPotential L γ f = LocalFieldAnalysis.rieszPotential L γ f := by rfl

/-- Pointwise evaluation formula for `rieszPotential`. -/
@[simp, grind =]
theorem rieszPotential_apply [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ) (x : L) :
    rieszPotential L γ f x = LocalFieldAnalysis.rieszPotential L γ f x := by rfl

end RieszPotentialDefs

section AlphaHarmonicDefs

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- A smooth Sobolev function $u \in \mathcal{H}_\infty(K^n)$ is $\alpha$-harmonic on a subset
$G \subseteq K^n$ if $(D^{\alpha,n} \widetilde{u})(x) = 0$ for every $x \in G$. -/
def IsAlphaHarmonic (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (α : ℝ)
    (u : SmoothSobolevSpace K n χ hχ) (G : Set (Fin n → K)) : Prop :=
  ∀ x ∈ G, vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) x = 0

/-- Defining identity for `IsAlphaHarmonic`. -/
theorem isAlphaHarmonic_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (α : ℝ)
    (u : SmoothSobolevSpace K n χ hχ) (G : Set (Fin n → K)) :
    IsAlphaHarmonic K n χ hχ α u G =
      ∀ x ∈ G, vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) x = 0 := by rfl

/-- Equivalent characterization of `IsAlphaHarmonic` in terms of `vladimirovSmoothOp` for
$n \ge 1$ and $\alpha > 0$. -/
theorem isAlphaHarmonic_iff_smoothOp {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {α : ℝ}
    (hα : 0 < α) (u : SmoothSobolevSpace K n χ hχ) (G : Set (Fin n → K)) :
    IsAlphaHarmonic K n χ hχ α u G ↔
      ∀ x ∈ G,
        smoothSobolevToC0 K n χ hχ (vladimirovSmoothOp K n χ hχ α hα.le u) x = 0 :=
  forall₂_congr fun x _ ↦ by rw [vladimirovSmoothOp_apply_eq_vladimirovOp hn hχ hα u x]

variable (K) in
/-- Pointwise $\alpha$-harmonicity on $G \subseteq K^n$ for a general function $u : K^n \to
\mathbb{C}$: at every $x \in G$, the hypersingular integrand converges in $L^1(K^n)$ and
$(D^{\alpha,n} u)(x) = 0$. -/
def IsAlphaHarmonicPointwise (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (α : ℝ) (u : (Fin n → K) → ℂ) (G : Set (Fin n → K)) : Prop :=
  ∀ x ∈ G,
    Integrable (fun y : Fin n → K ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)) (localVecHaar K n) ∧
    vladimirovOp K n α u x = 0

/-- Defining identity for `IsAlphaHarmonicPointwise`. -/
theorem isAlphaHarmonicPointwise_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (G : Set (Fin n → K)) :
    IsAlphaHarmonicPointwise K n α u G =
      ∀ x ∈ G,
        Integrable (fun y : Fin n → K ↦
          ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y))
          (localVecHaar K n) ∧
        vladimirovOp K n α u x = 0 := by rfl

/-- Every smooth $\alpha$-harmonic function $u \in \mathcal{H}_\infty(K^n)$ on $G$ satisfies
`IsAlphaHarmonicPointwise` on $G$ for $n \ge 1$ and $\alpha > 0$. -/
theorem isAlphaHarmonicPointwise_of_isAlphaHarmonic {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    {hχ : IsRankZeroAddChar K χ} {α : ℝ} (hα : 0 < α) {u : SmoothSobolevSpace K n χ hχ}
    {G : Set (Fin n → K)} (hu : IsAlphaHarmonic K n χ hχ α u G) :
    IsAlphaHarmonicPointwise K n α (smoothSobolevToC0 K n χ hχ u) G := fun x hx ↦
  ⟨by simpa only [← smoothSobolevToC0_apply] using u.integrable_vladimirovKernel hn hα x,
    hu x hx⟩

end AlphaHarmonicDefs

end Section4Definitions

/-! ### Eq. (29-2a) and Riesz Potential Integrability Erratum -/

section RieszPotentialKelvin

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- **Erratum (L295–310 / Eq. (29-2a)):** For EVERY local field $L$, $\gamma > 0$, and $x \ne 0$,
the indicator $f = \mathbf{1}_{\mathcal{O}_L}$ belongs to $\mathcal{D}(L) \subseteq
\mathcal{H}_\infty(L)$, yet NEITHER the inverted Riesz integrand
$y \mapsto |x^{-1} - y|_L^{\gamma - 1} f(y^{-1})$ NOR the weighted integrand
$z \mapsto |z|_L^{-(1+\gamma)} |x^{-1} z - 1|_L^{\gamma - 1} f(z)$ of Eq. (29-2a) is
$\mu_L$-integrable. -/
theorem rieszPotential_kelvin_not_integrable_indicator [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) {x : L} (hx : x ≠ 0) :
    let f : L → ℂ := (𝒪[L] : Set L).indicator 1
    f ∈ localSchwartz L ∧
      ¬ Integrable (fun z : L ↦
        ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
          (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z)
        (localAddHaar L) ∧
      ¬ Integrable (fun y : L ↦
        ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹)
        (localAddHaar L) := by
  let f : L → ℂ := (𝒪[L] : Set L).indicator 1
  have hf_sch : f ∈ localSchwartz L :=
    localSchwartz_indicator_isCompact_isOpen (IsNonarchimedeanLocalField.isCompact_closedBall L 1)
      (Valuation.isOpen_integer (R := L)) 1
  have hnot_z : ¬ Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z)
      (localAddHaar L) := by
    intro hint
    have hq1_r : (1 : ℝ) < Nat.card 𝓀[L] := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
    have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[L] := Nat.one_lt_cast.mpr Finite.one_lt_card
    have hx_val : normalizedValuationWithZero L x =
        WithZero.exp (normalizedValuation L (Units.mk0 x hx)).toAdd := by
      have h := normalizedValuationWithZero_coe (Units.mk0 x hx)
      rw [Units.val_mk0] at h; rwa [WithZero.exp, ofAdd_toAdd]
    let kx : ℤ := (normalizedValuation L (Units.mk0 x hx)).toAdd
    have hx_abs : normalizedAbsoluteValue L x = (Nat.card 𝓀[L] : ℚ≥0) ^ (-kx) :=
      mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp (mem_valuationSphere_iff.mpr hx_val)
    let k₀ : ℤ := max 0 (kx + 1)
    let S : ℕ → Set L := fun m ↦ valuationSphere L (k₀ + m)
    have hS_meas (m : ℕ) : MeasurableSet (S m) :=
      (valuationSphere_isOpen_isCompact _).1.measurableSet
    have hS_disj : Pairwise (Function.onFun Disjoint S) := fun m₁ m₂ hne ↦
      disjoint_left.mpr fun z hm hn ↦ hne (by
        have heq := WithZero.exp_injective
          ((mem_valuationSphere_iff.mp hm).symm.trans (mem_valuationSphere_iff.mp hn))
        omega)
    let g : L → ℂ := fun z ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z
    have h_on_S (m : ℕ) : ∀ z ∈ S m, ((Nat.card 𝓀[L] : ℝ≥0∞) ^ (k₀ + m)) ≤ ‖g z‖ₑ := fun z hz ↦ by
      have hz_abs : normalizedAbsoluteValue L z = (Nat.card 𝓀[L] : ℚ≥0) ^ (-(k₀ + m)) :=
        mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hz
      have hz_int : z ∈ (𝒪[L] : Set L) :=
        (mem_integer_iff_normalizedAbsoluteValue_le_one z).mpr
          (hz_abs ▸ zpow_le_one_of_nonpos₀ hq1.le (by omega))
      have hxinvz : x⁻¹ * z ∈ valuationBall L 1 := by
        rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul, map_inv₀, hx_abs, hz_abs,
          ← zpow_neg, neg_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
        exact zpow_le_zpow_right₀ hq1.le (by omega)
      have hgz_norm : ‖g z‖ = (Nat.card 𝓀[L] : ℝ) ^ (((k₀ + m : ℤ) : ℝ) * (1 + γ)) := by
        dsimp only [g, f]
        rw [Set.indicator_of_mem hz_int, Pi.one_apply, Complex.real_smul, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (NNRat.cast_nonneg _) _) (Real.rpow_nonneg (NNRat.cast_nonneg _) _)),
          normalizedAbsoluteValue_sub_one_of_mem_valuationBall_one hxinvz,
          NNRat.cast_one, Real.one_rpow, mul_one, hz_abs, NNRat.cast_zpow, NNRat.cast_natCast,
          ← Real.rpow_intCast (Nat.card 𝓀[L] : ℝ), ← Real.rpow_mul (zero_lt_one.trans hq1_r).le]
        congr 1; push_cast; ring
      have hpow_le : (Nat.card 𝓀[L] : ℝ) ^ ((k₀ + m : ℤ) : ℝ) ≤ ‖g z‖ := by
        rw [hgz_norm]
        have hkm : (0 : ℝ) ≤ ((k₀ + m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ k₀ + m)
        exact Real.rpow_le_rpow_of_exponent_le hq1_r.le (by nlinarith)
      have h_enn : (Nat.card 𝓀[L] : ℝ≥0∞) ^ (k₀ + m) =
          ENNReal.ofReal ((Nat.card 𝓀[L] : ℝ) ^ ((k₀ + m : ℤ) : ℝ)) := by
        have hq_nn : (Nat.card 𝓀[L] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ← ENNReal.ofReal_coe_nnreal,
          NNReal.coe_zpow, NNReal.coe_natCast, ← Real.rpow_intCast]
      rw [h_enn, ← ofReal_norm (g z)]; exact ENNReal.ofReal_le_ofReal hpow_le
    have hinf_m (m : ℕ) : (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) ≤
        ∫⁻ z in S m, ‖g z‖ₑ ∂(localAddHaar L) := by
      calc (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹)
        _ = (Nat.card 𝓀[L] : ℝ≥0∞) ^ (k₀ + m) *
              ((1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) * (Nat.card 𝓀[L] : ℝ≥0∞) ^ (-(k₀ + m))) := by
            rw [mul_left_comm, ← ENNReal.zpow_add (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
              (ENNReal.natCast_ne_top _), add_neg_cancel, zpow_zero, mul_one]
        _ = ∫⁻ _ in S m, (Nat.card 𝓀[L] : ℝ≥0∞) ^ (k₀ + m) ∂(localAddHaar L) := by
            rw [setLIntegral_const, localAddHaar_valuationSphere]
        _ ≤ ∫⁻ z in S m, ‖g z‖ₑ ∂(localAddHaar L) := setLIntegral_mono' (hS_meas m) (h_on_S m)
    have hpos_c : (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) ≠ 0 := by
      rw [ne_eq, tsub_eq_zero_iff_le, not_le, ENNReal.inv_lt_one]
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
    have htop : ∫⁻ z in ⋃ m : ℕ, S m, ‖g z‖ₑ ∂(localAddHaar L) = ∞ := by
      rw [lintegral_iUnion hS_meas hS_disj]
      exact eq_top_iff.mpr ((ENNReal.tsum_const_eq_top_of_ne_zero hpos_c).symm.trans_le
        (tsum_le_tsum hinf_m))
    have hfin := hint.2; rw [HasFiniteIntegral] at hfin
    exact hfin.ne (top_unique (htop.symm.trans_le (setLIntegral_le_lintegral _ _)))
  exact ⟨hf_sch, hnot_z, fun h ↦ hnot_z ((integrable_rieszPotential_fieldKelvin_iff γ f hx).mp h)⟩

/-- **Sharp Eq. (29-2a) under valid weighted integrability:** when $x \ne 0$ and the weighted
Riesz integrand $z \mapsto |z|_L^{-(1+\gamma)} |x^{-1} z - 1|_L^{\gamma - 1} f(z)$ is
$\mu_L$-integrable, all three Riesz-potential integrals converge and satisfy Eq. (29-2a). -/
theorem rieszPotential_kelvin_eq [MeasurableSpace L] [BorelSpace L] (γ : ℝ) (f : L → ℂ)
    {x : L} (hx : x ≠ 0)
    (hf : Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z) (localAddHaar L)) :
    Integrable (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹)
        (localAddHaar L) ∧
      Integrable (fun z : L ↦
        ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (γ - 1)) •
          (((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)) (localAddHaar L) ∧
      rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
        rieszPotentialConst L γ • ∫ z : L,
          ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
            (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z ∂(localAddHaar L) ∧
      rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
        ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
          rieszPotential L γ (fun z ↦ ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)
            x := by
  have hwt (z : L) :
      ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ)) *
        (normalizedAbsoluteValue L (x⁻¹ * z - 1) : ℝ) ^ (γ - 1)) • f z =
      ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
        (((normalizedAbsoluteValue L (x - z) : ℝ) ^ (γ - 1)) •
          (((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)) := by
    rw [show x⁻¹ * z - 1 = -(x⁻¹ * (x - z)) by field_simp [hx]; ring,
      normalizedAbsoluteValue_neg_local, map_mul, NNRat.cast_mul,
      Real.mul_rpow (NNRat.cast_nonneg _) (NNRat.cast_nonneg _), smul_smul, smul_smul]
    congr 1; ring
  have hc0 : (normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (NNRat.cast_pos.mpr ((normalizedAbsoluteValue L).pos (inv_ne_zero hx)))
      _).ne'
  have hint_z2 : Integrable (fun z : L ↦
      ((normalizedAbsoluteValue L (x - z) : ℝ) ^ (γ - 1)) •
        (((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)) (localAddHaar L) := by
    rw [← integrable_smul_iff hc0]; exact hf.congr (.of_forall hwt)
  have heq_main : rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
      ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
        rieszPotential L γ (fun z ↦ ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z) x := by
    rw [rieszPotential_apply, rieszPotential_apply]
    exact LocalFieldAnalysis.rieszPotential_fieldKelvin_eq γ f hx
  refine ⟨(integrable_rieszPotential_fieldKelvin_iff γ f hx).mpr hf, hint_z2, ?_, heq_main⟩
  rw [heq_main, rieszPotential_apply, LocalFieldAnalysis.rieszPotential_apply,
    ← rieszPotentialConst_def, smul_comm, ← integral_smul]
  congr 1; exact integral_congr_ae (.of_forall fun z ↦ (hwt z).symm)

/-- **Unconditional Eq. (29-2a) on $\mathcal{D}(L \setminus \{0\})$:** for $\gamma > 0$,
$\gamma \ne 1$, $x \ne 0$, and $f \in C_c^\infty(L \setminus \{0\})$, the Riesz constant is
nonzero, both sides are integrable, and Eq. (29-2a) holds. -/
theorem rieszPotential_kelvin_eq_of_puncturedLocalSchwartz [MeasurableSpace L] [BorelSpace L]
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) {f : L → ℂ} (hf : f ∈ puncturedLocalSchwartz L)
    {x : L} (hx : x ≠ 0) :
    rieszPotentialConst L γ ≠ 0 ∧
      Integrable (fun y : L ↦ ((normalizedAbsoluteValue L (x⁻¹ - y) : ℝ) ^ (γ - 1)) • f y⁻¹)
        (localAddHaar L) ∧
      rieszPotential L γ (fun y ↦ f y⁻¹) x⁻¹ =
        ((normalizedAbsoluteValue L x⁻¹ : ℝ) ^ (γ - 1)) •
          rieszPotential L γ (fun z ↦ ((normalizedAbsoluteValue L z : ℝ) ^ (-(1 + γ))) • f z)
            x := by
  obtain ⟨hc, hint, heq⟩ :=
    LocalFieldAnalysis.rieszPotential_fieldKelvin_eq_of_puncturedLocalSchwartz hγ hγ1 hf hx
  exact ⟨hc, hint, by simpa only [rieszPotential_apply] using heq⟩

end RieszPotentialKelvin

/-! ### Section 4 Main Kelvin Invariance Theorem and Eq. (4-1a) Erratum -/

section KelvinTheorem

section RepairedTheorem

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- **Sharp Repaired Main Kelvin Theorem (L325–328):** for every $n$, every integral basis
`B` of an unramified extension $L / K$, every $\alpha > 0$, every $u \in \mathcal{H}_\infty(K^n)$,
and every $x \ne 0$ in $K^n$:
1. the hypersingular integrand of $\mathcal{K} u$ at $x$ is $\mu_{K^n}$-integrable; and
2. $(D^{\alpha,n}(\mathcal{K} u))(x) = \|x\|_K^{-(\alpha + n)} (D^{\alpha,n} u)(\mathcal{J} x)$. -/
theorem kelvin_transform_theorem {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    (u : SmoothSobolevSpace K n χ hχ) {x : Fin n → K} (hx : x ≠ 0) :
    Integrable (fun y : Fin n → K ↦
      ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) •
        (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u) x -
          kelvinTransform B α (smoothSobolevToC0 K n χ hχ u) y)) (localVecHaar K n) ∧
      vladimirovOp K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) x =
        ((localVecNorm K x : ℝ) ^ (-(α + n))) •
          vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) (kelvinInversion B x) := by
  refine ⟨?_, ?_⟩
  · simpa only [kelvinTransform_def, smoothSobolevToC0_apply] using
      LocalFieldAnalysis.Unramified.integrable_vladimirovKernel_kelvinTransform_of_smooth
        B hα u hx
  · simpa only [vladimirovOp_apply, kelvinTransform_def, smoothSobolevToC0_apply,
        kelvinInversion_apply] using
      LocalFieldAnalysis.Unramified.vladimirovSingularOp_kelvinTransform_of_smooth B hα u hx

/-- **Multiplied Form of the Repaired Main Kelvin Theorem:**
$(D^{\alpha,n} u)(\mathcal{J} x) = \|x\|_K^{\alpha + n} (D^{\alpha,n}(\mathcal{K} u))(x)$ for
every $u \in \mathcal{H}_\infty(K^n)$, $\alpha > 0$, and $x \ne 0$. -/
theorem kelvin_transform_theorem_mul {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    (u : SmoothSobolevSpace K n χ hχ) {x : Fin n → K} (hx : x ≠ 0) :
    vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) (kelvinInversion B x) =
      ((localVecNorm K x : ℝ) ^ (α + n)) •
        vladimirovOp K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) x := by
  simpa only [vladimirovOp_apply, kelvinTransform_def, smoothSobolevToC0_apply,
      kelvinInversion_apply] using
    LocalFieldAnalysis.Unramified.vladimirovSingularOp_kelvinTransform_mul B hα u hx

/-- **Real-Valued Specialization (Abstract):** for $u \in \mathcal{H}_\infty^{\mathbb{R}}(K^n)$
and $\alpha > 0$, $\mathcal{K} u$ is real-valued everywhere, $(D^{\alpha,n}(\mathcal{K} u))(x)$
is real at every $x \ne 0$, and $(D^{\alpha,n} u)(\mathcal{J} x) =
\|x\|_K^{\alpha + n} (D^{\alpha,n}(\mathcal{K} u))(x)$. -/
theorem kelvin_transform_theorem_real {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    {u : SmoothSobolevSpace K n χ hχ} (hu : u ∈ SmoothSobolevSpaceReal K n χ hχ)
    {x : Fin n → K} (hx : x ≠ 0) :
    (∀ y : Fin n → K, (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u) y).im = 0) ∧
      (vladimirovOp K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) x).im = 0 ∧
      vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) (kelvinInversion B x) =
        ((localVecNorm K x : ℝ) ^ (α + n)) •
          vladimirovOp K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) x := by
  have hu_im : ∀ z : Fin n → K, (smoothSobolevToC0 K n χ hχ u z).im = 0 :=
    mem_SmoothSobolevSpaceReal_iff.mp hu
  have hkt_im : ∀ y : Fin n → K,
      (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u) y).im = 0 := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; rw [kelvinTransform_zero, Complex.zero_im]
    · rw [kelvinTransform_of_ne_zero B α _ hy, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hu_im _, mul_zero]
  have hsm_real := vladimirovSmoothOp_mem_real (one_le_of_integerBasis B) hχ hα hu
  have hop_im :
      (vladimirovOp K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) x).im = 0 := by
    rw [(kelvin_transform_theorem B hα u hx).2,
      ← vladimirovSmoothOp_apply_eq_vladimirovOp (one_le_of_integerBasis B) hχ hα u
        (kelvinInversion B x),
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (mem_SmoothSobolevSpaceReal_iff.mp hsm_real) (kelvinInversion B x), mul_zero]
  exact ⟨hkt_im, hop_im, kelvin_transform_theorem_mul B hα u hx⟩

end RepairedTheorem

/-- **Erratum (L320 / Eq. (4-1a) and L325–328 Theorem):** on $K = \mathbb{Q}_2$,
$L = \mathbb{Q}_2(\zeta_3)$, $n = 2$, $\alpha = 2$, and $u = \mathbf{1}_{\mathbb{Z}_2^2} \in
\mathcal{D}(\mathbb{Q}_2^2) \subset \mathcal{H}_\infty(\mathbb{Q}_2^2)$, the literal claim
$(D^{2,2} u)(x) = \|x\|^4 D^{2,2}(\mathcal{K} u)(x)$ fails both at $x = 0$ ($4/5 \ne 0$) and at
the nonzero interior point $x = (2, 0)$ with $\|x\| = 2^{-1} < 1$ ($4/5 \ne -1/5$, since
$(D^{2,2}(\mathcal{K} u))(x) = -16/5$ and $(D^{2,2} u)(\mathcal{J} x) = -1/5$). -/
theorem literal_kelvin_theorem_false
    (B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic]) :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
    let u : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
    let x : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), 0]
    (vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) 0 = 4 / 5 ∧
      ((localVecNorm ℚ_[2] (0 : Fin 2 → ℚ_[2]) : ℝ) ^ (2 + (2 : ℕ) : ℝ)) •
        vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)) 0 = 0 ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) 0 ≠
        ((localVecNorm ℚ_[2] (0 : Fin 2 → ℚ_[2]) : ℝ) ^ (2 + (2 : ℕ) : ℝ)) •
          vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)) 0) ∧
    (x ≠ 0 ∧ localVecNorm ℚ_[2] x = 2⁻¹ ∧
      kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) =
        ({0}ᶜ : Set (Fin 2 → ℚ_[2])).indicator
          (fun y ↦ if 1 ≤ localVecNorm ℚ_[2] y then 1 else 0) ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) x = 4 / 5 ∧
      vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)) x =
        -16 / 5 ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) (kelvinInversion B x) = -1 / 5 ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) x ≠
        ((localVecNorm ℚ_[2] x : ℝ) ^ (2 + (2 : ℕ) : ℝ)) •
          vladimirovOp ℚ_[2] 2 2
            (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)) x) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  let u : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
  let x : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), 0]
  have hu_c0 : (smoothSobolevToC0 ℚ_[2] 2 χ hχ u : (Fin 2 → ℚ_[2]) → ℂ) = f₀ :=
    toC0_ofLocalSchwartz_eq hχ hf₀
  obtain ⟨hc, hsing0, -, -, -, -, -⟩ := vladimirov_padic_two_witness
  have hx_norm : localVecNorm ℚ_[2] x = 2⁻¹ := by
    refine le_antisymm (localVecNorm_le_iff.mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [x, padicTwo_two_abs]
      · simp [x]
    · simpa [x, padicTwo_two_abs] using normalizedAbsoluteValue_le_localVecNorm x 0
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, localVecNorm_zero] at hx_norm; norm_num at hx_norm
  have hx_box : x ∈ integerBox ℚ_[2] (Fin 2) := by
    rw [mem_integerBox_iff_localVecNorm_le_one, hx_norm]; norm_num
  have hv0 : vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) 0 = 4 / 5 := by
    rw [hu_c0, vladimirovOp_apply]; exact hsing0
  have hvx : vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) x = 4 / 5 := by
    rw [hu_c0, vladimirovOp_apply]
    have htr : (fun z : Fin 2 → ℚ_[2] ↦ f₀ (z + x)) = f₀ := funext fun z ↦ by
      by_cases hz : z ∈ integerBox ℚ_[2] (Fin 2) <;> simp [f₀, add_mem_integerBox_iff hx_box, hz]
    have h1 := LocalFieldAnalysis.vladimirovSingularOp_translate (K := ℚ_[2]) (n := 2) 2 f₀ x 0
    rw [zero_add, htr] at h1; rw [← h1]; exact hsing0
  have hkt : kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u) =
      ({0}ᶜ : Set (Fin 2 → ℚ_[2])).indicator
        (fun y ↦ if 1 ≤ localVecNorm ℚ_[2] y then 1 else 0) := by
    ext y; rw [hu_c0]
    by_cases hy : y = 0
    · subst hy; rw [kelvinTransform_zero, Set.indicator_of_notMem (by simp)]
    · rw [kelvinTransform_of_ne_zero B 2 f₀ hy, show (2 : ℝ) - (2 : ℕ) = 0 by norm_num,
        Real.rpow_zero, one_smul, Set.indicator_of_mem (by simpa using hy)]
      have hpos : (0 : ℚ≥0) < localVecNorm ℚ_[2] y := localVecNorm_pos_iff.mpr hy
      have hmem : kelvinInversion B y ∈ integerBox ℚ_[2] (Fin 2) ↔ 1 ≤ localVecNorm ℚ_[2] y := by
        rw [mem_integerBox_iff_localVecNorm_le_one, localVecNorm_kelvinInversion B y,
          inv_le_one_iff₀]
        exact ⟨fun h ↦ h.resolve_left (not_le_of_gt hpos), fun h ↦ Or.inr h⟩
      by_cases h1 : 1 ≤ localVecNorm ℚ_[2] y
      · dsimp only [f₀]
        rw [Set.indicator_of_mem (hmem.mpr h1), Pi.one_apply,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      · dsimp only [f₀]
        rw [Set.indicator_of_notMem (mt hmem.mp h1),
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
  have hvJx : vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)
      (kelvinInversion B x) = -1 / 5 := by
    rw [hu_c0, vladimirovOp_apply, vladimirovSingularOp_apply, hc]
    have hJn : localVecNorm ℚ_[2] (kelvinInversion B x) = 2 := by
      rw [localVecNorm_kelvinInversion, hx_norm, inv_inv]
    have hJnot : kelvinInversion B x ∉ integerBox ℚ_[2] (Fin 2) := by
      rw [mem_integerBox_iff_localVecNorm_le_one, hJn]; norm_num
    have hfun : (fun y : Fin 2 → ℚ_[2] ↦
        ((localVecNorm ℚ_[2] (kelvinInversion B x - y) : ℝ) ^ (-((2 : ℕ) + 2 : ℝ))) •
          (f₀ (kelvinInversion B x) - f₀ y)) =
        (integerBox ℚ_[2] (Fin 2)).indicator (fun _ ↦ (-1 / 16 : ℂ)) := by
      ext y; by_cases hy : y ∈ integerBox ℚ_[2] (Fin 2)
      · have hylt : localVecNorm ℚ_[2] y < localVecNorm ℚ_[2] (kelvinInversion B x) := by
          rw [mem_integerBox_iff_localVecNorm_le_one] at hy
          rw [hJn]; exact hy.trans_lt (by norm_num)
        have hny : localVecNorm ℚ_[2] (kelvinInversion B x - y) = 2 := by
          rw [sub_eq_add_neg, localVecNorm_eq_of_lt (by simpa [localVecNorm_neg] using hylt), hJn]
        rw [Set.indicator_of_mem hy, show f₀ (kelvinInversion B x) = 0 from
            Set.indicator_of_notMem hJnot _,
          show f₀ y = 1 from Set.indicator_of_mem hy _, zero_sub, hny, Complex.real_smul,
          mul_neg_one]
        push_cast; norm_num
      · dsimp only [f₀]
        rw [Set.indicator_of_notMem hJnot, Set.indicator_of_notMem hy,
          Set.indicator_of_notMem hy, sub_self, smul_zero]
    rw [hfun, integral_indicator_const _ isOpen_integerBox.measurableSet, Complex.real_smul,
      Complex.real_smul, Measure.real, localVecHaar_integerBox, ENNReal.toReal_one]
    norm_num
  have hvkx : vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u)) x =
      -16 / 5 := by
    rw [(kelvin_transform_theorem B (by norm_num) u hx_ne).2, hvJx, hx_norm,
      NNRat.cast_inv, NNRat.cast_ofNat, Complex.real_smul]
    norm_num
  refine ⟨⟨hv0, ?_, ?_⟩, hx_ne, hx_norm, hkt, hvx, hvkx, hvJx, ?_⟩
  · rw [localVecNorm_zero, NNRat.cast_zero, Real.zero_rpow (by norm_num), zero_smul]
  · rw [hv0, localVecNorm_zero, NNRat.cast_zero, Real.zero_rpow (by norm_num), zero_smul]; norm_num
  · rw [hvx, hvkx, hx_norm, NNRat.cast_inv, NNRat.cast_ofNat, Complex.real_smul]; norm_num

end KelvinTheorem

/-! ### Section 4 Harmonicity Corollaries and Errata -/

section KelvinCorollaries

section CorollaryErrata

private noncomputable def harmTestFn : (Fin 2 → ℚ_[2]) → ℂ :=
  (integerBox ℚ_[2] (Fin 2)).indicator 1 +
    (4 / 3 : ℂ) • (localVecSphere ℚ_[2] 2 (-1)).indicator 1

private lemma harmTestFn_mem_localSchwartz : harmTestFn ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
  (localSchwartz (Fin 2 → ℚ_[2])).add_mem
    (localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1)
    ((localSchwartz (Fin 2 → ℚ_[2])).smul_mem (4 / 3 : ℂ)
      (localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 (-1))
        (isOpen_localVecSphere 2 (-1)) 1))

private lemma vladimirovOp_harmTestFn_eq_zero_of_mem_integerBox (x : Fin 2 → ℚ_[2])
    (hx : x ∈ integerBox ℚ_[2] (Fin 2)) :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    vladimirovOp ℚ_[2] 2 2 harmTestFn x = 0 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  let f₁ : (Fin 2 → ℚ_[2]) → ℂ := (localVecSphere ℚ_[2] 2 (-1)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  have hf₁ : f₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 (-1))
      (isOpen_localVecSphere 2 (-1)) 1
  obtain ⟨hc, hsing0, -, -, -, -, -⟩ := vladimirov_padic_two_witness
  have hint₀ :=
    integrable_vladimirovKernel_of_mem_localSchwartz (α := 2) (by omega) (by norm_num) hf₀ x
  have hint₁ := integrable_vladimirovKernel_of_mem_localSchwartz (α := 2) (by omega) (by norm_num)
    ((localSchwartz (Fin 2 → ℚ_[2])).smul_mem (4 / 3 : ℂ) hf₁) x
  have hv₀ : vladimirovOp ℚ_[2] 2 2 f₀ x = 4 / 5 := by
    have htr : (fun z : Fin 2 → ℚ_[2] ↦ f₀ (z + x)) = f₀ := funext fun z ↦ by
      by_cases hz : z ∈ integerBox ℚ_[2] (Fin 2) <;> simp [f₀, add_mem_integerBox_iff hx, hz]
    have h1 := LocalFieldAnalysis.vladimirovSingularOp_translate (K := ℚ_[2]) (n := 2) 2 f₀ x 0
    rw [zero_add, htr] at h1; rw [vladimirovOp_apply, ← h1]; exact hsing0
  have hv₁ : vladimirovOp ℚ_[2] 2 2 f₁ x = -3 / 5 := by
    have hx_le : localVecNorm ℚ_[2] x ≤ 1 := mem_integerBox_iff_localVecNorm_le_one.mp hx
    have hxnot : x ∉ localVecSphere ℚ_[2] 2 (-1) := by
      rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2]
      intro heq; rw [heq] at hx_le; norm_num at hx_le
    have hfun : (fun y : Fin 2 → ℚ_[2] ↦
        ((localVecNorm ℚ_[2] (x - y) : ℝ) ^ (-((2 : ℕ) + 2 : ℝ))) • (f₁ x - f₁ y)) =
        (localVecSphere ℚ_[2] 2 (-1)).indicator (fun _ ↦ (-1 / 16 : ℂ)) := by
      ext y; by_cases hy : y ∈ localVecSphere ℚ_[2] 2 (-1)
      · have hyn : localVecNorm ℚ_[2] y = 2 := by
          simpa [_root_.Padic.natCard_residueField 2] using mem_localVecSphere_iff.mp hy
        have hlt : localVecNorm ℚ_[2] x < localVecNorm ℚ_[2] (-y) := by
          rw [localVecNorm_neg, hyn]; exact hx_le.trans_lt (by norm_num)
        have hxy : localVecNorm ℚ_[2] (x - y) = 2 := by
          rw [sub_eq_add_neg, add_comm, localVecNorm_eq_of_lt hlt, localVecNorm_neg, hyn]
        rw [Set.indicator_of_mem hy, show f₁ x = 0 from Set.indicator_of_notMem hxnot _,
          show f₁ y = 1 from Set.indicator_of_mem hy _, zero_sub, hxy, Complex.real_smul,
          mul_neg_one]
        push_cast; norm_num
      · simp [f₁, hxnot, hy]
    rw [vladimirovOp_apply, vladimirovSingularOp_apply, hc, hfun,
      integral_indicator_const _ (measurableSet_localVecSphere 2 (-1)), Complex.real_smul,
      Complex.real_smul, localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2]
    norm_num
  have hres : vladimirovOp ℚ_[2] 2 2 harmTestFn x = 0 := by
    change vladimirovOp ℚ_[2] 2 2 (f₀ + (4 / 3 : ℂ) • f₁) x = 0
    rw [vladimirovOp_add 2 hint₀ hint₁, vladimirovOp_smul, hv₀, hv₁]; norm_num
  exact hres

private lemma kelvinTransform_harmTestFn_cases
    (B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic]) :
    (∀ y ∈ (localLatticeBox ℚ_[2] 2 2 : Set (Fin 2 → ℚ_[2])),
      kelvinTransform B 2 harmTestFn y = 0) ∧
    (∀ y ∈ localVecSphere ℚ_[2] 2 1,
      kelvinTransform B 2 harmTestFn y = (4 / 3 : ℂ)) ∧
    (∀ y ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ,
      kelvinTransform B 2 harmTestFn y = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact kelvinTransform_zero B 2 harmTestFn
    · rw [kelvinTransform_of_ne_zero B 2 harmTestFn hy0, show (2 : ℝ) - (2 : ℕ) = 0 by norm_num,
        Real.rpow_zero, one_smul]
      have hyle : localVecNorm ℚ_[2] y ≤ 4⁻¹ :=
        (by simpa [_root_.Padic.natCard_residueField 2] using
          mem_localLatticeBox_iff_localVecNorm_le.mp hy :
            localVecNorm ℚ_[2] y ≤ (2 : ℚ≥0) ^ (-2 : ℤ)).trans_eq (by norm_num)
      have hJge : 4 ≤ localVecNorm ℚ_[2] (kelvinInversion B y) := by
        rw [localVecNorm_kelvinInversion, ← inv_inv (4 : ℚ≥0),
          inv_le_inv₀ (by norm_num) (localVecNorm_pos_iff.mpr hy0)]
        exact hyle
      have hnot0 : kelvinInversion B y ∉ integerBox ℚ_[2] (Fin 2) := by
        rw [mem_integerBox_iff_localVecNorm_le_one]
        exact not_le_of_gt (lt_of_lt_of_le (by norm_num) hJge)
      have hnot1 : kelvinInversion B y ∉ localVecSphere ℚ_[2] 2 (-1) := by
        rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2]
        intro h; rw [h] at hJge; norm_num at hJge
      dsimp only [harmTestFn]
      rw [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem hnot0,
        Set.indicator_of_notMem hnot1, smul_zero, add_zero]
  · intro y hy
    have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_localVecSphere 2 1 (h0 ▸ hy)
    have hJn : localVecNorm ℚ_[2] (kelvinInversion B y) = 2 := by
      have hyn : localVecNorm ℚ_[2] y = 2⁻¹ := by
        simpa [_root_.Padic.natCard_residueField 2] using mem_localVecSphere_iff.mp hy
      rw [localVecNorm_kelvinInversion, hyn, inv_inv]
    have hnot0 : kelvinInversion B y ∉ integerBox ℚ_[2] (Fin 2) := by
      rw [mem_integerBox_iff_localVecNorm_le_one, hJn]; norm_num
    have hmem1 : kelvinInversion B y ∈ localVecSphere ℚ_[2] 2 (-1) := by
      rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2, hJn]; norm_num
    rw [kelvinTransform_of_ne_zero B 2 harmTestFn hy0, show (2 : ℝ) - (2 : ℕ) = 0 by norm_num,
      Real.rpow_zero, one_smul]
    dsimp only [harmTestFn]
    rw [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem hnot0,
      Set.indicator_of_mem hmem1, Pi.one_apply, smul_eq_mul, mul_one, zero_add]
  · intro y hy
    have hy_ge : 1 ≤ localVecNorm ℚ_[2] y := by
      by_contra hlt
      exact hy ((mem_localLatticeBox_padic_two_one_iff_lt_one y).mpr (lt_of_not_ge hlt))
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, localVecNorm_zero] at hy_ge; norm_num at hy_ge
    have hJn_le : localVecNorm ℚ_[2] (kelvinInversion B y) ≤ 1 := by
      rw [localVecNorm_kelvinInversion]; exact inv_le_one_of_one_le₀ hy_ge
    have hmem0 : kelvinInversion B y ∈ integerBox ℚ_[2] (Fin 2) :=
      mem_integerBox_iff_localVecNorm_le_one.mpr hJn_le
    have hnot1 : kelvinInversion B y ∉ localVecSphere ℚ_[2] 2 (-1) := by
      rw [mem_localVecSphere_iff, _root_.Padic.natCard_residueField 2]
      intro h; rw [h] at hJn_le; norm_num at hJn_le
    rw [kelvinTransform_of_ne_zero B 2 harmTestFn hy0, show (2 : ℝ) - (2 : ℕ) = 0 by norm_num,
      Real.rpow_zero, one_smul]
    dsimp only [harmTestFn]
    rw [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hmem0,
      Set.indicator_of_notMem hnot1, Pi.one_apply, smul_zero, add_zero]

/-- **Erratum (L330–333 Corollary at $G \ni 0$):** on $\mathbb{Q}_2^2$ with $\alpha = 2$, the
Schwartz function $u_{\mathrm{harm}} = \mathbf{1}_{\mathbb{Z}_2^2} + \frac{4}{3}
\mathbf{1}_{S_{\mathbb{Q}_2}^2(-1)} \in \mathcal{D}(\mathbb{Q}_2^2) \subset
\mathcal{H}_\infty(\mathbb{Q}_2^2)$ is $2$-harmonic on $\mathbb{Z}_2^2$ (which contains $0$),
yet $(D^{2,2}(\mathcal{K} u_{\mathrm{harm}}))(0) = -16 \ne 0$. -/
theorem literal_kelvin_corollary_at_zero_false :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    ∃ u_harm : SmoothSobolevSpace ℚ_[2] 2 χ hχ,
      (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm : (Fin 2 → ℚ_[2]) → ℂ) =
        (integerBox ℚ_[2] (Fin 2)).indicator 1 +
          (4 / 3 : ℂ) • (localVecSphere ℚ_[2] 2 (-1)).indicator 1 ∧
      (0 : Fin 2 → ℚ_[2]) ∈ integerBox ℚ_[2] (Fin 2) ∧
      IsAlphaHarmonic ℚ_[2] 2 χ hχ 2 u_harm (integerBox ℚ_[2] (Fin 2)) ∧
      ∀ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
        vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 0 =
          -16 ∧
        vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 0 ≠
          0 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let u_harm : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨harmTestFn, harmTestFn_mem_localSchwartz⟩
  have hu_c0 : (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm : (Fin 2 → ℚ_[2]) → ℂ) = harmTestFn :=
    toC0_ofLocalSchwartz_eq hχ harmTestFn_mem_localSchwartz
  have h0_mem : (0 : Fin 2 → ℚ_[2]) ∈ integerBox ℚ_[2] (Fin 2) :=
    mem_integerBox_iff_localVecNorm_le_one.mpr (by rw [localVecNorm_zero]; exact zero_le_one)
  have hharm : IsAlphaHarmonic ℚ_[2] 2 χ hχ 2 u_harm (integerBox ℚ_[2] (Fin 2)) := fun x hx ↦ by
    rw [hu_c0]; exact vladimirovOp_harmTestFn_eq_zero_of_mem_integerBox x hx
  have hB_all : ∀ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
      vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 0 =
        -16 ∧
      vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 0 ≠
        0 := fun B ↦ by
    obtain ⟨hc, -, -, -, -, -, -⟩ := vladimirov_padic_two_witness
    obtain ⟨hB2, hS1, hB1c⟩ := kelvinTransform_harmTestFn_cases B
    let F : (Fin 2 → ℚ_[2]) → ℂ := fun y ↦
      ((localVecNorm ℚ_[2] (0 - y) : ℝ) ^ (-((2 : ℕ) + 2 : ℝ))) •
        (kelvinTransform B 2 harmTestFn 0 - kelvinTransform B 2 harmTestFn y)
    let B₁ : Set (Fin 2 → ℚ_[2]) := (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))
    let B₂ : Set (Fin 2 → ℚ_[2]) := (localLatticeBox ℚ_[2] 2 2 : Set (Fin 2 → ℚ_[2]))
    let S₁ : Set (Fin 2 → ℚ_[2]) := localVecSphere ℚ_[2] 2 1
    have hB₂_eq : Set.EqOn F (fun _ ↦ 0) B₂ := fun y hy ↦ by
      dsimp only [F]; rw [kelvinTransform_zero, hB2 y hy, sub_self, smul_zero]
    have hS₁_eq : Set.EqOn F (fun _ ↦ (-64 / 3 : ℂ)) S₁ := fun y hy ↦ by
      have hyn : localVecNorm ℚ_[2] y = 2⁻¹ := by
        simpa [_root_.Padic.natCard_residueField 2] using mem_localVecSphere_iff.mp hy
      dsimp only [F]
      rw [kelvinTransform_zero, hS1 y hy, zero_sub, zero_sub, localVecNorm_neg, hyn,
        Complex.real_smul]
      push_cast; norm_num
    have hB₁c_eq : Set.EqOn F (fun y ↦ -(((localVecNorm ℚ_[2] y : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ))
        B₁ᶜ := fun y hy ↦ by
      dsimp only [F]
      rw [kelvinTransform_zero, hB1c y hy, zero_sub, zero_sub, localVecNorm_neg, Complex.real_smul]
      push_cast; ring
    obtain ⟨hcomp_int, hcomp_val⟩ := integrableOn_and_integral_compl_localLatticeBox_padic_two
    have hB₂_int : IntegrableOn F B₂ (localVecHaar ℚ_[2] 2) :=
      (integrableOn_zero (μ := localVecHaar ℚ_[2] 2) (s := B₂)).congr_fun
        (fun y hy ↦ (hB₂_eq hy).symm) (isOpen_localLatticeBox 2 2).measurableSet
    have hS₁_int : IntegrableOn F S₁ (localVecHaar ℚ_[2] 2) :=
      (integrableOn_const (isCompact_localVecSphere 2 1).measure_ne_top).congr_fun
        (fun y hy ↦ (hS₁_eq hy).symm) (measurableSet_localVecSphere 2 1)
    have hB₁c_int : IntegrableOn F B₁ᶜ (localVecHaar ℚ_[2] 2) :=
      (hcomp_int.ofReal.neg).congr_fun (fun y hy ↦ (hB₁c_eq hy).symm)
        (isOpen_localLatticeBox 2 1).measurableSet.compl
    have hB₁_union : S₁ ∪ B₂ = B₁ := by
      dsimp only [S₁, B₂, B₁]; rw [localVecSphere_eq_sdiff]
      exact Set.sdiff_union_of_subset (localLatticeBox_antitone 2 (by omega))
    have hdisj : Disjoint S₁ B₂ := by
      dsimp only [S₁, B₂]; rw [localVecSphere_eq_sdiff]; exact disjoint_sdiff_self_left
    have hval : vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2
        (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 0 = -16 := by
      rw [hu_c0, vladimirovOp_apply, vladimirovSingularOp_apply, hc]
      change (16 / 5 : ℝ) • ∫ y : Fin 2 → ℚ_[2], F y ∂(localVecHaar ℚ_[2] 2) = -16
      have hsplit : ∫ y : Fin 2 → ℚ_[2], F y ∂(localVecHaar ℚ_[2] 2) =
          (∫ y in B₁, F y ∂(localVecHaar ℚ_[2] 2)) +
            ∫ y in B₁ᶜ, F y ∂(localVecHaar ℚ_[2] 2) :=
        (integral_add_compl (isOpen_localLatticeBox 2 1).measurableSet
          (by rw [← integrableOn_univ, ← Set.union_compl_self B₁]
              exact (hB₁_union ▸ hS₁_int.union hB₂_int).union hB₁c_int)).symm
      have hB₁_val : ∫ y in B₁, F y ∂(localVecHaar ℚ_[2] 2) = -4 := by
        rw [← hB₁_union, setIntegral_union hdisj (isOpen_localLatticeBox 2 2).measurableSet
            hS₁_int hB₂_int,
          setIntegral_congr_fun (isOpen_localLatticeBox 2 2).measurableSet hB₂_eq, integral_zero,
          add_zero, setIntegral_congr_fun (measurableSet_localVecSphere 2 1) hS₁_eq,
          setIntegral_const, localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2,
          Complex.real_smul]
        norm_num
      have hB₁c_val : ∫ y in B₁ᶜ, F y ∂(localVecHaar ℚ_[2] 2) = -1 := by
        rw [setIntegral_congr_fun (isOpen_localLatticeBox 2 1).measurableSet.compl hB₁c_eq,
          integral_neg, integral_complex_ofReal, hcomp_val, Complex.ofReal_one]
      rw [hsplit, hB₁_val, hB₁c_val, Complex.real_smul]; norm_num
    exact ⟨hval, by rw [hval]; norm_num⟩
  exact ⟨u_harm, hu_c0, h0_mem, hharm, hB_all⟩

/-- **Erratum (L330–333 Corollary, $\mathcal{K} u \notin L^2(K^n) \supset \mathcal{H}_\infty$
for $\alpha \ge n/2$):** even when $0 \notin G$ (e.g. $G = S_{\mathbb{Q}_2}^2(0)$), the
function $u_{\mathrm{harm}} \in \mathcal{D}(\mathbb{Q}_2^2) \subset \mathcal{H}_\infty$ is
$2$-harmonic on $G$, yet $\mathcal{K} u_{\mathrm{harm}} \notin L^2(\mathbb{Q}_2^2)$ (and hence
$\mathcal{K} u_{\mathrm{harm}} \notin \mathcal{H}_\infty(\mathbb{Q}_2^2)$). -/
theorem kelvinTransform_not_mem_L2_of_alpha_ge_half_dim :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let G : Set (Fin 2 → ℚ_[2]) := localVecSphere ℚ_[2] 2 0
    ∃ u_harm : SmoothSobolevSpace ℚ_[2] 2 χ hχ,
      (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm : (Fin 2 → ℚ_[2]) → ℂ) =
        (integerBox ℚ_[2] (Fin 2)).indicator 1 +
          (4 / 3 : ℂ) • (localVecSphere ℚ_[2] 2 (-1)).indicator 1 ∧
      (0 : Fin 2 → ℚ_[2]) ∉ G ∧
      IsAlphaHarmonic ℚ_[2] 2 χ hχ 2 u_harm G ∧
      ∀ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
        ¬ MemLp (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 2
          (localVecHaar ℚ_[2] 2) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let u_harm : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨harmTestFn, harmTestFn_mem_localSchwartz⟩
  have hu_c0 : (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm : (Fin 2 → ℚ_[2]) → ℂ) = harmTestFn :=
    toC0_ofLocalSchwartz_eq hχ harmTestFn_mem_localSchwartz
  have hharm : IsAlphaHarmonic ℚ_[2] 2 χ hχ 2 u_harm (localVecSphere ℚ_[2] 2 0) :=
    fun x hx ↦ by
      rw [hu_c0]; refine vladimirovOp_harmTestFn_eq_zero_of_mem_integerBox x ?_
      rw [mem_integerBox_iff_localVecNorm_le_one]
      exact (by simpa using mem_localVecSphere_iff.mp hx : localVecNorm ℚ_[2] x = 1).le
  have hnotmem : ∀ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
      ¬ MemLp (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm)) 2
        (localVecHaar ℚ_[2] 2) := fun B hmem ↦ by
    rw [hu_c0] at hmem
    have hint_sq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    let μ := localVecHaar ℚ_[2] 2
    let S : ℕ → Set (Fin 2 → ℚ_[2]) := fun m ↦ localVecSphere ℚ_[2] 2 (-(m : ℤ))
    have hS_meas (m : ℕ) : MeasurableSet (S m) := measurableSet_localVecSphere 2 _
    have hS_disj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
      pairwiseDisjoint_localVecSphere 2 (by omega)
    obtain ⟨-, -, hB1c⟩ := kelvinTransform_harmTestFn_cases B
    let c : ℝ≥0∞ := 1 - (2 : ℝ≥0∞) ^ (-(2 : ℤ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      rw [ne_eq, tsub_eq_zero_iff_le, not_le, ENNReal.zpow_neg, zpow_two, ENNReal.inv_lt_one]
      norm_num
    have hge_m (m : ℕ) : c ≤ ∫⁻ y in S m, ‖‖kelvinTransform B 2 harmTestFn y‖ ^ 2‖ₑ ∂μ := by
      have hconst : Set.EqOn (fun y ↦ ‖‖kelvinTransform B 2 harmTestFn y‖ ^ 2‖ₑ)
          (fun _ ↦ 1) (S m) := fun y hy ↦ by
        have hyc : y ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2]))ᶜ := by
          rw [compl_localLatticeBox_padic_two_one_eq_iUnion]; exact mem_iUnion.mpr ⟨m, hy⟩
        dsimp only; rw [hB1c y hyc, norm_one, one_pow, eNorm_one]
      have hmeas_ge : c ≤ μ (S m) := by
        dsimp only [S, c]
        rw [localVecHaar_localVecSphere, _root_.Padic.natCard_residueField 2, mul_neg, neg_neg,
          Nat.cast_ofNat, show ((2 : ℕ) : ℤ) = 2 by rfl]
        have hge1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ ((2 : ℤ) * (m : ℤ)) := by
          rw [show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          exact one_le_pow₀ (by norm_num)
        simpa only [mul_one] using mul_le_mul' le_rfl hge1
      rw [setLIntegral_congr_fun (hS_meas m) hconst, setLIntegral_const, one_mul]
      exact hmeas_ge
    have htop : ∫⁻ y in ⋃ m : ℕ, S m, ‖‖kelvinTransform B 2 harmTestFn y‖ ^ 2‖ₑ ∂μ = ∞ := by
      rw [lintegral_iUnion hS_meas hS_disj]
      exact eq_top_iff.mpr ((ENNReal.tsum_const_eq_top_of_ne_zero hc_ne).symm.trans_le
        (tsum_le_tsum hge_m))
    have hfin := hint_sq.2; rw [HasFiniteIntegral] at hfin
    exact hfin.ne (top_unique (htop.symm.trans_le (setLIntegral_le_lintegral _ _)))
  exact ⟨u_harm, hu_c0, zero_notMem_localVecSphere 2 0, hharm, hnotmem⟩

end CorollaryErrata

section RepairedCorollaries

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- **Sharp Repaired Corollary 1 (Pointwise $\alpha$-Harmonicity on $\mathcal{J}(G)$):** for any
subset $G \subseteq K^n \setminus \{0\}$, if $u \in \mathcal{H}_\infty(K^n)$ is $\alpha$-harmonic
on $G$ ($\alpha > 0$), then $\mathcal{K} u$ is pointwise $\alpha$-harmonic on
$\mathcal{J}(G) \subseteq K^n \setminus \{0\}$. -/
theorem kelvin_transform_corollary_pointwise {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    {u : SmoothSobolevSpace K n χ hχ} {G : Set (Fin n → K)}
    (hG : G ⊆ ({0}ᶜ : Set (Fin n → K))) (hu : IsAlphaHarmonic K n χ hχ α u G) :
    IsAlphaHarmonicPointwise K n α (kelvinTransform B α (smoothSobolevToC0 K n χ hχ u))
      (kelvinInversion B '' G) := by
  rintro y ⟨x, hxG, rfl⟩
  have hy0 : kelvinInversion B x ≠ 0 :=
    LocalFieldAnalysis.Unramified.kelvinInversion_ne_zero B (hG hxG)
  obtain ⟨hint, heq⟩ := kelvin_transform_theorem B hα u hy0
  exact ⟨hint, by rw [heq, kelvinInversion_invol, hu x hxG, smul_zero]⟩

/-- **Punctured Schwartz Preservation and Sobolev Lifting:** if $\varphi \in \mathcal{D}(K^n)$
satisfies $\varphi(0) = 0$ (i.e. $\varphi \in \mathcal{D}(K^n \setminus \{0\})$), then
$\mathcal{K} \varphi \in \mathcal{D}(K^n \setminus \{0\})$ and $\mathcal{K} \varphi$ lifts to
a smooth Sobolev element $v \in \mathcal{H}_\infty(K^n)$ with $\widetilde{v} = \mathcal{K}
\varphi$. -/
theorem kelvin_transform_sobolev_of_puncturedLocalSchwartz {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ puncturedLocalSchwartz (Fin n → K)) :
    kelvinTransform B α φ ∈ puncturedLocalSchwartz (Fin n → K) ∧
      ∃ v : SmoothSobolevSpace K n χ hχ,
        (smoothSobolevToC0 K n χ hχ v : (Fin n → K) → ℂ) = kelvinTransform B α φ := by
  have hk_punc : kelvinTransform B α φ ∈ puncturedLocalSchwartz (Fin n → K) := by
    simpa only [kelvinTransform_def] using
      LocalFieldAnalysis.Unramified.kelvinTransform_mem_puncturedLocalSchwartz B α hφ
  refine ⟨hk_punc, LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ ⟨kelvinTransform B α φ,
    hk_punc.1⟩, toC0_ofLocalSchwartz_eq hχ hk_punc.1⟩

/-- **Sharp Repaired Corollary 2 (Sobolev $\alpha$-Harmonicity on $\mathcal{J}(G)$):** if $u$ is
$\alpha$-harmonic on $G \subseteq K^n \setminus \{0\}$ ($\alpha > 0$) and $v \in
\mathcal{H}_\infty(K^n)$ satisfies $\widetilde{v} = \mathcal{K} \widetilde{u}$ (which always
holds when $u \in \mathcal{D}(K^n \setminus \{0\})$), then $v$ is $\alpha$-harmonic on
$\mathcal{J}(G)$ in $\mathcal{H}_\infty(K^n)$. -/
theorem kelvin_transform_corollary_sobolev {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {α : ℝ} (hα : 0 < α)
    {u v : SmoothSobolevSpace K n χ hχ} {G : Set (Fin n → K)}
    (hG : G ⊆ ({0}ᶜ : Set (Fin n → K))) (hu : IsAlphaHarmonic K n χ hχ α u G)
    (hv : (smoothSobolevToC0 K n χ hχ v : (Fin n → K) → ℂ) =
      kelvinTransform B α (smoothSobolevToC0 K n χ hχ u)) :
    IsAlphaHarmonic K n χ hχ α v (kelvinInversion B '' G) := fun y hy ↦ by
  rw [hv]; exact (kelvin_transform_corollary_pointwise B hα hG hu y hy).2

end RepairedCorollaries

end KelvinCorollaries

/-! ### Joint Non-Vacuity Witness on $\mathbb{Q}_2^2$ and $\mathbb{Q}_2(\zeta_3)$ -/

section ConcreteJointWitness

/-- Joint non-vacuity witness on $K = \mathbb{Q}_2$, $L = \mathbb{Q}_2(\zeta_3)$, $n = 2$:
1. $u_1 = \mathbf{1}_{S_{\mathbb{Q}_2}^2(0)} \in \mathcal{D}(\mathbb{Q}_2^2 \setminus \{0\})$
   satisfies the Eq. (2-1) unramified reduction, `kelvin_transform_theorem_mul` for $\alpha = 2$
   and $\alpha = 1$, `kelvinTransform B 2 u₁.toC0 ∈ puncturedLocalSchwartz`,
   `SmoothSobolevSpaceReal`, and nonvanishing values $-3/20$ at $x_0 = (2, 2^{-1})$ and $-12/5$ at
   $\mathcal{J}(x_0)$;
2. $u_{\mathrm{harm}} \in \mathcal{D}(\mathbb{Q}_2^2)$ is $2$-harmonic on
   $S_{\mathbb{Q}_2}^2(0) \subseteq \mathbb{Q}_2^2 \setminus \{0\}$ and $\mathcal{K}
   u_{\mathrm{harm}}$ is pointwise $2$-harmonic on $\mathcal{J}(S_{\mathbb{Q}_2}^2(0))$;
3. Eq. (29-2a) holds on $\mathcal{D}(\mathbb{Q}_2(\zeta_3) \setminus \{0\})$ with the nonzero
   test function $\mathbf{1}_{S_L(1)}$. -/
theorem unramifiedQuadratic_kelvin_joint_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
    have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let φ₁ : (Fin 2 → ℚ_[2]) → ℂ := (localVecSphere ℚ_[2] 2 0).indicator 1
    have hφ₁ : φ₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 0)
        (isOpen_localVecSphere 2 0) 1
    let u₁ : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨φ₁, hφ₁⟩
    let x₀ : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
    ∃ (B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic])
      (u_harm : SmoothSobolevSpace ℚ_[2] 2 χ hχ),
      (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm : (Fin 2 → ℚ_[2]) → ℂ) =
        (integerBox ℚ_[2] (Fin 2)).indicator 1 +
          (4 / 3 : ℂ) • (localVecSphere ℚ_[2] 2 (-1)).indicator 1 ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) x₀ =
        fieldVladimirovOp UnramifiedQuadratic (2 / 2)
          (fun w ↦ smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁ ((coordIsom B).symm w)) (coordIsom B x₀) ∧
      vladimirovOp ℚ_[2] 2 1 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) x₀ =
        fieldVladimirovOp UnramifiedQuadratic (1 / 2)
          (fun w ↦ smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁ ((coordIsom B).symm w)) (coordIsom B x₀) ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) (kelvinInversion B x₀) =
        ((localVecNorm ℚ_[2] x₀ : ℝ) ^ (2 + (2 : ℕ) : ℝ)) •
          vladimirovOp ℚ_[2] 2 2 (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁)) x₀ ∧
      vladimirovOp ℚ_[2] 2 1 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) (kelvinInversion B x₀) =
        ((localVecNorm ℚ_[2] x₀ : ℝ) ^ (1 + (2 : ℕ) : ℝ)) •
          vladimirovOp ℚ_[2] 2 1 (kelvinTransform B 1 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁)) x₀ ∧
      kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) ∈
        puncturedLocalSchwartz (Fin 2 → ℚ_[2]) ∧
      u₁ ∈ SmoothSobolevSpaceReal ℚ_[2] 2 χ hχ ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) x₀ = (-3 / 20 : ℂ) ∧
      vladimirovOp ℚ_[2] 2 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) (kelvinInversion B x₀) =
        (-12 / 5 : ℂ) ∧
      IsAlphaHarmonic ℚ_[2] 2 χ hχ 2 u_harm (localVecSphere ℚ_[2] 2 0) ∧
      IsAlphaHarmonicPointwise ℚ_[2] 2 2
        (kelvinTransform B 2 (smoothSobolevToC0 ℚ_[2] 2 χ hχ u_harm))
        (kelvinInversion B '' localVecSphere ℚ_[2] 2 0) ∧
      ((valuationSphere UnramifiedQuadratic 1).indicator (1 : UnramifiedQuadratic → ℂ) ∈
        puncturedLocalSchwartz UnramifiedQuadratic ∧
        ∀ f : UnramifiedQuadratic → ℂ, f ∈ puncturedLocalSchwartz UnramifiedQuadratic →
          ∀ w : UnramifiedQuadratic, w ≠ 0 →
            rieszPotential UnramifiedQuadratic 2 (fun y ↦ f y⁻¹) w⁻¹ =
              ((normalizedAbsoluteValue UnramifiedQuadratic w⁻¹ : ℝ) ^ (2 - 1 : ℝ)) •
                rieszPotential UnramifiedQuadratic 2
                  (fun z ↦ ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ) ^
                    (-(1 + 2 : ℝ))) • f z) w) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
  have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let φ₁ : (Fin 2 → ℚ_[2]) → ℂ := (localVecSphere ℚ_[2] 2 0).indicator 1
  have hφ₁ : φ₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_localVecSphere 2 0)
      (isOpen_localVecSphere 2 0) 1
  let u₁ : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨φ₁, hφ₁⟩
  let x₀ : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
  obtain ⟨B, -, -, -, -, hkt_punc, -, hmul2, hvx₀, hvJx₀, hriesz⟩ :=
    LocalFieldAnalysis.Unramified.unramifiedQuadratic_vladimirov_kelvin_witness
  have hu₁_c0 : (smoothSobolevToC0 ℚ_[2] 2 χ hχ
      (LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨φ₁, hφ₁⟩) :
        (Fin 2 → ℚ_[2]) → ℂ) = φ₁ := toC0_ofLocalSchwartz_eq hχ hφ₁
  have hx₀_ne : x₀ ≠ 0 := by intro h0; have h1 := congrFun h0 0; norm_num [x₀] at h1
  have hu₁_real : u₁ ∈ SmoothSobolevSpaceReal ℚ_[2] 2 χ hχ := by
    rw [mem_SmoothSobolevSpaceReal_iff]
    intro y; rw [show smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁ = _ from rfl, hu₁_c0]
    by_cases hy : y ∈ localVecSphere ℚ_[2] 2 0 <;> simp [φ₁, hy]
  have hS_sub : localVecSphere ℚ_[2] 2 0 ⊆ ({0}ᶜ : Set (Fin 2 → ℚ_[2])) := fun y hy h0 ↦
    zero_notMem_localVecSphere 2 0 (h0 ▸ hy)
  obtain ⟨u_harm, hu_harm_c0, -, hharm_S, -⟩ := kelvinTransform_not_mem_L2_of_alpha_ge_half_dim
  have ⟨hopen, hcomp⟩ := valuationSphere_isOpen_isCompact (L := UnramifiedQuadratic) 1
  have hfL : (valuationSphere UnramifiedQuadratic 1).indicator (1 : UnramifiedQuadratic → ℂ) ∈
      puncturedLocalSchwartz UnramifiedQuadratic :=
    (mem_puncturedLocalSchwartz_iff_apply_zero
      (localSchwartz_indicator_isCompact_isOpen hcomp hopen 1)).mpr
      (Set.indicator_of_notMem (zero_notMem_valuationSphere 1) _)
  refine ⟨B, u_harm, hu_harm_c0,
    vladimirovOp_eq_fieldVladimirovOp B (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) x₀ 2,
    vladimirovOp_eq_fieldVladimirovOp B (smoothSobolevToC0 ℚ_[2] 2 χ hχ u₁) x₀ 1,
    ?_, kelvin_transform_theorem_mul B (by norm_num) u₁ hx₀_ne, ?_, hu₁_real, ?_, ?_, hharm_S,
    kelvin_transform_corollary_pointwise B (by norm_num) hS_sub hharm_S, ⟨hfL, ?_⟩⟩
  · simpa only [vladimirovOp_apply, kelvinTransform_def, smoothSobolevToC0_apply,
      kelvinInversion_apply] using hmul2
  · rw [kelvinTransform_def, hu₁_c0]; exact hkt_punc
  · rw [vladimirovOp_apply, hu₁_c0]; exact hvx₀
  · rw [vladimirovOp_apply, kelvinInversion_apply, hu₁_c0]; exact hvJx₀
  · intro f hf w hw; simpa only [rieszPotential_apply] using hriesz f hf w hw

end ConcreteJointWitness

end Papers.arxiv_2511_02858
