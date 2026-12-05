module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Papers.arxiv_2510_02889.AugmentedStationary

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Deflated Augmented Consensus Matrix, Schur Stability, and Geometric Ergodicity

Deflation of the augmented consensus matrix by its stationary rank-one projection and geometric
ergodicity of matrix powers:

1. **Deflation `augDeflation`**: `augDeflation_def`, `augDeflation_apply`, and
   `one_vecMul_augDeflation_eq_zero`.
2. **Spectral radius and Schur stability**: `norm_lt_one_of_mem_spectrum_augDeflation`,
   `augDeflation_isSchurStable`, and `perronRoot_augDeflation_lt_one`.
3. **Geometric power convergence**: `pow_sub_vecMulVec_eq_augDeflation_pow`,
   `exists_augConsensusMatrix_pow_sub_le`, and `exists_augConsensusMatrix_pow_mulVec_sub_le`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2510_02889

/-! ### 1. Deflated augmented consensus matrix and Schur stability -/

section DeflationAndErgodicity

/-- Deflated augmented consensus matrix `augConsensusMatrix C τ - vecMulVec πbar 1`. -/
noncomputable def augDeflation {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (τbar : ℕ) :
    Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ :=
  augConsensusMatrix (τbar := τbar) C τ - Matrix.vecMulVec (augStationaryVec C τ τbar) 1

/-- Definitional unfolding of `augDeflation`. -/
theorem augDeflation_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) :
    augDeflation C τ τbar =
      augConsensusMatrix (τbar := τbar) C τ -
        Matrix.vecMulVec (augStationaryVec C τ τbar) 1 := rfl

/-- Entry evaluation for `augDeflation`. -/
@[simp, grind =]
theorem augDeflation_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (a b : Fin (τbar + 1) × Fin n) :
    augDeflation C τ τbar a b =
      augConsensusMatrix (τbar := τbar) C τ a b - augStationaryVec C τ τbar a := by
  simp [augDeflation_def]

/-- Left action of `1` annihilates `augDeflation`: `1 ᵥ* augDeflation C τ τbar = 0`. -/
theorem one_vecMul_augDeflation_eq_zero {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    1 ᵥ* augDeflation C τ τbar = 0 := by
  have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  ext b
  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, augDeflation_apply,
    Finset.sum_sub_distrib, Matrix.sum_col_of_mem_colStochastic haug b,
    sum_augStationaryVec hC hC_irr hτ, sub_self, Pi.zero_apply]

/-- Every complex eigenvalue of `augDeflation C τ τbar` has modulus strictly less than `1`. -/
theorem norm_lt_one_of_mem_spectrum_augDeflation {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((augDeflation C τ τbar).map Complex.ofRealHom)) :
    ‖μ‖ < 1 := by
  classical
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · obtain ⟨z, hz_ne, hz_eq⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let Q := augDeflation C τ τbar
    let Cbar := augConsensusMatrix (τbar := τbar) C τ
    let πbar := augStationaryVec C τ τbar
    have hsum_Q : ∑ a, (Q.map Complex.ofRealHom *ᵥ z) a = 0 := by
      have h1Q : (1 : Fin (τbar + 1) × Fin n → ℂ) ᵥ* Q.map Complex.ofRealHom = 0 := by
        ext b
        have hb := congrArg Complex.ofReal
          (congrFun (one_vecMul_augDeflation_eq_zero hC hC_irr hτ) b)
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, Pi.zero_apply, ← Complex.ofReal_sum] at hb ⊢
        exact hb
      calc ∑ a, (Q.map Complex.ofRealHom *ᵥ z) a
          = (1 : Fin (τbar + 1) × Fin n → ℂ) ⬝ᵥ (Q.map Complex.ofRealHom *ᵥ z) := by
              simp [dotProduct]
        _ = ((1 : Fin (τbar + 1) × Fin n → ℂ) ᵥ* Q.map Complex.ofRealHom) ⬝ᵥ z :=
            Matrix.dotProduct_mulVec _ _ _
        _ = 0 := by rw [h1Q, zero_dotProduct]
    have hsum_z : ∑ a, z a = 0 := by
      have h : ∑ a, (μ • z) a = 0 := by
        rw [← hz_eq]
        exact hsum_Q
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
      exact (mul_eq_zero.mp h).resolve_left hμ0
    have hP_z : (Matrix.vecMulVec πbar 1).map Complex.ofRealHom *ᵥ z = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Matrix.vecMulVec_apply, Pi.one_apply, mul_one, ← Finset.mul_sum, hsum_z, mul_zero,
        Pi.zero_apply]
    have hC_z : Cbar.map Complex.ofRealHom *ᵥ z = μ • z := by
      have hsplit : Cbar.map Complex.ofRealHom =
          Q.map Complex.ofRealHom + (Matrix.vecMulVec πbar 1).map Complex.ofRealHom := by
        ext a b; simp [Q, Cbar, πbar, augDeflation_def]
      rw [hsplit, Matrix.add_mulVec, hz_eq, hP_z, add_zero]
    let E := essentialClass C τ τbar
    let z_c : ↥Eᶜ → ℂ := fun e ↦ z e.1
    by_cases hzc : z_c = 0
    · have hz_compl : ∀ a ∉ E, z a = 0 := fun a ha ↦ congrFun hzc ⟨a, ha⟩
      let z_E : E → ℂ := fun e ↦ z e.1
      have hzE_ne : z_E ≠ 0 := by
        intro h0
        apply hz_ne
        ext a
        by_cases ha : a ∈ E
        · exact congrFun h0 ⟨a, ha⟩
        · exact hz_compl a ha
      let B := Matrix.submatrixClass Cbar E
      have hBzE : B.map Complex.ofReal *ᵥ z_E = μ • z_E := by
        ext e
        have he := congrFun hC_z e.1
        rw [Matrix.mulVec, dotProduct] at he ⊢
        calc ∑ b : E, (B.map Complex.ofReal) e b * z_E b
            = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩,
                (Cbar.map Complex.ofRealHom) e.1 b * z b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n, (Cbar.map Complex.ofRealHom) e.1 b * z b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∉ E := fun h ↦
                hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
              rw [hz_compl b hbE, mul_zero]
          _ = (μ • z) e.1 := he
      have hsum_zE : ∑ e : E, z_E e = 0 := by
        calc ∑ e : E, z_E e
            = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩, z b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n, z b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∉ E := fun h ↦
                hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
              exact hz_compl b hbE
          _ = 0 := hsum_z
      let π_E : E → ℝ := fun e ↦ πbar e.1
      have hπE_pos : ∀ e : E, 0 < π_E e := fun e ↦
        (augStationaryVec_pos_iff_mem hC hC_irr hτ e.1).mpr e.2
      have hπE_sum : ∑ e : E, π_E e = 1 := by
        calc ∑ e : E, π_E e
            = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩, πbar b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n, πbar b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∉ E := fun h ↦
                hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
              exact augStationaryVec_eq_zero_of_not_mem hC hC_irr hτ hbE
          _ = 1 := sum_augStationaryVec hC hC_irr hτ
      have hBπ : B *ᵥ π_E = (1 : ℝ) • π_E := by
        rw [one_smul]
        ext e
        have he := congrFun (augConsensusMatrix_mulVec_augStationaryVec hC hC_irr hτ) e.1
        rw [Matrix.mulVec, dotProduct] at he ⊢
        calc ∑ b : E, B e b * π_E b
            = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩,
                Cbar e.1 b * πbar b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n, Cbar e.1 b * πbar b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∉ E := fun h ↦
                hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
              dsimp [πbar]
              rw [augStationaryVec_eq_zero_of_not_mem hC hC_irr hτ hbE, mul_zero]
          _ = π_E e := he
      have hB1 : Bᵀ *ᵥ (1 : E → ℝ) = (1 : ℝ) • (1 : E → ℝ) := by
        rw [one_smul, Matrix.mulVec_transpose]
        exact Matrix.one_vecMul_of_mem_colStochastic
          (submatrixClass_augConsensusMatrix_mem_colStochastic hC hτ)
      have hQEz :
          ((1 : ℝ)⁻¹ • B - Matrix.vecMulVec π_E 1).map Complex.ofReal *ᵥ z_E = μ • z_E := by
        rw [inv_one, one_smul]
        ext e
        have h1 : (B - Matrix.vecMulVec π_E 1).map Complex.ofReal *ᵥ z_E =
            B.map Complex.ofReal *ᵥ z_E -
              (Matrix.vecMulVec π_E 1).map Complex.ofReal *ᵥ z_E := by
          rw [← Matrix.sub_mulVec]; congr 1; ext a b; simp
        have h2 : (Matrix.vecMulVec π_E 1).map Complex.ofReal *ᵥ z_E = 0 := by
          ext a
          simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum_zE]
        rw [h1, h2, sub_zero, hBzE]
      have hμ_spec :
          μ ∈ spectrum ℂ (((1 : ℝ)⁻¹ • B - Matrix.vecMulVec π_E 1).map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z_E, hzE_ne, hQEz⟩
      have hprim := submatrixClass_augConsensusMatrix_isPrimitive hC_irr hτ hdiag
      exact hprim.norm_lt_one_of_mem_spectrum_deflation one_pos hπE_pos hBπ hB1
        (by simpa [dotProduct] using hπE_sum) hμ_spec
    · let M := Matrix.submatrixClass Cbar Eᶜ
      have hMzc : M.map Complex.ofRealHom *ᵥ z_c = μ • z_c := by
        ext e
        have he := congrFun hC_z e.1
        rw [Matrix.mulVec, dotProduct] at he ⊢
        calc ∑ b : ↥Eᶜ, (M.map Complex.ofRealHom) e b * z_c b
            = ∑ b ∈ (Finset.univ : Finset ↥Eᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩,
                (Cbar.map Complex.ofRealHom) e.1 b * z b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n, (Cbar.map Complex.ofRealHom) e.1 b * z b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∈ E := by
                by_contra hbc
                exact hb (Finset.mem_map.mpr ⟨⟨b, hbc⟩, Finset.mem_univ _, rfl⟩)
              have h0 : Cbar e.1 b = 0 := augConsensusMatrix_eq_zero_of_not_mem_mem
                (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) e.2 hbE
              simp [h0]
          _ = (μ • z) e.1 := he
      have hpow_z : ((M.map Complex.ofRealHom) ^ (τbar + 1)) *ᵥ z_c = μ ^ (τbar + 1) • z_c :=
        Matrix.pow_mulVec_eq_pow_smul hMzc (τbar + 1)
      have hMpow0 : (M.map Complex.ofRealHom) ^ (τbar + 1) = 0 := by
        rw [← Matrix.map_pow M Complex.ofRealHom (τbar + 1),
          pow_submatrixClass_compl_eq_zero C τ]
        ext a b; simp
      rw [hMpow0, Matrix.zero_mulVec] at hpow_z
      have hμ_pow : μ ^ (τbar + 1) = 0 := (smul_eq_zero.mp hpow_z.symm).resolve_right hzc
      exact absurd hμ_pow (pow_ne_zero (τbar + 1) hμ0)

/-- Schur stability of `augDeflation C τ τbar`. -/
theorem augDeflation_isSchurStable {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    (augDeflation C τ τbar).IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun _ hμ ↦
    norm_lt_one_of_mem_spectrum_augDeflation hC hC_irr hτ hdiag hμ

/-- Spectral radius bound `perronRoot (augDeflation C τ τbar) < 1`. -/
theorem perronRoot_augDeflation_lt_one {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    Matrix.perronRoot (augDeflation C τ τbar) < 1 := by
  have hschur := augDeflation_isSchurStable hC hC_irr hτ hdiag
  have hsrad : spectralRadius ℂ ((augDeflation C τ τbar).map Complex.ofRealHom) < 1 :=
    Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hschur
  have heq : spectralRadius ℂ ((augDeflation C τ τbar).map Complex.ofRealHom) =
      ENNReal.ofReal (Matrix.perronRoot (augDeflation C τ τbar)) :=
    (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot _).symm
  rw [heq] at hsrad
  exact ENNReal.ofReal_lt_one.mp hsrad

/-! ### 2. Geometric convergence of augmented matrix powers -/

/-- Spectral deflation power identity `C̄ ^ k - vecMulVec πbar 1 = augDeflation ^ k` for `k ≥ 1`.
-/
theorem pow_sub_vecMulVec_eq_augDeflation_pow {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    {k : ℕ} (hk : 1 ≤ k) :
    augConsensusMatrix (τbar := τbar) C τ ^ k -
        Matrix.vecMulVec (augStationaryVec C τ τbar) 1 =
      augDeflation C τ τbar ^ k := by
  have h1 := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  have hAv : augConsensusMatrix (τbar := τbar) C τ *ᵥ augStationaryVec C τ τbar =
      (1 : ℝ) • augStationaryVec C τ τbar := by
    rw [one_smul]; exact augConsensusMatrix_mulVec_augStationaryVec hC hC_irr hτ
  have hAw : (augConsensusMatrix (τbar := τbar) C τ)ᵀ *ᵥ (1 : Fin (τbar + 1) × Fin n → ℝ) =
      (1 : ℝ) • (1 : Fin (τbar + 1) × Fin n → ℝ) := by
    rw [one_smul, Matrix.mulVec_transpose]
    exact Matrix.one_vecMul_of_mem_colStochastic h1
  have hdot : (1 : Fin (τbar + 1) × Fin n → ℝ) ⬝ᵥ augStationaryVec C τ τbar = 1 := by
    simpa [dotProduct] using sum_augStationaryVec hC hC_irr hτ
  have hpow := Matrix.pow_smul_eq_add_pow_sub_vecMulVec (one_ne_zero (α := ℝ)) hAv hAw hdot hk
  simp only [inv_one, one_smul] at hpow
  rw [hpow, add_sub_cancel_left]
  rfl

/-- Exponential convergence of powers of `augConsensusMatrix C τ` to the stationary rank-one
projection `vecMulVec (augStationaryVec C τ τbar) 1` in both entrywise and `L^∞` operator norms.
-/
theorem exists_augConsensusMatrix_pow_sub_le {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0, ∀ (k : ℕ) (a b : Fin (τbar + 1) × Fin n),
      |(augConsensusMatrix (τbar := τbar) C τ ^ k -
        Matrix.vecMulVec (augStationaryVec C τ τbar) (1 : Fin (τbar + 1) × Fin n → ℝ)) a b| ≤
        T * γ₁ ^ k := by
  have hρ := perronRoot_augDeflation_lt_one hC hC_irr hτ hdiag
  obtain ⟨T₀, hT₀, γ₁, hγ₁, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  refine ⟨γ₁, hγ₁, max T₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun k a b ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero, mul_one, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      mul_one]
    have h1 : |(1 : Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ) a b| ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hπ_nn : 0 ≤ augStationaryVec C τ τbar a := augStationaryVec_nonneg hC hC_irr hτ a
    have hπ_le : augStationaryVec C τ τbar a ≤ 1 := by
      rw [← sum_augStationaryVec hC hC_irr hτ]
      exact Finset.single_le_sum (fun x _ ↦ augStationaryVec_nonneg hC hC_irr hτ x)
        (Finset.mem_univ a)
    calc |(1 : Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ) a b -
          augStationaryVec C τ τbar a|
        ≤ |(1 : Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ) a b| +
            |augStationaryVec C τ τbar a| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 (by rw [abs_of_nonneg hπ_nn]; exact hπ_le)
      _ = 2 := by norm_num
      _ ≤ max T₀ 2 := le_max_right _ _
  · rw [pow_sub_vecMulVec_eq_augDeflation_pow hC hC_irr hτ hk]
    exact (hbound k a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hγ₁.1.le k))

/-- Exponential convergence of `augConsensusMatrix C τ ^ k *ᵥ y₀` to the scaled stationary vector
`(∑ b, y₀ b) • augStationaryVec C τ τbar` in the Euclidean `PiLp 2` norm. -/
theorem exists_augConsensusMatrix_pow_mulVec_sub_le {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀) :
    ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0, ∀ (y₀ : Fin (τbar + 1) × Fin n → ℝ) (k : ℕ),
      ‖WithLp.toLp 2 (augConsensusMatrix (τbar := τbar) C τ ^ k *ᵥ y₀ -
          (∑ b, y₀ b) • augStationaryVec C τ τbar)‖ ≤
        (T * ∑ b, |y₀ b|) * γ₁ ^ k := by
  obtain ⟨γ₁, hγ₁, T₀, hT₀, hbound⟩ := exists_augConsensusMatrix_pow_sub_le hC hC_irr hτ hdiag
  let N : ℝ := Fintype.card (Fin (τbar + 1) × Fin n)
  refine ⟨γ₁, hγ₁, √N * T₀, mul_pos (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Fintype.card_pos (α := Fin (τbar + 1) × Fin n)))) hT₀, fun y₀ k ↦ ?_⟩
  have hvec : augConsensusMatrix (τbar := τbar) C τ ^ k *ᵥ y₀ -
      (∑ b, y₀ b) • augStationaryVec C τ τbar =
      (augConsensusMatrix (τbar := τbar) C τ ^ k -
        Matrix.vecMulVec (augStationaryVec C τ τbar) (1 : Fin (τbar + 1) × Fin n → ℝ)) *ᵥ y₀ := by
    rw [Matrix.sub_mulVec]
    congr 1
    ext a
    simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_mul]
  rw [hvec]
  let S : ℝ := ∑ b, |y₀ b|
  have hentry : ∀ a, |((augConsensusMatrix (τbar := τbar) C τ ^ k -
      Matrix.vecMulVec (augStationaryVec C τ τbar) (1 : Fin (τbar + 1) × Fin n → ℝ)) *ᵥ y₀) a| ≤
      (T₀ * S) * γ₁ ^ k := by
    intro a
    rw [Matrix.mulVec, dotProduct]
    calc |∑ b, (augConsensusMatrix (τbar := τbar) C τ ^ k -
            Matrix.vecMulVec (augStationaryVec C τ τbar)
              (1 : Fin (τbar + 1) × Fin n → ℝ)) a b * y₀ b|
        ≤ ∑ b, |(augConsensusMatrix (τbar := τbar) C τ ^ k -
            Matrix.vecMulVec (augStationaryVec C τ τbar)
              (1 : Fin (τbar + 1) × Fin n → ℝ)) a b * y₀ b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b, |(augConsensusMatrix (τbar := τbar) C τ ^ k -
            Matrix.vecMulVec (augStationaryVec C τ τbar)
              (1 : Fin (τbar + 1) × Fin n → ℝ)) a b| * |y₀ b| :=
          Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
      _ ≤ ∑ b, (T₀ * γ₁ ^ k) * |y₀ b| :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hbound k a b) (abs_nonneg _)
      _ = (T₀ * S) * γ₁ ^ k := by rw [← Finset.mul_sum]; ring
  have hsq : ‖WithLp.toLp 2 ((augConsensusMatrix (τbar := τbar) C τ ^ k -
      Matrix.vecMulVec (augStationaryVec C τ τbar) (1 : Fin (τbar + 1) × Fin n → ℝ)) *ᵥ y₀)‖ ^ 2 ≤
      ((√N * T₀ * S) * γ₁ ^ k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, (((augConsensusMatrix (τbar := τbar) C τ ^ k -
            Matrix.vecMulVec (augStationaryVec C τ τbar)
              (1 : Fin (τbar + 1) × Fin n → ℝ)) *ᵥ y₀) a) ^ 2
        ≤ ∑ _a : Fin (τbar + 1) × Fin n, ((T₀ * S) * γ₁ ^ k) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry a) 2
      _ = N * ((T₀ * S) * γ₁ ^ k) ^ 2 := by simp [N]
      _ = √N ^ 2 * ((T₀ * S) * γ₁ ^ k) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = ((√N * T₀ * S) * γ₁ ^ k) ^ 2 := by ring
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrhs_nn : 0 ≤ (√N * T₀ * S) * γ₁ ^ k := by
    have := hγ₁.1; positivity
  exact (le_of_sq_le_sq hsq hrhs_nn).trans_eq (by ring)

end DeflationAndErgodicity

end Papers.arxiv_2510_02889
