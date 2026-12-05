module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2512_14871.HopfDimension
public import Papers.arxiv_2512_14871.MainTheoremNonzero
public import Papers.arxiv_2512_14871.RealIsotropy
public import Papers.arxiv_2512_14871.UnipotentDecomposition
public import Papers.arxiv_2512_14871.ZeroNormalForms

/-!
# Main Theorem Part 2 (Zero / ±1 Eigenvalues), Remark 2.6(i), and Non-Vacuity

Proves Theorem 2.5(2) (`\label{stabw2}`, `(4.32)–(4.42)`) and Remark 2.6(i) of
`arXiv:2512.14871v1` under standard Lean axioms: for `α₁ > ⋯ > α_N > 0`, the isotropy groups
`Σ_{𝒦₀}` and `Σ_{𝒪₀}` (`𝒪₀ = ε exp(𝒦₀)`, `ε ∈ {-1, 1}`) coincide, satisfy
`Σ_{𝒦₀} = Σ_{𝒪₀} = Ψ⁻¹ 𝕏 Ψ` inside `O_n(ℂ)` for a subgroup `𝕏 ⊂ 𝕋^{α,μ̃}` satisfying Conditions
(I)–(III) for `B_r = stabw2B₀ α μ r`, split as `𝕏 ≃* 𝕍 ⋊ 𝕆` with `B_r`-pseudo-orthogonal `𝕆` and
`(2.8)–(2.9)` generators for `𝕍`, and have the exact rational Lie and affine Krull dimension. Also
records the genuine-carrier subscript counterexample for `(2.16)`/`(3.3)` and joint non-vacuity
witnesses for Theorems 2.5(1), 2.5(2), and Corollary 2.7(1)–(2).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Theorem 2.5(2) and Remark 2.6(i) -/

private abbrev ZeroDMat {N : ℕ} (μ d : Fin N → ℕ) :=
  Matrix (Fin (sumDims fun r => μ r * d r)) (Fin (sumDims fun r => μ r * d r)) ℂ

private noncomputable def zeroAmbHom {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ →*
      GL (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ :=
  (Matrix.GeneralLinearGroup.reindex ℂ (finCongr (zeroFormDim_eq α μ))).toMonoidHom.comp
    (conjToGLHom (stabw2Psi α μ))

private theorem zeroAmbHom_injective {N : ℕ} (α μ : Fin N → ℕ) :
    Function.Injective (zeroAmbHom α μ) :=
  (Matrix.GeneralLinearGroup.reindex ℂ (finCongr (zeroFormDim_eq α μ))).injective.comp
    (conjToGLHom_injective (stabw2Psi α μ))

private theorem zeroAmbHom_val {N : ℕ} (α μ : Fin N → ℕ)
    (Q : Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) :
    ((zeroAmbHom α μ Q : GL (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ) :
        Matrix (Fin (sumDims fun r => α r * tildeMu α μ r))
          (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ) =
      uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (Q : Matrix _ _ ℂ) := by
  ext; simp [zeroAmbHom]

private theorem stabw2_iso_conj_aux {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {M : ZeroDMat μ (fun r => zeroBlockDim (α r))}
    (hM_comm : ∀ X : Matrix (Fin (sumDims fun r => α r * tildeMu α μ r))
        (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ,
      uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) M * X =
        X * uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) M ↔
      IsBlockUpperToeplitz α (tildeMu α μ) X) :
    (isotropySubgroup M).map (zeroAmbHom α μ) =
      (altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).map
          ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype) := by
  let Φ := uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ))
  let B₀ := stabw2B₀ α μ
  let B := constAltFormCoeffs α (tildeMu α μ) B₀
  ext X
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, mem_isotropySubgroup_iff_commute,
    mem_altFormSubgroup_iff]
  constructor
  · rintro ⟨Q, hQc, rfl⟩
    have hcm : Φ M * Φ Q.1 = Φ Q.1 * Φ M := by simpa [Φ, map_mul] using congrArg Φ hQc
    have hT : IsBlockUpperToeplitz α (tildeMu α μ) (Φ Q.1) := (hM_comm (Φ Q.1)).mp hcm
    have hF : altFlipMatrix α (tildeMu α μ) * (Φ Q.1)ᵀ * altFlipMatrix α (tildeMu α μ) *
        altFormMatrix B * (Φ Q.1) = altFormMatrix B :=
      (uReindex0_conj_form α μ hα0 Q.1).mp Q.2
    let gT : toeplitzBlockGroup α (tildeMu α μ) hα :=
      ⟨zeroAmbHom α μ Q, (mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα _).mpr <| by
        rw [zeroAmbHom_val]; exact hT⟩
    refine ⟨gT, ?_, rfl⟩
    change altFlipMatrix α (tildeMu α μ) * (zeroAmbHom α μ Q).valᵀ *
      altFlipMatrix α (tildeMu α μ) * altFormMatrix B * (zeroAmbHom α μ Q).val = altFormMatrix B
    rw [zeroAmbHom_val]; exact hF
  · rintro ⟨g, hgF, rfl⟩
    let Qm := Φ.symm g.1.val
    have hQo : Qm ∈ Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ := by
      rw [uReindex0_conj_form α μ hα0 Qm, show Φ Qm = g.1.val from Φ.apply_symm_apply g.1.val]
      exact hgF
    have hQc : M * Qm = Qm * M := Φ.injective <| by
      rw [map_mul, map_mul, show Φ Qm = g.1.val from Φ.apply_symm_apply g.1.val]
      exact (hM_comm g.1.val).mpr ((mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα g.1).mp g.2)
    refine ⟨⟨Qm, hQo⟩, hQc, Units.ext ?_⟩
    rw [zeroAmbHom_val]; exact Φ.apply_symm_apply g.1.val

private theorem skewZero_comm_iff {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * tildeMu α μ r))
      (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ) :
    uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (skewZeroForm α μ) * X =
      X * uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (skewZeroForm α μ) ↔
    IsBlockUpperToeplitz α (tildeMu α μ) X := by
  let Ω := permOmegaDirectSum α (tildeMu α μ) ℂ
  have hX : Ωᵀ * (Ω * X * Ωᵀ) * Ω = X := by
    calc Ωᵀ * (Ω * X * Ωᵀ) * Ω = (Ωᵀ * Ω) * X * (Ωᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = X := by simp [Ω, permOmegaDirectSum_transpose_mul_self]
  rw [uReindex0_stabw2Psi_skew, zeroJordanGen_def, ← hX,
    ← sylvester_jordan_conj_iff_isBlockUpperToeplitz α (tildeMu α μ) 0 (Ω * X * Ωᵀ), hX]
  set J₀ := blockDiagFin fun r : Fin N =>
    hBlockMatrix fun (j k : Fin (tildeMu α μ r)) => if j = k then jordanBlock (α r) 0 else 0
  constructor <;> intro h
  · calc J₀ * (Ω * X * Ωᵀ) = Ω * ((Ωᵀ * J₀ * Ω) * X * Ωᵀ) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
      _ = Ω * (X * (Ωᵀ * J₀ * Ω) * Ωᵀ) := by rw [h]
      _ = (Ω * X * Ωᵀ) * J₀ := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.mul_one]
  · calc (Ωᵀ * J₀ * Ω) * X = Ωᵀ * (J₀ * (Ω * X * Ωᵀ) * Ω) := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.mul_one]
      _ = Ωᵀ * ((Ω * X * Ωᵀ) * J₀ * Ω) := by rw [h]
      _ = X * (Ωᵀ * J₀ * Ω) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.one_mul]

private theorem exp_sub_eq_main {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have hpow : ∀ k : ℕ, (A.submatrix e e) ^ k = (A ^ k).submatrix e e := fun k => by
    induction k with | zero => simp [Matrix.submatrix_one_equiv] | succ k ih =>
      rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]
  have hts : ∀ f : ℕ → Matrix n n ℂ, (∑' k, f k).submatrix e e = ∑' k, (f k).submatrix e e :=
    fun f => Function.LeftInverse.map_tsum f (g := Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm)
      (continuous_id.matrix_reindex e.symm e.symm) (g' := Matrix.reindexLinearEquiv ℂ ℂ e e)
      (continuous_id.matrix_reindex e e) (fun _ => by ext; simp)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]; dsimp only; rw [hts]
  exact tsum_congr fun k => by ext; simp [hpow]

private theorem exp_zeroJordanGen {N : ℕ} (α μ' : Fin N → ℕ) :
    NormedSpace.exp (zeroJordanGen α μ') = (permOmegaDirectSum α μ' ℂ)ᵀ *
      (blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ' r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) 0) else 0) *
      permOmegaDirectSum α μ' ℂ := by
  let Ω := permOmegaDirectSum α μ' ℂ
  have hbd : ∀ {K : ℕ} {dims : Fin K → ℕ} (M : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) ℂ),
      NormedSpace.exp (blockDiagFin M) = blockDiagFin (fun r => NormedSpace.exp (M r)) := by
    intro K dims M
    have hb : ∀ B : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) ℂ, blockDiagFin B =
        (Matrix.blockDiagonal' B).submatrix (blockFinEquiv dims).symm (blockFinEquiv dims).symm :=
      fun B => by
        ext u v; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective u
        obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective v
        simp only [blockDiagFin_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.blockDiagonal'_apply]; split_ifs with h <;> [subst h; skip] <;> rfl
    rw [hb M, hb, exp_sub_eq_main, Matrix.exp_blockDiagonal']
    refine congrArg (fun f => (Matrix.blockDiagonal' f).submatrix _ _) (funext fun r => ?_)
    rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
    let _ := fun s => Matrix.linftyOpNormedRing (n := Fin (dims s)) (α := ℂ)
    let _ := fun s => Matrix.linftyOpNormedAlgebra (n := Fin (dims s)) (R := ℚ) (α := ℂ)
    let _ := fun s => Matrix.linftyOpCompleteSpace (R := ℂ) (p := Fin (dims s)) (q := Fin (dims s))
    have hs : Summable (fun (k : ℕ) (s : Fin K) => (k.factorial : ℚ)⁻¹ • M s ^ k) :=
      Pi.summable.mpr fun s => by
        have h := @NormedSpace.expSeries_summable ℚ (Matrix (Fin (dims s)) (Fin (dims s)) ℂ) _ _ _
          Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linftyOpCompleteSpace (M s)
        simp only [NormedSpace.expSeries_apply_eq] at h; exact h
    exact ((Pi.hasSum.mp hs.hasSum) r).tsum_eq.symm
  have hdd : ∀ (r : Fin N),
      NormedSpace.exp (hBlockMatrix fun (j k : Fin (μ' r)) =>
        if j = k then jordanBlock (α r) 0 else 0) =
      hBlockMatrix fun (j k : Fin (μ' r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) 0) else 0 := fun r => by
    let e : Fin (μ' r * α r) ≃ Fin (sumDims fun _ : Fin (μ' r) => α r) :=
      (mulFinEquiv _ _).symm.trans
        ((Equiv.sigmaEquivProd (Fin (μ' r)) (Fin (α r))).symm.trans (blockFinEquiv _))
    have hb : ∀ B : Matrix (Fin (α r)) (Fin (α r)) ℂ,
        (hBlockMatrix fun (j k : Fin (μ' r)) => if j = k then B else 0) =
          (blockDiagFin (dims := fun _ : Fin (μ' r) => α r) (fun _ => B)).submatrix e e :=
      fun B => by
        ext p q; obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
        obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q
        simp only [hBlockMatrix_apply, Matrix.submatrix_apply, e, Equiv.trans_apply,
          Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply, blockDiagFin_apply]
        by_cases h : j = k <;> [subst h; skip] <;> simp [*]
    rw [hb, exp_sub_eq_main, hbd, ← hb (NormedSpace.exp (jordanBlock (α r) 0))]
  rw [zeroJordanGen_def, perm_transpose_mul_mul (permOmegaDirectSumEquiv α μ')
      (permOmegaDirectSumEquiv α μ') Ω Ω (permOmegaDirectSum_apply α μ' ℂ)
      (permOmegaDirectSum_apply α μ' ℂ), exp_sub_eq_main, hbd,
    show (fun r => NormedSpace.exp (hBlockMatrix fun (j k : Fin (μ' r)) =>
      if j = k then jordanBlock (α r) 0 else 0)) = _ from funext hdd,
    ← perm_transpose_mul_mul (permOmegaDirectSumEquiv α μ') (permOmegaDirectSumEquiv α μ') Ω Ω
      (permOmegaDirectSum_apply α μ' ℂ) (permOmegaDirectSum_apply α μ' ℂ)]

private theorem orthZero_comm_iff {N : ℕ} (α μ : Fin N → ℕ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (X : Matrix (Fin (sumDims fun r => α r * tildeMu α μ r))
      (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ) :
    uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (orthZeroForm α μ ε) * X =
      X * uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) (orthZeroForm α μ ε) ↔
    IsBlockUpperToeplitz α (tildeMu α μ) X := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [uReindex0_stabw2Psi_orth, Matrix.smul_mul, Matrix.mul_smul, smul_right_inj hε0,
    exp_zeroJordanGen]
  let Ω := permOmegaDirectSum α (tildeMu α μ) ℂ
  have hX : Ωᵀ * (Ω * X * Ωᵀ) * Ω = X := by
    calc Ωᵀ * (Ω * X * Ωᵀ) * Ω = (Ωᵀ * Ω) * X * (Ωᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = X := by simp [Ω, permOmegaDirectSum_transpose_mul_self]
  rw [← hX, ← sylvester_exp_jordan_conj_iff_isBlockUpperToeplitz α (tildeMu α μ) 0 (Ω * X * Ωᵀ), hX]
  set E₀ := blockDiagFin fun r : Fin N =>
    hBlockMatrix fun (j k : Fin (tildeMu α μ r)) =>
      if j = k then NormedSpace.exp (jordanBlock (α r) 0) else 0
  constructor <;> intro h
  · calc E₀ * (Ω * X * Ωᵀ) = Ω * ((Ωᵀ * E₀ * Ω) * X * Ωᵀ) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
      _ = Ω * (X * (Ωᵀ * E₀ * Ω) * Ωᵀ) := by rw [h]
      _ = (Ω * X * Ωᵀ) * E₀ := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.mul_one]
  · calc (Ωᵀ * E₀ * Ω) * X = Ωᵀ * (E₀ * (Ω * X * Ωᵀ) * Ω) := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.mul_one]
      _ = Ωᵀ * ((Ω * X * Ωᵀ) * E₀ * Ω) := by rw [h]
      _ = X * (Ωᵀ * E₀ * Ω) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.one_mul]

/-- Theorem 2.5(2) (`\label{stabw2}`, `(4.42)`): conjugation by `stabw2Psi α μ` maps
`isotropySubgroup (skewZeroForm α μ)` onto `altFormSubgroup α (tildeMu α μ) hα B`. -/
theorem thm_stabw2_skew_conj {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) :
    (isotropySubgroup (skewZeroForm α μ)).map
        ((Matrix.GeneralLinearGroup.reindex ℂ
            (finCongr (zeroFormDim_eq α μ))).toMonoidHom.comp
          (conjToGLHom (stabw2Psi α μ))) =
      (altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).map
          ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype) :=
  stabw2_iso_conj_aux hα hα0 (skewZero_comm_iff α μ)

/-- Theorem 2.5(2): conjugation by `stabw2Psi α μ` maps
`isotropySubgroup (orthZeroForm α μ ε)` (`ε = ±1`) onto `altFormSubgroup α (tildeMu α μ) hα B`. -/
theorem thm_stabw2_orth_conj {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    (isotropySubgroup (orthZeroForm α μ ε)).map
        ((Matrix.GeneralLinearGroup.reindex ℂ
            (finCongr (zeroFormDim_eq α μ))).toMonoidHom.comp
          (conjToGLHom (stabw2Psi α μ))) =
      (altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).map
          ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype) :=
  stabw2_iso_conj_aux hα hα0 (orthZero_comm_iff α μ hε)

/-- Theorem 2.5(2): for `StrictAnti α` with `∀ r, 0 < α r` and `ε ∈ {-1, 1}`,
`Σ_{𝒦₀}` and `Σ_{𝒪₀}` coincide. -/
theorem thm_stabw2_isotropy_eq {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    isotropySubgroup (skewZeroForm α μ) = isotropySubgroup (orthZeroForm α μ ε) := by
  apply Subgroup.map_injective (zeroAmbHom_injective α μ)
  exact (thm_stabw2_skew_conj hα hα0).trans (thm_stabw2_orth_conj hα hα0 hε).symm

/-- Remark 2.6(i): explicit conjugation `Σ_{𝒦₀} = Σ_{𝒪₀} = Ψ⁻¹ 𝕏 Ψ` with
`Ψ = stabw2Psi α μ` and Lemma 3.1 parameter correspondence `solveAltFormMatrix`. -/
theorem remark_OpI_zero_psi {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (Q : Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) :
    (Q ∈ isotropySubgroup (skewZeroForm α μ) ↔ Q ∈ isotropySubgroup (orthZeroForm α μ ε)) ∧
      (Q ∈ isotropySubgroup (skewZeroForm α μ) ↔
        ∃ X ∈ altFormSubgroup α (tildeMu α μ) hα
            (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)),
          (Q : Matrix _ _ ℂ) =
            (stabw2Psi α μ)⁻¹.val *
              X.1.val.submatrix (finCongr (zeroFormDim_eq α μ))
                (finCongr (zeroFormDim_eq α μ)) *
              (stabw2Psi α μ).val) := by
  let e1 := finCongr (zeroFormDim_eq α μ)
  let Φ := uReindex0 (stabw2Psi α μ) e1
  let B₀ := stabw2B₀ α μ
  let B := constAltFormCoeffs α (tildeMu α μ) B₀
  have heq : isotropySubgroup (skewZeroForm α μ) = isotropySubgroup (orthZeroForm α μ ε) :=
    thm_stabw2_isotropy_eq hα hα0 hε
  refine ⟨by rw [heq], ?_⟩
  have hmap := thm_stabw2_skew_conj (μ := μ) hα hα0
  have hin : Q ∈ isotropySubgroup (skewZeroForm α μ) ↔
      zeroAmbHom α μ Q ∈ (altFormSubgroup α (tildeMu α μ) hα B).map
        ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype) := by
    rw [← hmap]; exact (Subgroup.mem_map_iff_mem (zeroAmbHom_injective α μ)).symm
  rw [hin]; constructor
  · rintro ⟨X, hX, hXQ⟩
    refine ⟨X, hX, ?_⟩
    have hmat : X.1.val = Φ (Q : Matrix _ _ ℂ) := by
      have := congrArg Units.val hXQ
      change X.1.val = (zeroAmbHom α μ Q).val at this
      rw [this, zeroAmbHom_val]
    have hinv := congrArg Φ.symm hmat
    rw [Φ.symm_apply_apply] at hinv
    rw [uReindex0_symm_apply] at hinv
    exact hinv.symm
  · rintro ⟨X, hX, hQeq⟩
    refine ⟨X, hX, Units.ext ?_⟩
    rw [zeroAmbHom_val]; change X.1.val = Φ (Q : Matrix _ _ ℂ)
    rw [hQeq, ← uReindex0_symm_apply (stabw2Psi α μ) e1 X.1.val, Φ.apply_symm_apply]

/-- Theorem 2.5(2): every `X ∈ 𝕏` satisfies Conditions (I)–(III)
(`lemma_eqT_iff`, `condition_I_diagZero`, `condition_II_diagRemainder_congr`,
`condition_III_upperBlocks_unique`) for `B = constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)`. -/
theorem thm_stabw2_conditions_I_II_III {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) :
    let B := constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)
    (∀ X : GL (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ,
      (∃ hT : X ∈ toeplitzBlockGroup α (tildeMu α μ) hα,
          ⟨X, hT⟩ ∈ altFormSubgroup α (tildeMu α μ) hα B) ↔
        ∃ (A₀ : DiagBlockFamily (tildeMu α μ)) (Alow : LowerBlockFamily α (tildeMu α μ))
          (Z : AltFormFamily α (tildeMu α μ)),
          (∀ r, (A₀ r)ᵀ * stabw2B₀ α μ r * A₀ r = stabw2B₀ α μ r) ∧
          (∀ r, Z r ⟨0, hα0 r⟩ = 0) ∧
          (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) →
            (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
          X.val = solveAltFormMatrix α B B A₀ Alow Z) ∧
    (∀ (A₀ : DiagBlockFamily (tildeMu α μ)) (Alow : LowerBlockFamily α (tildeMu α μ)),
      (∀ r, (A₀ r)ᵀ * stabw2B₀ α μ r * A₀ r = stabw2B₀ α μ r) →
        altFlipMatrix α (tildeMu α μ) * (solveAltFormMatrix α B B A₀ Alow 0)ᵀ *
          altFlipMatrix α (tildeMu α μ) * altFormMatrix B *
          solveAltFormMatrix α B B A₀ Alow 0 = altFormMatrix B) ∧
    (∀ {A₁ A₂ : BlockSeqFamily (tildeMu α μ)},
      (∀ u v idx, min (α u) (α v) ≤ idx → A₁ u v idx = 0) →
      (∀ u v idx, min (α u) (α v) ≤ idx → A₂ u v idx = 0) →
      altFlipMatrix α (tildeMu α μ) * (blockToeplitzSeq α (tildeMu α μ) A₁)ᵀ *
        altFlipMatrix α (tildeMu α μ) * altFormMatrix B * blockToeplitzSeq α (tildeMu α μ) A₁ =
        altFormMatrix B →
      altFlipMatrix α (tildeMu α μ) * (blockToeplitzSeq α (tildeMu α μ) A₂)ᵀ *
        altFlipMatrix α (tildeMu α μ) * altFormMatrix B * blockToeplitzSeq α (tildeMu α μ) A₂ =
        altFormMatrix B →
      (∀ r s idx, s ≤ r → A₁ r s idx = A₂ r s idx) → A₁ = A₂) := by
  intro B
  have hB : AltFormCoeffs α (tildeMu α μ) B := altFormCoeffs_stabw2B₀ α μ hα0
  have hcondI := (condition_I_diagZero hα hB hB).2
  refine ⟨fun X => ?_, fun A₀ Alow hA₀ => hcondI A₀ Alow (fun r => by
      simpa [B, constAltFormCoeffs_zero _ _ _ r (hα0 r)] using hA₀ r),
    fun hz₁ hz₂ hs₁ hs₂ => condition_III_upperBlocks_unique hα hB hB hz₁ hz₂ hs₁ hs₂⟩
  have hsol_iff := lemma_eqT_iff hα hB hB X.val
  constructor
  · rintro ⟨hT, hF⟩
    obtain ⟨A₀, Alow, Z, hA₀, hZ0, hZT, hX⟩ :=
      hsol_iff.mp ⟨(mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα X).mp hT,
        (mem_altFormSubgroup_iff α (tildeMu α μ) hα B ⟨X, hT⟩).mp hF⟩
    exact ⟨A₀, Alow, Z, fun r => by
      simpa [B, constAltFormCoeffs_zero _ _ _ r (hα0 r)] using hA₀ r, hZ0, hZT, hX⟩
  · rintro ⟨A₀, Alow, Z, hA₀, hZ0, hZT, hX⟩
    have ⟨hT, hF⟩ := hsol_iff.mpr ⟨A₀, Alow, Z, fun r => by
      simpa [B, constAltFormCoeffs_zero _ _ _ r (hα0 r)] using hA₀ r, hZ0, hZT, hX⟩
    have hT' := (mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα X).mpr hT
    exact ⟨hT', (mem_altFormSubgroup_iff α (tildeMu α μ) hα B ⟨X, hT'⟩).mpr hF⟩

private noncomputable def stabw2MulEquivOfConj {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {M : ZeroDMat μ (fun r => zeroBlockDim (α r))}
    (hconj : (isotropySubgroup M).map (zeroAmbHom α μ) =
      (altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).map
          ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype)) :
    isotropySubgroup M ≃*
      altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  ((isotropySubgroup M).equivMapOfInjective (zeroAmbHom α μ) (zeroAmbHom_injective α μ)).trans <|
    (MulEquiv.subgroupCongr hconj).trans <|
      ((altFormSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))).equivMapOfInjective
        ((toeplitzBlockGroup α (tildeMu α μ) hα).subtype) Subtype.coe_injective).symm

/-- Theorem 2.5(2): group isomorphism `Σ_{𝒦₀} ≃* 𝕏` inside `𝕋^{α,μ̃}`. -/
noncomputable def thm_stabw2_skew_mulEquiv {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) :
    isotropySubgroup (skewZeroForm α μ) ≃*
      altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  stabw2MulEquivOfConj hα (thm_stabw2_skew_conj hα hα0)

/-- Theorem 2.5(2): group isomorphism `Σ_{𝒪₀} ≃* 𝕏` inside `𝕋^{α,μ̃}`. -/
noncomputable def thm_stabw2_orth_mulEquiv {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    isotropySubgroup (orthZeroForm α μ ε) ≃*
      altFormSubgroup α (tildeMu α μ) hα
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  stabw2MulEquivOfConj hα (thm_stabw2_orth_conj hα hα0 hε)

/-- Theorem 2.5(2): semidirect product isomorphism `Σ_{𝒦₀} ≃* 𝕍 ⋊ 𝕆`. -/
noncomputable def thm_stabw2_skew_semidirectProductEquiv {N : ℕ} {α μ : Fin N → ℕ}
    (hα : StrictAnti α) (hα0 : ∀ r, 0 < α r) :
    isotropySubgroup (skewZeroForm α μ) ≃*
      altFormUnipotentSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) ⋊[altFormConjAction α (tildeMu α μ)
            hα (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))]
        altFormDiagSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  (thm_stabw2_skew_mulEquiv hα hα0).trans
    (altFormSemidirectProductEquiv α (tildeMu α μ) hα (stabw2B₀ α μ) hα0
      (isUnit_det_stabw2B₀ α μ) (stabw2B₀_transpose α μ hα0)).symm

/-- Theorem 2.5(2): semidirect product isomorphism `Σ_{𝒪₀} ≃* 𝕍 ⋊ 𝕆`. -/
noncomputable def thm_stabw2_orth_semidirectProductEquiv {N : ℕ} {α μ : Fin N → ℕ}
    (hα : StrictAnti α) (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    isotropySubgroup (orthZeroForm α μ ε) ≃*
      altFormUnipotentSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) ⋊[altFormConjAction α (tildeMu α μ)
            hα (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))]
        altFormDiagSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  (thm_stabw2_orth_mulEquiv hα hα0 hε).trans
    (altFormSemidirectProductEquiv α (tildeMu α μ) hα (stabw2B₀ α μ) hα0
      (isUnit_det_stabw2B₀ α μ) (stabw2B₀_transpose α μ hα0)).symm

/-- Theorem 2.5(2): characterization of `𝕆` as block-diagonal Toeplitz matrices
`⨁_r (⨁_{j=1}^{α_r} Q_r)` with each `Q_r` being `stabw2B₀ α μ r`-pseudo-orthogonal. -/
theorem thm_stabw2_diag_characterization {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) (X : toeplitzBlockGroup α (tildeMu α μ) hα) :
    (∃ hX : X ∈ altFormSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)),
        (⟨X, hX⟩ : altFormSubgroup α (tildeMu α μ) hα
          (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))) ∈
          altFormDiagSubgroup α (tildeMu α μ) hα
            (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ))) ↔
      ∃ Q : ∀ r, Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ,
        (∀ r, (Q r)ᵀ * stabw2B₀ α μ r * Q r = stabw2B₀ α μ r) ∧
        X.1.val = toeplitzDiagMatrix α (tildeMu α μ) Q :=
  altFormDiagSubgroup_const_iff α (tildeMu α μ) hα (stabw2B₀ α μ) hα0 X

private theorem isBlockUpperToeplitz_diagZero_unit {N : ℕ} {α μ' : Fin N → ℕ} (hα : StrictAnti α)
    {M : Matrix (Fin (sumDims fun r => α r * μ' r)) (Fin (sumDims fun r => α r * μ' r)) ℂ}
    (hT : IsBlockUpperToeplitz α μ' M) (h1 : ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ' M r h0 = 1) :
    IsUnit M := by
  have hnil : IsNilpotent (M - 1) := ⟨_, pow_sub_one_eq_zero_of_diag_eq_one hα hT h1⟩
  exact (show 1 + (M - 1) = M by abel) ▸ hnil.isUnit_one_add

/-- Theorem 2.5(2): generation of the unipotent subgroup `𝕍` by `(2.8)`
(`toeplitzUnipotentAsZ`) and `(2.9)` (`toeplitzUnipotentH`), both via constructive factorization
(`altFormUnipotentSubgroup_factorization_const`), converse inclusion, subgroup-closure equality, and
sharp nilpotency `(V - 1)^{2 α_0 - 1} = 0`. -/
theorem thm_stabw2_unipotent_generators {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) :
    let B₀ := stabw2B₀ α μ
    let B := constAltFormCoeffs α (tildeMu α μ) B₀
    let Gen : Set (altFormSubgroup α (tildeMu α μ) hα B) :=
      {U | (∃ Z : ∀ r : Fin N, Fin (α r) →
              Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ,
            (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) →
              (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
            (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z) ∨
          (∃ (p t : Fin N) (hpt : p < t) (k : ℕ) (_hk : k < α t)
              (F : Matrix (Fin (tildeMu α μ t)) (Fin (tildeMu α μ p)) ℂ),
            (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F)}
    altFormUnipotentSubgroup α (tildeMu α μ) hα B = Subgroup.closure Gen ∧
    (∀ V ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
      (∀ (hN : 0 < N), ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (2 * α ⟨0, hN⟩ - 1) = 0) ∧
      ∃ (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ)
        (U₀ : altFormSubgroup α (tildeMu α μ) hα B)
        (l : List (altFormSubgroup α (tildeMu α μ) hα B)),
        (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) →
          (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
        (U₀.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z ∧
        (∀ U ∈ l, ∃ (p t : Fin N) (hpt : p < t) (k : ℕ) (_hk : k < α t)
            (F : Matrix (Fin (tildeMu α μ t)) (Fin (tildeMu α μ p)) ℂ),
            (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F) ∧
        V = U₀ * l.prod) ∧
    (∀ Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ,
      (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) →
      ∃ U ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
        (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z) ∧
    (∀ (p t : Fin N) (hpt : p < t) (k : ℕ)
      (F : Matrix (Fin (tildeMu α μ t)) (Fin (tildeMu α μ p)) ℂ),
      ∃ U ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
        (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F) := by
  intro B₀ B Gen
  have hB : AltFormCoeffs α (tildeMu α μ) B := altFormCoeffs_stabw2B₀ α μ hα0
  have hdet := isUnit_det_stabw2B₀ α μ
  have hBT := stabw2B₀_transpose α μ hα0
  have hZ_mem : ∀ Z : ∀ r : Fin N, Fin (α r) →
      Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ,
      (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) →
      ∃ U ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
        (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z := fun Z hZT => by
    let W := toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z
    have hT := isBlockUpperToeplitz_toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z
    have hdiag : ∀ r (h0 : 0 < α r), toeplitzDiagZero α (tildeMu α μ) W r h0 = 1 := fun r h0 => by
      ext x y; dsimp only [W]; rw [toeplitzDiagZero_def, Matrix.of_apply]
      exact toeplitzUnipotentAsZ_diag_zero α (tildeMu α μ) B₀ Z r ⟨0, h0⟩ x y
    let gW : GL (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ :=
      (isBlockUpperToeplitz_diagZero_unit hα hT hdiag).unit
    let gWT : toeplitzBlockGroup α (tildeMu α μ) hα :=
      ⟨gW, (mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα gW).mpr hT⟩
    let U : altFormSubgroup α (tildeMu α μ) hα B :=
      ⟨gWT, (mem_altFormSubgroup_iff α (tildeMu α μ) hα B gWT).mpr
        (toeplitzUnipotentAsZ_solves_altForm hα0 hdet hBT hZT)⟩
    exact ⟨U, (mem_altFormUnipotentSubgroup_iff α (tildeMu α μ) hα B U).mpr hdiag, rfl⟩
  have hH_mem : ∀ (p t : Fin N) (hpt : p < t) (k : ℕ)
      (F : Matrix (Fin (tildeMu α μ t)) (Fin (tildeMu α μ p)) ℂ),
      ∃ U ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
        (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F :=
    fun p t hpt k F => by
      let H := toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F
      have hT := isBlockUpperToeplitz_toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F
      have hdiag : ∀ r (h0 : 0 < α r), toeplitzDiagZero α (tildeMu α μ) H r h0 = 1 :=
        fun r h0 => by
          ext x y; dsimp only [H]; rw [toeplitzDiagZero_def, Matrix.of_apply]
          by_cases hrp : r = p
          · subst hrp; simp [toeplitzUnipotentH_def, toeplitzUnipotentHDiagBlock_def]
          · by_cases hrt : r = t
            · subst hrt; simp [toeplitzUnipotentH_def, toeplitzUnipotentHDiagBlock_def, hpt.ne']
            · rw [toeplitzUnipotentH_block_outside α (tildeMu α μ) B₀ p t hpt k F
                (Or.inl ⟨hrp, hrt⟩)]
              simp only [↓reduceDIte, Matrix.one_apply,
                (mulFinEquiv (α r) (tildeMu α μ r)).injective.eq_iff, Prod.mk.injEq, true_and]
      let gH : GL (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ :=
        (isBlockUpperToeplitz_diagZero_unit hα hT hdiag).unit
      let gHT : toeplitzBlockGroup α (tildeMu α μ) hα :=
        ⟨gH, (mem_toeplitzBlockGroup_iff α (tildeMu α μ) hα gH).mpr hT⟩
      let U : altFormSubgroup α (tildeMu α μ) hα B :=
        ⟨gHT, (mem_altFormSubgroup_iff α (tildeMu α μ) hα B gHT).mpr
          (toeplitzUnipotentH_solves_altForm hpt (hα hpt) hα0 hdet hBT k F)⟩
      exact ⟨U, (mem_altFormUnipotentSubgroup_iff α (tildeMu α μ) hα B U).mpr hdiag, rfl⟩
  have hfactor : ∀ V ∈ altFormUnipotentSubgroup α (tildeMu α μ) hα B,
      (∀ (hN : 0 < N), ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (2 * α ⟨0, hN⟩ - 1) = 0) ∧
      ∃ (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (tildeMu α μ r)) (Fin (tildeMu α μ r)) ℂ)
        (U₀ : altFormSubgroup α (tildeMu α μ) hα B)
        (l : List (altFormSubgroup α (tildeMu α μ) hα B)),
        (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) →
          (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
        (U₀.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentAsZ α (tildeMu α μ) B₀ Z ∧
        (∀ U ∈ l, ∃ (p t : Fin N) (hpt : p < t) (k : ℕ) (_hk : k < α t)
            (F : Matrix (Fin (tildeMu α μ t)) (Fin (tildeMu α μ p)) ℂ),
            (U.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α (tildeMu α μ) B₀ p t hpt k F) ∧
        V = U₀ * l.prod := fun V hV =>
    ⟨fun hN => pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup
        α (tildeMu α μ) hα B hB hN hV,
      altFormUnipotentSubgroup_factorization_const α (tildeMu α μ) hα B₀ hα0 hdet hBT V hV⟩
  refine ⟨le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_), hfactor, hZ_mem, hH_mem⟩
  · intro V hV
    obtain ⟨Z, U₀, l, hZT, hU₀, hl, rfl⟩ := (hfactor V hV).2
    refine (Subgroup.closure Gen).mul_mem (Subgroup.subset_closure (Or.inl ⟨Z, hZT, hU₀⟩)) ?_
    refine Subgroup.list_prod_mem (Subgroup.closure Gen) fun U hU => Subgroup.subset_closure ?_
    obtain ⟨p, t, hpt, k, hk, F, hUF⟩ := hl U hU
    exact Or.inr ⟨p, t, hpt, k, hk, F, hUF⟩
  · rintro U (⟨Z, hZT, hUZ⟩ | ⟨p, t, hpt, k, _, F, hUH⟩)
    · obtain ⟨U', hU', hU'Z⟩ := hZ_mem Z hZT
      have hUU' : U = U' := Subtype.ext (Subtype.ext (Units.ext (hUZ.trans hU'Z.symm)))
      exact hUU' ▸ hU'
    · obtain ⟨U', hU', hU'H⟩ := hH_mem p t hpt k F
      have hUU' : U = U' := Subtype.ext (Subtype.ext (Units.ext (hUH.trans hU'H.symm)))
      exact hUU' ▸ hU'

private noncomputable def stabw2LieEquivAux {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r)
    {M : ZeroDMat μ (fun r => zeroBlockDim (α r))}
    (hM_comm : ∀ X : Matrix (Fin (sumDims fun r => α r * tildeMu α μ r))
        (Fin (sumDims fun r => α r * tildeMu α μ r)) ℂ,
      uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) M * X =
        X * uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ)) M ↔
      IsBlockUpperToeplitz α (tildeMu α μ) X) :
    isotropyLieSubmodule M ≃ₗ[ℂ]
      altFormTangentSubmodule α (tildeMu α μ)
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  let Φ := uReindex0 (stabw2Psi α μ) (finCongr (zeroFormDim_eq α μ))
  let B := constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)
  { toFun := fun Y => ⟨Φ Y.1, by
      rcases (mem_isotropyLieSubmodule_iff M Y.1).mp Y.2 with ⟨hs, hc⟩
      rw [mem_altFormTangentSubmodule_iff]
      refine ⟨(hM_comm (Φ Y.1)).mp ?_, (uReindex0_conj_tangent α μ hα0 Y.1).mp hs⟩
      simpa [Φ, map_mul] using congrArg Φ hc.symm⟩
    invFun := fun X => ⟨Φ.symm X.1, by
      rcases (mem_altFormTangentSubmodule_iff α (tildeMu α μ) B X.1).mp X.2 with ⟨hT, hF⟩
      rw [mem_isotropyLieSubmodule_iff, uReindex0_conj_tangent α μ hα0,
        show Φ (Φ.symm X.1) = X.1 from Φ.apply_symm_apply X.1]
      refine ⟨hF, Φ.injective ?_⟩
      rw [map_mul, map_mul, Φ.apply_symm_apply]
      exact ((hM_comm X.1).mpr hT).symm⟩
    map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul Φ _ _)
    left_inv := fun Y => Subtype.ext (Φ.symm_apply_apply Y.1)
    right_inv := fun X => Subtype.ext (Φ.apply_symm_apply X.1) }

/-- `ℂ`-linear equivalence between `isotropyLieSubmodule (skewZeroForm α μ)` and
`altFormTangentSubmodule α (tildeMu α μ) B`. -/
noncomputable def thm_stabw2_skew_lieEquiv {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r) :
    isotropyLieSubmodule (skewZeroForm α μ) ≃ₗ[ℂ]
      altFormTangentSubmodule α (tildeMu α μ)
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  stabw2LieEquivAux α μ hα0 (skewZero_comm_iff α μ)

/-- `ℂ`-linear equivalence between `isotropyLieSubmodule (orthZeroForm α μ ε)` (`ε = ±1`) and
`altFormTangentSubmodule α (tildeMu α μ) B`. -/
noncomputable def thm_stabw2_orth_lieEquiv {N : ℕ} (α μ : Fin N → ℕ) (hα0 : ∀ r, 0 < α r)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    isotropyLieSubmodule (orthZeroForm α μ ε) ≃ₗ[ℂ]
      altFormTangentSubmodule α (tildeMu α μ)
        (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) :=
  stabw2LieEquivAux α μ hα0 (orthZero_comm_iff α μ hε)

private theorem odd_tildeMu_sum_eq {N : ℕ} (α μ : Fin N → ℕ) :
    (∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (tildeMu α μ r : ℚ)) =
      ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  refine Finset.sum_congr rfl fun r hr => ?_
  have hodd : Odd (α r) := (Finset.mem_filter.mp hr).2
  rw [tildeMu_of_not_even α μ (Nat.not_even_iff_odd.mpr hodd)]

/-- Theorem 2.5(2): complex Lie-algebra dimension of `Σ_{𝒦₀}` (repaired
off-diagonal subscript `α_r`). -/
theorem thm_stabw2_skew_dim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) :
    (Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) : ℚ) =
      (∑ r : Fin N, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
        ∑ s ∈ Finset.univ.filter (· < r),
          (α r : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
      ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  rw [(thm_stabw2_skew_lieEquiv α μ hα0).finrank_eq,
    finrank_altFormTangentSubmodule hα (altFormCoeffs_stabw2B₀ α μ hα0), odd_tildeMu_sum_eq]

/-- Theorem 2.5(2): complex Lie-algebra dimension of `Σ_{𝒪₀}` (`ε = ±1`). -/
theorem thm_stabw2_orth_dim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    (Module.finrank ℂ (isotropyLieSubmodule (orthZeroForm α μ ε)) : ℚ) =
      (∑ r : Fin N, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
        ∑ s ∈ Finset.univ.filter (· < r),
          (α r : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
      ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  rw [(thm_stabw2_orth_lieEquiv α μ hα0 hε).finrank_eq,
    finrank_altFormTangentSubmodule hα (altFormCoeffs_stabw2B₀ α μ hα0), odd_tildeMu_sum_eq]

/-- Theorem 2.5(2): affine coordinate-ring Krull dimension of `Σ_{𝒦₀}` and
`Σ_{𝒪₀}` over `ℂ` via `isotropyHopfIdeal`, matching the rational dimension formula. -/
theorem thm_stabw2_krullDim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    (hα0 : ∀ r, 0 < α r) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ d : ℕ,
      ringKrullDim (↑(TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ
          (sumDims fun r => μ r * zeroBlockDim (α r))) ⧸
            (isotropyHopfIdeal (skewZeroForm α μ)).toIdeal) = (d : WithBot ℕ∞) ∧
      ringKrullDim (↑(TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ
          (sumDims fun r => μ r * zeroBlockDim (α r))) ⧸
            (isotropyHopfIdeal (orthZeroForm α μ ε)).toIdeal) = (d : WithBot ℕ∞) ∧
      (d : ℚ) =
        (∑ r : Fin N, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
          ∑ s ∈ Finset.univ.filter (· < r),
            (α r : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
        ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  have heq_dim : Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) =
      Module.finrank ℂ (isotropyLieSubmodule (orthZeroForm α μ ε)) := by
    exact_mod_cast (thm_stabw2_skew_dim hα hα0).trans (thm_stabw2_orth_dim hα hα0 hε).symm
  refine ⟨Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)),
    ringKrullDim_isotropyHopfIdeal_eq (skewZeroForm α μ), ?_, thm_stabw2_skew_dim hα hα0⟩
  rw [ringKrullDim_isotropyHopfIdeal_eq, heq_dim]

/-! ### 2. Counterexample for Theorem 2.5(2) / `(3.3)` and joint non-vacuity checks -/

/-- Counterexample for `README.md` (`## Formalization Notes`, Theorem 2.5(2) / `(3.3)` dimension
subscript): for `α = ![3, 2]` and `μ = ![1, 1]`, `tildeMu α μ = ![1, 2]`, the true dimension is
`9`, whereas the printed `α_s` formula evaluates to `11 ≠ 9`. -/
theorem errata_counterexample_stabw2_dim_subscript :
    let α : Fin 2 → ℕ := ![3, 2]
    let μ : Fin 2 → ℕ := ![1, 1]
    StrictAnti α ∧ (∀ r, 0 < α r) ∧
      (Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) : ℚ) = 9 ∧
      ((∑ r : Fin 2, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
        ∑ s ∈ Finset.univ.filter (· < r),
          (α s : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
        ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ)) = 11 ∧
      (Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) : ℚ) ≠
        (∑ r : Fin 2, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
          ∑ s ∈ Finset.univ.filter (· < r),
            (α s : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
          ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  dsimp only
  let α : Fin 2 → ℕ := ![3, 2]
  let μ : Fin 2 → ℕ := ![1, 1]
  have hα : StrictAnti α := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hα0 : ∀ r, 0 < α r := fun r => by fin_cases r <;> decide
  have htm : tildeMu α μ 0 = 1 ∧ tildeMu α μ 1 = 2 :=
    ⟨by rw [tildeMu_of_not_even α μ (by decide : ¬ Even (α 0))]; rfl,
     by rw [tildeMu_of_even α μ (by decide : Even (α 1))]; rfl⟩
  have hodd3 : Odd 3 := by decide
  have hodd2 : ¬ Odd 2 := by decide
  have htrue : (Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) : ℚ) = 9 := by
    rw [thm_stabw2_skew_dim hα hα0]
    simp only [Fin.sum_univ_two, Finset.sum_filter, htm.1, htm.2]
    have h0 : α 0 = 3 := rfl
    have h1 : α 1 = 2 := rfl
    have hm0 : μ 0 = 1 := rfl
    simp [h0, h1, hm0, hodd3, hodd2]; norm_num
  have hprint :
      ((∑ r : Fin 2, ((1 / 2 : ℚ) * (tildeMu α μ r : ℚ) ^ 2 * (α r : ℚ) +
        ∑ s ∈ Finset.univ.filter (· < r),
          (α s : ℚ) * (tildeMu α μ r : ℚ) * (tildeMu α μ s : ℚ))) -
        ∑ r ∈ Finset.univ.filter (fun r => Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ)) = 11 := by
    simp only [Fin.sum_univ_two, Finset.sum_filter, htm.1, htm.2]
    have h0 : α 0 = 3 := rfl
    have h1 : α 1 = 2 := rfl
    have hm0 : μ 0 = 1 := rfl
    simp [h0, h1, hm0, hodd3, hodd2]; norm_num
  refine ⟨hα, hα0, htrue, hprint, ?_⟩
  rw [htrue, hprint]; norm_num

/-- Joint non-vacuity witness for Theorems 2.5(1) and 2.5(2) on `α = ![3, 2]`, `μ = ![1, 1]`,
`lam = 1`, `ε = -1`: verifies that all hypotheses of `thm_stabw1_*` and `thm_stabw2_*` hold
simultaneously on a concrete non-degenerate object with non-trivial isotropy elements and positive
Lie/Krull dimension `9`. -/
theorem nonvacuity_thm_stabw1_and_stabw2 :
    let α : Fin 2 → ℕ := ![3, 2]
    let μ : Fin 2 → ℕ := ![1, 1]
    let lam : ℂ := 1
    let ε : ℂ := -1
    StrictAnti α ∧ (∀ r, 0 < α r) ∧ lam ≠ 0 ∧
      (Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) ∧ (ε = 1 ∨ ε = -1) ∧
      AltFormCoeffs α (tildeMu α μ) (constAltFormCoeffs α (tildeMu α μ) (stabw2B₀ α μ)) ∧
      IsSkewSymm (skewNonzeroForm α μ lam) ∧
      orthNonzeroForm α μ lam ∈
        Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * (2 * α r))) ℂ ∧
      IsSkewSymm (skewZeroForm α μ) ∧
      orthZeroForm α μ ε ∈
        Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ ∧
      (∃ Q ∈ isotropySubgroup (skewNonzeroForm α μ lam), Q ≠ 1) ∧
      (∃ Q ∈ isotropySubgroup (skewZeroForm α μ), Q ≠ 1) ∧
      Module.finrank ℂ (isotropyLieSubmodule (skewNonzeroForm α μ lam)) = 9 ∧
      Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) = 9 := by
  dsimp only
  let α : Fin 2 → ℕ := ![3, 2]
  let μ : Fin 2 → ℕ := ![1, 1]
  have hα : StrictAnti α := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hα0 : ∀ r, 0 < α r := fun r => by fin_cases r <;> decide
  have hexp : Complex.exp (1 : ℂ) ≠ 1 ∧ Complex.exp (1 : ℂ) ≠ -1 := by
    rw [exp_ne_one_and_neg_one_iff]; intro k hk
    have him := congr_arg Complex.im hk; simp [Real.pi_ne_zero] at him
    have hre := congr_arg Complex.re hk; norm_num at hre
  have hneg1 : (-1 : Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
      (Fin (sumDims fun r => μ r * (2 * α r))) ℂ) ∈ Matrix.orthogonalGroup _ ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  have hneg2 : (-1 : Matrix (Fin (sumDims fun r => μ r * zeroBlockDim (α r)))
      (Fin (sumDims fun r => μ r * zeroBlockDim (α r))) ℂ) ∈ Matrix.orthogonalGroup _ ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  have hdim1 : Module.finrank ℂ (isotropyLieSubmodule (skewNonzeroForm α μ 1)) = 9 := by
    rw [thm_stabw1_skew_dim hα one_ne_zero]; decide
  have hdim2 : Module.finrank ℂ (isotropyLieSubmodule (skewZeroForm α μ)) = 9 := by
    exact_mod_cast (errata_counterexample_stabw2_dim_subscript).2.2.1
  let i1 : Fin (sumDims fun r => μ r * (2 * α r)) := ⟨0, by rw [sumDims_def]; decide⟩
  let i2 : Fin (sumDims fun r => μ r * zeroBlockDim (α r)) :=
    ⟨0, by
      rw [sumDims_def, Fin.sum_univ_two, zeroBlockDim_of_not_even _ (by decide : ¬ Even (α 0)),
        zeroBlockDim_of_even _ (by decide : Even (α 1))]
      decide⟩
  refine ⟨hα, hα0, one_ne_zero, hexp, Or.inr rfl, altFormCoeffs_stabw2B₀ α μ hα0,
    isSkewSymm_skewNonzeroForm α μ 1, orthNonzeroForm_mem_orthogonalGroup α μ 1,
    isSkewSymm_skewZeroForm α μ, orthZeroForm_mem_orthogonalGroup α μ (Or.inr rfl),
    ⟨⟨-1, hneg1⟩, by rw [mem_isotropySubgroup_iff_commute]; simp, fun h => by
      have h00 := congr_fun (congr_fun (congrArg Subtype.val h) i1) i1
      norm_num at h00⟩,
    ⟨⟨-1, hneg2⟩, by rw [mem_isotropySubgroup_iff_commute]; simp, fun h => by
      have h00 := congr_fun (congr_fun (congrArg Subtype.val h) i2) i2
      norm_num at h00⟩,
    hdim1, hdim2⟩

/-- Joint non-vacuity witness for Corollary 2.7(1) and 2.7(2) on `m = ![1, 2]`, `σ = ![1, 2]`,
`φ = ![π / 3, π / 4]`, `M₁ = 2`, `M₂ = 1`: verifies all hypotheses hold jointly with
explicitly witnessed isomorphism domains and non-trivial isotropy elements. -/
theorem nonvacuity_cor_stabr :
    let m : Fin 2 → ℕ := ![1, 2]
    let σ : Fin 2 → ℝ := ![1, 2]
    let φ : Fin 2 → ℝ := ![Real.pi / 3, Real.pi / 4]
    (∀ j : Fin 2, σ j ≠ 0) ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j → σ i ≠ σ j ∧ σ i ≠ -σ j) ∧
      (∀ (j : Fin 2) (k : ℤ), φ j ≠ k * Real.pi) ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j → Real.cos (φ i) ≠ Real.cos (φ j)) ∧
      Nonempty (realIsotropySubgroup (realSkewNormalForm m σ 2) ≃*
        ((∀ j : Fin 2, Matrix.unitaryGroup (Fin (m j)) ℂ) × Matrix.orthogonalGroup (Fin 2) ℝ)) ∧
      Nonempty (realIsotropySubgroup (realOrthNormalForm m φ 2 1) ≃*
        ((∀ j : Fin 2, Matrix.unitaryGroup (Fin (m j)) ℂ) ×
          Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 1) ℝ)) ∧
      (∃ g ∈ realIsotropySubgroup (realSkewNormalForm m σ 2), g ≠ 1) ∧
      (∃ g ∈ realIsotropySubgroup (realOrthNormalForm m φ 2 1), g ≠ 1) := by
  dsimp only
  let m : Fin 2 → ℕ := ![1, 2]
  let σ : Fin 2 → ℝ := ![1, 2]
  let φ : Fin 2 → ℝ := ![Real.pi / 3, Real.pi / 4]
  have hσ_ne : ∀ j : Fin 2, σ j ≠ 0 := fun j => by fin_cases j <;> norm_num [σ]
  have hσ_dist : ∀ ⦃i j : Fin 2⦄, i ≠ j → σ i ≠ σ j ∧ σ i ≠ -σ j := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [σ]
  have hφ_nontriv : ∀ (j : Fin 2) (k : ℤ), φ j ≠ k * Real.pi := by
    intro j k hk; fin_cases j
    · have h1 : ((3 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by dsimp [φ] at hk; linarith)
      have := Int.cast_injective h1; omega
    · have h1 : ((4 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by dsimp [φ] at hk; linarith)
      have := Int.cast_injective h1; omega
  have hφ_dist : ∀ ⦃i j : Fin 2⦄, i ≠ j → Real.cos (φ i) ≠ Real.cos (φ j) := by
    have hpi := Real.pi_pos
    have hcos_lt : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
        (by linarith)
    intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ne_of_lt hcos_lt
    · exact (ne_of_lt hcos_lt).symm
    · exact (hij rfl).elim
  have hneg1 : (-1 : Matrix (Fin (sumDims (fun j => m j * 2) + 2))
      (Fin (sumDims (fun j => m j * 2) + 2)) ℝ) ∈ Matrix.orthogonalGroup _ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  have hneg2 : (-1 : Matrix (Fin (sumDims (fun j => m j * 2) + 2 + 1))
      (Fin (sumDims (fun j => m j * 2) + 2 + 1)) ℝ) ∈ Matrix.orthogonalGroup _ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  refine ⟨hσ_ne, hσ_dist, hφ_nontriv, hφ_dist,
    ⟨cor_stabr_skew_mulEquiv m σ 2 hσ_ne hσ_dist⟩,
    ⟨cor_stabr_orth_mulEquiv m φ 2 1 hφ_nontriv hφ_dist⟩,
    ⟨⟨-1, hneg1⟩, by rw [mem_realIsotropySubgroup_iff]; simp, fun h => by
      have h00 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
      norm_num at h00⟩,
    ⟨⟨-1, hneg2⟩, by rw [mem_realIsotropySubgroup_iff]; simp, fun h => by
      have h00 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
      norm_num at h00⟩⟩

end Papers.arxiv_2512_14871
