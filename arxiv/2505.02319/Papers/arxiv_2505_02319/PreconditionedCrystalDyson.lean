module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02319.AdaptiveDysonSolver
public import Papers.arxiv_2505_02319.KerkerPreconditioning

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kerker-Preconditioned and Brillouin-Zone Adaptive Dyson Solvers

Formalizes charge-conserving Kerker-preconditioned Dyson convergence under unpreconditioned inner
conjugate-gradient tolerances, the periodic-crystal Brillouin-zone `k`-point adaptive Dyson solver,
and a joint 3D plane-wave DFT, Hartree, Kerker, Fermi–Dirac, and Dyson verification theorem for
Michael F. Herbst and Bonan Sun, *Efficient Krylov methods for linear response in plane-wave
electronic structure calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard
Lean axioms.

## Main declarations

- **Kerker-preconditioned Dyson equation**: `norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le`,
  `norm_preconditioned_dyson_residual_le_of_inexact_gmres`,
  `norm_preconditioned_dyson_residual_le_of_safeguard`.
- **Perfect-crystal Brillouin-zone Dyson solver**: `crystalDysonBoundPrefactor`,
  `crystalDysonBoundPrefactor_def`, `crystalDysonBoundPrefactor_zero_vol`,
  `crystalDysonBoundPrefactor_zero_weight`, `crystalDysonBoundPrefactor_zero_kernel`,
  `crystalDysonBoundPrefactor_zero_vec`, `crystalDysonBoundPrefactor_pos`,
  `norm_crystalDielectricAdjoint_sub_inexact_le_of_prefactor`,
  `norm_crystal_dyson_residual_le_of_inexact_gmres`.
- **Joint intended-domain verification**: `dyson_kerker_plane_wave_joint_nonvacuous`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 3.3,
    lines 1203–1208 & 1264–1271: Euclidean contraction `‖T (E - E_tilde) v‖ ≤ ‖(E - E_tilde) v‖`
    and preservation of the unpreconditioned inner CG tolerance recipe on the Kerker-preconditioned
    Dyson equation `T (I - χ_0 K) δρ = T δρ_0`.
  - Section 4.1.1 and
    `supplement_main_arxiv.tex` Appendix F
    (`\label{supp:perfect_crystals}`, equation (358)), lines 317–365:
    Brillouin-zone `k`-point prefactor `C_{i,nk}` with `1 / Nmp` error equidistribution across
    irreducible `k`-points and adaptive Dyson accuracy for periodic crystals.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

private lemma toEuclideanLin_mul_apply {m n p 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [RCLike 𝕜] (M : Matrix m n 𝕜) (N : Matrix n p 𝕜)
    (v : EuclideanSpace 𝕜 p) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M N).symm

/-! ### 1. Kerker-Preconditioned Dyson Equation -/

section KerkerPreconditionedDyson
variable {Ng Nb Nocc Nunocc m : ℕ}

/-- Real-space Kerker contraction of the inexact dielectric adjoint matvec error: if `T_real`
complexifies to `kerkerPrecond W d` with `d i ∈ (0, 1]` for `i ≠ 0`, then applying `T_real` never
increases the Euclidean error `‖(E - E_tilde) v‖`. -/
theorem norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le [NeZero Ng]
    (Ωvol : ℝ) {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1)
    {T_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hT_map : T_real.map Complex.ofReal = kerkerPrecond W d)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb))
    (v : EuclideanSpace ℝ (Fin Ng)) :
    ‖T_real.toEuclideanLin
        ((dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
          inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v)‖ ≤
      ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ :=
  (realKerkerPrecond_properties hW hW0 hd_pos hd_le hT_map).2.2.2 _

/-- Adaptive inexact GMRES convergence for the Kerker-preconditioned Dyson equation
`(T_real * E) δρ = T_real δρ₀`: because `‖T_real‖ = 1`, keeping the **exact same unpreconditioned**
inner CG tolerance prefactors `dysonBoundPrefactor` guarantees preconditioned Dyson residual
`≤ τ`. -/
theorem norm_preconditioned_dyson_residual_le_of_inexact_gmres [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1)
    {T_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hT_map : T_real.map Complex.ofReal = kerkerPrecond W d)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) (hσ : 0 < H.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : T_real.toEuclideanLin δρ₀ -
        T_real.toEuclideanLin
          (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
          (WithLp.toLp 2 fun r ↦ V r j.castSucc)) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j))
    {τ : ℝ} {τcg₀ : Fin Nocc → ℝ} {τcg : Fin m → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (τ / 3))
    (hQ : ∀ (j : Fin m) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) n *
        ((H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(T_real * dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual
        (T_real.toEuclideanLin δρ₀) (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg (Matrix.gmresEstResidual H β)]
  let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
  let A_pre := T_real * E_mat
  let e₀_T := T_real.toEuclideanLin
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) -
    A_pre.toEuclideanLin x₀
  have hinex : A_pre.IsInexactSquareArnoldi
      (Matrix.of fun r j ↦
        (T_real.toEuclideanLin (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K
          (δφQ j) (WithLp.toLp 2 fun s ↦ V s j.castSucc))).ofLp r -
        (A_pre *ᵥ fun s ↦ V s j.castSucc) r) V H :=
    Matrix.IsInexactSquareArnoldi.of_inexactMatvec hV hH fun j ↦
      congr_arg (WithLp.ofLp (p := 2)) (harnoldi j)
  have hres₀' : (T_real.toEuclideanLin δρ₀ - A_pre.toEuclideanLin x₀) - e₀_T =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    dsimp only [e₀_T]
    rw [← hres₀]
    abel
  have he₀_T : ‖e₀_T‖ ≤ τ / 3 := by
    have heq : e₀_T = -T_real.toEuclideanLin (E_mat.toEuclideanLin x₀ -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) := by
      dsimp only [e₀_T, A_pre]
      rw [toEuclideanLin_mul_apply, map_sub]
      abel
    rw [heq, norm_neg]
    exact (norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le Ωvol hW hW0 hd_pos hd_le hT_map
      Z Φ Hρ f fDeriv ε_occ K δφQ₀ x₀).trans
      (norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
        hH_perp hf hlt hle (by positivity) K x₀ hQ₀ hcg₀ hτ₀)
  refine hinex.norm_linearResidual_le_of_equalSplit hσ hres₀' he₀_T (fun j hj ↦ ?_) hend
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun r ↦ V r j.castSucc
  have hcol : (WithLp.toLp 2 fun r ↦
      (T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j)).ofLp r -
        (A_pre *ᵥ fun s ↦ V s j.castSucc) r) =
      -T_real.toEuclideanLin (E_mat.toEuclideanLin v_j -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j) := by
    change T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j) -
        A_pre.toEuclideanLin v_j = _
    dsimp only [A_pre]
    rw [toEuclideanLin_mul_apply, map_sub]
    abel
  change ‖WithLp.toLp 2 fun r ↦
      (T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j)).ofLp r -
        (A_pre *ᵥ fun s ↦ V s j.castSucc) r‖ ≤ _
  rw [hcol, norm_neg]
  have hm : 1 ≤ m := Fin.pos (H.minSingularValue_pos_iff.mp hσ).1.some
  have hδj : 0 ≤ (H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
      (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) :=
    mul_nonneg (div_nonneg hσ.le (by positivity)) (div_nonneg hτ (norm_nonneg _))
  exact (norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le Ωvol hW hW0 hd_pos hd_le hT_map
    Z Φ Hρ f fDeriv ε_occ K (δφQ j) v_j).trans
    (norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
      hH_perp hf hlt hle hδj K v_j (hQ j) (hcg j) (fun n hKv ↦ hτcg j n hKv hj))

/-- On-the-fly singular-value safeguard for the Kerker-preconditioned Dyson equation
`(T_real * E) δρ = T_real δρ₀` at step `i ≤ m` with `0 < s ≤ H_i.minSingularValue` under the
unpreconditioned CG tolerance prefactors `dysonBoundPrefactor`. -/
theorem norm_preconditioned_dyson_residual_le_of_safeguard [NeZero Ng] [NeZero Nocc]
    {i m : ℕ} (him : i ≤ m) {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i₀ : Fin Ng, i₀ ≠ 0 → 0 < d i₀) (hd_le : ∀ i₀ : Fin Ng, i₀ ≠ 0 → d i₀ ≤ 1)
    {T_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hT_map : T_real.map Complex.ofReal = kerkerPrecond W d)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V_i : Matrix (Fin Ng) (Fin (i + 1)) ℝ} {H_i : Matrix (Fin (i + 1)) (Fin i) ℝ}
    (hV : V_i.IsUnitaryCols) (hH : H_i.IsRectUpperHessenberg)
    {s τ : ℝ} (hs : 0 < s) (hsH : s ≤ H_i.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin i → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : T_real.toEuclideanLin δρ₀ -
        T_real.toEuclideanLin
          (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) =
      β • V_i.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin i,
      T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
          (WithLp.toLp 2 fun r ↦ V_i r j.castSucc)) =
      V_i.toEuclideanLin (WithLp.toLp 2 fun r ↦ H_i r j))
    {τcg₀ : Fin Nocc → ℝ} {τcg : Fin i → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (τ / 3))
    (hQ : ∀ (j : Fin i) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin i) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin i) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) n *
        ((s / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H_i β‖ ≤ τ / 3) :
    ‖(T_real * dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual
        (T_real.toEuclideanLin δρ₀) (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg (Matrix.gmresEstResidual H_i β)]
  have hσ : 0 < H_i.minSingularValue := hs.trans_le hsH
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Fin.pos (H_i.minSingularValue_pos_iff.mp hσ).1.some) him)
  let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
  let A_pre := T_real * E_mat
  let e₀_T := T_real.toEuclideanLin
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) -
    A_pre.toEuclideanLin x₀
  have hinex : A_pre.IsInexactSquareArnoldi
      (Matrix.of fun r j ↦
        (T_real.toEuclideanLin (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K
          (δφQ j) (WithLp.toLp 2 fun s ↦ V_i s j.castSucc))).ofLp r -
        (A_pre *ᵥ fun s ↦ V_i s j.castSucc) r) V_i H_i :=
    Matrix.IsInexactSquareArnoldi.of_inexactMatvec hV hH fun j ↦
      congr_arg (WithLp.ofLp (p := 2)) (harnoldi j)
  have hres₀' : (T_real.toEuclideanLin δρ₀ - A_pre.toEuclideanLin x₀) - e₀_T =
      β • V_i.toEuclideanLin (EuclideanSpace.single 0 1) := by
    dsimp only [e₀_T]
    rw [← hres₀]
    abel
  have he₀_T : ‖e₀_T‖ ≤ τ / 3 := by
    have heq : e₀_T = -T_real.toEuclideanLin (E_mat.toEuclideanLin x₀ -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀) := by
      dsimp only [e₀_T, A_pre]
      rw [toEuclideanLin_mul_apply, map_sub]
      abel
    rw [heq, norm_neg]
    exact (norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le Ωvol hW hW0 hd_pos hd_le hT_map
      Z Φ Hρ f fDeriv ε_occ K δφQ₀ x₀).trans
      (norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
        hH_perp hf hlt hle (by positivity) K x₀ hQ₀ hcg₀ hτ₀)
  refine hinex.norm_linearResidual_le_of_safeguard him hres₀' hs hsH he₀_T (fun j hj ↦ ?_) hend
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun r ↦ V_i r j.castSucc
  have hcol : (WithLp.toLp 2 fun r ↦
      (T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j)).ofLp r -
        (A_pre *ᵥ fun s ↦ V_i s j.castSucc) r) =
      -T_real.toEuclideanLin (E_mat.toEuclideanLin v_j -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j) := by
    change T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j) -
        A_pre.toEuclideanLin v_j = _
    dsimp only [A_pre]
    rw [toEuclideanLin_mul_apply, map_sub]
    abel
  change ‖WithLp.toLp 2 fun r ↦
      (T_real.toEuclideanLin
        (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j)).ofLp r -
        (A_pre *ᵥ fun s ↦ V_i s j.castSucc) r‖ ≤ _
  rw [hcol, norm_neg]
  have hδj : 0 ≤ (s / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
      (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) :=
    mul_nonneg (div_nonneg hs.le (by positivity)) (div_nonneg hτ (norm_nonneg _))
  exact (norm_kerkerPrecond_dielectricAdjoint_sub_inexact_le Ωvol hW hW0 hd_pos hd_le hT_map
    Z Φ Hρ f fDeriv ε_occ K (δφQ j) v_j).trans
    (norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
      hH_perp hf hlt hle hδj K v_j (hQ j) (hcg j) (fun n hKv ↦ hτcg j n hKv hj))

end KerkerPreconditionedDyson

/-! ### 2. Perfect-Crystal Brillouin-Zone Adaptive Dyson Solver -/

section CrystalDyson
variable {Ng Nmp m : ℕ} {Nb Nocc Nunocc : Fin Nmp → ℕ}

/-- Brillouin-zone Sternheimer conjugate-gradient tolerance prefactor
`√Ωvol * (ε_next k - ε_occ k n) /`
`(2 * f_k k n * w_k k * ‖K v‖ * ‖F_k⁻¹ Φ_k‖_{2,∞} * Nmp * √(Ng * Nocc k))`
distributing the target matvec error equally across `Nmp` irreducible `k`-points. -/
noncomputable def crystalDysonBoundPrefactor (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    (k : Fin Nmp) (n : Fin (Nocc k)) : ℝ :=
  Real.sqrt Ωvol * (ε_next k - ε_occ k n) /
    (2 * f_k k n * w_k k * ‖K.toEuclideanLin v‖ *
      (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm *
      (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)))

/-- Definitional expansion of `crystalDysonBoundPrefactor`. -/
theorem crystalDysonBoundPrefactor_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K v k n =
      Real.sqrt Ωvol * (ε_next k - ε_occ k n) /
        (2 * f_k k n * w_k k * ‖K.toEuclideanLin v‖ *
          (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm *
          (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ))) := by rfl

/-- At zero cell volume `Ωvol = 0`, `crystalDysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem crystalDysonBoundPrefactor_zero_vol (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalDysonBoundPrefactor 0 W w_k Z_k Φ_k f_k ε_occ ε_next K v k n = 0 := by
  simp [crystalDysonBoundPrefactor_def]

/-- At zero `k`-point weight profile `w_k = 0`, `crystalDysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem crystalDysonBoundPrefactor_zero_weight (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalDysonBoundPrefactor Ωvol W 0 Z_k Φ_k f_k ε_occ ε_next K v k n = 0 := by
  simp [crystalDysonBoundPrefactor_def]

/-- For the zero interaction kernel `K = 0`, `crystalDysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem crystalDysonBoundPrefactor_zero_kernel (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (w_k : Fin Nmp → ℝ)
    (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next 0 v k n = 0 := by
  simp [crystalDysonBoundPrefactor_def]

/-- At the zero input vector `v = 0`, `crystalDysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem crystalDysonBoundPrefactor_zero_vec (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (w_k : Fin Nmp → ℝ)
    (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (ε_next : Fin Nmp → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K 0 k n = 0 := by
  simp [crystalDysonBoundPrefactor_def]

/-- Strict positivity of `crystalDysonBoundPrefactor` at an active `k`-point `0 < w_k k` and
active perturbation `K.toEuclideanLin v ≠ 0`. -/
theorem crystalDysonBoundPrefactor_pos [NeZero Ng] [NeZero Nmp] [∀ k, NeZero (Nocc k)]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {w_k : Fin Nmp → ℝ}
    {Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ}
    {Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ}
    {f_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ} {ε_next : Fin Nmp → ℝ}
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {v : EuclideanSpace ℝ (Fin Ng)}
    {k : Fin Nmp} {n : Fin (Nocc k)} (hw : 0 < w_k k) (hZk : (Z_k k).IsUnitaryCols)
    (hΦk : (Φ_k k).IsUnitaryCols) (hfk : 0 < f_k k n) (hlt : ε_occ k n < ε_next k)
    (hKv : K.toEuclideanLin v ≠ 0) :
    0 < crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K v k n := by
  have hM : 0 < (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm :=
    maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos (Nocc k)) hW hZk hΦk
  have hNmp : 0 < (Nmp : ℝ) := Nat.cast_pos.mpr (NeZero.pos Nmp)
  have hN : 0 < Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos Ng))
      (Nat.cast_pos.mpr (NeZero.pos (Nocc k))))
  have hkv : 0 < ‖K.toEuclideanLin v‖ := norm_pos_iff.mpr hKv
  have hgap : 0 < ε_next k - ε_occ k n := sub_pos.mpr hlt
  have hS : 0 < Real.sqrt Ωvol := Real.sqrt_pos.mpr hΩ
  rw [crystalDysonBoundPrefactor_def]
  positivity

/-- Perfect-crystal Brillouin-zone matvec error budget guarantee: across `Nmp` irreducible
`k`-points with `0 ≤ w_k k`, bounding the Sternheimer CG residuals at active points `w_k k ≠ 0` and
`K.toEuclideanLin v ≠ 0` by `crystalDysonBoundPrefactor ... k n * δ` bounds the inexact crystal
dielectric adjoint evaluation error by `δ`. -/
theorem norm_crystalDielectricAdjoint_sub_inexact_le_of_prefactor [NeZero Ng] [NeZero Nmp]
    [∀ k, NeZero (Nocc k)] {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {w_k : Fin Nmp → ℝ} (hw : ∀ k : Fin Nmp, 0 ≤ w_k k)
    {Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ} (hZ : ∀ k, (Z_k k).IsUnitaryCols)
    {Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ}
    (hΦ : ∀ k, (Φ_k k).IsUnitaryCols)
    {Φ_perp : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nunocc k)) ℂ}
    (hΦ_perp : ∀ k, (Φ_perp k).IsUnitaryCols)
    (hpart : ∀ k, occupiedProj (Φ_k k) + occupiedProj (Φ_perp k) = 1)
    {Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ}
    {ε_unocc : ∀ k : Fin Nmp, Fin (Nunocc k) → ℝ}
    (hH_perp : ∀ k, Hρ_k k * Φ_perp k = Φ_perp k * Matrix.diagonal (fun j ↦ (ε_unocc k j : ℂ)))
    {f_k fDeriv_k ε_occ τcg : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ} (hf : ∀ k n, 0 < f_k k n)
    {ε_next : Fin Nmp → ℝ} (hlt : ∀ k n, ε_occ k n < ε_next k)
    (hle : ∀ k j, ε_next k ≤ ε_unocc k j) {δ : ℝ} (hδ : 0 ≤ δ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    {δφQ_approx : ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k))}
    (hQ_approx : ∀ k n, (unoccupiedProj (Φ_k k)).toEuclideanLin (δφQ_approx k n) = δφQ_approx k n)
    (hres : ∀ k n, w_k k ≠ 0 → K.toEuclideanLin v ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K v n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ_approx k n)‖ ≤
          τcg k n)
    (hτcg : ∀ k n, w_k k ≠ 0 → K.toEuclideanLin v ≠ 0 →
      τcg k n ≤ crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K v k n * δ) :
    ‖(crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ K).toEuclideanLin
          v - inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K
          δφQ_approx v‖ ≤ δ := by
  let τcg_eff : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ := fun k n ↦
    if w_k k = 0 then
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K v n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ_approx k n)‖
    else τcg k n
  have hres_eff : ∀ k n, K.toEuclideanLin v ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K v n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ_approx k n)‖ ≤
          τcg_eff k n := fun k n hKv ↦ by
    dsimp only [τcg_eff]
    split_ifs with hwk
    · exact le_rfl
    · exact hres k n hwk hKv
  have hbase := norm_crystalDielectricAdjoint_sub_inexact_le (Φ_k := Φ_k) (fDeriv_k := fDeriv_k)
    (τcg := τcg_eff) hΩ hW hw hZ hΦ_perp hpart hH_perp (fun k n ↦ (hf k n).le) hlt hle K v
    hQ_approx hres_eff
  by_cases hKv : K.toEuclideanLin v = 0
  · refine hbase.trans ?_
    rw [hKv, norm_zero, mul_zero, zero_mul]
    exact hδ
  · let S := Real.sqrt Ωvol
    let RNg := Real.sqrt (Ng : ℝ)
    let kv := ‖K.toEuclideanLin v‖
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hΩ
    have hRNg_pos : 0 < RNg := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos Ng))
    have hkv_pos : 0 < kv := norm_pos_iff.mpr hKv
    have hNmp_pos : 0 < (Nmp : ℝ) := Nat.cast_pos.mpr (NeZero.pos Nmp)
    have hterm_le (k : Fin Nmp) :
        w_k k * Real.sqrt (Nocc k) *
            (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm *
            Finset.univ.sup' Finset.univ_nonempty
              (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg_eff k n) ≤
          (S / (2 * kv * (Nmp : ℝ) * RNg)) * δ := by
      by_cases hwk : w_k k = 0
      · rw [hwk, zero_mul, zero_mul, zero_mul]
        exact mul_nonneg (by positivity) hδ
      · have hwk_pos : 0 < w_k k := lt_of_le_of_ne (hw k) (Ne.symm hwk)
        let Mk := (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm
        let RNk := Real.sqrt (Nocc k : ℝ)
        have hMk_pos : 0 < Mk :=
          maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos (Nocc k)) hW (hZ k) (hΦ k)
        have hRNk_pos : 0 < RNk := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (Nocc k)))
        have hsup : Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg_eff k n) ≤
            (S / (2 * w_k k * kv * Mk * (Nmp : ℝ) * RNg * RNk)) * δ := by
          refine Finset.sup'_le _ _ fun n _ ↦ ?_
          have hgap : 0 < ε_next k - ε_occ k n := sub_pos.mpr (hlt k n)
          have hfn : 0 < f_k k n := hf k n
          have heff : τcg_eff k n = τcg k n := by simp [τcg_eff, hwk]
          rw [heff]
          calc (f_k k n / (ε_next k - ε_occ k n)) * τcg k n
              ≤ (f_k k n / (ε_next k - ε_occ k n)) *
                  (crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K v k n * δ) :=
                mul_le_mul_of_nonneg_left (hτcg k n hwk hKv) (div_nonneg hfn.le hgap.le)
            _ = (S / (2 * w_k k * kv * Mk * (Nmp : ℝ) * RNg * RNk)) * δ := by
                rw [crystalDysonBoundPrefactor_def, Real.sqrt_mul (Nat.cast_nonneg Ng)]
                change (f_k k n / (ε_next k - ε_occ k n)) *
                    ((S * (ε_next k - ε_occ k n) /
                      (2 * f_k k n * w_k k * kv * Mk * (Nmp : ℝ) * (RNg * RNk))) * δ) =
                  (S / (2 * w_k k * kv * Mk * (Nmp : ℝ) * RNg * RNk)) * δ
                have hfn_ne : f_k k n ≠ 0 := hfn.ne'
                have hgap_ne : ε_next k - ε_occ k n ≠ 0 := hgap.ne'
                have hwk_ne : w_k k ≠ 0 := hwk_pos.ne'
                have hkv_ne : kv ≠ 0 := hkv_pos.ne'
                have hMk_ne : Mk ≠ 0 := hMk_pos.ne'
                have hNmp_ne : (Nmp : ℝ) ≠ 0 := hNmp_pos.ne'
                have hRNg_ne : RNg ≠ 0 := hRNg_pos.ne'
                have hRNk_ne : RNk ≠ 0 := hRNk_pos.ne'
                field_simp
        calc w_k k * RNk * Mk * Finset.univ.sup' Finset.univ_nonempty
                (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg_eff k n)
            ≤ w_k k * RNk * Mk * ((S / (2 * w_k k * kv * Mk * (Nmp : ℝ) * RNg * RNk)) * δ) :=
              mul_le_mul_of_nonneg_left hsup (by positivity)
          _ = (S / (2 * kv * (Nmp : ℝ) * RNg)) * δ := by
              have hwk_ne : w_k k ≠ 0 := hwk_pos.ne'
              have hRNk_ne : RNk ≠ 0 := hRNk_pos.ne'
              have hMk_ne : Mk ≠ 0 := hMk_pos.ne'
              have hkv_ne : kv ≠ 0 := hkv_pos.ne'
              have hNmp_ne : (Nmp : ℝ) ≠ 0 := hNmp_pos.ne'
              have hRNg_ne : RNg ≠ 0 := hRNg_pos.ne'
              field_simp
    refine hbase.trans ?_
    calc 2 * (RNg / S) * kv * ∑ k : Fin Nmp, w_k k * Real.sqrt (Nocc k) *
            (planeWaveInverse Ωvol W (Z_k k) * Φ_k k).maxRowEuclideanNorm *
            Finset.univ.sup' Finset.univ_nonempty
              (fun n ↦ (f_k k n / (ε_next k - ε_occ k n)) * τcg_eff k n)
        ≤ 2 * (RNg / S) * kv * ∑ _ : Fin Nmp, (S / (2 * kv * (Nmp : ℝ) * RNg)) * δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k) (by positivity)
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hS_ne : S ≠ 0 := hS_pos.ne'
          have hRNg_ne : RNg ≠ 0 := hRNg_pos.ne'
          have hkv_ne : kv ≠ 0 := hkv_pos.ne'
          have hNmp_ne : (Nmp : ℝ) ≠ 0 := hNmp_pos.ne'
          field_simp

/-- Adaptive inexact GMRES convergence guarantee for the perfect-crystal Brillouin-zone Dyson
equation `E_crys δρ = δρ₀` across `Nmp` irreducible `k`-points with inner tolerances scaled by
`crystalDysonBoundPrefactor`. -/
theorem norm_crystal_dyson_residual_le_of_inexact_gmres [NeZero Ng] [NeZero Nmp]
    [∀ k, NeZero (Nocc k)] {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {w_k : Fin Nmp → ℝ} (hw : ∀ k : Fin Nmp, 0 ≤ w_k k)
    {Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ} (hZ : ∀ k, (Z_k k).IsUnitaryCols)
    {Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ}
    (hΦ : ∀ k, (Φ_k k).IsUnitaryCols)
    {Φ_perp : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nunocc k)) ℂ}
    (hΦ_perp : ∀ k, (Φ_perp k).IsUnitaryCols)
    (hpart : ∀ k, occupiedProj (Φ_k k) + occupiedProj (Φ_perp k) = 1)
    {Hρ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nb k)) ℂ}
    {ε_unocc : ∀ k : Fin Nmp, Fin (Nunocc k) → ℝ}
    (hH_perp : ∀ k, Hρ_k k * Φ_perp k = Φ_perp k * Matrix.diagonal (fun j ↦ (ε_unocc k j : ℂ)))
    {f_k fDeriv_k ε_occ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ} (hf : ∀ k n, 0 < f_k k n)
    {ε_next : Fin Nmp → ℝ} (hlt : ∀ k n, ε_occ k n < ε_next k)
    (hle : ∀ k j, ε_next k ≤ ε_unocc k j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) (hσ : 0 < H.minSingularValue)
    {δφQ₀ : ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k))}
    {δφQ : Fin m → ∀ k : Fin Nmp, Fin (Nocc k) → EuclideanSpace ℂ (Fin (Nb k))}
    (hres₀ : δρ₀ - inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ
        K δφQ₀ x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j))
    {τ : ℝ} {τcg₀ : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ}
    {τcg : Fin m → ∀ k : Fin Nmp, Fin (Nocc k) → ℝ}
    (hQ₀ : ∀ k n, (unoccupiedProj (Φ_k k)).toEuclideanLin (δφQ₀ k n) = δφQ₀ k n)
    (hcg₀ : ∀ k n, w_k k ≠ 0 → K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K x₀ n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ₀ k n)‖ ≤ τcg₀ k n)
    (hτ₀ : ∀ k n, w_k k ≠ 0 → K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ k n ≤ crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K x₀ k n *
        (τ / 3))
    (hQ : ∀ j k n, (unoccupiedProj (Φ_k k)).toEuclideanLin (δφQ j k n) = δφQ j k n)
    (hcg : ∀ j k n, w_k k ≠ 0 →
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W (Z_k k) (Φ_k k) K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) n -
        (sternheimerMatrix (Φ_k k) (Hρ_k k) (ε_occ k n)).toEuclideanLin (δφQ j k n)‖ ≤
          τcg j k n)
    (hτcg : ∀ j k n, w_k k ≠ 0 →
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j k n ≤ crystalDysonBoundPrefactor Ωvol W w_k Z_k Φ_k f_k ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) k n *
        ((H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ K).linearResidual
        δρ₀ (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg (Matrix.gmresEstResidual H β)]
  let E_crys := crystalDielectricAdjointMatrix Ωvol W w_k Z_k Φ_k Hρ_k f_k fDeriv_k ε_occ K
  let e₀ := inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K δφQ₀ x₀ -
    E_crys.toEuclideanLin x₀
  have hinex : E_crys.IsInexactSquareArnoldi
      (Matrix.of fun r j ↦
        (inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K (δφQ j)
          (WithLp.toLp 2 fun s ↦ V s j.castSucc)).ofLp r -
        (E_crys *ᵥ fun s ↦ V s j.castSucc) r) V H :=
    Matrix.IsInexactSquareArnoldi.of_inexactMatvec hV hH fun j ↦
      congr_arg (WithLp.ofLp (p := 2)) (harnoldi j)
  have hres₀' : (δρ₀ - E_crys.toEuclideanLin x₀) - e₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    dsimp only [e₀]
    rw [← hres₀]
    abel
  have he₀ : ‖e₀‖ ≤ τ / 3 := by
    dsimp only [e₀, E_crys]
    rw [norm_sub_rev]
    exact norm_crystalDielectricAdjoint_sub_inexact_le_of_prefactor hΩ hW hw hZ hΦ hΦ_perp hpart
      hH_perp hf hlt hle (by positivity) K x₀ hQ₀ hcg₀ hτ₀
  refine hinex.norm_linearResidual_le_of_equalSplit hσ hres₀' he₀ (fun j hj ↦ ?_) hend
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun r ↦ V r j.castSucc
  have hcol : (WithLp.toLp 2 fun r ↦
      (inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K (δφQ j)
        v_j).ofLp r - (E_crys *ᵥ fun s ↦ V s j.castSucc) r) =
      inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K (δφQ j) v_j -
        E_crys.toEuclideanLin v_j := rfl
  change ‖WithLp.toLp 2 fun r ↦
      (inexactCrystalDielectricAdjointApply Ωvol W w_k Z_k Φ_k f_k fDeriv_k ε_occ K (δφQ j)
        v_j).ofLp r - (E_crys *ᵥ fun s ↦ V s j.castSucc) r‖ ≤ _
  rw [hcol, norm_sub_rev]
  have hm : 1 ≤ m := Fin.pos (H.minSingularValue_pos_iff.mp hσ).1.some
  have hδj : 0 ≤ (H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
      (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) :=
    mul_nonneg (div_nonneg hσ.le (by positivity)) (div_nonneg hτ (norm_nonneg _))
  exact norm_crystalDielectricAdjoint_sub_inexact_le_of_prefactor hΩ hW hw hZ hΦ hΦ_perp hpart
    hH_perp hf hlt hle hδj K v_j (hQ j) (hcg j) (fun k n hwk hKv ↦ hτcg j k n hwk hKv hj)

end CrystalDyson

/-! ### 3. Joint Plane-Wave, Hartree, Kerker, Fermi–Dirac, and Dyson Verification -/

section JointVerification

private lemma hessenberg_col_props {a : ℝ} (ha : 0 < a) (β : ℝ) :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![a], ![0]]
    H.IsRectUpperHessenberg ∧ H.minSingularValue = a ∧ Matrix.gmresEstResidual H β = 0 := by
  intro H
  have hH : H.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
  have hnorm_eq (y : EuclideanSpace ℝ (Fin 1)) : ‖H.toEuclideanLin y‖ = a * ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha.le (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [H, Matrix.toLpLin_apply, dotProduct, Real.norm_eq_abs, sq_abs, mul_pow]
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single, PiLp.norm_single]
  have hle : H.minSingularValue ≤ a := by
    have hm := H.minSingularValue_mul_norm_le u; rwa [hnorm_eq u, hu, mul_one, mul_one] at hm
  have hge : a ≤ H.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin, Nat.sub_self,
      ← Matrix.l2_opNorm_eq_singularValues_zero]
    have hm := H.l2_opNorm_mulVec u
    have heq : (EuclideanSpace.equiv (Fin 2) ℝ).symm (H *ᵥ u.ofLp) = H.toEuclideanLin u := rfl
    rwa [heq, hnorm_eq u, hu, mul_one, mul_one] at hm
  let rhs : EuclideanSpace ℝ (Fin 2) := β • EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![β / a]
  have hHy : H.toEuclideanLin y = rhs := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i
    · simp [H, y, rhs, Matrix.toLpLin_apply, EuclideanSpace.single, div_mul_cancel₀ _ ha.ne']
    · simp [H, y, rhs, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hls := Matrix.isLeastSquaresSol_fgmresCoeff H β y
  rw [hHy, sub_self, norm_zero] at hls
  have hH_coeff : H.toEuclideanLin (Matrix.fgmresCoeff H β) = rhs :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hls (norm_nonneg _)))
  exact ⟨hH, le_antisymm hle hge, by rw [Matrix.gmresEstResidual_def, hH_coeff, sub_self]⟩

private lemma dftMatrix_two_eq_of :
    Matrix.dftMatrix 2 =
      Matrix.of ![![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹],
        ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)]] := by
  ext i j
  rw [dftMatrix_two_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma map_ofReal_realPartMatrix_dft2_diag (g : Fin 2 → ℝ) :
    (realPartMatrix ((Matrix.dftMatrix 2)ᴴ * Matrix.diagonal (fun i : Fin 2 ↦ (g i : ℂ)) *
        Matrix.dftMatrix 2)).map Complex.ofReal =
      (Matrix.dftMatrix 2)ᴴ * Matrix.diagonal (fun i : Fin 2 ↦ (g i : ℂ)) *
        Matrix.dftMatrix 2 := by
  let W_R := realPartMatrix (Matrix.dftMatrix 2)
  have hW : W_R.map Complex.ofReal = Matrix.dftMatrix 2 := by
    ext i j
    have him : (Matrix.dftMatrix 2 i j).im = 0 := by
      simpa [imagPartMatrix_apply] using congr_fun (congr_fun imagPartMatrix_dftMatrix_two i) j
    exact Complex.ext (by dsimp only [W_R]; rw [Matrix.map_apply, Complex.ofReal_re,
      realPartMatrix_apply]) (by rw [Matrix.map_apply, Complex.ofReal_im, him])
  have hreal : (W_Rᵀ * Matrix.diagonal g * W_R).map Complex.ofReal =
      (Matrix.dftMatrix 2)ᴴ * Matrix.diagonal (fun i : Fin 2 ↦ (g i : ℂ)) *
        Matrix.dftMatrix 2 := by
    rw [← hW]; ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, apply_ite]
  rw [← hreal]; ext i j; simp [realPartMatrix_apply]

/-- Joint intended-domain verification on a 3D orthorhombic cell `A = diag(2, 1, 1)` with
reciprocal lattice `B = diag(π, 2π, 2π)`, `2`-point unitary DFT `Matrix.dftMatrix 2`, plane-wave
zero-padding `Z`, spherical Fourier cutoff grid, Coulomb Hartree kernel `K_real`, Kerker
preconditioner `T_real`, and Fermi–Dirac smearing occupation, witnessing that all hypotheses of
`norm_dyson_residual_le_of_inexact_gmres` and
`norm_preconditioned_dyson_residual_le_of_inexact_gmres` hold simultaneously with active guards and
genuinely inexact inner Sternheimer solves. -/
theorem dyson_kerker_plane_wave_joint_nonvacuous :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin 2 → (Fin 3 → ℤ))
      (Φ Φ_perp : Matrix (Fin 2) (Fin 1) ℂ) (Hρ : Matrix (Fin 2) (Fin 2) ℂ)
      (ε_occ ε_unocc : Fin 1 → ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
      (H H_T : Matrix (Fin 2) (Fin 1) ℝ) (δρ₀ x₀ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      let Ωvol := cellVolume A
      let W := Matrix.dftMatrix 2
      let Z := planeWaveZeroPad (Fin.castLEEmb (le_refl 2))
      let K_real := realPartMatrix (hartreeKernelMatrix W B gridIdx)
      let d := fun i ↦ kerkerFourierMultiplier Real.pi (recipGridVec B (gridIdx i))
      let T_real := realPartMatrix (kerkerPrecond W d)
      let f := fun n ↦ smearingOccupation fermiDirac 1 1 (ε_occ n)
      let fDeriv := fun n ↦ deriv (smearingOccupation fermiDirac 1 1) (ε_occ n)
      let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K_real
      IsReciprocalLatticePair A B ∧ 0 < Ωvol ∧
        (∀ i : Fin 2, gridIdx i ∈ sphericalFourierSet B (Real.pi ^ 2 / 2)) ∧
        K_real.map Complex.ofReal = hartreeKernelMatrix W B gridIdx ∧
        T_real.map Complex.ofReal = kerkerPrecond W d ∧ T_real.PosDef ∧ ‖T_real‖ = 1 ∧
        ‖K_real * T_real‖ ≤ 4 / Real.pi ∧
        Φ.IsUnitaryCols ∧ Φ_perp.IsUnitaryCols ∧ occupiedProj Φ + occupiedProj Φ_perp = 1 ∧
        Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)) ∧
        (∀ n : Fin 1, 0 < f n ∧ ε_occ n < 3) ∧ (∀ j : Fin 1, 3 ≤ ε_unocc j) ∧
        susceptibilityMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ ≠ 0 ∧ E_mat ≠ 1 ∧
        K_real.toEuclideanLin x₀ ≠ 0 ∧
        K_real.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r 0) ≠ 0 ∧
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K_real (fun _ ↦ 0) x₀ ≠
          E_mat.toEuclideanLin x₀ ∧
        0 < H.minSingularValue ∧ 0 < H_T.minSingularValue ∧ 0 < τ ∧
        ‖E_mat.linearResidual δρ₀ (Matrix.fgmresUpdate x₀ V.firstCols H 1)‖ ≤ τ ∧
        ‖(T_real * E_mat).linearResidual (T_real.toEuclideanLin δρ₀)
            (Matrix.fgmresUpdate x₀ V.firstCols H_T (1 / 2))‖ ≤ τ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![2 * Real.pi / 2, 2 * Real.pi / 1, 2 * Real.pi / 1]
  have hAB : IsReciprocalLatticePair A B :=
    isReciprocalLatticePair_diagonal two_ne_zero one_ne_zero one_ne_zero
  have hΩ_eq : cellVolume A = 2 := by
    rw [cellVolume_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hΩ : 0 < cellVolume A := hAB.cellVolume_pos
  let gridIdx : Fin 2 → (Fin 3 → ℤ) := ![0, ![1, 0, 0]]
  have hg1_ne : gridIdx 1 ≠ 0 := fun h ↦ by simpa [gridIdx] using congr_fun h 0
  have hG1_sq : ‖recipGridVec B (gridIdx 1)‖ ^ 2 = Real.pi ^ 2 := by
    rw [recipGridVec_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [B, gridIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hG1_norm : ‖recipGridVec B (gridIdx 1)‖ = Real.pi :=
    (sq_eq_sq₀ (norm_nonneg _) Real.pi_pos.le).mp hG1_sq
  have hsph : ∀ i : Fin 2, gridIdx i ∈ sphericalFourierSet B (Real.pi ^ 2 / 2) := fun i ↦ by
    fin_cases i
    · exact zero_mem_sphericalFourierSet B _
    · change gridIdx 1 ∈ sphericalFourierSet B (Real.pi ^ 2 / 2)
      rw [mem_sphericalFourierSet_iff, hG1_norm, mul_div_cancel₀ _ two_ne_zero,
        Real.sqrt_sq Real.pi_pos.le]
  let W := Matrix.dftMatrix 2
  let Z := planeWaveZeroPad (Fin.castLEEmb (le_refl 2))
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.dftMatrix_mem_unitaryGroup 2
  have hW0 : ∀ j : Fin 2, W 0 j = (Real.sqrt (2 : ℕ) : ℂ)⁻¹ := fun j ↦ by
    simp [W, Matrix.dftMatrix_apply]
  have hZ : Z.IsUnitaryCols := isUnitaryCols_planeWaveZeroPad _
  have hZ_one : Z = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, planeWaveZeroPad_apply]
  have hW_of : W = Matrix.of ![![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹],
      ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)]] := dftMatrix_two_eq_of
  have hW_herm : Wᴴ = W := by
    rw [hW_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
  let K_real := realPartMatrix (hartreeKernelMatrix W B gridIdx)
  have hK_map : K_real.map Complex.ofReal = hartreeKernelMatrix W B gridIdx := by
    dsimp only [K_real, W]
    rw [hartreeKernelMatrix_def, hartreeFourierMatrix_def]
    exact map_ofReal_realPartMatrix_dft2_diag _
  have hd_hartree : hartreeFourierDiag B gridIdx 1 = 4 / Real.pi := by
    rw [hartreeFourierDiag_of_ne_zero B hg1_ne, hG1_sq]
    have hpi := Real.pi_ne_zero; field_simp
  let d : Fin 2 → ℝ := fun i ↦ kerkerFourierMultiplier Real.pi (recipGridVec B (gridIdx i))
  have hd1 : d 1 = 1 / 2 := by
    dsimp only [d]; rw [kerkerFourierMultiplier_def, hG1_sq]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero; field_simp; ring
  have hd_pos : ∀ i : Fin 2, i ≠ 0 → 0 < d i := fun i hi ↦ by
    obtain rfl : i = 1 := Fin.ext (by omega); rw [hd1]; norm_num
  have hd_le : ∀ i : Fin 2, i ≠ 0 → d i ≤ 1 := fun i hi ↦ by
    obtain rfl : i = 1 := Fin.ext (by omega); rw [hd1]; norm_num
  let T_real := realPartMatrix (kerkerPrecond W d)
  obtain ⟨hT_map, hT_pos, -, hT_norm, -⟩ :=
    realPartMatrix_kerkerPrecond_dftMatrix_two_properties (d := d)
      (by rw [hd1]; norm_num) (by rw [hd1]; norm_num)
  have hKT_le : ‖K_real * T_real‖ ≤ 4 / Real.pi := by
    refine (l2_opNorm_realHartree_mul_realKerker_le hW hW0 B Real.pi_ne_zero rfl
      hK_map hT_map).1.trans_eq ?_
    have hpi := Real.pi_ne_zero; field_simp
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_pos : 0 < s2 := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp only [s2]; rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s2, s2], ![-s2, s2]]
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, hs2_sq] <;> norm_num
  let v_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r ↦ V r 0
  have hv_single : V.toEuclideanLin (EuclideanSpace.single 0 1) = v_neg := by
    apply WithLp.ofLp_injective 2; ext r
    fin_cases r <;> simp [V, v_neg, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hv_norm : ‖v_neg‖ = 1 := by
    rw [← hv_single, hV.norm_toEuclideanLin, EuclideanSpace.single, PiLp.norm_single, norm_one]
  let vC : Fin 2 → ℂ := fun r ↦ (v_neg.ofLp r : ℂ)
  have hhalf : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
  have hWvC : W *ᵥ vC = ![0, 1] := by
    rw [hW_of]; ext i; fin_cases i
    · simp [vC, v_neg, V, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Complex.ofReal_inv]
    · simp [vC, v_neg, V, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, hs2_sq, hhalf]
  have hWe1 : Wᴴ *ᵥ ![(0 : ℂ), 1] = vC := by
    rw [hW_herm, hW_of]; ext i; fin_cases i <;>
      simp [vC, v_neg, V, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Complex.ofReal_inv]
  have hKv : K_real.toEuclideanLin v_neg = (4 / Real.pi) • v_neg := by
    apply WithLp.ofLp_injective 2; ext r; apply Complex.ofReal_injective
    have hmap : (((K_real.toEuclideanLin v_neg).ofLp r : ℝ) : ℂ) =
        ((K_real.map Complex.ofReal) *ᵥ vC) r := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vC]
    rw [hmap, hK_map, hartreeKernelMatrix_def, hartreeFourierMatrix_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWvC]
    have hdiag : Matrix.diagonal (fun i ↦ (hartreeFourierDiag B gridIdx i : ℂ)) *ᵥ ![(0 : ℂ), 1] =
        ((4 / Real.pi : ℝ) : ℂ) • ![(0 : ℂ), 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd_hartree]
    rw [hdiag, Matrix.mulVec_smul, hWe1]; simp [vC]
  have hTv : T_real.toEuclideanLin v_neg = (1 / 2 : ℝ) • v_neg := by
    apply WithLp.ofLp_injective 2; ext r; apply Complex.ofReal_injective
    have hmap : (((T_real.toEuclideanLin v_neg).ofLp r : ℝ) : ℂ) =
        ((T_real.map Complex.ofReal) *ᵥ vC) r := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vC]
    rw [hmap, hT_map, kerkerPrecond_dftMatrix_eq_diagonal 2 d, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWvC]
    have hdiag : Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) *ᵥ
        ![(0 : ℂ), 1] = ((1 / 2 : ℝ) : ℂ) • ![(0 : ℂ), 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd1]
    rw [hdiag, Matrix.mulVec_smul, hWe1]
    simp [vC]
  have hKv_norm : ‖K_real.toEuclideanLin v_neg‖ = 4 / Real.pi := by
    rw [hKv, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hKv_ne : K_real.toEuclideanLin v_neg ≠ 0 := by
    rw [← norm_ne_zero_iff, hKv_norm]; positivity
  have hKv_unit : ‖K_real.toEuclideanLin v_neg‖⁻¹ • K_real.toEuclideanLin v_neg = v_neg := by
    rw [hKv_norm, hKv, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let Φ_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(0 : ℂ)], ![1]]
  let Hρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  let ε_occ : Fin 1 → ℝ := ![1]
  let ε_unocc : Fin 1 → ℝ := ![3]
  let f : Fin 1 → ℝ := fun n ↦ smearingOccupation fermiDirac 1 1 (ε_occ n)
  let fDeriv : Fin 1 → ℝ := fun n ↦ deriv (smearingOccupation fermiDirac 1 1) (ε_occ n)
  obtain ⟨hΦ, hΦ_perp, hpart, -, -, hpinv, -, -, -⟩ := sternheimer_fin_two_witness
  have hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)) := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [Hρ, Φ_perp, ε_unocc, Matrix.mul_apply, Fin.sum_univ_two]
  have hf_pos : ∀ n : Fin 1, 0 < f n := fun n ↦ by
    dsimp only [f]; rw [smearingOccupation_def]; exact fermiDirac_pos _
  have hlt : ∀ n : Fin 1, ε_occ n < 3 := fun n ↦ by fin_cases n; norm_num [ε_occ]
  have hle : ∀ j : Fin 1, 3 ≤ ε_unocc j := fun j ↦ by fin_cases j; norm_num [ε_unocc]
  have hgw : gridWeight (cellVolume A) 2 = 1 := by
    rw [hΩ_eq, gridWeight_def]; exact div_self (by positivity)
  have hFinv : planeWaveInverse (cellVolume A) W Z = W := by
    rw [planeWaveInverse_def, hgw, Complex.ofReal_one, inv_one, one_smul, hZ_one, hW_herm,
      Matrix.mul_one]
  have hF : planeWaveForward (cellVolume A) W Z = W := by
    rw [planeWaveForward_def, hgw, Complex.ofReal_one, one_smul, hZ_one, Matrix.conjTranspose_one,
      Matrix.one_mul]
  have hpert : orbitalPertVec (cellVolume A) W Z v_neg.ofLp (fun i ↦ Φ i 0) = ![0, (s2 : ℂ)] := by
    rw [orbitalPertVec_def, hF, hFinv]
    have hprod : (fun r ↦ (v_neg.ofLp r : ℂ)) * (W *ᵥ fun i ↦ Φ i 0) = (s2 : ℂ) • vC := by
      rw [hW_of]; ext r; fin_cases r <;>
        simp [Φ, vC, s2, Matrix.mulVec, dotProduct, ← Complex.ofReal_inv, mul_comm]
    rw [hprod, Matrix.mulVec_smul, hWvC]; ext i; fin_cases i <;> simp
  have hinner0 : orbitalPertInner (cellVolume A) W Z v_neg.ofLp (fun i ↦ Φ i 0) (fun i ↦ Φ i 0) =
      0 := by rw [orbitalPertInner_def, hpert]; simp [Φ, dotProduct, Fin.sum_univ_two]
  have hP0 : occupiedOrbitalResponse (cellVolume A) W Z Φ f fDeriv ε_occ v_neg.ofLp = 0 := by
    ext n i; fin_cases n; rw [occupiedOrbitalResponse_def, Fin.sum_univ_one]; simp [hinner0]
  have hocc0 : occupationShift fDeriv (orbitalEigenvalueShift (cellVolume A) W Z Φ v_neg.ofLp) =
      0 := by
    ext n; fin_cases n
    simp [occupationShift_def, fermiLevelShift_def, orbitalEigenvalueShift_def, hinner0]
  have hinex_v : inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ K_real
      (fun _ ↦ 0) v_neg = v_neg := by
    rw [inexactDielectricAdjointApply_def]; dsimp only
    rw [hKv_unit, hP0, hocc0]
    have hod0 : orbitalDensityVec (cellVolume A) W Z Φ f 0
        (fun _ ↦ (0 : EuclideanSpace ℂ (Fin 2)).ofLp) 0 = 0 := by
      apply WithLp.ofLp_injective 2; ext r; simp [orbitalDensityVec_apply]
    rw [hod0, smul_zero, sub_zero]
  have hrhs : sternheimerRHS (cellVolume A) W Z Φ v_neg.ofLp 0 = ![0, -(s2 : ℂ)] := by
    rw [sternheimerRHS_def, hpert]; ext i; fin_cases i <;>
      simp [Φ, unoccupiedProj_apply, occupiedProj_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  have hres_rhs : rescaledSternheimerRHS (cellVolume A) W Z Φ K_real v_neg 0 =
      WithLp.toLp 2 ![0, -(s2 : ℂ)] := by
    rw [rescaledSternheimerRHS_def, hKv_unit, hrhs]
  have hrhs_pos : 0 < ‖rescaledSternheimerRHS (cellVolume A) W Z Φ K_real v_neg 0‖ := by
    rw [norm_pos_iff, hres_rhs]; intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℂ (Fin 2) ↦ (z.ofLp 1).re) h0
    simp at h1; linarith [hs2_pos]
  let E_mat := dielectricAdjointMatrix (cellVolume A) W Z Φ Hρ f fDeriv ε_occ K_real
  have hinex_ne : inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ K_real
      (fun _ ↦ 0) v_neg ≠ E_mat.toEuclideanLin v_neg := by
    rw [hinex_v, toEuclideanLin_dielectricAdjointMatrix_eq_rescaled, dielectricAdjointRescaled_def,
      hKv_unit, susceptibilityLin_apply, hP0, hocc0]
    intro heq
    have hsub := sub_eq_self.mp heq.symm
    have hsmul := (smul_eq_zero.mp hsub).resolve_left (norm_ne_zero_iff.mpr hKv_ne)
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hsmul
    have hQ0 : (sternheimerMatrix Φ Hρ (ε_occ 0)).pinv *ᵥ
        sternheimerRHS (cellVolume A) W Z Φ v_neg.ofLp 0 = ![0, -((1 / 2 : ℂ) * (s2 : ℂ))] := by
      rw [show ε_occ 0 = 1 from rfl, hpinv, hrhs]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmul0 : (planeWaveInverse (cellVolume A) W Z * Φ) 0 0 = (s2 : ℂ) := by
      rw [hFinv, hW_of]; simp [Φ, s2, Matrix.mul_apply, Fin.sum_univ_two]
    have hvec0 : (planeWaveInverse (cellVolume A) W Z *ᵥ
        ((sternheimerMatrix Φ Hρ (ε_occ 0)).pinv *ᵥ
          sternheimerRHS (cellVolume A) W Z Φ v_neg.ofLp 0)) 0 = -((1 / 4 : ℝ) : ℂ) := by
      rw [hQ0, hFinv, hW_of]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      have hreal : s2 * -((1 / 2 : ℝ) * s2) = -(1 / 4 : ℝ) := by nlinarith [hs2_sq]
      simpa [s2] using congr_arg Complex.ofReal hreal
    simp only [orbitalDensityVec_apply, Fin.sum_univ_one, Pi.zero_apply, zero_add, zero_mul,
      add_zero, hmul0, hvec0, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, WithLp.ofLp_zero] at h0
    have hf0 := hf_pos 0
    nlinarith [hs2_pos]
  have hE_ne : E_mat ≠ 1 := fun h1 ↦ hinex_ne (by rw [hinex_v, h1]; simp)
  have hχ_ne : susceptibilityMatrix (cellVolume A) W Z Φ Hρ f fDeriv ε_occ ≠ 0 := fun h0 ↦
    hE_ne (by dsimp only [E_mat]; rw [dielectricAdjointMatrix_def, h0, Matrix.zero_mul, sub_zero])
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let H_T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![0]]
  obtain ⟨hH, hσH, hestH⟩ := hessenberg_col_props zero_lt_one 1
  obtain ⟨hHT, hσHT, hestHT⟩ := hessenberg_col_props (by positivity : (0 : ℝ) < 1 / 2) (1 / 2)
  let C₀ := dysonBoundPrefactor (cellVolume A) W Z Φ f ε_occ 3 K_real v_neg 0
  have hC₀ : 0 < C₀ := dysonBoundPrefactor_pos hΩ hW hZ hΦ (hf_pos 0) (hlt 0) hKv_ne
  let r_norm := ‖rescaledSternheimerRHS (cellVolume A) W Z Φ K_real v_neg 0‖
  let τ : ℝ := 3 * r_norm / C₀
  have hτ_pos : 0 < τ := div_pos (mul_pos (by positivity) hrhs_pos) hC₀
  have hC_tau : C₀ * (τ / 3) = r_norm := by
    dsimp only [τ]; have hC := hC₀.ne'; field_simp
  let δρ₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • v_neg
  have hres₀_unprec : δρ₀ - inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ
      K_real (fun _ ↦ 0) v_neg = (1 : ℝ) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [hinex_v, hv_single]; dsimp only [δρ₀]; ext r; simp; ring
  have hH0 : WithLp.toLp 2 (fun r ↦ H r 0) = EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext r; fin_cases r <;> simp [H, EuclideanSpace.single]
  have harn_unprec : ∀ j : Fin 1,
      inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ K_real (fun _ ↦ 0)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j) := fun j ↦ by
    fin_cases j
    change inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ K_real (fun _ ↦ 0)
      v_neg = V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r 0)
    rw [hinex_v, hH0, hv_single]
  have hres₀_prec : T_real.toEuclideanLin δρ₀ -
      T_real.toEuclideanLin (inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ
        K_real (fun _ ↦ 0) v_neg) =
        (1 / 2 : ℝ) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    dsimp only [δρ₀]; rw [hinex_v, map_smul, hTv, hv_single]
    ext r; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hHT0 : WithLp.toLp 2 (fun r ↦ H_T r 0) = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext r; fin_cases r <;> simp [H_T, EuclideanSpace.single]
  have harn_prec : ∀ j : Fin 1,
      T_real.toEuclideanLin (inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv ε_occ
        K_real (fun _ ↦ 0) (WithLp.toLp 2 fun r ↦ V r j.castSucc)) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H_T r j) := fun j ↦ by
    fin_cases j
    change T_real.toEuclideanLin (inexactDielectricAdjointApply (cellVolume A) W Z Φ f fDeriv
      ε_occ K_real (fun _ ↦ 0) v_neg) = V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H_T r 0)
    rw [hinex_v, hTv, hHT0, map_smul, hv_single]
  have hunprec := norm_dyson_residual_le_of_inexact_gmres (Φ := Φ) (Φ_perp := Φ_perp) (H := H)
    hΩ hW hZ hΦ hΦ_perp hpart hH_perp hf_pos hlt hle hV hH (by rw [hσH]; exact zero_lt_one)
    hres₀_unprec harn_unprec (τ := τ) (τcg₀ := fun _ ↦ r_norm) (τcg := fun _ _ ↦ r_norm)
    (fun _ ↦ map_zero _) (fun n _ ↦ by fin_cases n; rw [map_zero, sub_zero]; exact le_rfl)
    (fun n _ ↦ by fin_cases n; exact hC_tau.symm.le) (fun _ _ ↦ map_zero _)
    (fun j n _ ↦ by fin_cases j; fin_cases n; rw [map_zero, sub_zero]; exact le_rfl)
    (fun j n _ _ ↦ by
      fin_cases j; fin_cases n
      rw [hσH, Matrix.norm_gmresEstResidual_zero_steps, norm_one]
      have hfac : ((1 : ℝ) / (3 * (1 : ℕ))) * (τ / 1) = τ / 3 := by norm_num; ring
      change r_norm ≤ C₀ * (((1 : ℝ) / (3 * (1 : ℕ))) * (τ / 1))
      rw [hfac, hC_tau])
    (by rw [hestH, norm_zero]; positivity)
  have hprec := norm_preconditioned_dyson_residual_le_of_inexact_gmres (Φ := Φ) (Φ_perp := Φ_perp)
    (H := H_T) hΩ hW hW0 hd_pos hd_le hT_map hZ hΦ hΦ_perp hpart hH_perp hf_pos hlt hle hV hHT
    (by rw [hσHT]; positivity) hres₀_prec harn_prec (τ := τ) (τcg₀ := fun _ ↦ r_norm)
    (τcg := fun _ _ ↦ r_norm) (fun _ ↦ map_zero _)
    (fun n _ ↦ by fin_cases n; rw [map_zero, sub_zero]; exact le_rfl)
    (fun n _ ↦ by fin_cases n; exact hC_tau.symm.le) (fun _ _ ↦ map_zero _)
    (fun j n _ ↦ by fin_cases j; fin_cases n; rw [map_zero, sub_zero]; exact le_rfl)
    (fun j n _ _ ↦ by
      fin_cases j; fin_cases n
      rw [hσHT, Matrix.norm_gmresEstResidual_zero_steps, Real.norm_of_nonneg (by positivity)]
      have hfac : ((1 / 2 : ℝ) / (3 * (1 : ℕ))) * (τ / (1 / 2)) = τ / 3 := by norm_num; ring
      change r_norm ≤ C₀ * (((1 / 2 : ℝ) / (3 * (1 : ℕ))) * (τ / (1 / 2)))
      rw [hfac, hC_tau])
    (by rw [hestHT, norm_zero]; positivity)
  exact ⟨A, B, gridIdx, Φ, Φ_perp, Hρ, ε_occ, ε_unocc, V, H, H_T, δρ₀, v_neg, τ, hAB, hΩ, hsph,
    hK_map, hT_map, hT_pos, hT_norm, hKT_le, hΦ, hΦ_perp, hpart, hH_perp,
    fun n ↦ ⟨hf_pos n, hlt n⟩, hle, hχ_ne, hE_ne, hKv_ne, hKv_ne, hinex_ne,
    by rw [hσH]; exact zero_lt_one, by rw [hσHT]; positivity, hτ_pos, hunprec, hprec⟩

end JointVerification

end Papers.arxiv_2505_02319
