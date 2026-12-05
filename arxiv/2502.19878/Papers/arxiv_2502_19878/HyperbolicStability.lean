module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19878.JacobianAndStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Hyperbolic Necessity, Chetaev Instability, and Critical Flip Counterexample for 1-Cycles

This module completes the mathematical analysis of the `1`-cycle Schur stability criterion
`\label{eq:Schur}` (`ρ(Q'(X)) < 1`) in Section III of Medvedev, Proskurnikov, and Zhusubaliyev
(`arXiv:2502.19878v1`) under standard Lean axioms:

1. **Chetaev quadratic instability for supercritical spectral radius (`1 < ρ(Q'(X))`)**:
   via Sylvester–Stein operator injectivity on complexified matrices and Chetaev quadratic cone
   growth, any fixed point `X` of a Fréchet-differentiable map `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
   whose Jacobian `M` has `1 < spectralRadius ℂ (M.map Complex.ofRealHom)` is Lyapunov unstable
   (`not_isDiscreteLyapunovStable_of_one_lt_spectralRadius`,
   `not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius`).
2. **Hyperbolic 1-cycle and `m`-cycle equivalence**: when `firingMapJacobian A F Φ X` has no
   eigenvalues on the complex unit circle (`∀ μ ∈ spectrum ℂ ..., ‖μ‖ ≠ 1`), local asymptotic
   stability, Lyapunov stability, Schur stability, and `ρ(Q'(X)) < 1` are all equivalent
   (`isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic`,
   `isDiscreteLocallyAsymptoticallyStable_mCycle_iff_of_hyperbolic`).
3. **Smooth C1--C3 counterexample at the critical flip boundary `ρ(Q'(X)) = 1`**:
   on the 3D Wiener compartmental plant `wienerMatrix 1 2 3 1 2` (`0 < a₁ < a₂ < a₃`, `0 < g₁, g₂`),
   smooth `C^∞` modulation functions `F(z) = 100 - (45 / 2) * arctan(z - ȳ₀)` and `Φ(z) = log 2`
   satisfy standing conditions **C1**, **C2**, and **C3**, possess a unique strictly positive
   `1`-cycle `X` whose Jacobian has eigenvalue `-1` and complex spectral radius equal to `1`
   (hence is not Schur-stable), yet `X` is locally asymptotically stable for the nonlinear firing
   map (`exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one`).

## Main declarations

- `not_isDiscreteLyapunovStable_of_one_lt_spectralRadius`: nonlinear Lyapunov instability whenever
  `1 < spectralRadius ℂ (M.map Complex.ofRealHom)`.
- `not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius`: specialization to `1`-cycles
  of `firingMap A F Φ`.
- `isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic`: sharp hyperbolic N&S repair
  of `\label{eq:Schur}` (`IsDiscreteLocallyAsymptoticallyStable ↔ ρ(Q'(X)) < 1`).
- `isDiscreteLocallyAsymptoticallyStable_mCycle_iff_of_hyperbolic`: hyperbolic N&S theorem for
  `m`-cycles.
- `exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one`: smooth **C1--C3** `1`-cycle on a
  3D Wiener compartmental plant that is locally asymptotically stable despite `ρ(Q'(X)) = 1`.

## Source correspondence

- `EMBC25.tex`, Section III (`Dynamics`, lines 229--233, 256--262):
  `\label{eq:Schur}` (`ρ(Q'(X)) < 1`) and `m`-cycle stability criterion.

## Formalization notes

- **Hyperbolicity requirement in `\label{eq:Schur}` (Section III, lines 229--233)**:
  In `arXiv:2502.19878v1`, `ρ(Q'(X)) < 1` is stated unconditionally as necessary and sufficient
  for `1`-cycle orbital stability. The counterexample
  `exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one` constructs a smooth `C^∞`
  modulation pair `(F, Φ)` satisfying standing conditions **C1--C3** on a 3D Wiener compartmental
  plant whose unique positive `1`-cycle `X` has `ρ(Q'(X)) = 1` (multiplier `-1` at a supercritical
  period-doubling boundary) yet is locally asymptotically stable under `firingMap A F Φ`. Under
  hyperbolicity (`∀ μ ∈ spectrum ℂ ..., ‖μ‖ ≠ 1`), necessity and sufficiency hold sharply
  (`isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic`).
-/

public section

open Filter Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Chetaev quadratic instability when `1 < spectralRadius` -/

private lemma le_spectralRadius_of_mem_spectrum {A : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) :
    (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ A := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le μ hμ le_rfl

private lemma exists_mem_spectrum_one_lt_norm {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hρ : 1 < spectralRadius ℂ (M.map Complex.ofRealHom)) :
    ∃ μ₀ ∈ spectrum ℂ (M.map Complex.ofRealHom), 1 < ‖μ₀‖ := by
  by_contra! hle
  have hbound : spectralRadius ℂ (M.map Complex.ofRealHom) ≤ 1 := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    exact_mod_cast hle μ hμ
  exact not_le_of_gt hρ hbound

private lemma mem_roots_charpoly_of_mem_spectrum {A : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) :
    μ ∈ A.charpoly.roots := by
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  by_contra hdet
  have hmul : ((Matrix.scalar (Fin 3)) μ - A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec]
    have hsm : (Matrix.scalar (Fin 3)) μ *ᵥ v = μ • v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hsm, hAv, sub_self]
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

private lemma exists_nonresonant_scale (A : Matrix (Fin 3) (Fin 3) ℂ) {r : ℝ} (hr : 1 < r) :
    ∃ θ ∈ Set.Ioo (1 : ℝ) r,
      ∀ μ₁ ∈ spectrum ℂ A, ∀ μ₂ ∈ spectrum ℂ A, μ₁ * μ₂ ≠ (θ : ℂ) ^ 2 := by
  let S : Finset ℂ := A.charpoly.roots.toFinset
  let T : Finset ℝ := (S ×ˢ S).image (fun p ↦ √‖p.1 * p.2‖)
  have hinf : (Set.Ioo (1 : ℝ) r).Infinite := Set.Ioo_infinite hr
  obtain ⟨θ, hθ_mem, hθ_not⟩ := (hinf.sdiff T.finite_toSet).nonempty
  refine ⟨θ, hθ_mem, fun μ₁ hμ₁ μ₂ hμ₂ hprod ↦ hθ_not ?_⟩
  have h1S : μ₁ ∈ S := Multiset.mem_toFinset.mpr (mem_roots_charpoly_of_mem_spectrum hμ₁)
  have h2S : μ₂ ∈ S := Multiset.mem_toFinset.mpr (mem_roots_charpoly_of_mem_spectrum hμ₂)
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_mem.1
  have hnorm : √‖μ₁ * μ₂‖ = θ := by
    rw [hprod, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le,
      Real.sqrt_sq hθ_pos.le]
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(μ₁, μ₂), Finset.mem_product.mpr ⟨h1S, h2S⟩, hnorm⟩)

private lemma mem_spectrum_of_transpose_mulVec {B : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ}
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (hBv : Bᵀ *ᵥ v = μ • v) :
    μ ∈ spectrum ℂ B := by
  have hdet0 : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Bᵀ).det = 0 := by
    by_contra hne
    have hmul : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Bᵀ) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBv, sub_self]
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hne hmul)
  have hdetB : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B).det = 0 := by
    have htr : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B)ᵀ =
        μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Bᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul]
    rw [← Matrix.det_transpose, htr, hdet0]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  intro hu
  exact hu.ne_zero (by simpa [Algebra.algebraMap_eq_smul_one] using hdetB)

private lemma ker_steinExpand_eq_bot {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hnonres : ∀ μ₁ ∈ spectrum ℂ (B.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (B.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    LinearMap.ker
      ({ toFun := fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ Bᵀ * X * B - X
         map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
         map_smul' := fun c X ↦ by
           simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] } :
        Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) = ⊥ := by
  let Bℂ : Matrix (Fin 3) (Fin 3) ℂ := B.map Complex.ofRealHom
  let Lℂ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun Y ↦ Bℂᵀ * Y * Bℂ - Y
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  let W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := LinearMap.ker Lℂ
  rw [Submodule.eq_bot_iff]
  intro X hX
  by_contra hX_ne
  have hBX : Bᵀ * X * B = X := sub_eq_zero.mp hX
  let Xℂ : Matrix (Fin 3) (Fin 3) ℂ := X.map Complex.ofRealHom
  have hXℂ_ne : Xℂ ≠ 0 := by
    intro h0
    apply hX_ne
    ext i j
    exact Complex.ofReal_eq_zero.mp (congr_fun (congr_fun h0 i) j)
  have hXℂ_mem : Xℂ ∈ W := by
    change Bℂᵀ * Xℂ * Bℂ - Xℂ = 0
    have hmap := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.map Complex.ofRealHom) hBX
    have htr : (Bᵀ).map Complex.ofRealHom = Bℂᵀ := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, htr] at hmap
    exact sub_eq_zero.mpr hmap
  have : Nontrivial W :=
    ⟨⟨0, W.zero_mem⟩, ⟨Xℂ, hXℂ_mem⟩, fun h ↦ hXℂ_ne (Subtype.ext_iff.mp h).symm⟩
  let R : Module.End ℂ W :=
    { toFun := fun y ↦ ⟨y.1 * Bℂ, by
        have hy : Bℂᵀ * y.1 * Bℂ = y.1 := sub_eq_zero.mp y.2
        change Bℂᵀ * (y.1 * Bℂ) * Bℂ - y.1 * Bℂ = 0
        rw [← Matrix.mul_assoc Bℂᵀ y.1 Bℂ, hy, sub_self]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Matrix.add_mul y₁.1 y₂.1 Bℂ)
      map_smul' := fun c y ↦ Subtype.ext (Matrix.smul_mul c y.1 Bℂ) }
  obtain ⟨μ₂, hμ₂⟩ := Module.End.exists_eigenvalue R
  obtain ⟨⟨Y, hY_mem⟩, hY_eig⟩ := hμ₂.exists_hasEigenvector
  have hY_ne : Y ≠ 0 := fun h0 ↦ hY_eig.2 (Subtype.ext h0)
  have hYB : Y * Bℂ = μ₂ • Y := congr_arg Subtype.val hY_eig.apply_eq_smul
  have hBYB : Bℂᵀ * Y * Bℂ = Y := sub_eq_zero.mp hY_mem
  have hμ₂_ne : μ₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hYB
    rw [Matrix.mul_assoc, hYB, Matrix.mul_zero] at hBYB
    exact hY_ne hBYB.symm
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin 3, Y i j ≠ 0 := by
    by_contra! hall
    exact hY_ne (Matrix.ext hall)
  have hrow_ne : (fun j ↦ Y i₀ j) ≠ 0 := fun h ↦ hij (congr_fun h j₀)
  have hrow_eig : Bℂᵀ *ᵥ (fun j ↦ Y i₀ j) = μ₂ • (fun j ↦ Y i₀ j) := by
    ext k
    have hk := congr_fun (congr_fun hYB i₀) k
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hk
  have hμ₂_spec : μ₂ ∈ spectrum ℂ Bℂ := mem_spectrum_of_transpose_mulVec hrow_ne hrow_eig
  have hBTY : Bℂᵀ * Y = μ₂⁻¹ • Y := by
    have h1 : μ₂ • (Bℂᵀ * Y) = Y := by
      rw [← Matrix.mul_smul, ← hYB, ← Matrix.mul_assoc, hBYB]
    have h2 := congr_arg (μ₂⁻¹ • ·) h1
    rwa [inv_smul_smul₀ hμ₂_ne] at h2
  have hcol_ne : (fun i ↦ Y i j₀) ≠ 0 := fun h ↦ hij (congr_fun h i₀)
  have hcol_eig : Bℂᵀ *ᵥ (fun i ↦ Y i j₀) = μ₂⁻¹ • (fun i ↦ Y i j₀) := by
    ext i
    have hi := congr_fun (congr_fun hBTY i) j₀
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
  have hμ₁_spec : μ₂⁻¹ ∈ spectrum ℂ Bℂ := mem_spectrum_of_transpose_mulVec hcol_ne hcol_eig
  exact hnonres μ₂⁻¹ hμ₁_spec μ₂ hμ₂_spec (inv_mul_cancel₀ hμ₂_ne)

private lemma exists_chetaev_matrix {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hρ : 1 < spectralRadius ℂ (M.map Complex.ofRealHom)) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) (u₀ : Fin 3 → ℝ),
      P.IsSymm ∧ 1 < θ ∧ u₀ ≠ 0 ∧ 0 < u₀ ⬝ᵥ (P *ᵥ u₀) ∧
      Mᵀ * P * M = θ ^ 2 • (P + 1) := by
  let Mℂ : Matrix (Fin 3) (Fin 3) ℂ := M.map Complex.ofRealHom
  obtain ⟨μ₀, hμ₀_mem, hμ₀_gt⟩ := exists_mem_spectrum_one_lt_norm hρ
  obtain ⟨θ, ⟨hθ_gt1, hθ_lt⟩, hθ_nonres⟩ := exists_nonresonant_scale Mℂ hμ₀_gt
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt1
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  let B : Matrix (Fin 3) (Fin 3) ℝ := θ⁻¹ • M
  have hB_nonres : ∀ μ₁ ∈ spectrum ℂ (B.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (B.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1 := by
    intro μ₁ hμ₁ μ₂ hμ₂ hprod
    have hscale : ∀ {z : ℂ}, z ∈ spectrum ℂ (B.map Complex.ofRealHom) →
        (θ : ℂ) * z ∈ spectrum ℂ Mℂ := by
      intro z hz
      obtain ⟨v, hv_ne, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, ?_⟩
      have hmap : B.map Complex.ofRealHom = ((θ : ℂ)⁻¹) • Mℂ := by
        ext i j; simp [B, Mℂ]
      rw [hmap, Matrix.smul_mulVec] at hBv
      have hsmul := congr_arg ((θ : ℂ) • ·) hBv
      have hθℂ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_ne
      simpa [smul_smul, mul_inv_cancel₀ hθℂ_ne] using hsmul
    refine hθ_nonres ((θ : ℂ) * μ₁) (hscale hμ₁) ((θ : ℂ) * μ₂) (hscale hμ₂) ?_
    calc ((θ : ℂ) * μ₁) * ((θ : ℂ) * μ₂)
        = (θ : ℂ) ^ 2 * (μ₁ * μ₂) := by ring
      _ = (θ : ℂ) ^ 2 := by rw [hprod, mul_one]
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun X ↦ Bᵀ * X * B - X
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp (ker_steinExpand_eq_bot hB_nonres)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨P₀, hP₀⟩ := hsurj 1
  have hP₀_eq : Bᵀ * P₀ * B - P₀ = 1 := hP₀
  let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (P₀ + P₀ᵀ)
  have hPsymm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  have hBPB : Bᵀ * P * B - P = 1 := by
    have htr := congr_arg Matrix.transpose hP₀_eq
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, ← Matrix.mul_assoc] at htr
    have hsum : Bᵀ * (P₀ + P₀ᵀ) * B - (P₀ + P₀ᵀ) = 1 + 1 := by
      calc Bᵀ * (P₀ + P₀ᵀ) * B - (P₀ + P₀ᵀ)
          = (Bᵀ * P₀ * B - P₀) + (Bᵀ * P₀ᵀ * B - P₀ᵀ) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = 1 + 1 := by rw [hP₀_eq, htr]
    calc Bᵀ * P * B - P
        = (1 / 2 : ℝ) • (Bᵀ * (P₀ + P₀ᵀ) * B - (P₀ + P₀ᵀ)) := by
            dsimp only [P]
            rw [Matrix.mul_smul Bᵀ (1 / 2 : ℝ) (P₀ + P₀ᵀ), Matrix.smul_mul (1 / 2 : ℝ) _ B,
              smul_sub]
      _ = (1 / 2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + 1) := by rw [hsum]
      _ = 1 := by ext i j; simp; ring
  have hMPM : Mᵀ * P * M = θ ^ 2 • (P + 1) := by
    have hB_eq : Bᵀ * P * B = P + 1 := (sub_eq_iff_eq_add.mp hBPB).trans (add_comm 1 P)
    have hB_expand : Bᵀ * P * B = (θ⁻¹ ^ 2) • (Mᵀ * P * M) := by
      dsimp only [B]
      rw [Matrix.transpose_smul, Matrix.smul_mul θ⁻¹ Mᵀ P,
        Matrix.mul_smul (θ⁻¹ • (Mᵀ * P)) θ⁻¹ M, Matrix.smul_mul θ⁻¹ (Mᵀ * P) M, smul_smul, sq]
    rw [hB_expand] at hB_eq
    have hmul := congr_arg ((θ ^ 2) • ·) hB_eq
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hθ_ne, one_pow, one_smul] at hmul
    exact hmul
  -- Extract real vector `u₀` with `0 < u₀ ⬝ᵥ (P *ᵥ u₀)` from the complex eigenvector for `μ₀`:
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ₀_mem
  let x : Fin 3 → ℝ := fun i ↦ (v i).re
  let y : Fin 3 → ℝ := fun i ↦ (v i).im
  have hxy_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hni : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
      by_contra! hle
      have hre : (v i₀).re = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      have him : (v i₀).im = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      exact hi₀ (Complex.ext hre him)
    have hsum_x : (v i₀).re ^ 2 ≤ x ⬝ᵥ x := by
      simpa [dotProduct, sq, x] using
        Finset.single_le_sum (f := fun i ↦ (v i).re * (v i).re)
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀)
    have hsum_y : (v i₀).im ^ 2 ≤ y ⬝ᵥ y := by
      simpa [dotProduct, sq, y] using
        Finset.single_le_sum (f := fun i ↦ (v i).im * (v i).im)
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hMx : M *ᵥ x = fun i ↦ (μ₀ * v i).re := by
    ext i
    have hi := congr_arg Complex.re (congr_fun hMv i)
    simpa [Mℂ, Matrix.mulVec, dotProduct, x] using hi
  have hMy : M *ᵥ y = fun i ↦ (μ₀ * v i).im := by
    ext i
    have hi := congr_arg Complex.im (congr_fun hMv i)
    simpa [Mℂ, Matrix.mulVec, dotProduct, y] using hi
  have hquad_sum :
      (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) + (M *ᵥ y) ⬝ᵥ (P *ᵥ (M *ᵥ y)) =
        ‖μ₀‖ ^ 2 * (x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y)) := by
    rw [hMx, hMy]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, x, y,
      Complex.mul_re, Complex.mul_im, Complex.norm_def, Complex.normSq_apply]
    have hsymm01 : P 1 0 = P 0 1 := hPsymm.apply 0 1
    have hsymm02 : P 2 0 = P 0 2 := hPsymm.apply 0 2
    have hsymm12 : P 2 1 = P 1 2 := hPsymm.apply 1 2
    rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)),
      hsymm01, hsymm02, hsymm12]
    ring
  have hquad_id : ∀ z : Fin 3 → ℝ,
      (M *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z)) = θ ^ 2 * (z ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ z) := by
    intro z
    calc (M *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z))
        = (z ᵥ* Mᵀ) ⬝ᵥ (P *ᵥ (M *ᵥ z)) := by rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ (Mᵀ *ᵥ (P *ᵥ (M *ᵥ z))) := by rw [← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ ((Mᵀ * P * M) *ᵥ z) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ ((θ ^ 2 • (P + 1)) *ᵥ z) := by rw [hMPM]
      _ = θ ^ 2 * (z ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ z) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, Matrix.one_mulVec,
              dotProduct_add, smul_eq_mul]
  have hineq : (‖μ₀‖ ^ 2 - θ ^ 2) * (x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y)) =
      θ ^ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    linarith [hquad_sum, hquad_id x, hquad_id y]
  have hdiff_pos : 0 < ‖μ₀‖ ^ 2 - θ ^ 2 := by nlinarith [hθ_pos, hθ_lt]
  have hsum_pos : 0 < x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
    have hprod_pos : 0 < (‖μ₀‖ ^ 2 - θ ^ 2) * (x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y)) := by
      rw [hineq]; positivity
    exact pos_of_mul_pos_right hprod_pos hdiff_pos.le
  by_cases hx_pos : 0 < x ⬝ᵥ (P *ᵥ x)
  · refine ⟨P, θ, x, hPsymm, hθ_gt1, ?_, hx_pos, hMPM⟩
    intro hx0; rw [hx0, Matrix.mulVec_zero, dotProduct_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  · have hy_pos : 0 < y ⬝ᵥ (P *ᵥ y) := by linarith
    refine ⟨P, θ, y, hPsymm, hθ_gt1, ?_, hy_pos, hMPM⟩
    intro hy0; rw [hy0, Matrix.mulVec_zero, dotProduct_zero] at hy_pos; exact lt_irrefl 0 hy_pos

private lemma dotProduct_norm_bound (P : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ (∑ i : Fin 3, ∑ j : Fin 3, |P i j|) * ‖u‖ * ‖v‖ := by
  have hu : ∀ i, |u i| ≤ ‖u‖ := fun i ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
  have hv : ∀ j, |v j| ≤ ‖v‖ := fun j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  calc |u ⬝ᵥ (P *ᵥ v)|
      = |∑ i : Fin 3, u i * ∑ j : Fin 3, P i j * v j| := rfl
    _ ≤ ∑ i : Fin 3, |u i * ∑ j : Fin 3, P i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |u i| * |∑ j : Fin 3, P i j * v j| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin 3, ‖u‖ * ∑ j : Fin 3, |P i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (hu i) ?_ (abs_nonneg _) (norm_nonneg u)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
    _ = (∑ i : Fin 3, ∑ j : Fin 3, |P i j|) * ‖u‖ * ‖v‖ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma norm_sq_le_dotProduct_self (z : Fin 3 → ℝ) :
    ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have hle : ‖z‖ ≤ √(z ⬝ᵥ z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa [dotProduct, sq] using
      Finset.single_le_sum (f := fun j : Fin 3 ↦ z j * z j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  calc ‖z‖ ^ 2 ≤ (√(z ⬝ᵥ z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hle 2
    _ = z ⬝ᵥ z := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- **Nonlinear Chetaev instability for supercritical spectral radius**: if `f X = X`, `f` has
Fréchet derivative `M` at `X`, and `1 < spectralRadius ℂ (M.map Complex.ofRealHom)`, then `X` is
not discrete-time Lyapunov stable (`¬ Dynamics.IsDiscreteLyapunovStable f X`). -/
theorem not_isDiscreteLyapunovStable_of_one_lt_spectralRadius
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {X : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hfix : f X = X)
    (hfderiv : HasFDerivAt f (Matrix.mulVecLin M).toContinuousLinearMap X)
    (hρ : 1 < spectralRadius ℂ (M.map Complex.ofRealHom)) :
    ¬ Dynamics.IsDiscreteLyapunovStable f X := by
  obtain ⟨P, θ, u₀, hPsymm, hθ_gt1, hu₀_ne, hu₀_pos, hMPM⟩ := exists_chetaev_matrix hρ
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ f (X + z) - X
  have hg_fderiv : HasFDerivAt g (Matrix.mulVecLin M).toContinuousLinearMap 0 := by
    have hadd : HasFDerivAt (fun z : Fin 3 → ℝ ↦ X + z)
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 :=
      (hasFDerivAt_id (0 : Fin 3 → ℝ)).const_add X
    have hfX : HasFDerivAt f (Matrix.mulVecLin M).toContinuousLinearMap (X + (0 : Fin 3 → ℝ)) := by
      simpa [add_zero] using hfderiv
    have hcomp : HasFDerivAt (fun z : Fin 3 → ℝ ↦ f (X + z))
        (Matrix.mulVecLin M).toContinuousLinearMap 0 := by
      simpa using hfX.comp 0 hadd
    exact hcomp.sub_const X
  let C_P : ℝ := max 1 (∑ i : Fin 3, ∑ j : Fin 3, |P i j|)
  let C_PM : ℝ := max 1 (∑ i : Fin 3, ∑ j : Fin 3, |(Mᵀ * P) i j|)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCPM_pos : 0 < C_PM := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt1
  let η : ℝ := min 1 (θ ^ 2 / (4 * C_PM + 2 * C_P))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hlittle := hg_fderiv.isLittleO.bound hη_pos
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := hlittle
  have hquad_M : ∀ z : Fin 3 → ℝ,
      (M *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z)) = θ ^ 2 * (z ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ z) := fun z ↦ by
    calc (M *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z))
        = (z ᵥ* Mᵀ) ⬝ᵥ (P *ᵥ (M *ᵥ z)) := by rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ (Mᵀ *ᵥ (P *ᵥ (M *ᵥ z))) := by rw [← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ ((Mᵀ * P * M) *ᵥ z) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ ((θ ^ 2 • (P + 1)) *ᵥ z) := by rw [hMPM]
      _ = θ ^ 2 * (z ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ z) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, Matrix.one_mulVec,
              dotProduct_add, smul_eq_mul]
  -- One-step Chetaev quadratic expansion in `{z | ‖z‖ < ε₀}`:
  have hstep : ∀ z : Fin 3 → ℝ, ‖z‖ < ε₀ → 0 < z ⬝ᵥ (P *ᵥ z) →
      θ ^ 2 * (z ⬝ᵥ (P *ᵥ z)) ≤ g z ⬝ᵥ (P *ᵥ g z) := by
    intro z hz hVz_pos
    let e : Fin 3 → ℝ := g z - M *ᵥ z
    have he_norm : ‖e‖ ≤ η * ‖z‖ := by
      have hb := hε₀_ball (y := z) (by simpa [dist_zero_right] using hz)
      simpa [e, g, hfix] using hb
    have hgz : g z = M *ᵥ z + e := (add_sub_cancel (M *ᵥ z) (g z)).symm
    have hexpand : g z ⬝ᵥ (P *ᵥ g z) =
        (M *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z)) + 2 * (z ⬝ᵥ ((Mᵀ * P) *ᵥ e)) + e ⬝ᵥ (P *ᵥ e) := by
      have hsymm_term : e ⬝ᵥ (P *ᵥ (M *ᵥ z)) = (M *ᵥ z) ⬝ᵥ (P *ᵥ e) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq, dotProduct_comm]
      have hMT : (M *ᵥ z) ⬝ᵥ (P *ᵥ e) = z ⬝ᵥ ((Mᵀ * P) *ᵥ e) := by
        rw [← Matrix.vecMul_transpose M z, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [hgz, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hsymm_term, hMT]
      ring
    have hcross : |z ⬝ᵥ ((Mᵀ * P) *ᵥ e)| ≤ C_PM * η * ‖z‖ ^ 2 := by
      calc |z ⬝ᵥ ((Mᵀ * P) *ᵥ e)|
          ≤ (∑ i, ∑ j, |(Mᵀ * P) i j|) * ‖z‖ * ‖e‖ := dotProduct_norm_bound (Mᵀ * P) z e
        _ ≤ C_PM * ‖z‖ * (η * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
              he_norm (norm_nonneg e) (by positivity)
        _ = C_PM * η * ‖z‖ ^ 2 := by ring
    have hquad_e : |e ⬝ᵥ (P *ᵥ e)| ≤ C_P * η * ‖z‖ ^ 2 := by
      have hη_le1 : η ≤ 1 := min_le_left _ _
      calc |e ⬝ᵥ (P *ᵥ e)|
          ≤ (∑ i, ∑ j, |P i j|) * ‖e‖ * ‖e‖ := dotProduct_norm_bound P e e
        _ ≤ C_P * (η * ‖z‖) * (η * ‖z‖) :=
            mul_le_mul (mul_le_mul (le_max_right _ _) he_norm (norm_nonneg e) hCP_pos.le)
              he_norm (norm_nonneg e) (by positivity)
        _ = C_P * η * (η * ‖z‖ ^ 2) := by ring
        _ ≤ C_P * η * (1 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hη_le1 (sq_nonneg ‖z‖)) (by positivity)
        _ = C_P * η * ‖z‖ ^ 2 := by ring
    have hη_bound : (2 * C_PM + C_P) * η ≤ θ ^ 2 := by
      have hle : η ≤ θ ^ 2 / (4 * C_PM + 2 * C_P) := min_le_right _ _
      have hden_pos : 0 < 4 * C_PM + 2 * C_P := by positivity
      have hmul := (le_div_iff₀ hden_pos).mp hle
      linarith [mul_nonneg hCPM_pos.le hη_pos.le, mul_nonneg hCP_pos.le hη_pos.le]
    have hrem : -(θ ^ 2 * (z ⬝ᵥ z)) ≤ 2 * (z ⬝ᵥ ((Mᵀ * P) *ᵥ e)) + e ⬝ᵥ (P *ᵥ e) := by
      have h1 := neg_abs_le (z ⬝ᵥ ((Mᵀ * P) *ᵥ e))
      have h2 := neg_abs_le (e ⬝ᵥ (P *ᵥ e))
      have hz2 := norm_sq_le_dotProduct_self z
      have hprod : (2 * C_PM + C_P) * η * ‖z‖ ^ 2 ≤ θ ^ 2 * (z ⬝ᵥ z) :=
        (mul_le_mul_of_nonneg_right hη_bound (sq_nonneg ‖z‖)).trans
          (mul_le_mul_of_nonneg_left hz2 (sq_nonneg θ))
      linarith
    rw [hexpand, hquad_M]
    linarith
  -- Assume `f` were Lyapunov stable at `X` and derive a contradiction on `X + δ • u₀`:
  intro hstab
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm] at hstab
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hstab ε₀ hε₀_pos
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let s : ℝ := (δ₀ / 2) / ‖u₀‖
  have hs_pos : 0 < s := div_pos (half_pos hδ₀_pos) hu₀_norm_pos
  let z₀ : Fin 3 → ℝ := s • u₀
  have hz₀_lt : ‖(X + z₀) - X‖ < δ₀ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le,
      div_mul_cancel₀ _ hu₀_norm_pos.ne']
    linarith
  have horbit_bound : ∀ n : ℕ, ‖g^[n] z₀‖ < ε₀ := by
    have hconj : ∀ n : ℕ, g^[n] z₀ = f^[n] (X + z₀) - X := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [g]
    intro n
    rw [hconj n]
    exact hδ₀ (X + z₀) hz₀_lt n
  have hVz₀_pos : 0 < z₀ ⬝ᵥ (P *ᵥ z₀) := by
    have hsq : z₀ ⬝ᵥ (P *ᵥ z₀) = s ^ 2 * (u₀ ⬝ᵥ (P *ᵥ u₀)) := by
      simp [z₀, Matrix.mulVec_smul, smul_dotProduct, sq, mul_assoc]
    rw [hsq]; positivity
  have hpow_le : ∀ n : ℕ, (θ ^ 2) ^ n * (z₀ ⬝ᵥ (P *ᵥ z₀)) ≤ (g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos_n : 0 < (g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀)) :=
        lt_of_lt_of_le (by positivity) ih
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      calc (θ ^ 2) * ((θ ^ 2) ^ n * (z₀ ⬝ᵥ (P *ᵥ z₀)))
          ≤ θ ^ 2 * ((g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀))) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg θ)
        _ ≤ (g (g^[n] z₀)) ⬝ᵥ (P *ᵥ (g (g^[n] z₀))) :=
            hstep (g^[n] z₀) (horbit_bound n) hpos_n
  have hupper : ∀ n : ℕ, (g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀)) ≤ C_P * ε₀ ^ 2 := fun n ↦ by
    have hn := (horbit_bound n).le
    calc (g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀))
        ≤ |(g^[n] z₀) ⬝ᵥ (P *ᵥ (g^[n] z₀))| := le_abs_self _
      _ ≤ (∑ i, ∑ j, |P i j|) * ‖g^[n] z₀‖ * ‖g^[n] z₀‖ :=
          dotProduct_norm_bound P (g^[n] z₀) (g^[n] z₀)
      _ ≤ C_P * ε₀ * ε₀ :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hn (norm_nonneg _) hCP_pos.le)
            hn (norm_nonneg _) (by positivity)
      _ = C_P * ε₀ ^ 2 := by ring
  have hθ2_gt1 : 1 < θ ^ 2 := by nlinarith [hθ_gt1]
  have hunbdd : Tendsto (fun n : ℕ ↦ (θ ^ 2) ^ n * (z₀ ⬝ᵥ (P *ᵥ z₀))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ2_gt1).atTop_mul_const hVz₀_pos
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hunbdd (C_P * ε₀ ^ 2 + 1)).exists
  linarith [hpow_le N, hupper N]

/-- **Supercritical spectral-radius instability for `1`-cycles of `firingMap`**: if `X` is a
fixed point of `firingMap A F Φ` with `F` and `Φ` differentiable at `linearOutput X` and
`1 < spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom)`, then `X` is not
Lyapunov stable (and hence not locally asymptotically stable). -/
theorem not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hfix : firingMap A F Φ X = X)
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X))
    (hρ : 1 < spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (firingMap A F Φ) X :=
  not_isDiscreteLyapunovStable_of_one_lt_spectralRadius hfix
    (hasFDerivAt_firingMap_of_differentiableAt hF hΦ) hρ

/-- **Hyperbolic necessary and sufficient Schur criterion for `1`-cycles** (sharp repair of
`\label{eq:Schur}`): when `firingMapJacobian A F Φ X` has no eigenvalues on the complex unit circle
(`∀ μ ∈ spectrum ℂ ..., ‖μ‖ ≠ 1`), local asymptotic stability of `X`, Lyapunov stability of `X`,
Schur stability of `firingMapJacobian A F Φ X`, and `ρ(Q'(X)) < 1` are all equivalent. -/
theorem isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hfix : firingMap A F Φ X = X)
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X))
    (hhyp : ∀ μ ∈ spectrum ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom), ‖μ‖ ≠ 1) :
    (Dynamics.IsDiscreteLocallyAsymptoticallyStable (firingMap A F Φ) X ↔
        spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1) ∧
      (Dynamics.IsDiscreteLyapunovStable (firingMap A F Φ) X ↔
        spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1) := by
  have hlyap_imp : Dynamics.IsDiscreteLyapunovStable (firingMap A F Φ) X →
      spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1 := by
    intro hlyap
    by_contra hnot_lt
    have hnot_schur : ¬ (firingMapJacobian A F Φ X).IsSchurStable :=
      fun hs ↦ hnot_lt (Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hs)
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hnot_schur
    push Not at hnot_schur
    obtain ⟨μ, hμ_mem, hμ_ge⟩ := hnot_schur
    have hμ_gt : 1 < ‖μ‖ := lt_of_le_of_ne hμ_ge (hhyp μ hμ_mem).symm
    have hρ_gt : 1 < spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) :=
      lt_of_lt_of_le (by exact_mod_cast hμ_gt) (le_spectralRadius_of_mem_spectrum hμ_mem)
    exact not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius hfix hF hΦ hρ_gt hlyap
  refine ⟨⟨fun hlas ↦ hlyap_imp hlas.isDiscreteLyapunovStable,
      isDiscreteLocallyAsymptoticallyStable_firingMap hfix hF hΦ⟩,
    ⟨hlyap_imp, fun hρ ↦
      (isDiscreteLocallyAsymptoticallyStable_firingMap hfix hF hΦ hρ).isDiscreteLyapunovStable⟩⟩

/-- **Hyperbolic necessary and sufficient Schur criterion for `m`-cycles**: when `mCycleJacobian`
has no eigenvalues on the complex unit circle, local asymptotic stability of `X` under
`(firingMap A F Φ)^[m]` is equivalent to
`spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) < 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_mCycle_iff_of_hyperbolic
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {m : ℕ} {X : Fin 3 → ℝ}
    (hcyc : IsMCycle A F Φ m X)
    (hdiff : ∀ k < m,
      DifferentiableAt ℝ F (linearOutput ((firingMap A F Φ)^[k] X)) ∧
        DifferentiableAt ℝ Φ (linearOutput ((firingMap A F Φ)^[k] X)))
    (hhyp : ∀ μ ∈ spectrum ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom), ‖μ‖ ≠ 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable ((firingMap A F Φ)^[m]) X ↔
      spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) < 1 := by
  refine ⟨fun hlas ↦ ?_, isDiscreteLocallyAsymptoticallyStable_mCycle hcyc hdiff⟩
  by_contra hnot_lt
  have hnot_schur : ¬ (mCycleJacobian A F Φ m X).IsSchurStable :=
    fun hs ↦ hnot_lt (Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hs)
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hnot_schur
  push Not at hnot_schur
  obtain ⟨μ, hμ_mem, hμ_ge⟩ := hnot_schur
  have hμ_gt : 1 < ‖μ‖ := lt_of_le_of_ne hμ_ge (hhyp μ hμ_mem).symm
  have hρ_gt : 1 < spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) :=
    lt_of_lt_of_le (by exact_mod_cast hμ_gt) (le_spectralRadius_of_mem_spectrum hμ_mem)
  exact not_isDiscreteLyapunovStable_of_one_lt_spectralRadius (isMCycle_iff.mp hcyc).2
    (hasFDerivAt_iterate_firingMap m hdiff) hρ_gt hlas.isDiscreteLyapunovStable

/-! ### 2. Genuine-carrier smooth C1--C3 counterexample at `ρ(Q'(X)) = 1` -/

private def critPlant : Matrix (Fin 3) (Fin 3) ℝ :=
  wienerMatrix 1 2 3 1 2

private noncomputable def critCycle : Fin 3 → ℝ :=
  oneCyclePoint critPlant (Real.log 2) 100

private noncomputable def critF : ℝ → ℝ :=
  fun z ↦ 100 - (45 / 2 : ℝ) * Real.arctan (z - linearOutput critCycle)

private noncomputable def critPhi : ℝ → ℝ :=
  fun _ ↦ Real.log 2

private noncomputable def critLinMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 / 2 : ℝ), 0, -45 / 4;
     1 / 4, 1 / 4, -45 / 8;
     1 / 8, 1 / 4, -43 / 16]

private lemma critExp_eq :
    NormedSpace.exp (Real.log 2 • critPlant) =
      !![(1 / 2 : ℝ), 0, 0;
         1 / 4, 1 / 4, 0;
         1 / 8, 1 / 4, 1 / 8] := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have he1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log h2]; norm_num
  have he2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    have h : -(2 * Real.log 2) = (2 : ℕ) * (-Real.log 2) := by push_cast; ring
    rw [h, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h2]; norm_num
  have he3 : Real.exp (-(3 * Real.log 2)) = 1 / 8 := by
    have h : -(3 * Real.log 2) = (3 : ℕ) * (-Real.log 2) := by push_cast; ring
    rw [h, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h2]; norm_num
  rw [critPlant, exp_smul_wienerMatrix_eq 1 2 3 1 2 (by norm_num) (by norm_num) (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [he1, he2, he3] <;> norm_num

private lemma critJ_eq :
    jacobianJ critPlant (Real.log 2) = ![(1 / 2 : ℝ), 1 / 4, 1 / 8] := by
  rw [jacobianJ_def, critExp_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma critCycle_fixedPt :
    firingMap critPlant critF critPhi critCycle = critCycle := by
  have hT_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp [critPlant]
  refine (firingMap_eq_self_iff_oneCyclePoint 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by simpa [critPhi] using hT_pos)).mpr ?_
  simp [critCycle, critPlant, critPhi, critF]

private lemma critJacobian_eq :
    firingMapJacobian critPlant critF critPhi critCycle = critLinMatrix := by
  have hdF : HasDerivAt critF (-45 / 2 : ℝ) (linearOutput critCycle) := by
    have hsub : HasDerivAt (fun z : ℝ ↦ z - linearOutput critCycle)
        1 (linearOutput critCycle) := by
      simpa using (hasDerivAt_id (linearOutput critCycle)).sub_const (linearOutput critCycle)
    have harc : HasDerivAt (fun z : ℝ ↦ Real.arctan (z - linearOutput critCycle)) 1
        (linearOutput critCycle) :=
      (hsub.arctan.congr_deriv (by simp))
    exact ((harc.const_mul (45 / 2 : ℝ)).const_sub 100).congr_deriv (by ring)
  have hdΦ : HasDerivAt critPhi 0 (linearOutput critCycle) :=
    hasDerivAt_const (linearOutput critCycle) (Real.log 2)
  rw [firingMapJacobian_of_fixedPt critCycle_fixedPt, hdF.deriv, hdΦ.deriv]
  have hΦ0 : critPhi (linearOutput critCycle) = Real.log 2 := rfl
  rw [hΦ0, critExp_eq, critJ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [critLinMatrix, Matrix.add_apply, Matrix.mul_apply, outputMatrix_apply] <;> norm_num

private lemma critLinMatrix_spectralRadius_eq_one :
    spectralRadius ℂ (critLinMatrix.map Complex.ofRealHom) = 1 := by
  let Mℂ : Matrix (Fin 3) (Fin 3) ℂ := critLinMatrix.map Complex.ofRealHom
  -- `-1` is an eigenvalue with eigenvector `v = ![15/2, 3, 1]`:
  have hneg1_mem : (-1 : ℂ) ∈ spectrum ℂ Mℂ := by
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨![(15 / 2 : ℂ), 3, 1], ?_, ?_⟩
    · intro h0
      have h2 := congr_fun h0 2
      norm_num at h2
    · ext i
      fin_cases i <;>
        simp [Mℂ, critLinMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hge1 : (1 : ENNReal) ≤ spectralRadius ℂ Mℂ := by
    simpa using le_spectralRadius_of_mem_spectrum hneg1_mem
  have hle1 : spectralRadius ℂ Mℂ ≤ 1 := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hroot : Polynomial.eval μ Mℂ.charpoly = 0 :=
      Polynomial.IsRoot.def.mp
        ((Polynomial.mem_roots Mℂ.charpoly_monic.ne_zero).mp
          (mem_roots_charpoly_of_mem_spectrum hμ))
    have hpoly : Polynomial.eval μ Mℂ.charpoly =
        (1 / 64 : ℂ) * (μ + 1) * (64 * μ ^ 2 + 60 * μ - 1) := by
      rw [Matrix.eval_charpoly, Matrix.det_fin_three]
      simp [Mℂ, critLinMatrix, Matrix.scalar_apply]
      ring
    rw [hpoly] at hroot
    rcases mul_eq_zero.mp hroot with h1 | hquad
    · rcases mul_eq_zero.mp h1 with h64 | hμ1
      · norm_num at h64
      · have hμ_eq : μ = -1 := eq_neg_iff_add_eq_zero.mpr hμ1
        rw [hμ_eq]; simp
    · -- If `‖μ‖ > 1`, reverse triangle inequality contradicts `64 μ^2 + 60 μ = 1`:
      suffices hnorm_le : ‖μ‖ ≤ 1 by exact_mod_cast hnorm_le
      by_contra! hgt
      have hsq : 64 * μ ^ 2 + 60 * μ = 1 := sub_eq_zero.mp hquad
      have h1 : ‖64 * μ ^ 2‖ - ‖-(60 * μ)‖ ≤ ‖64 * μ ^ 2 - (-(60 * μ))‖ :=
        norm_sub_norm_le (64 * μ ^ 2) (-(60 * μ))
      rw [sub_neg_eq_add, hsq, norm_neg] at h1
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, norm_one] at h1
      nlinarith [hgt]
  exact le_antisymm hle1 hge1

private noncomputable def arctanRem (s : ℝ) : ℝ :=
  (45 / 2 : ℝ) * (s - Real.arctan s)

private lemma arctanRem_bounds_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs_hi : s ≤ 1 / 2) :
    5 * s ^ 3 ≤ arctanRem s ∧ arctanRem s ≤ (15 / 2 : ℝ) * s ^ 3 := by
  have hd_rem : ∀ t : ℝ, HasDerivAt arctanRem ((45 / 2 : ℝ) * t ^ 2 / (1 + t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    refine (h1.const_mul (45 / 2 : ℝ)).congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hlo : 5 * s ^ 3 ≤ arctanRem s := by
    let g₁ : ℝ → ℝ := fun t ↦ arctanRem t - 5 * t ^ 3
    have hg₁_d : ∀ t : ℝ, HasDerivAt g₁
        ((45 / 2 : ℝ) * t ^ 2 / (1 + t ^ 2) - 15 * t ^ 2) t := fun t ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 3) (5 * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (5 : ℝ)
      exact (hd_rem t).sub (hp.congr_deriv (by ring))
    have hmono : MonotoneOn g₁ (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t _ ↦ (hg₁_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₁_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg₁_d t).deriv, sub_nonneg, le_div_iff₀ (by positivity)]
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg t]
    have h0 : g₁ 0 ≤ g₁ s := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs_hi⟩ hs0
    simpa [g₁, arctanRem] using h0
  have hhi : arctanRem s ≤ (15 / 2 : ℝ) * s ^ 3 := by
    let g₂ : ℝ → ℝ := fun t ↦ (15 / 2 : ℝ) * t ^ 3 - arctanRem t
    have hg₂_d : ∀ t : ℝ, HasDerivAt g₂
        ((45 / 2 : ℝ) * t ^ 2 - (45 / 2 : ℝ) * t ^ 2 / (1 + t ^ 2)) t := fun t ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ (15 / 2 : ℝ) * x ^ 3) ((45 / 2 : ℝ) * t ^ 2) t := by
        exact ((hasDerivAt_pow 3 t).const_mul (15 / 2 : ℝ)).congr_deriv (by ring)
      exact hp.sub (hd_rem t)
    have hmono : MonotoneOn g₂ (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t _ ↦ (hg₂_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₂_d t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
      rw [(hg₂_d t).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have h0 : g₂ 0 ≤ g₂ s := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs_hi⟩ hs0
    simpa [g₂, arctanRem] using h0
  exact ⟨hlo, hhi⟩

private lemma arctanRem_odd (s : ℝ) : arctanRem (-s) = -arctanRem s := by
  simp [arctanRem, Real.arctan_neg]; ring

private lemma arctanRem_mul_bounds {s : ℝ} (hs : |s| ≤ 1 / 2) :
    5 * s ^ 4 ≤ s * arctanRem s ∧ |arctanRem s| ≤ (15 / 2 : ℝ) * |s| ^ 3 := by
  rcases le_total 0 s with hs0 | hs0
  · have hsh : s ≤ 1 / 2 := (le_abs_self s).trans hs
    obtain ⟨hlo, hhi⟩ := arctanRem_bounds_nonneg hs0 hsh
    have hnn : 0 ≤ arctanRem s := (by positivity : (0 : ℝ) ≤ 5 * s ^ 3).trans hlo
    rw [abs_of_nonneg hnn, abs_of_nonneg hs0]
    exact ⟨by nlinarith, hhi⟩
  · have hns0 : 0 ≤ -s := neg_nonneg.mpr hs0
    have hnsh : -s ≤ 1 / 2 := (neg_le_abs s).trans hs
    obtain ⟨hlo, hhi⟩ := arctanRem_bounds_nonneg hns0 hnsh
    have hnn : 0 ≤ arctanRem (-s) := (by positivity : (0 : ℝ) ≤ 5 * (-s) ^ 3).trans hlo
    have hmul : s * arctanRem s = (-s) * arctanRem (-s) := by rw [arctanRem_odd]; ring
    have habs : |arctanRem s| = arctanRem (-s) := by
      have h : arctanRem s = -arctanRem (-s) := by rw [arctanRem_odd, neg_neg]
      rw [h, abs_neg, abs_of_nonneg hnn]
    rw [hmul, habs, abs_of_nonpos hs0]
    exact ⟨by nlinarith, hhi⟩

private lemma arctanRem_diff_bound {a b : ℝ} :
    |arctanRem (a + b) - arctanRem a| ≤ (45 / 2 : ℝ) * (|a| + |b|) ^ 2 * |b| := by
  let K : ℝ := (45 / 2 : ℝ) * (|a| + |b|) ^ 2
  have hd_rem : ∀ t : ℝ, HasDerivAt arctanRem ((45 / 2 : ℝ) * t ^ 2 / (1 + t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    refine (h1.const_mul (45 / 2 : ℝ)).congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  let I : Set ℝ := Set.uIcc a (a + b)
  have hconv : Convex ℝ I := convex_uIcc a (a + b)
  have hbound : ∀ t ∈ I, ‖deriv arctanRem t‖ ≤ K := by
    intro t ht
    rw [(hd_rem t).deriv, Real.norm_of_nonneg (by positivity)]
    have hle1 : (45 / 2 : ℝ) * t ^ 2 / (1 + t ^ 2) ≤ (45 / 2 : ℝ) * t ^ 2 :=
      div_le_self (by positivity) (by nlinarith [sq_nonneg t])
    have habs_t : |t| ≤ |a| + |b| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, neg_abs_le a, neg_abs_le b, abs_nonneg b],
          by linarith only [h1, h2, le_abs_self a, le_abs_self b, abs_nonneg b]⟩
    have ht2 : t ^ 2 ≤ (|a| + |b|) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs_t 2
    exact hle1.trans (mul_le_mul_of_nonneg_left ht2 (by norm_num))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd_rem t).differentiableAt) hbound hconv
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simpa [Real.norm_eq_abs, add_sub_cancel_left, K] using hmvt

private noncomputable def critLyap (z : Fin 3 → ℝ) : ℝ :=
  let α := -2 * z 0 - 8 * z 1 + 40 * z 2
  let u₀ := z 0 - (15 / 2 : ℝ) * α
  let u₁ := z 1 - 3 * α
  α ^ 2 + (|u₀| + 24 * |u₁|) ^ 2

private lemma critStep_eq (z : Fin 3 → ℝ) :
    firingMap critPlant critF critPhi (critCycle + z) - critCycle =
      critLinMatrix *ᵥ z + arctanRem (z 2) • ![(1 / 2 : ℝ), 1 / 4, 1 / 8] := by
  have hF_shift : critF (linearOutput (critCycle + z)) =
      critF (linearOutput critCycle) - (45 / 2 : ℝ) * z 2 + arctanRem (z 2) := by
    simp [critF, arctanRem, linearOutput_apply]; ring
  calc firingMap critPlant critF critPhi (critCycle + z) - critCycle
      = firingMap critPlant critF critPhi (critCycle + z) -
          firingMap critPlant critF critPhi critCycle := by rw [critCycle_fixedPt]
    _ = NormedSpace.exp (Real.log 2 • critPlant) *ᵥ
          (z + (-((45 / 2 : ℝ) * z 2) + arctanRem (z 2)) • inputVec) := by
          simp only [firingMap_def, critPhi, hF_shift]
          rw [← Matrix.mulVec_sub]
          congr 1; ext i; simp [Pi.add_apply, Pi.sub_apply]; ring
    _ = critLinMatrix *ᵥ z + arctanRem (z 2) • ![(1 / 2 : ℝ), 1 / 4, 1 / 8] := by
          rw [critExp_eq]
          ext i
          fin_cases i <;>
            simp [critLinMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma critLyap_bounds (z : Fin 3 → ℝ) :
    (1 / 100 : ℝ) * ‖z‖ ^ 2 ≤ critLyap z ∧ critLyap z ≤ 17000000 * ‖z‖ ^ 2 := by
  dsimp only [critLyap]
  set α := -2 * z 0 - 8 * z 1 + 40 * z 2 with hα
  set u₀ := z 0 - (15 / 2 : ℝ) * α with hu₀
  set u₁ := z 1 - 3 * α with hu₁
  set q := |u₀| + 24 * |u₁| with hq
  have hz0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
  have hz1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
  have hz2 : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2
  have hα_abs : |α| ≤ 50 * ‖z‖ := by
    rw [hα]; exact abs_le.mpr ⟨by linarith [abs_le.mp hz0, abs_le.mp hz1, abs_le.mp hz2],
      by linarith [abs_le.mp hz0, abs_le.mp hz1, abs_le.mp hz2]⟩
  have hq_abs : q ≤ 4000 * ‖z‖ := by
    have hu0_abs : |u₀| ≤ 376 * ‖z‖ := by
      rw [hu₀]; exact abs_le.mpr ⟨by linarith [abs_le.mp hz0, abs_le.mp hα_abs],
        by linarith [abs_le.mp hz0, abs_le.mp hα_abs]⟩
    have hu1_abs : |u₁| ≤ 151 * ‖z‖ := by
      rw [hu₁]; exact abs_le.mpr ⟨by linarith [abs_le.mp hz1, abs_le.mp hα_abs],
        by linarith [abs_le.mp hz1, abs_le.mp hα_abs]⟩
    linarith only [hq, hu0_abs, hu1_abs]
  have hq_nn : 0 ≤ q := by positivity
  have hup : α ^ 2 + q ^ 2 ≤ 17000000 * ‖z‖ ^ 2 := by
    have h1 : α ^ 2 ≤ (50 * ‖z‖) ^ 2 := by
      rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg α) hα_abs 2
    have h2 : q ^ 2 ≤ (4000 * ‖z‖) ^ 2 := pow_le_pow_left₀ hq_nn hq_abs 2
    have hid : (50 * ‖z‖) ^ 2 + (4000 * ‖z‖) ^ 2 = 16002500 * ‖z‖ ^ 2 := by ring
    linarith only [h1, h2, hid, sq_nonneg ‖z‖]
  -- Lower bound via `‖z‖ ≤ 8 |α| + q`:
  have hnorm_le : ‖z‖ ≤ 8 * |α| + q := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |z 0| ≤ 8 * |α| + q
      have hz0_eq : z 0 = u₀ + (15 / 2 : ℝ) * α := by rw [hu₀]; ring
      have htri : |z 0| ≤ |u₀| + (15 / 2 : ℝ) * |α| := by
        rw [hz0_eq]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2)])
      rw [hq]; linarith only [htri, abs_nonneg α, abs_nonneg u₁]
    · change |z 1| ≤ 8 * |α| + q
      have hz1_eq : z 1 = u₁ + 3 * α := by rw [hu₁]; ring
      have htri : |z 1| ≤ |u₁| + 3 * |α| := by
        rw [hz1_eq]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      rw [hq]; linarith only [htri, abs_nonneg α, abs_nonneg u₀, abs_nonneg u₁]
    · change |z 2| ≤ 8 * |α| + q
      have hz2_eq : z 2 = α + ((1 / 20 : ℝ) * u₀ + (1 / 5 : ℝ) * u₁) := by
        rw [hu₀, hu₁, hα]; ring
      have htri : |z 2| ≤ |α| + ((1 / 20 : ℝ) * |u₀| + (1 / 5 : ℝ) * |u₁|) := by
        rw [hz2_eq]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)])
      rw [hq]; linarith only [htri, abs_nonneg α, abs_nonneg u₀, abs_nonneg u₁]
  have hlo : (1 / 100 : ℝ) * ‖z‖ ^ 2 ≤ α ^ 2 + q ^ 2 := by
    have hsq : ‖z‖ ^ 2 ≤ (8 * |α| + q) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm_le 2
    have hcs : (8 * |α| + q) ^ 2 ≤ 100 * (α ^ 2 + q ^ 2) := by
      have h := sq_nonneg (|α| - 8 * q)
      have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
      nlinarith only [h, ha2, sq_nonneg q]
    linarith only [hsq, hcs]
  exact ⟨hlo, hup⟩

private lemma abs_lin_comb3 {c₁ c₂ c₃ x₁ x₂ x₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    |-c₁ * x₁ - c₂ * x₂ - c₃ * x₃| ≤ c₁ * |x₁| + c₂ * |x₂| + c₃ * |x₃| := by
  have heq : -c₁ * x₁ - c₂ * x₂ - c₃ * x₃ = -(c₁ * x₁ + (c₂ * x₂ + c₃ * x₃)) := by ring
  rw [heq, abs_neg]
  have h1 : |c₁ * x₁| = c₁ * |x₁| := by rw [abs_mul, abs_of_nonneg hc₁]
  have h2 : |c₂ * x₂| = c₂ * |x₂| := by rw [abs_mul, abs_of_nonneg hc₂]
  have h3 : |c₃ * x₃| = c₃ * |x₃| := by rw [abs_mul, abs_of_nonneg hc₃]
  linarith [abs_add_le (c₁ * x₁) (c₂ * x₂ + c₃ * x₃), abs_add_le (c₂ * x₂) (c₃ * x₃)]

private lemma critLyap_algebraic_step {α u₀ u₁ u₂ q r r₀ Δr α' u₀' u₁' q' : ℝ}
    (hq : q = |u₀| + 24 * |u₁|)
    (hu₂ : u₂ = (1 / 20 : ℝ) * u₀ + (1 / 5 : ℝ) * u₁)
    (hΔr : Δr = r - r₀)
    (hα' : α' = -α + 2 * r)
    (hu₀' : u₀' = -(1 / 16 : ℝ) * u₀ - (9 / 4 : ℝ) * u₁ - (29 / 2 : ℝ) * r)
    (hu₁' : u₁' = -(1 / 32 : ℝ) * u₀ - (7 / 8 : ℝ) * u₁ - (23 / 4 : ℝ) * r)
    (hq' : q' = |u₀'| + 24 * |u₁'|)
    (hV : α ^ 2 + q ^ 2 ≤ 1 / 10000000000)
    (hr₀_mul : 5 * α ^ 4 ≤ α * r₀)
    (hr₀_abs : |r₀| ≤ (15 / 2 : ℝ) * |α| ^ 3)
    (hr_abs : |r| ≤ (15 / 2 : ℝ) * |α + u₂| ^ 3)
    (hΔ_bound : |Δr| ≤ (45 / 2 : ℝ) * (|α| + |u₂|) ^ 2 * |u₂|) :
    α' ^ 2 + q' ^ 2 ≤ (α ^ 2 + q ^ 2) - 9 * α ^ 4 - (1 / 256 : ℝ) * q ^ 2 := by
  have hq_nn : 0 ≤ q := by rw [hq]; positivity
  have hq'_nn : 0 ≤ q' := by rw [hq']; positivity
  have hα2 : α ^ 2 ≤ 1 / 10000000000 := by linarith only [hV, sq_nonneg q]
  have hq2 : q ^ 2 ≤ 1 / 10000000000 := by linarith only [hV, sq_nonneg α]
  have hα_abs : |α| ≤ 1 / 100000 := by
    have ha2 : |α| ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hα2]
    by_contra! hgt
    exact not_lt_of_ge ha2 (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num))
  have hq_le : q ≤ 1 / 100000 := by
    have hq2' : q ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by linarith only [hq2]
    by_contra! hgt
    exact not_lt_of_ge hq2' (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num))
  have hu₂_abs : |u₂| ≤ (1 / 20 : ℝ) * q := by
    have htri : |u₂| ≤ (1 / 20 : ℝ) * |u₀| + (1 / 5 : ℝ) * |u₁| := by
      rw [hu₂]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)])
    rw [hq]; linarith only [htri, abs_nonneg u₁]
  have hq'_le : q' ≤ (31 / 32 : ℝ) * q + 153 * |r| := by
    have h0 : |u₀'| ≤ (1 / 16 : ℝ) * |u₀| + (9 / 4 : ℝ) * |u₁| + (29 / 2 : ℝ) * |r| := by
      rw [hu₀']; exact abs_lin_comb3 (by norm_num) (by norm_num) (by norm_num)
    have h1 : |u₁'| ≤ (1 / 32 : ℝ) * |u₀| + (7 / 8 : ℝ) * |u₁| + (23 / 4 : ℝ) * |r| := by
      rw [hu₁']; exact abs_lin_comb3 (by norm_num) (by norm_num) (by norm_num)
    linarith only [h0, h1, hq, hq', abs_nonneg u₀, abs_nonneg r]
  have hr_bound : 153 * |r| ≤ 5000 * |α| ^ 3 + 200 * q ^ 3 := by
    have hz2_le : |α + u₂| ≤ |α| + (1 / 20 : ℝ) * q :=
      (abs_add_le α u₂).trans (by linarith only [hu₂_abs])
    have hcube : |α + u₂| ^ 3 ≤ (|α| + (1 / 20 : ℝ) * q) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hz2_le 3
    have hexp : (|α| + (1 / 20 : ℝ) * q) ^ 3 ≤ 4 * |α| ^ 3 + 4 * ((1 / 20 : ℝ) * q) ^ 3 := by
      have hid : (|α| + (1 / 20 : ℝ) * q) ^ 3 +
          3 * (|α| + (1 / 20 : ℝ) * q) * (|α| - (1 / 20 : ℝ) * q) ^ 2 =
          4 * |α| ^ 3 + 4 * ((1 / 20 : ℝ) * q) ^ 3 := by ring
      have hrem : 0 ≤ 3 * (|α| + (1 / 20 : ℝ) * q) * (|α| - (1 / 20 : ℝ) * q) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg α) (by positivity)))
          (sq_nonneg _)
      linarith only [hid, hrem]
    have h1 : |r| ≤ (15 / 2 : ℝ) * (4 * |α| ^ 3 + 4 * ((1 / 20 : ℝ) * q) ^ 3) :=
      hr_abs.trans ((mul_le_mul_of_nonneg_left hcube (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hexp (by norm_num)))
    have hpow_eq : ((1 / 20 : ℝ) * q) ^ 3 = (1 / 8000 : ℝ) * q ^ 3 := by ring
    rw [hpow_eq] at h1
    linarith only [h1, pow_nonneg (abs_nonneg α) 3, pow_nonneg hq_nn 3]
  have hq'2_le : q' ^ 2 ≤ (31 / 32 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * α ^ 4 + (1 / 128 : ℝ) * q ^ 2 := by
    have hsq1 : q' ^ 2 ≤ ((31 / 32 : ℝ) * q + 153 * |r|) ^ 2 :=
      pow_le_pow_left₀ hq'_nn hq'_le 2
    have hsq2 : ((31 / 32 : ℝ) * q + 153 * |r|) ^ 2 ≤
        (31 / 32 : ℝ) * q ^ 2 + 32 * (153 * |r|) ^ 2 := by
      have hs1 : 0 ≤ 31 * (153 * |r| - (1 / 32 : ℝ) * q) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have hid : ((31 / 32 : ℝ) * q + 153 * |r|) ^ 2 +
          31 * (153 * |r| - (1 / 32 : ℝ) * q) ^ 2 =
          (31 / 32 : ℝ) * q ^ 2 + 32 * (153 * |r|) ^ 2 := by ring
      linarith only [hs1, hid]
    have hr2 : (153 * |r|) ^ 2 ≤ 2 * (5000 * |α| ^ 3) ^ 2 + 2 * (200 * q ^ 3) ^ 2 := by
      have h1 : (153 * |r|) ^ 2 ≤ (5000 * |α| ^ 3 + 200 * q ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_bound 2
      have h2 : 0 ≤ (5000 * |α| ^ 3 - 200 * q ^ 3) ^ 2 := sq_nonneg _
      have hid : (5000 * |α| ^ 3 + 200 * q ^ 3) ^ 2 + (5000 * |α| ^ 3 - 200 * q ^ 3) ^ 2 =
          2 * (5000 * |α| ^ 3) ^ 2 + 2 * (200 * q ^ 3) ^ 2 := by ring
      linarith only [h1, h2, hid]
    have ha6 : (|α| ^ 3) ^ 2 = α ^ 4 * α ^ 2 := by
      have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
      calc (|α| ^ 3) ^ 2 = (|α| ^ 2) ^ 3 := by ring
        _ = (α ^ 2) ^ 3 := by rw [ha2]
        _ = α ^ 4 * α ^ 2 := by ring
    have ha6_le : 64 * (5000 * |α| ^ 3) ^ 2 ≤ (1 / 2 : ℝ) * α ^ 4 := by
      have hrew : 64 * (5000 * |α| ^ 3) ^ 2 = (1600000000 * α ^ 4) * α ^ 2 := by
        rw [mul_pow, ha6]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hα2
        (show (0 : ℝ) ≤ 1600000000 * α ^ 4 by positivity)
      linarith only [hmul, show (0 : ℝ) ≤ α ^ 4 by positivity]
    have hq6_le : 64 * (200 * q ^ 3) ^ 2 ≤ (1 / 128 : ℝ) * q ^ 2 := by
      have hq4 : q ^ 4 ≤ 1 / 10000000000 := by
        have hq2_le1 : q ^ 2 ≤ 1 := by linarith only [hq2]
        have hmul := mul_le_mul_of_nonneg_left hq2_le1 (sq_nonneg q)
        have hq4_eq : q ^ 4 = q ^ 2 * q ^ 2 := by ring
        linarith only [hq4_eq, hmul, hq2]
      have hrew : 64 * (200 * q ^ 3) ^ 2 = (2560000 * q ^ 2) * q ^ 4 := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hq4
        (show (0 : ℝ) ≤ 2560000 * q ^ 2 by positivity)
      linarith only [hmul, sq_nonneg q]
    linarith only [hsq1, hsq2, hr2, ha6_le, hq6_le]
  have hΔr_abs : |Δr| ≤ 3 * (α ^ 2 + q ^ 2) * q := by
    have h1 : (|α| + |u₂|) ^ 2 ≤ 2 * α ^ 2 + 2 * q ^ 2 := by
      have hu2_sq : |u₂| ^ 2 ≤ q ^ 2 := by
        have hp := pow_le_pow_left₀ (abs_nonneg u₂) hu₂_abs 2
        have hp_eq : ((1 / 20 : ℝ) * q) ^ 2 = (1 / 400 : ℝ) * q ^ 2 := by ring
        linarith only [hp, hp_eq, sq_nonneg q]
      have ha_sq : |α| ^ 2 = α ^ 2 := sq_abs α
      have h0 : 0 ≤ (|α| - |u₂|) ^ 2 := sq_nonneg _
      have hid : (|α| + |u₂|) ^ 2 + (|α| - |u₂|) ^ 2 = 2 * |α| ^ 2 + 2 * |u₂| ^ 2 := by ring
      linarith only [hu2_sq, ha_sq, h0, hid]
    have hprod : (45 / 2 : ℝ) * (|α| + |u₂|) ^ 2 * |u₂| ≤
        (45 / 2 : ℝ) * (2 * α ^ 2 + 2 * q ^ 2) * ((1 / 20 : ℝ) * q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hu₂_abs
        (abs_nonneg u₂) (by positivity)
    have hprod_eq : (45 / 2 : ℝ) * (2 * α ^ 2 + 2 * q ^ 2) * ((1 / 20 : ℝ) * q) =
        (9 / 4 : ℝ) * ((α ^ 2 + q ^ 2) * q) := by ring
    have hnn : 0 ≤ (α ^ 2 + q ^ 2) * q := by positivity
    linarith only [hΔ_bound.trans hprod, hprod_eq, hnn]
  have hα'2_le : α' ^ 2 ≤ α ^ 2 - (19 / 2 : ℝ) * α ^ 4 + (3 / 256 : ℝ) * q ^ 2 := by
    have hsplit : α' = (-α + 2 * r₀) + 2 * Δr := by rw [hα', hΔr]; ring
    have hbase : (-α + 2 * r₀) ^ 2 ≤ α ^ 2 - 19 * α ^ 4 := by
      have hr0_sq : r₀ ^ 2 ≤ 64 * (α ^ 4 * α ^ 2) := by
        have h1 : |r₀| ^ 2 ≤ ((15 / 2 : ℝ) * |α| ^ 3) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg r₀) hr₀_abs 2
        have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
        have hr2 : |r₀| ^ 2 = r₀ ^ 2 := sq_abs r₀
        have ha6 : ((15 / 2 : ℝ) * |α| ^ 3) ^ 2 = (225 / 4 : ℝ) * (α ^ 4 * α ^ 2) := by
          calc ((15 / 2 : ℝ) * |α| ^ 3) ^ 2 = (225 / 4 : ℝ) * (|α| ^ 2) ^ 3 := by ring
            _ = (225 / 4 : ℝ) * (α ^ 2) ^ 3 := by rw [ha2]
            _ = (225 / 4 : ℝ) * (α ^ 4 * α ^ 2) := by ring
        rw [hr2, ha6] at h1
        have hnn : 0 ≤ α ^ 4 * α ^ 2 := by positivity
        linarith only [h1, hnn]
      have ha6_small : 256 * (α ^ 4 * α ^ 2) ≤ α ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left hα2 (show (0 : ℝ) ≤ 256 * α ^ 4 by positivity)
        linarith only [hmul, show (0 : ℝ) ≤ α ^ 4 by positivity]
      have hid : (-α + 2 * r₀) ^ 2 = α ^ 2 - 4 * (α * r₀) + 4 * r₀ ^ 2 := by ring
      linarith only [hid, hr₀_mul, hr0_sq, ha6_small]
    have hlin_abs : |-α + 2 * r₀| ≤ 2 * |α| := by
      have h1 : |-α + 2 * r₀| ≤ |α| + 2 * |r₀| :=
        (abs_add_le (-α) (2 * r₀)).trans_eq
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      have h2 : 2 * |r₀| ≤ |α| := by
        have ha2 : |α| ^ 2 ≤ 1 / 10000000000 := by rwa [sq_abs]
        have hmul := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ 15 * |α| by positivity)
        have hrew : (15 * |α|) * |α| ^ 2 = 2 * ((15 / 2 : ℝ) * |α| ^ 3) := by ring
        linarith only [hr₀_abs, hmul, hrew, abs_nonneg α]
      linarith only [h1, h2]
    have hexp : α' ^ 2 ≤ (-α + 2 * r₀) ^ 2 + 4 * |-α + 2 * r₀| * |Δr| + 4 * |Δr| ^ 2 := by
      rw [hsplit]
      have h1 := le_abs_self ((-α + 2 * r₀) * Δr)
      rw [abs_mul] at h1
      have h2 : Δr ^ 2 = |Δr| ^ 2 := (sq_abs Δr).symm
      have hid : ((-α + 2 * r₀) + 2 * Δr) ^ 2 =
          (-α + 2 * r₀) ^ 2 + 4 * ((-α + 2 * r₀) * Δr) + 4 * Δr ^ 2 := by ring
      linarith only [h1, h2, hid]
    have hcross : 4 * |-α + 2 * r₀| * |Δr| ≤ (19 / 2 : ℝ) * α ^ 4 + (2 / 256 : ℝ) * q ^ 2 := by
      have h1 : 4 * |-α + 2 * r₀| * |Δr| ≤ 4 * (2 * |α|) * (3 * (α ^ 2 + q ^ 2) * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlin_abs (by norm_num)) hΔr_abs
          (abs_nonneg Δr) (by positivity)
      have ha3q : 24 * |α| * α ^ 2 * q ≤ 9 * α ^ 4 + 16 * (α ^ 2 * q ^ 2) := by
        have hsq := sq_nonneg (3 * α ^ 2 - 4 * |α| * q)
        have ha2 : |α| ^ 2 = α ^ 2 := sq_abs α
        have hrew : (3 * α ^ 2 - 4 * |α| * q) ^ 2 =
            9 * α ^ 4 - 24 * |α| * α ^ 2 * q + 16 * |α| ^ 2 * q ^ 2 := by ring
        rw [ha2] at hrew
        linarith only [hsq, hrew]
      have ha2q2 : 16 * (α ^ 2 * q ^ 2) ≤ (1 / 256 : ℝ) * q ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hα2 (sq_nonneg q)
        linarith only [hmul, sq_nonneg q]
      have haq3 : 24 * |α| * q ^ 3 ≤ (1 / 256 : ℝ) * q ^ 2 := by
        have hprod : |α| * q ≤ (1 / 100000 : ℝ) * (1 / 100000) :=
          mul_le_mul hα_abs hq_le hq_nn (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg q)
        have hrew : (|α| * q) * q ^ 2 = |α| * q ^ 3 := by ring
        linarith only [hmul, hrew, sq_nonneg q]
      have hexp2 : 4 * (2 * |α|) * (3 * (α ^ 2 + q ^ 2) * q) =
          24 * |α| * α ^ 2 * q + 24 * |α| * q ^ 3 := by ring
      linarith only [h1, ha3q, ha2q2, haq3, hexp2, show (0 : ℝ) ≤ α ^ 4 by positivity]
    have hΔr2 : 4 * |Δr| ^ 2 ≤ (1 / 256 : ℝ) * q ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hV hq_nn
      have hΔ1 : |Δr| ≤ (1 / 32 : ℝ) * q := by linarith only [hΔr_abs, hmul, hq_nn]
      have hsq := pow_le_pow_left₀ (abs_nonneg Δr) hΔ1 2
      have hrew : ((1 / 32 : ℝ) * q) ^ 2 = (1 / 1024 : ℝ) * q ^ 2 := by ring
      rw [hrew] at hsq
      linarith only [hsq, sq_nonneg q]
    linarith only [hbase, hexp, hcross, hΔr2]
  linarith only [hq'2_le, hα'2_le, sq_nonneg q]

private lemma critLyap_step {z : Fin 3 → ℝ} (hV : critLyap z ≤ 1 / 10000000000) :
    let z' := firingMap critPlant critF critPhi (critCycle + z) - critCycle
    let α := -2 * z 0 - 8 * z 1 + 40 * z 2
    let q := |z 0 - (15 / 2 : ℝ) * α| + 24 * |z 1 - 3 * α|
    critLyap z' ≤ critLyap z - 9 * α ^ 4 - (1 / 256 : ℝ) * q ^ 2 := by
  intro z' α q
  let u₀ : ℝ := z 0 - (15 / 2 : ℝ) * α
  let u₁ : ℝ := z 1 - 3 * α
  let u₂ : ℝ := (1 / 20 : ℝ) * u₀ + (1 / 5 : ℝ) * u₁
  have hz2_eq : z 2 = α + u₂ := by dsimp [u₂, u₀, u₁, α]; ring
  have hα2 : α ^ 2 ≤ 1 / 10000000000 := by
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    change α ^ 2 + q ^ 2 ≤ _ at hV
    linarith only [hV, hq2]
  have hq2 : q ^ 2 ≤ 1 / 10000000000 := by
    have ha2 : 0 ≤ α ^ 2 := sq_nonneg α
    change α ^ 2 + q ^ 2 ≤ _ at hV
    linarith only [hV, ha2]
  have hα_abs : |α| ≤ 1 / 100000 := by
    have ha2 : |α| ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hα2]
    by_contra! hgt
    exact not_lt_of_ge ha2 (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num))
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_le : q ≤ 1 / 100000 := by
    have hq2' : q ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by linarith only [hq2]
    by_contra! hgt
    exact not_lt_of_ge hq2' (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num))
  have hu₂_abs : |u₂| ≤ (1 / 20 : ℝ) * q := by
    have htri : |u₂| ≤ (1 / 20 : ℝ) * |u₀| + (1 / 5 : ℝ) * |u₁| := by
      dsimp only [u₂]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)])
    change |u₂| ≤ (1 / 20 : ℝ) * (|u₀| + 24 * |u₁|)
    linarith only [htri, abs_nonneg u₁]
  have hz2_abs : |z 2| ≤ 1 / 2 := by
    rw [hz2_eq]
    exact (abs_add_le α u₂).trans (by linarith only [hα_abs, hq_le, hu₂_abs])
  let r : ℝ := arctanRem (z 2)
  let r₀ : ℝ := arctanRem α
  have hz'_eq : z' = critLinMatrix *ᵥ z + r • ![(1 / 2 : ℝ), 1 / 4, 1 / 8] := critStep_eq z
  let α' : ℝ := -2 * z' 0 - 8 * z' 1 + 40 * z' 2
  let u₀' : ℝ := z' 0 - (15 / 2 : ℝ) * α'
  let u₁' : ℝ := z' 1 - 3 * α'
  let q' : ℝ := |u₀'| + 24 * |u₁'|
  have hα'_eq : α' = -α + 2 * r := by
    dsimp [α', α]; rw [hz'_eq]; simp [critLinMatrix, dotProduct, Fin.sum_univ_three]; ring
  have hu₀'_eq : u₀' = -(1 / 16 : ℝ) * u₀ - (9 / 4 : ℝ) * u₁ - (29 / 2 : ℝ) * r := by
    dsimp [u₀', α', u₀, u₁, α]; rw [hz'_eq]
    simp [critLinMatrix, dotProduct, Fin.sum_univ_three]; ring
  have hu₁'_eq : u₁' = -(1 / 32 : ℝ) * u₀ - (7 / 8 : ℝ) * u₁ - (23 / 4 : ℝ) * r := by
    dsimp [u₁', α', u₀, u₁, α]; rw [hz'_eq]
    simp [critLinMatrix, dotProduct, Fin.sum_univ_three]; ring
  obtain ⟨hr₀_mul, hr₀_abs⟩ := arctanRem_mul_bounds (hα_abs.trans (by norm_num))
  obtain ⟨_, hr_abs⟩ := arctanRem_mul_bounds hz2_abs
  have hr_abs' : |r| ≤ (15 / 2 : ℝ) * |α + u₂| ^ 3 := by
    change |arctanRem (z 2)| ≤ (15 / 2 : ℝ) * |α + u₂| ^ 3
    rw [← hz2_eq]; exact hr_abs
  have hΔ' : |r - r₀| ≤ (45 / 2 : ℝ) * (|α| + |u₂|) ^ 2 * |u₂| := by
    change |arctanRem (z 2) - arctanRem α| ≤ (45 / 2 : ℝ) * (|α| + |u₂|) ^ 2 * |u₂|
    rw [hz2_eq]; exact arctanRem_diff_bound
  exact critLyap_algebraic_step rfl rfl rfl hα'_eq hu₀'_eq hu₁'_eq rfl hV
    hr₀_mul hr₀_abs hr_abs' hΔ'

private lemma critCycle_isDiscreteLocallyAsymptoticallyStable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (firingMap critPlant critF critPhi) critCycle := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun z ↦ firingMap critPlant critF critPhi (critCycle + z) - critCycle
  have hconj : ∀ (n : ℕ) (z : Fin 3 → ℝ),
      g^[n] z = (firingMap critPlant critF critPhi)^[n] (critCycle + z) - critCycle := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [g]
  let r₀ : ℝ := 1 / 10000000000
  have hr₀_pos : 0 < r₀ := by positivity
  have hinv : ∀ {z : Fin 3 → ℝ}, critLyap z ≤ r₀ → critLyap (g z) ≤ critLyap z := by
    intro z hz
    have hstep := critLyap_step hz
    dsimp only at hstep
    set α := -2 * z 0 - 8 * z 1 + 40 * z 2
    set q := |z 0 - (15 / 2 : ℝ) * α| + 24 * |z 1 - 3 * α|
    have ha4 : 0 ≤ α ^ 4 := by positivity
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    linarith only [hstep, ha4, hq2]
  have horbit_le : ∀ {z : Fin 3 → ℝ}, critLyap z ≤ r₀ →
      ∀ n : ℕ, critLyap (g^[n] z) ≤ critLyap z := by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hinv (ih.trans hz)).trans ih
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · -- Lyapunov stability:
    let r : ℝ := min r₀ ((1 / 200 : ℝ) * ε ^ 2)
    have hr_pos : 0 < r := lt_min hr₀_pos (by positivity)
    let δ : ℝ := √(r / 17000000)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    refine ⟨δ, hδ_pos, fun x hx n ↦ ?_⟩
    let z : Fin 3 → ℝ := x - critCycle
    have hxz : x = critCycle + z := (add_sub_cancel critCycle x).symm
    have hz_V : critLyap z ≤ r := by
      have hz2 : ‖z‖ ^ 2 ≤ r / 17000000 := by
        have h1 : ‖z‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hx.le 2
        have hsq : δ ^ 2 = r / 17000000 := Real.sq_sqrt (by positivity)
        exact h1.trans_eq hsq
      have hmul := mul_le_mul_of_nonneg_left hz2 (by norm_num : (0 : ℝ) ≤ 17000000)
      exact (critLyap_bounds z).2.trans (hmul.trans_eq (by ring))
    have hn_V : critLyap (g^[n] z) ≤ r :=
      (horbit_le (hz_V.trans (min_le_left _ _)) n).trans hz_V
    have hn_norm2 : (1 / 100 : ℝ) * ‖g^[n] z‖ ^ 2 ≤ (1 / 200 : ℝ) * ε ^ 2 :=
      (critLyap_bounds (g^[n] z)).1.trans (hn_V.trans (min_le_right _ _))
    have hn_lt : ‖g^[n] z‖ < ε := by
      by_contra! hge
      have hsq : ε ^ 2 ≤ ‖g^[n] z‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
      nlinarith only [hn_norm2, hsq, sq_nonneg ε, hε]
    rw [hxz, ← hconj n z]
    exact hn_lt
  · -- Local attractivity:
    let δ : ℝ := √(r₀ / 17000000)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    let z : Fin 3 → ℝ := x - critCycle
    have hxz : x = critCycle + z := (add_sub_cancel critCycle x).symm
    have hz_V : critLyap z ≤ r₀ := by
      have hz2 : ‖z‖ ^ 2 ≤ r₀ / 17000000 := by
        have h1 : ‖z‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hx.le 2
        have hsq : δ ^ 2 = r₀ / 17000000 := Real.sq_sqrt (by positivity)
        exact h1.trans_eq hsq
      have hmul := mul_le_mul_of_nonneg_left hz2 (by norm_num : (0 : ℝ) ≤ 17000000)
      exact (critLyap_bounds z).2.trans (hmul.trans_eq (by ring))
    have hanti : Antitone (fun n : ℕ ↦ critLyap (g^[n] z)) :=
      antitone_nat_of_succ_le fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact hinv ((horbit_le hz_V n).trans hz_V)
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ critLyap (g^[n] z)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * ‖g^[n] z‖ ^ 2).trans
        (critLyap_bounds (g^[n] z)).1
    have hv_tendsto := tendsto_atTop_ciInf hanti hbdd
    have hdiff_zero : Tendsto (fun n : ℕ ↦ critLyap (g^[n] z) - critLyap (g^[n + 1] z))
        atTop (𝓝 0) := by
      simpa [sub_self] using hv_tendsto.sub (hv_tendsto.comp (tendsto_add_atTop_nat 1))
    have hV_zero : Tendsto (fun n : ℕ ↦ critLyap (g^[n] z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hdiff_zero ⊢
      intro ε hε
      let η : ℝ := min (9 * (ε / 2) ^ 2) ((1 / 256 : ℝ) * (ε / 2))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      obtain ⟨N, hN⟩ := hdiff_zero η hη_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hstep := critLyap_step ((horbit_le hz_V n).trans hz_V)
      dsimp only at hstep
      change critLyap (g (g^[n] z)) ≤ _ at hstep
      rw [← Function.iterate_succ_apply' g n z] at hstep
      set αn := -2 * (g^[n] z) 0 - 8 * (g^[n] z) 1 + 40 * (g^[n] z) 2
      set qn := |(g^[n] z) 0 - (15 / 2 : ℝ) * αn| + 24 * |(g^[n] z) 1 - 3 * αn|
      have ha4_nn : 0 ≤ αn ^ 4 := by positivity
      have hq2_nn : 0 ≤ qn ^ 2 := sq_nonneg qn
      have hd_lt : critLyap (g^[n] z) - critLyap (g^[n + 1] z) < η := by
        have hd := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith only [hstep, ha4_nn, hq2_nn])] at hd
        exact hd
      have ha4_lt : 9 * αn ^ 4 < 9 * (ε / 2) ^ 2 :=
        lt_of_le_of_lt (by linarith only [hstep, hq2_nn]) (hd_lt.trans_le (min_le_left _ _))
      have ha2_lt : αn ^ 2 < ε / 2 := by
        have hpow_eq : αn ^ 4 = (αn ^ 2) ^ 2 := by ring
        have hsq : (αn ^ 2) ^ 2 < (ε / 2) ^ 2 := by linarith only [ha4_lt, hpow_eq]
        by_contra! hge
        exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 2) hsq
      have hq2_lt : qn ^ 2 < ε / 2 := by
        have h1 : (1 / 256 : ℝ) * qn ^ 2 < (1 / 256 : ℝ) * (ε / 2) :=
          lt_of_le_of_lt (by linarith only [hstep, ha4_nn]) (hd_lt.trans_le (min_le_right _ _))
        linarith only [h1]
      have hVn_nn : 0 ≤ critLyap (g^[n] z) := by
        change 0 ≤ αn ^ 2 + qn ^ 2; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hVn_nn]
      change αn ^ 2 + qn ^ 2 < ε
      linarith only [ha2_lt, hq2_lt]
    have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖g^[n] z‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hV_zero ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hV_zero ((1 / 100 : ℝ) * ε ^ 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hV_lt := hN n hn
      have hVn_nn : 0 ≤ critLyap (g^[n] z) :=
        (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * ‖g^[n] z‖ ^ 2).trans (critLyap_bounds _).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hVn_nn] at hV_lt
      have hsq : ‖g^[n] z‖ ^ 2 < ε ^ 2 := by
        linarith only [hV_lt, (critLyap_bounds (g^[n] z)).1]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_contra! hge
      exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2) hsq
    refine hnorm_zero.congr fun n ↦ ?_
    rw [hconj n z, ← hxz]

/-- **Smooth C1--C3 counterexample at the critical flip boundary `ρ(Q'(X)) = 1`**: on a genuine 3D
Wiener compartmental plant `wienerMatrix a₁ a₂ a₃ g₁ g₂` (`0 < a₁ < a₂ < a₃` and `0 < g₁, g₂`),
there exist `C^∞` modulation functions `(F, Φ)` satisfying standing conditions **C1**, **C2**, and
**C3** such that the unique positive `1`-cycle `X` has Jacobian spectral radius equal to `1` (hence
is not Schur-stable), yet `X` is discrete-time locally asymptotically stable under
`firingMap A F Φ`. -/
theorem exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one :
    ∃ (a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ) (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ),
      0 < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ 0 < g₁ ∧ 0 < g₂ ∧
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      IsContinuousMonotoneModulation F Φ ∧
      IsNegativeFeedbackModulation F Φ ∧
      IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ ∧
      (∀ i, 0 < X i) ∧
      firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X ∧
      spectralRadius ℂ
        ((firingMapJacobian (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X).map Complex.ofRealHom) = 1 ∧
      ¬ (firingMapJacobian (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X).IsSchurStable ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ) X := by
  have hT_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) critF := by
    unfold critF
    exact contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)))
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) critPhi := contDiff_const
  have hc2 : IsNegativeFeedbackModulation critF critPhi := by
    refine isNegativeFeedbackModulation_iff.mpr ⟨fun x _ y _ hxy ↦ ?_, fun _ _ _ _ _ ↦ le_rfl⟩
    unfold critF
    have harc : Real.arctan (x - linearOutput critCycle) ≤
        Real.arctan (y - linearOutput critCycle) :=
      Real.arctan_mono (sub_le_sub_right hxy _)
    linarith
  have hc1 : IsContinuousMonotoneModulation critF critPhi :=
    hc2.isContinuousMonotoneModulation hF_smooth.continuous.continuousOn
      hΦ_smooth.continuous.continuousOn
  have hc3 : IsBoundedPositiveModulation critF critPhi
      50 150 ((1 / 2 : ℝ) * Real.log 2) (2 * Real.log 2) := by
    rw [isBoundedPositiveModulation_iff]
    refine ⟨by positivity, by linarith, by norm_num, by norm_num, fun z _ ↦ ?_, fun z _ ↦ ?_⟩
    · unfold critPhi; exact ⟨by linarith, by linarith⟩
    · unfold critF
      have hlo := Real.neg_pi_div_two_lt_arctan (z - linearOutput critCycle)
      have hhi := Real.arctan_lt_pi_div_two (z - linearOutput critCycle)
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      exact ⟨by linarith, by linarith⟩
  have hX_pos : ∀ i, 0 < critCycle i :=
    oneCyclePoint_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT_pos (by norm_num)
  have hρ_eq1 : spectralRadius ℂ
      ((firingMapJacobian critPlant critF critPhi critCycle).map Complex.ofRealHom) = 1 := by
    rw [critJacobian_eq, critLinMatrix_spectralRadius_eq_one]
  have hnot_schur : ¬ (firingMapJacobian critPlant critF critPhi critCycle).IsSchurStable := by
    intro hs
    have hlt := Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hs
    rw [hρ_eq1] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨1, 2, 3, 1, 2, 50, 150, (1 / 2 : ℝ) * Real.log 2, 2 * Real.log 2,
    critF, critPhi, critCycle,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hF_smooth, hΦ_smooth, hc1, hc2, hc3, hX_pos, critCycle_fixedPt, hρ_eq1, hnot_schur,
    critCycle_isDiscreteLocallyAsymptoticallyStable⟩

end Papers.arxiv_2502_19878
