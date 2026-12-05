module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2504_16599.ThinPhaseWaveEquilibria

import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Thin Phase Wave Linearized Jacobian and Fourier Block Diagonalization

Complex discrete Fourier block diagonalization of the Jacobian of the 2D higher-order swarmalator
vector field at the positive-chirality thin phase wave equilibrium (Section 3.2.3 of
Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

The characteristic polynomial factorization, stability equivalence, and source-errata
counterexamples are completed in `Papers.arxiv_2504_16599.ThinPhaseWave`.

## Main declarations

- `Papers.arxiv_2504_16599.fderiv_vectorField_thinPhaseWaveConfig`: translation invariance of
  the linearized vector field at thin phase wave equilibria.
- `Papers.arxiv_2504_16599.thinWaveJacCLM`: canonical zero-offset linearized Jacobian operator.
- `Papers.arxiv_2504_16599.dftBlockDiagMatrix`: explicit $3 \times 3$ Fourier mode blocks.
- `Papers.arxiv_2504_16599.map_charpoly_thinWaveJacCLM`: complex characteristic polynomial
  equals the product of the $N$ $3 \times 3$ Fourier block characteristic polynomials for every
  $N \ge 3$.

## Source correspondence

- Section 3.2.3, Eq. (9): `fderiv_vectorField_thinPhaseWaveConfig`, `dftBlockDiagMatrix`,
  `map_charpoly_thinWaveJacCLM`.

## Formalization Notes

- At $N = 4$, the Fourier mode $2 \equiv -2 \pmod 4$ triggers $4 \mid 4$ in the triadic kernel,
  producing the anomalous $m = 2$ block in `dftBlockDiagMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics Polynomial

private lemma thinWave_not_dvd_two {N : ℕ} (hN : 3 ≤ N) : ¬ (N : ℤ) ∣ 2 := by
  intro ⟨m, hm⟩
  have hpos : 0 < m := by nlinarith
  nlinarith

/-- Translation invariance of the Jacobian of `vectorField` at the thin phase wave
configuration: the Fréchet derivative does not depend on the offset constants $(C_1, C_2, C_3)$.
-/
theorem fderiv_vectorField_thinPhaseWaveConfig (N : ℕ) (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N C₁ C₂ C₃) =
      fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0) := by
  refine ContinuousLinearMap.ext fun dz ↦ ?_
  have h1 : (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N C₁ C₂ C₃) dz).1 =
      (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0) dz).1 := by
    ext i
    rw [fderiv_vectorField_apply, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velX_apply, fderiv_velX_apply]
    simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_snd, thinWaveCoord_def]
    refine congrArg (J / (N : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  have h2 : (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N C₁ C₂ C₃) dz).2.1 =
      (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0) dz).2.1 := by
    ext i
    rw [fderiv_vectorField_apply, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velY_apply, fderiv_velY_apply]
    simp only [thinPhaseWaveConfig_snd_fst, thinPhaseWaveConfig_snd_snd, thinWaveCoord_def]
    refine congrArg (J / (N : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  have h3 : (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N C₁ C₂ C₃) dz).2.2 =
      (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0) dz).2.2 := by
    ext i
    rw [fderiv_vectorField_apply, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velTheta_apply, fderiv_velTheta_apply]
    simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_fst,
      thinPhaseWaveConfig_snd_snd, thinWaveCoord_def]
    congr 1
    · refine congrArg (K₁ / (N : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      ring_nf
    · refine congrArg (K₂ / ((N : ℝ) ^ 2) * ·)
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
      ring_nf
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Zero-offset linearized Jacobian operator of the identical zero-drift zero-frequency 2D
higher-order swarmalator vector field at the positive-chirality thin phase wave equilibrium. -/
noncomputable def thinWaveJacCLM (N : ℕ) (J K₁ K₂ : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0)

theorem thinWaveJacCLM_def (N : ℕ) (J K₁ K₂ : ℝ) :
    thinWaveJacCLM N J K₁ K₂ =
      fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N 0 0 0) := rfl

private lemma thinWaveJacCLM_apply_components {N : ℕ} (J K₁ K₂ : ℝ)
    (dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (thinWaveJacCLM N J K₁ K₂ dz).1 i =
      (J / (N : ℝ)) * ∑ j : Fin N,
        (Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 * (dz.1 j - dz.1 i) -
         Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 * (dz.2.2 j - dz.2.2 i)) ∧
    (thinWaveJacCLM N J K₁ K₂ dz).2.1 i =
      (J / (N : ℝ)) * ∑ j : Fin N,
        (Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 * (dz.2.1 j - dz.2.1 i) -
         Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 * (dz.2.2 j - dz.2.2 i)) ∧
    (thinWaveJacCLM N J K₁ K₂ dz).2.2 i =
      (K₁ / (N : ℝ)) * ∑ j : Fin N,
        (2 * Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 * (dz.2.2 j - dz.2.2 i) -
         Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 *
           ((dz.1 j - dz.1 i) + (dz.2.1 j - dz.2.1 i))) +
      (K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N,
        (2 * Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k - thinWaveCoord N 0 i) ^ 2 *
            (2 * dz.2.2 j - dz.2.2 k - dz.2.2 i) -
         Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k - thinWaveCoord N 0 i) ^ 2 *
            ((2 * dz.1 j - dz.1 k - dz.1 i) + (2 * dz.2.1 j - dz.2.1 k - dz.2.1 i))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [thinWaveJacCLM_def, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velX_apply]
    simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_snd]
    congr 1; congr 1; funext j; ring
  · rw [thinWaveJacCLM_def, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velY_apply]
    simp only [thinPhaseWaveConfig_snd_fst, thinPhaseWaveConfig_snd_snd]
    congr 1; congr 1; funext j; ring
  · rw [thinWaveJacCLM_def, fderiv_vectorField_apply]
    dsimp only
    rw [fderiv_velTheta_apply]
    simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_fst, thinPhaseWaveConfig_snd_snd]
    congr 1
    · congr 1; congr 1; funext j; ring
    · congr 1; congr 1; funext j; congr 1; funext k; ring

private lemma complex_cos_sq_eq (θ : ℝ) :
    ((Real.cos θ ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ)) +
        (1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
  have hcos : ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  rw [Complex.ofReal_pow, hcos]
  have hsq1 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsq2 : Complex.exp (-(θ : ℂ) * Complex.I) ^ 2 =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  linear_combination (1 / 4 : ℂ) * hsq1 + (1 / 4 : ℂ) * hsq2 + (1 / 2 : ℂ) * hmul

private noncomputable def thinWaveBaseBasis (N : ℕ) :
    Module.Basis (Fin N ⊕ Fin N ⊕ Fin N) ℝ ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  (Pi.basisFun ℝ (Fin N)).prod ((Pi.basisFun ℝ (Fin N)).prod (Pi.basisFun ℝ (Fin N)))

private lemma thinWaveBaseBasis_repr_fst {N : ℕ}
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (thinWaveBaseBasis N).repr z (Sum.inl i) = z.1 i := by
  simp [thinWaveBaseBasis, Module.Basis.prod_repr_inl]

private lemma thinWaveBaseBasis_repr_snd_fst {N : ℕ}
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (thinWaveBaseBasis N).repr z (Sum.inr (Sum.inl i)) = z.2.1 i := by
  simp [thinWaveBaseBasis, Module.Basis.prod_repr_inr, Module.Basis.prod_repr_inl]

private lemma thinWaveBaseBasis_repr_snd_snd {N : ℕ}
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (thinWaveBaseBasis N).repr z (Sum.inr (Sum.inr i)) = z.2.2 i := by
  simp [thinWaveBaseBasis, Module.Basis.prod_repr_inr]

private lemma toMatrix_thinWaveJacCLM_mulVec_real {N : ℕ} (J K₁ K₂ : ℝ)
    (w : Fin N ⊕ Fin N ⊕ Fin N → ℝ) :
    (LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap).mulVec w = fun idx ↦
      let dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
        (fun i ↦ w (Sum.inl i), fun i ↦ w (Sum.inr (Sum.inl i)),
         fun i ↦ w (Sum.inr (Sum.inr i)))
      match idx with
      | Sum.inl i => (thinWaveJacCLM N J K₁ K₂ dz).1 i
      | Sum.inr (Sum.inl i) => (thinWaveJacCLM N J K₁ K₂ dz).2.1 i
      | Sum.inr (Sum.inr i) => (thinWaveJacCLM N J K₁ K₂ dz).2.2 i := by
  let dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
    (fun i ↦ w (Sum.inl i), fun i ↦ w (Sum.inr (Sum.inl i)),
     fun i ↦ w (Sum.inr (Sum.inr i)))
  have hrepr : (thinWaveBaseBasis N).repr dz = Finsupp.equivFunOnFinite.symm w := by
    ext idx
    rcases idx with i | i | i
    · rw [thinWaveBaseBasis_repr_fst]; rfl
    · rw [thinWaveBaseBasis_repr_snd_fst]; rfl
    · rw [thinWaveBaseBasis_repr_snd_snd]; rfl
  have hmul : (LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap).mulVec w =
      (thinWaveBaseBasis N).repr (thinWaveJacCLM N J K₁ K₂ dz) := by
    have h := LinearMap.toMatrix_mulVec_repr (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap dz
    simpa [hrepr] using h
  ext idx
  rw [hmul]
  rcases idx with i | i | i
  · exact thinWaveBaseBasis_repr_fst _ i
  · exact thinWaveBaseBasis_repr_snd_fst _ i
  · exact thinWaveBaseBasis_repr_snd_snd _ i

private lemma toMatrix_thinWaveJacCLM_mulVec_theta {N : ℕ} (J K₁ K₂ : ℝ)
    (v : Fin N ⊕ Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    ((thinWaveJacCLM N J K₁ K₂
        (fun j ↦ (v (Sum.inl j)).re, fun j ↦ (v (Sum.inr (Sum.inl j))).re,
         fun j ↦ (v (Sum.inr (Sum.inr j))).re)).2.2 i : ℂ) +
      Complex.I * ((thinWaveJacCLM N J K₁ K₂
        (fun j ↦ (v (Sum.inl j)).im, fun j ↦ (v (Sum.inr (Sum.inl j))).im,
         fun j ↦ (v (Sum.inr (Sum.inr j))).im)).2.2 i : ℂ) =
      ((K₁ / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N,
        (2 * ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
            (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr i))) -
         ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
           ((v (Sum.inl j) - v (Sum.inl i)) +
            (v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inl i))))) +
      ((K₂ / ((N : ℝ) ^ 2) : ℝ) : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
        (2 * ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
              thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
            (2 * v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr k)) -
              v (Sum.inr (Sum.inr i))) -
         ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
              thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
           ((2 * v (Sum.inl j) - v (Sum.inl k) - v (Sum.inl i)) +
            (2 * v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inl k)) -
              v (Sum.inr (Sum.inl i))))) := by
  have hsum1 : ∀ (g : Fin N → (Fin N ⊕ Fin N ⊕ Fin N → ℂ) → ℂ),
      (∀ j, g j (fun x ↦ ((v x).re : ℂ)) + Complex.I * g j (fun x ↦ ((v x).im : ℂ)) = g j v) →
      (∑ j : Fin N, g j (fun x ↦ ((v x).re : ℂ))) +
        Complex.I * (∑ j : Fin N, g j (fun x ↦ ((v x).im : ℂ))) =
      ∑ j : Fin N, g j v := by
    intro g hg; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hg j
  have hsum2 : ∀ (g : Fin N → Fin N → (Fin N ⊕ Fin N ⊕ Fin N → ℂ) → ℂ),
      (∀ j k, g j k (fun x ↦ ((v x).re : ℂ)) +
        Complex.I * g j k (fun x ↦ ((v x).im : ℂ)) = g j k v) →
      (∑ j : Fin N, ∑ k : Fin N, g j k (fun x ↦ ((v x).re : ℂ))) +
        Complex.I * (∑ j : Fin N, ∑ k : Fin N, g j k (fun x ↦ ((v x).im : ℂ))) =
      ∑ j : Fin N, ∑ k : Fin N, g j k v := by
    intro g hg; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hg j k
  have hre := (thinWaveJacCLM_apply_components J K₁ K₂
    (fun j ↦ (v (Sum.inl j)).re, fun j ↦ (v (Sum.inr (Sum.inl j))).re,
     fun j ↦ (v (Sum.inr (Sum.inr j))).re) i).2.2
  have him := (thinWaveJacCLM_apply_components J K₁ K₂
    (fun j ↦ (v (Sum.inl j)).im, fun j ↦ (v (Sum.inr (Sum.inl j))).im,
     fun j ↦ (v (Sum.inr (Sum.inr j))).im) i).2.2
  simp only [hre, him, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  have hK1 := hsum1 (fun j u ↦
    (2 : ℂ) * ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
      (u (Sum.inr (Sum.inr j)) - u (Sum.inr (Sum.inr i))) -
    ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
      ((u (Sum.inl j) - u (Sum.inl i)) +
        (u (Sum.inr (Sum.inl j)) - u (Sum.inr (Sum.inl i))))) fun j ↦ by
    dsimp only
    conv_rhs =>
      rw [← Complex.re_add_im (v (Sum.inl j)), ← Complex.re_add_im (v (Sum.inl i)),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl i))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr i)))]
    ring
  have hK2 := hsum2 (fun j k u ↦
    (2 : ℂ) * ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
      ((2 : ℂ) * u (Sum.inr (Sum.inr j)) - u (Sum.inr (Sum.inr k)) -
        u (Sum.inr (Sum.inr i))) -
    ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
      (((2 : ℂ) * u (Sum.inl j) - u (Sum.inl k) - u (Sum.inl i)) +
        ((2 : ℂ) * u (Sum.inr (Sum.inl j)) - u (Sum.inr (Sum.inl k)) -
          u (Sum.inr (Sum.inl i))))) fun j k ↦ by
    dsimp only
    conv_rhs =>
      rw [← Complex.re_add_im (v (Sum.inl j)), ← Complex.re_add_im (v (Sum.inl k)),
        ← Complex.re_add_im (v (Sum.inl i)),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl k))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl i))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr k))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr i)))]
    ring
  linear_combination ((K₁ / (N : ℝ) : ℝ) : ℂ) * hK1 +
    ((K₂ / ((N : ℝ) ^ 2) : ℝ) : ℂ) * hK2

private lemma toMatrix_thinWaveJacCLM_mulVec {N : ℕ} (J K₁ K₂ : ℝ)
    (v : Fin N ⊕ Fin N ⊕ Fin N → ℂ) :
    ((LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap).map (algebraMap ℝ ℂ)).mulVec v =
      fun idx ↦ match idx with
      | Sum.inl i =>
        ((J / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N,
          (((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (v (Sum.inl j) - v (Sum.inl i)) -
           ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr i))))
      | Sum.inr (Sum.inl i) =>
        ((J / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N,
          (((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inl i))) -
           ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr i))))
      | Sum.inr (Sum.inr i) =>
        ((K₁ / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N,
          (2 * ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr i))) -
           ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
             ((v (Sum.inl j) - v (Sum.inl i)) +
              (v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inl i))))) +
        ((K₂ / ((N : ℝ) ^ 2) : ℝ) : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
          (2 * ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
                thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
              (2 * v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inr k)) -
                v (Sum.inr (Sum.inr i))) -
           ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
                thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
             ((2 * v (Sum.inl j) - v (Sum.inl k) - v (Sum.inl i)) +
              (2 * v (Sum.inr (Sum.inl j)) - v (Sum.inr (Sum.inl k)) -
                v (Sum.inr (Sum.inl i))))) := by
  let A : Matrix (Fin N ⊕ Fin N ⊕ Fin N) (Fin N ⊕ Fin N ⊕ Fin N) ℝ :=
    LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap
  have hreal := @toMatrix_thinWaveJacCLM_mulVec_real N J K₁ K₂
  have hsplit : ∀ (f : Fin N ⊕ Fin N ⊕ Fin N → ℂ),
      f = (fun x ↦ ((f x).re : ℂ)) + Complex.I • (fun x ↦ ((f x).im : ℂ)) := by
    intro f; ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im (f x)).symm
  conv_lhs => rw [hsplit v]
  have hmulC : ∀ w : Fin N ⊕ Fin N ⊕ Fin N → ℝ,
      (A.map (algebraMap ℝ ℂ)).mulVec (fun x ↦ (w x : ℂ)) = fun x ↦ ((A.mulVec w x : ℝ) : ℂ) := by
    intro w; ext x
    simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hmulC (fun x ↦ (v x).re), hmulC (fun x ↦ (v x).im)]
  have hsum1 : ∀ (g : Fin N → (Fin N ⊕ Fin N ⊕ Fin N → ℂ) → ℂ),
      (∀ j, g j (fun x ↦ ((v x).re : ℂ)) + Complex.I * g j (fun x ↦ ((v x).im : ℂ)) = g j v) →
      (∑ j : Fin N, g j (fun x ↦ ((v x).re : ℂ))) +
        Complex.I * (∑ j : Fin N, g j (fun x ↦ ((v x).im : ℂ))) =
      ∑ j : Fin N, g j v := by
    intro g hg; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hg j
  ext idx
  rcases idx with i | i | i
  · have hre := (thinWaveJacCLM_apply_components J K₁ K₂
      (fun j ↦ (v (Sum.inl j)).re, fun j ↦ (v (Sum.inr (Sum.inl j))).re,
       fun j ↦ (v (Sum.inr (Sum.inr j))).re) i).1
    have him := (thinWaveJacCLM_apply_components J K₁ K₂
      (fun j ↦ (v (Sum.inl j)).im, fun j ↦ (v (Sum.inr (Sum.inl j))).im,
       fun j ↦ (v (Sum.inr (Sum.inr j))).im) i).1
    rw [hreal (fun x ↦ (v x).re), hreal (fun x ↦ (v x).im)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hre, him, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_sub]
    rw [mul_left_comm Complex.I, ← mul_add]; congr 1
    refine hsum1 (fun j u ↦
      ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (u (Sum.inl j) - u (Sum.inl i)) -
      ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (u (Sum.inr (Sum.inr j)) - u (Sum.inr (Sum.inr i)))) fun j ↦ ?_
    dsimp only
    conv_rhs =>
      rw [← Complex.re_add_im (v (Sum.inl j)), ← Complex.re_add_im (v (Sum.inl i)),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr i)))]
    ring
  · have hre := (thinWaveJacCLM_apply_components J K₁ K₂
      (fun j ↦ (v (Sum.inl j)).re, fun j ↦ (v (Sum.inr (Sum.inl j))).re,
       fun j ↦ (v (Sum.inr (Sum.inr j))).re) i).2.1
    have him := (thinWaveJacCLM_apply_components J K₁ K₂
      (fun j ↦ (v (Sum.inl j)).im, fun j ↦ (v (Sum.inr (Sum.inl j))).im,
       fun j ↦ (v (Sum.inr (Sum.inr j))).im) i).2.1
    rw [hreal (fun x ↦ (v x).re), hreal (fun x ↦ (v x).im)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hre, him, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_sub]
    rw [mul_left_comm Complex.I, ← mul_add]; congr 1
    refine hsum1 (fun j u ↦
      ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (u (Sum.inr (Sum.inl j)) - u (Sum.inr (Sum.inl i))) -
      ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (u (Sum.inr (Sum.inr j)) - u (Sum.inr (Sum.inr i)))) fun j ↦ ?_
    dsimp only
    conv_rhs =>
      rw [← Complex.re_add_im (v (Sum.inr (Sum.inl j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inl i))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr j))),
        ← Complex.re_add_im (v (Sum.inr (Sum.inr i)))]
    ring
  · rw [hreal (fun x ↦ (v x).re), hreal (fun x ↦ (v x).im)]
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      toMatrix_thinWaveJacCLM_mulVec_theta J K₁ K₂ v i

private noncomputable def dftMode (N : ℕ) (m : Fin N) (j : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ))

private noncomputable def dftMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j m ↦ dftMode N m j

private noncomputable def dftInvMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m j ↦ (N : ℂ)⁻¹ *
    Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ))

private lemma dftInvMatrixC_mul_dftMatrixC (N : ℕ) [NeZero N] :
    dftInvMatrixC N * dftMatrixC N = 1 := by
  ext m m'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ j : Fin N, dftInvMatrixC N m j * dftMatrixC N j m' =
      (N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((m' : ℤ) - (m : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
    intro j
    simp only [dftInvMatrixC, dftMatrixC, Matrix.of_apply, dftMode]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div]
  by_cases hmm : m = m'
  · subst hmm
    simp [inv_mul_cancel₀ hN0]
  · have hndvd : ¬ (N : ℤ) ∣ ((m' : ℤ) - (m : ℤ)) := by
      intro ⟨q, hq⟩
      have hm1 := m.isLt
      have hm2 := m'.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact hmm (Fin.ext (by omega))
    simp [hmm, hndvd]

private noncomputable def sum3ToProdEquiv (N : ℕ) : Fin N ⊕ Fin N ⊕ Fin N ≃ Fin N × Fin 3 where
  toFun
    | Sum.inl i => (i, 0)
    | Sum.inr (Sum.inl i) => (i, 1)
    | Sum.inr (Sum.inr i) => (i, 2)
  invFun
    | (i, 0) => Sum.inl i
    | (i, 1) => Sum.inr (Sum.inl i)
    | (i, 2) => Sum.inr (Sum.inr i)
  left_inv x := by rcases x with i | i | i <;> rfl
  right_inv x := by rcases x with ⟨i, j⟩; fin_cases j <;> rfl

/-- Explicit $3 \times 3$ complex Fourier mode block of the linearized thin phase wave Jacobian at
Fourier index $m \in \mathrm{Fin}\,N$, distinguishing $m = 0$, the anomalous $N = 4, m = 2$ mode,
the generic mode-2 pair ($m = 2$ or $m + 2 = N$), and all remaining modes. -/
noncomputable def dftBlockDiagMatrix (N : ℕ) (J K₁ K₂ : ℝ) :
    Fin N → Matrix (Fin 3) (Fin 3) ℂ := fun m =>
  Matrix.of fun r c =>
    if (m : ℕ) = 0 then 0
    else if (N : ℕ) = 4 ∧ (m : ℕ) = 2 then
      match r, c with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => (J : ℂ)
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => (J : ℂ)
      | 2, 0 => (K₁ : ℂ) | 2, 1 => (K₁ : ℂ) | 2, 2 => -2 * (K₂ : ℂ)
    else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then
      match r, c with
      | 0, 0 => -(J : ℂ) / 4 | 0, 1 => 0 | 0, 2 => 3 * (J : ℂ) / 4
      | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 4 | 1, 2 => 3 * (J : ℂ) / 4
      | 2, 0 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
      | 2, 1 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
      | 2, 2 => -((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2
    else
      match r, c with
      | 0, 0 => -(J : ℂ) / 2 | 0, 1 => 0 | 0, 2 => (J : ℂ) / 2
      | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 2 | 1, 2 => (J : ℂ) / 2
      | 2, 0 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
      | 2, 1 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
      | 2, 2 => -((K₁ : ℂ) + (K₂ : ℂ))

theorem dftBlockDiagMatrix_apply (N : ℕ) (J K₁ K₂ : ℝ) (m : Fin N) (r c : Fin 3) :
    dftBlockDiagMatrix N J K₁ K₂ m r c =
      if (m : ℕ) = 0 then 0
      else if (N : ℕ) = 4 ∧ (m : ℕ) = 2 then
        match r, c with
        | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => (J : ℂ)
        | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => (J : ℂ)
        | 2, 0 => (K₁ : ℂ) | 2, 1 => (K₁ : ℂ) | 2, 2 => -2 * (K₂ : ℂ)
      else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then
        match r, c with
        | 0, 0 => -(J : ℂ) / 4 | 0, 1 => 0 | 0, 2 => 3 * (J : ℂ) / 4
        | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 4 | 1, 2 => 3 * (J : ℂ) / 4
        | 2, 0 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
        | 2, 1 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
        | 2, 2 => -((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2
      else
        match r, c with
        | 0, 0 => -(J : ℂ) / 2 | 0, 1 => 0 | 0, 2 => (J : ℂ) / 2
        | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 2 | 1, 2 => (J : ℂ) / 2
        | 2, 0 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
        | 2, 1 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
        | 2, 2 => -((K₁ : ℂ) + (K₂ : ℂ)) := rfl

private lemma sum_exp_shift_eq_delta {N : ℕ} (hN : 0 < N) (a : ℤ) (i : Fin N) :
    ((N : ℂ)⁻¹) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
      (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ a then 1 else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
      (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (i : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) / (N : ℂ)) := by
    intro j
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (((N * q : ℤ) : ℂ)) * (i : ℂ) /
        (N : ℂ)) = 1 := by
      have harg : -2 * Real.pi * Complex.I * (((N * q : ℤ) : ℂ)) * (i : ℂ) / (N : ℂ) =
          ((-q * (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, one_mul, inv_mul_cancel₀ hN0]
  · simp

private lemma dvd_iff_zero_or_two_of_fin {N : ℕ} (hN : 3 ≤ N) (m : Fin N) :
    ((N : ℤ) ∣ (m : ℤ) ↔ (m : ℕ) = 0) ∧
    ((N : ℤ) ∣ ((m : ℤ) + 2) ↔ (m : ℕ) + 2 = N) ∧
    ((N : ℤ) ∣ ((m : ℤ) - 2) ↔ (m : ℕ) = 2) := by
  have hm := m.isLt
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
      ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩⟩
  · obtain ⟨q, hq⟩ := h
    have hq0 : q = 0 := by nlinarith
    have hm0 : (m : ℤ) = 0 := by rw [hq, hq0, mul_zero]
    exact_mod_cast hm0
  · obtain ⟨q, hq⟩ := h
    have hq1 : q = 1 := by nlinarith
    have hmN : (m : ℤ) + 2 = (N : ℤ) := by rw [hq, hq1, mul_one]
    exact_mod_cast hmN
  · refine ⟨1, ?_⟩
    omega
  · obtain ⟨q, hq⟩ := h
    have hq0 : q = 0 := by nlinarith
    have hm2 : (m : ℤ) - 2 = 0 := by rw [hq, hq0, mul_zero]
    omega

private lemma sum_cos_sq_mul_dftMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N) (i : Fin N) :
    ((N : ℂ)⁻¹) * ∑ j : Fin N,
      ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (dftMode N m j - dftMode N m i) =
      if (m : ℕ) = 0 then 0
      else if N = 4 ∧ (m : ℕ) = 2 then 0
      else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then -(1 / 4 : ℂ) * dftMode N m i
      else -(1 / 2 : ℂ) * dftMode N m i := by
  have hpos : 0 < N := by omega
  have hndvd2 : ¬ (N : ℤ) ∣ 2 := thinWave_not_dvd_two hN
  have hndvdn2 : ¬ (N : ℤ) ∣ (-2 : ℤ) := fun h ↦ hndvd2 (Int.dvd_neg.mp h)
  have hdvd_iff := dvd_iff_zero_or_two_of_fin hN m
  have hexpand : ∀ j : Fin N,
      ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (dftMode N m j - dftMode N m i) =
      dftMode N m i *
        ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
         (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
         (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) -
         (1 / 2 : ℂ) -
         (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) -
         (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) := by
    intro j
    rw [complex_cos_sq_eq]
    simp only [thinWaveCoord_zero_offset, dftMode]
    have h1 : 2 * Complex.I * (((2 * Real.pi / (N : ℝ)) * (j : ℝ) -
        (2 * Real.pi / (N : ℝ)) * (i : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
      push_cast; ring
    have h2 : -2 * Complex.I * (((2 * Real.pi / (N : ℝ)) * (j : ℝ) -
        (2 * Real.pi / (N : ℝ)) * (i : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    have ha : Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hb : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [ha]; linear_combination
      (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) /
        (N : ℂ)) * hb +
      (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) /
        (N : ℂ)) * hc
  simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm ((N : ℂ)⁻¹) (dftMode N m i)]
  have hsum_step : ∀ (a : ℤ), ((N : ℂ)⁻¹) * ∑ j : Fin N, Complex.exp
      (2 * Real.pi * Complex.I * (a : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ a then 1 else 0 := fun a ↦ sum_exp_shift_eq_delta hpos a i
  have hinvN : ((N : ℂ)⁻¹) * ((N : ℂ) * (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hN0C, one_mul]
  have hdistrib : ((N : ℂ)⁻¹) *
      ((1 / 2 : ℂ) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
       (1 / 4 : ℂ) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
       (1 / 4 : ℂ) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) -
       (N : ℂ) * (1 / 2 : ℂ) -
       (1 / 4 : ℂ) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) -
       (1 / 4 : ℂ) * ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      (1 / 2 : ℂ) * (if (N : ℤ) ∣ (m : ℤ) then 1 else 0) +
      (1 / 4 : ℂ) * (if (N : ℤ) ∣ ((m : ℤ) + 2) then 1 else 0) +
      (1 / 4 : ℂ) * (if (N : ℤ) ∣ ((m : ℤ) - 2) then 1 else 0) -
      (1 / 2 : ℂ) -
      (1 / 4 : ℂ) * (if (N : ℤ) ∣ (2 : ℤ) then 1 else 0) -
      (1 / 4 : ℂ) * (if (N : ℤ) ∣ (-2 : ℤ) then 1 else 0) := by
    rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add, mul_left_comm _ (1 / 2 : ℂ),
      mul_left_comm _ (1 / 4 : ℂ), mul_left_comm _ (1 / 4 : ℂ),
      mul_left_comm _ (1 / 4 : ℂ), mul_left_comm _ (1 / 4 : ℂ),
      hsum_step m, hsum_step (m + 2), hsum_step (m - 2), hsum_step 2, hsum_step (-2), hinvN]
  rw [hdistrib, ite_eq_right_iff.mpr fun h ↦ absurd h hndvd2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hndvdn2]
  simp_rw [hdvd_iff.1, hdvd_iff.2.1, hdvd_iff.2.2]
  split_ifs <;> first | omega | ring

private lemma sum_sin_sq_mul_dftMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N) (i : Fin N) :
    ((N : ℂ)⁻¹) * ∑ j : Fin N,
      ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (dftMode N m j - dftMode N m i) =
      if (m : ℕ) = 0 then 0
      else if N = 4 ∧ (m : ℕ) = 2 then -(1 : ℂ) * dftMode N m i
      else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then -(3 / 4 : ℂ) * dftMode N m i
      else -(1 / 2 : ℂ) * dftMode N m i := by
  have hpos : 0 < N := by omega
  have : NeZero N := ⟨hpos.ne'⟩
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff : ∀ j : Fin N,
      ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (dftMode N m j - dftMode N m i) =
      (dftMode N m j - dftMode N m i) -
      ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (dftMode N m j - dftMode N m i) := by
    intro j
    have hpythC : ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) +
        ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (thinWaveCoord N 0 j - thinWaveCoord N 0 i)
    linear_combination (dftMode N m j - dftMode N m i) * hpythC
  have hsplit_sum :
      ((N : ℂ)⁻¹) * ∑ j : Fin N,
        ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (dftMode N m j - dftMode N m i) =
      ((N : ℂ)⁻¹) * ∑ j : Fin N, (dftMode N m j - dftMode N m i) -
      ((N : ℂ)⁻¹) * ∑ j : Fin N,
        ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (dftMode N m j - dftMode N m i) := by
    simp_rw [hdiff, Finset.sum_sub_distrib, mul_sub]
  have hsum_plain : ((N : ℂ)⁻¹) * ∑ j : Fin N, (dftMode N m j - dftMode N m i) =
      (if (m : ℕ) = 0 then 1 else 0) - dftMode N m i := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0C, one_mul]
    have hd : ∑ j : Fin N, dftMode N m j = if (m : ℕ) = 0 then (N : ℂ) else 0 := by
      have hd0 := sum_exp_two_pi_mul_int_div N (m : ℤ)
      simp_rw [(dvd_iff_zero_or_two_of_fin hN m).1] at hd0
      exact hd0
    rw [hd]
    split_ifs
    · rw [inv_mul_cancel₀ hN0C]
    · rw [mul_zero]
  rw [hsplit_sum, hsum_plain, sum_cos_sq_mul_dftMode hN m i]
  by_cases hm0 : (m : ℕ) = 0
  · have hm0_eq : m = (0 : Fin N) := Fin.ext hm0
    simp [hm0_eq, dftMode]
  · split_ifs <;> first | omega | ring

private lemma sum_triadic_exp_shift {N : ℕ} (hN : 0 < N) (a b : ℤ) (i : Fin N) :
    ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      (if (N : ℤ) ∣ a then 1 else 0) * (if (N : ℤ) ∣ b then 1 else 0) := by
  have hfact : ∑ j : Fin N, ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      (∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) *
      (∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hfact, sq, mul_mul_mul_comm, sum_exp_shift_eq_delta hN a i, sum_exp_shift_eq_delta hN b i]

private lemma triadic_cos_sq_expand {N : ℕ} (m i j k : Fin N) :
    ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
        thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
      (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
    dftMode N m i *
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
       ((1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 4 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
        ((1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 4 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
         (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
          (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
              (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
           (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
              (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
            (-(1 / 2 : ℂ) * (1 : ℂ) +
             (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
              (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
                (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
              -(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
              (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
                (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))))))))))) := by
  rw [complex_cos_sq_eq]
  simp only [thinWaveCoord_zero_offset, dftMode]
  have harg1 : 2 * Complex.I * ((2 * ((2 * Real.pi / (N : ℝ)) * (j : ℝ)) -
      (2 * Real.pi / (N : ℝ)) * (k : ℝ) - (2 * Real.pi / (N : ℝ)) * (i : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) +
      2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
    push_cast; ring
  have harg2 : -2 * Complex.I * ((2 * ((2 * Real.pi / (N : ℝ)) * (j : ℝ)) -
      (2 * Real.pi / (N : ℝ)) * (k : ℝ) - (2 * Real.pi / (N : ℝ)) * (i : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) +
      2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
    push_cast; ring
  rw [harg1, harg2, Complex.exp_add, Complex.exp_add]
  have hj : Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hk : Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((k : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hjp4 : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 4 : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hjm4 : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 4 : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hkp2 : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hkm2 : Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hj, hk]
  set E := Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) / (N : ℂ))
  set Ej4 := Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
    (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))
  set Ejn4 := Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
    (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))
  set Ek2 := Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
    (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))
  set Ekn2 := Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
    (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))
  linear_combination
    (1 / 2 : ℂ) * E * Ekn2 * hjp4 +
    (1 / 2 : ℂ) * E * Ek2 * hjm4 -
    (1 / 4 : ℂ) * E * Ej4 * hkm2 -
    (1 / 4 : ℂ) * E * Ejn4 * hkp2

private lemma sum_triadic_cos_sq_mul_dftMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N) (i : Fin N) :
    ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
      ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
      if (m : ℕ) = 0 then 0
      else if N = 4 ∧ (m : ℕ) = 2 then -(1 : ℂ) * dftMode N m i
      else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then -(1 / 2 : ℂ) * dftMode N m i
      else -(1 / 2 : ℂ) * dftMode N m i := by
  have hpos : 0 < N := by omega
  have hndvd2 : ¬ (N : ℤ) ∣ 2 := thinWave_not_dvd_two hN
  have hndvdn2 : ¬ (N : ℤ) ∣ (-2 : ℤ) := fun h ↦ hndvd2 (Int.dvd_neg.mp h)
  have hndvd4_of_ne4 : N ≠ 4 → ¬ (N : ℤ) ∣ 4 := by
    intro hne4 ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hq_le : q ≤ 1 := by nlinarith
    have hq1 : q = 1 := by omega
    have hN4 : (N : ℤ) = 4 := by rw [hq, hq1, mul_one]
    exact hne4 (by exact_mod_cast hN4)
  have hdvd_iff := dvd_iff_zero_or_two_of_fin hN m
  have hexpand := triadic_cos_sq_expand m i
  have t1 : ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ _k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ (m : ℤ) then 1 else 0 := by
    simpa using sum_triadic_exp_shift hpos (m : ℤ) 0 i
  have t2 := sum_triadic_exp_shift hpos ((m : ℤ) + 4) (-2) i
  have t3 := sum_triadic_exp_shift hpos ((m : ℤ) - 4) 2 i
  have t4 : ((N : ℂ)⁻¹ ^ 2) * ∑ _j : Fin N, ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
        (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ (m : ℤ) then 1 else 0 := by
    simpa using sum_triadic_exp_shift hpos 0 (m : ℤ) i
  have t5 := sum_triadic_exp_shift hpos 4 ((m : ℤ) - 2) i
  have t6 := sum_triadic_exp_shift hpos (-4) ((m : ℤ) + 2) i
  have t7 : ((N : ℂ)⁻¹ ^ 2) * ∑ _j : Fin N, ∑ _k : Fin N, (1 : ℂ) = 1 := by
    simpa using sum_triadic_exp_shift hpos 0 0 i
  have t8 := sum_triadic_exp_shift hpos 4 (-2) i
  have t9 := sum_triadic_exp_shift hpos (-4) 2 i
  simp_rw [hexpand, ← Finset.mul_sum]
  rw [mul_left_comm ((N : ℂ)⁻¹ ^ 2) (dftMode N m i)]
  have hinner : ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
       ((1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 4 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
        ((1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 4 : ℤ) : ℂ) *
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
         (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
            (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
          (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 : ℤ) : ℂ) *
              (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
           (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) + 2 : ℤ) : ℂ) *
              (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
            (-(1 / 2 : ℂ) * (1 : ℂ) +
             (-(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
              (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) *
                (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))) +
              -(1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) *
              (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) *
                (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) / (N : ℂ))))))))))) =
      (if (N : ℤ) ∣ (m : ℤ) then 1 else 0) +
      (1 / 2 : ℂ) * ((if (N : ℤ) ∣ ((m : ℤ) + 4) then 1 else 0) *
        (if (N : ℤ) ∣ (-2 : ℤ) then 1 else 0)) +
      (1 / 2 : ℂ) * ((if (N : ℤ) ∣ ((m : ℤ) - 4) then 1 else 0) *
        (if (N : ℤ) ∣ (2 : ℤ) then 1 else 0)) -
      (1 / 2 : ℂ) * (if (N : ℤ) ∣ (m : ℤ) then 1 else 0) -
      (1 / 4 : ℂ) * ((if (N : ℤ) ∣ (4 : ℤ) then 1 else 0) *
        (if (N : ℤ) ∣ ((m : ℤ) - 2) then 1 else 0)) -
      (1 / 4 : ℂ) * ((if (N : ℤ) ∣ (-4 : ℤ) then 1 else 0) *
        (if (N : ℤ) ∣ ((m : ℤ) + 2) then 1 else 0)) -
      (1 / 2 : ℂ) -
      (1 / 4 : ℂ) * ((if (N : ℤ) ∣ (4 : ℤ) then 1 else 0) *
        (if (N : ℤ) ∣ (-2 : ℤ) then 1 else 0)) -
      (1 / 4 : ℂ) * ((if (N : ℤ) ∣ (-4 : ℤ) then 1 else 0) *
        (if (N : ℤ) ∣ (2 : ℤ) then 1 else 0)) := by
    have hadd2 : ∀ f g : Fin N → Fin N → ℂ,
        (∑ j : Fin N, ∑ k : Fin N, (f j k + g j k)) =
        (∑ j : Fin N, ∑ k : Fin N, f j k) + (∑ j : Fin N, ∑ k : Fin N, g j k) := by
      intro f g; simp only [Finset.sum_add_distrib]
    have hcmul2 : ∀ (c : ℂ) (f : Fin N → Fin N → ℂ),
        (∑ j : Fin N, ∑ k : Fin N, c * f j k) = c * ∑ j : Fin N, ∑ k : Fin N, f j k := by
      intro c f; simp_rw [← Finset.mul_sum]
    rw [hadd2, hadd2, hadd2, hadd2, hadd2, hadd2, hadd2, hadd2]
    rw [hcmul2, hcmul2, hcmul2, hcmul2, hcmul2, hcmul2, hcmul2, hcmul2]
    linear_combination t1 + (1 / 2 : ℂ) * t2 + (1 / 2 : ℂ) * t3 - (1 / 2 : ℂ) * t4 -
      (1 / 4 : ℂ) * t5 - (1 / 4 : ℂ) * t6 - (1 / 2 : ℂ) * t7 - (1 / 4 : ℂ) * t8 -
      (1 / 4 : ℂ) * t9
  rw [hinner, ite_eq_right_iff.mpr fun h ↦ absurd h hndvd2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hndvdn2]
  simp_rw [hdvd_iff.1, hdvd_iff.2.1, hdvd_iff.2.2]
  by_cases hN4 : N = 4
  · subst hN4
    have hd4 : ((4 : ℕ) : ℤ) ∣ (4 : ℤ) := ⟨1, by norm_num⟩
    have hdn4 : ((4 : ℕ) : ℤ) ∣ (-4 : ℤ) := ⟨-1, by norm_num⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd4 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hdn4 h)]
    split_ifs <;> first | omega | ring
  · have hnd4 : ¬ (N : ℤ) ∣ 4 := hndvd4_of_ne4 hN4
    have hndn4 : ¬ (N : ℤ) ∣ (-4 : ℤ) := fun h ↦ hnd4 (Int.dvd_neg.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd4),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hndn4)]
    split_ifs <;> first | omega | ring

private lemma sum_triadic_sin_sq_mul_dftMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N) (i : Fin N) :
    ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
      ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
      if (m : ℕ) = 0 then 0
      else if N = 4 ∧ (m : ℕ) = 2 then 0
      else if (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N then -(1 / 2 : ℂ) * dftMode N m i
      else -(1 / 2 : ℂ) * dftMode N m i := by
  have hpos : 0 < N := by omega
  have : NeZero N := ⟨hpos.ne'⟩
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff : ∀ j k : Fin N,
      ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
      (2 * dftMode N m j - dftMode N m k - dftMode N m i) -
      ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
        (2 * dftMode N m j - dftMode N m k - dftMode N m i) := by
    intro j k
    have hpythC :
        ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) +
        ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
          thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq
        (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k - thinWaveCoord N 0 i)
    linear_combination (2 * dftMode N m j - dftMode N m k - dftMode N m i) * hpythC
  have hsplit_sum :
      ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
        ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
            thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
      ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
        (2 * dftMode N m j - dftMode N m k - dftMode N m i) -
      ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
        ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
            thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (2 * dftMode N m j - dftMode N m k - dftMode N m i) := by
    simp_rw [hdiff, Finset.sum_sub_distrib, mul_sub]
  have hsum_plain : ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
      (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
      (if (m : ℕ) = 0 then 1 else 0) - dftMode N m i := by
    have hd : ∑ j : Fin N, dftMode N m j = if (m : ℕ) = 0 then (N : ℂ) else 0 := by
      have hd0 := sum_exp_two_pi_mul_int_div N (m : ℤ)
      simp_rw [(dvd_iff_zero_or_two_of_fin hN m).1] at hd0
      exact hd0
    have hsplit2 : ∑ j : Fin N, ∑ k : Fin N, (2 * dftMode N m j - dftMode N m k - dftMode N m i) =
        2 * (N : ℂ) * (∑ j : Fin N, dftMode N m j) -
        (N : ℂ) * (∑ k : Fin N, dftMode N m k) - (N : ℂ) ^ 2 * dftMode N m i := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hsplit2, hd]
    split_ifs with hm0
    · have hm0_eq : m = (0 : Fin N) := Fin.ext hm0
      simp [hm0_eq, dftMode, hN0C]
      ring
    · have hinv2 : (N : ℂ)⁻¹ ^ 2 * (-((N : ℂ) ^ 2 * dftMode N m i)) = -dftMode N m i := by
        rw [mul_neg, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hN0C, one_pow, one_mul]
      linear_combination hinv2
  rw [hsplit_sum, hsum_plain, sum_triadic_cos_sq_mul_dftMode hN m i]
  by_cases hm0 : (m : ℕ) = 0
  · have hm0_eq : m = (0 : Fin N) := Fin.ext hm0
    simp [hm0_eq, dftMode]
  · split_ifs <;> first | omega | ring

private lemma jac_mulVec_basis_mode_theta {N : ℕ} (hN : 3 ≤ N) (K₁ K₂ : ℝ) (m i : Fin N)
    (c : Fin 3) :
    ((K₁ / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N,
        (2 * ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
            ((match (Sum.inr (Sum.inr j) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inr i) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)) -
         ((Real.sin (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
           (((match (Sum.inl j : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inl i : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)) +
            ((match (Sum.inr (Sum.inl j) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inl i) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)))) +
      ((K₂ / ((N : ℝ) ^ 2) : ℝ) : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
        (2 * ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
              thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
            (2 * (match (Sum.inr (Sum.inr j) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inr k) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inr i) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)) -
         ((Real.sin (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
              thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
           ((2 * (match (Sum.inl j : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inl k : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inl i : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)) +
            (2 * (match (Sum.inr (Sum.inl j) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inl k) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0) -
             (match (Sum.inr (Sum.inl i) : Fin N ⊕ Fin N ⊕ Fin N), c with
              | Sum.inl x, 0 => dftMode N m x | Sum.inr (Sum.inl x), 1 => dftMode N m x
              | Sum.inr (Sum.inr x), 2 => dftMode N m x | _, _ => 0)))) =
      dftBlockDiagMatrix N 0 K₁ K₂ m 2 c * dftMode N m i := by
  rcases c with ⟨c, hc⟩
  interval_cases c
  · simp only [Fin.zero_eta, Fin.isValue, sub_self, mul_zero, add_zero, zero_sub,
      Finset.sum_neg_distrib, mul_neg]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, mul_assoc (K₁ : ℂ), mul_assoc (K₂ : ℂ),
      sum_sin_sq_mul_dftMode hN m i, sum_triadic_sin_sq_mul_dftMode hN m i]
    simp only [dftBlockDiagMatrix, Matrix.of_apply]
    split_ifs <;> ring
  · simp only [Fin.mk_one, Fin.isValue, sub_self, mul_zero, zero_add, zero_sub,
      Finset.sum_neg_distrib, mul_neg]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, mul_assoc (K₁ : ℂ), mul_assoc (K₂ : ℂ),
      sum_sin_sq_mul_dftMode hN m i, sum_triadic_sin_sq_mul_dftMode hN m i]
    simp only [dftBlockDiagMatrix, Matrix.of_apply]
    split_ifs <;> ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, add_zero, mul_zero, sub_zero]
    simp_rw [mul_assoc (2 : ℂ), ← Finset.mul_sum]
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    have hk1 := sum_cos_sq_mul_dftMode hN m i
    have hk2 := sum_triadic_cos_sq_mul_dftMode hN m i
    have hlhs : (K₁ : ℂ) * (N : ℂ)⁻¹ * ((2 : ℂ) * ∑ j : Fin N,
        ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (dftMode N m j - dftMode N m i)) +
      (K₂ : ℂ) * (N : ℂ)⁻¹ ^ 2 * ((2 : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
        ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
            thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (2 * dftMode N m j - dftMode N m k - dftMode N m i)) =
      2 * (K₁ : ℂ) * ((N : ℂ)⁻¹ * ∑ j : Fin N,
        ((Real.cos (thinWaveCoord N 0 j - thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (dftMode N m j - dftMode N m i)) +
      2 * (K₂ : ℂ) * ((N : ℂ)⁻¹ ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
        ((Real.cos (2 * thinWaveCoord N 0 j - thinWaveCoord N 0 k -
            thinWaveCoord N 0 i) ^ 2 : ℝ) : ℂ) *
          (2 * dftMode N m j - dftMode N m k - dftMode N m i)) := by ring
    rw [hlhs, hk1, hk2]
    simp only [dftBlockDiagMatrix, Matrix.of_apply]
    split_ifs <;> ring

private lemma jac_mulVec_basis_mode {N : ℕ} (hN : 3 ≤ N) (J K₁ K₂ : ℝ) (m : Fin N)
    (c : Fin 3) :
    ((LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
        (thinWaveJacCLM N J K₁ K₂).toLinearMap).map (algebraMap ℝ ℂ)).mulVec
      (fun idx ↦ match idx, c with
        | Sum.inl j, 0 => dftMode N m j
        | Sum.inr (Sum.inl j), 1 => dftMode N m j
        | Sum.inr (Sum.inr j), 2 => dftMode N m j
        | _, _ => 0) =
      fun idx ↦ match idx with
        | Sum.inl i => dftBlockDiagMatrix N J K₁ K₂ m 0 c * dftMode N m i
        | Sum.inr (Sum.inl i) => dftBlockDiagMatrix N J K₁ K₂ m 1 c * dftMode N m i
        | Sum.inr (Sum.inr i) => dftBlockDiagMatrix N J K₁ K₂ m 2 c * dftMode N m i := by
  rw [toMatrix_thinWaveJacCLM_mulVec]
  ext idx
  rcases idx with i | i | i
  · rcases c with ⟨c, hc⟩
    interval_cases c
    · simp only [Fin.zero_eta, Fin.isValue, sub_self, mul_zero, sub_zero, Complex.ofReal_div,
        Complex.ofReal_natCast]
      rw [div_eq_mul_inv, mul_assoc, sum_cos_sq_mul_dftMode hN m i]
      simp only [dftBlockDiagMatrix, Matrix.of_apply]
      split_ifs <;> ring
    · simp [dftBlockDiagMatrix]
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, mul_zero, zero_sub,
        Finset.sum_neg_distrib, mul_neg, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [div_eq_mul_inv, mul_assoc, sum_sin_sq_mul_dftMode hN m i]
      simp only [dftBlockDiagMatrix, Matrix.of_apply]
      split_ifs <;> ring
  · rcases c with ⟨c, hc⟩
    interval_cases c
    · simp [dftBlockDiagMatrix]
    · simp only [Fin.mk_one, Fin.isValue, sub_self, mul_zero, sub_zero, Complex.ofReal_div,
        Complex.ofReal_natCast]
      rw [div_eq_mul_inv, mul_assoc, sum_cos_sq_mul_dftMode hN m i]
      simp only [dftBlockDiagMatrix, Matrix.of_apply]
      split_ifs <;> ring
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, mul_zero, zero_sub,
        Finset.sum_neg_distrib, mul_neg, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [div_eq_mul_inv, mul_assoc, sum_sin_sq_mul_dftMode hN m i]
      simp only [dftBlockDiagMatrix, Matrix.of_apply]
      split_ifs <;> ring
  · have ht := jac_mulVec_basis_mode_theta hN K₁ K₂ m i c
    have hd : dftBlockDiagMatrix N 0 K₁ K₂ m 2 c = dftBlockDiagMatrix N J K₁ K₂ m 2 c := by
      rcases c with ⟨c, hc⟩; interval_cases c <;> simp [dftBlockDiagMatrix]
    rwa [hd] at ht

private noncomputable def fullDFTPerm (N : ℕ) :
    Matrix (Fin N ⊕ Fin N ⊕ Fin N) (Fin N × Fin 3) ℂ :=
  Matrix.of fun idx p ↦ match idx, p.2 with
    | Sum.inl j, 0 => dftMatrixC N j p.1
    | Sum.inr (Sum.inl j), 1 => dftMatrixC N j p.1
    | Sum.inr (Sum.inr j), 2 => dftMatrixC N j p.1
    | _, _ => 0

private noncomputable def fullDFTInvPerm (N : ℕ) :
    Matrix (Fin N × Fin 3) (Fin N ⊕ Fin N ⊕ Fin N) ℂ :=
  Matrix.of fun p idx ↦ match p.2, idx with
    | 0, Sum.inl j => dftInvMatrixC N p.1 j
    | 1, Sum.inr (Sum.inl j) => dftInvMatrixC N p.1 j
    | 2, Sum.inr (Sum.inr j) => dftInvMatrixC N p.1 j
    | _, _ => 0

private lemma fullDFTInvPerm_mul_fullDFTPerm (N : ℕ) [NeZero N] :
    fullDFTInvPerm N * fullDFTPerm N = 1 := by
  ext ⟨m, r⟩ ⟨m', c⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fintype.sum_sum_type]
  have hdft : ∑ x : Fin N, dftInvMatrixC N m x * dftMatrixC N x m' =
      if m = m' then 1 else 0 := by
    have h := congrFun (congrFun (dftInvMatrixC_mul_dftMatrixC N) m) m'
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  fin_cases r <;> fin_cases c <;> simp [fullDFTInvPerm, fullDFTPerm, hdft]

private lemma fullDFTPerm_col_eq (N : ℕ) (m : Fin N) (c : Fin 3) :
    (fun k : Fin N ⊕ Fin N ⊕ Fin N ↦ fullDFTPerm N k (m, c)) = fun k ↦
      match k, c with
      | Sum.inl j, 0 => dftMode N m j
      | Sum.inr (Sum.inl j), 1 => dftMode N m j
      | Sum.inr (Sum.inr j), 2 => dftMode N m j
      | _, _ => 0 := by
  ext k
  rcases k with j | j | j <;> fin_cases c <;> simp [fullDFTPerm, dftMatrixC]

private lemma jac_mul_fullDFTPerm {N : ℕ} (hN : 3 ≤ N) (J K₁ K₂ : ℝ) :
    ((LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap).map (algebraMap ℝ ℂ)) * fullDFTPerm N =
      fullDFTPerm N *
        (Matrix.reindex (Equiv.prodComm (Fin 3) (Fin N)) (Equiv.prodComm (Fin 3) (Fin N))
          (Matrix.blockDiagonal (dftBlockDiagMatrix N J K₁ K₂))) := by
  ext idx ⟨m, c⟩
  have hcol :
      (((LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
        (thinWaveJacCLM N J K₁ K₂).toLinearMap).map (algebraMap ℝ ℂ)) * fullDFTPerm N)
        idx (m, c) =
      (((LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
        (thinWaveJacCLM N J K₁ K₂).toLinearMap).map (algebraMap ℝ ℂ)).mulVec
          fun k ↦ fullDFTPerm N k (m, c)) idx := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, fullDFTPerm_col_eq N m c, congrFun (jac_mulVec_basis_mode hN J K₁ K₂ m c) idx]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.reindex_apply, Equiv.prodComm_symm,
    fullDFTPerm, Matrix.of_apply, dftMatrixC]
  rcases idx with i | i | i
  · rw [Finset.sum_eq_single m (fun m' _ hmm' ↦ by
        simp [Matrix.blockDiagonal_apply_ne _ _ _ hmm'])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [Fin.sum_univ_three, Matrix.blockDiagonal_apply_eq, mul_comm]
  · rw [Finset.sum_eq_single m (fun m' _ hmm' ↦ by
        simp [Matrix.blockDiagonal_apply_ne _ _ _ hmm'])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [Fin.sum_univ_three, Matrix.blockDiagonal_apply_eq, mul_comm]
  · rw [Finset.sum_eq_single m (fun m' _ hmm' ↦ by
        simp [Matrix.blockDiagonal_apply_ne _ _ _ hmm'])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [Fin.sum_univ_three, Matrix.blockDiagonal_apply_eq, mul_comm]

/-- Complex characteristic polynomial of `thinWaveJacCLM N J K₁ K₂` equals the product of the
characteristic polynomials of the $N$ explicit $3 \times 3$ Fourier mode blocks for every
$N \ge 3$. -/
theorem map_charpoly_thinWaveJacCLM {N : ℕ} (hN : 3 ≤ N) (J K₁ K₂ : ℝ) :
    (thinWaveJacCLM N J K₁ K₂).toLinearMap.charpoly.map (algebraMap ℝ ℂ) =
      ∏ m : Fin N, (dftBlockDiagMatrix N J K₁ K₂ m).charpoly := by
  have : NeZero N := ⟨by omega⟩
  let A : Matrix (Fin N ⊕ Fin N ⊕ Fin N) (Fin N ⊕ Fin N ⊕ Fin N) ℝ :=
    LinearMap.toMatrix (thinWaveBaseBasis N) (thinWaveBaseBasis N)
      (thinWaveJacCLM N J K₁ K₂).toLinearMap
  let B : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℂ :=
    Matrix.reindex (Equiv.prodComm (Fin 3) (Fin N)) (Equiv.prodComm (Fin 3) (Fin N))
      (Matrix.blockDiagonal (dftBlockDiagMatrix N J K₁ K₂))
  let P : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℂ :=
    Matrix.reindex (sum3ToProdEquiv N) (Equiv.refl _) (fullDFTPerm N)
  let Q : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℂ :=
    Matrix.reindex (Equiv.refl _) (sum3ToProdEquiv N) (fullDFTInvPerm N)
  have hPQ : Q * P = 1 := by
    ext x y
    simp only [Q, P, Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply,
      Matrix.submatrix_apply]
    have hcomp := (sum3ToProdEquiv N).symm.sum_comp
      (fun k ↦ fullDFTInvPerm N x k * fullDFTPerm N k y)
    rw [hcomp]
    simpa [Matrix.mul_apply] using congrFun (congrFun (fullDFTInvPerm_mul_fullDFTPerm N) x) y
  have hQP : P * Q = 1 := mul_eq_one_comm.2 hPQ
  let Ar : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℂ :=
    Matrix.reindex (sum3ToProdEquiv N) (sum3ToProdEquiv N) (A.map (algebraMap ℝ ℂ))
  have hArP : Ar * P = P * B := by
    have hmul := jac_mul_fullDFTPerm hN J K₁ K₂
    ext x y
    simp only [Ar, P, Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply,
      Matrix.submatrix_apply]
    have hxy := congrFun (congrFun hmul ((sum3ToProdEquiv N).symm x)) y
    rw [Matrix.mul_apply, Matrix.mul_apply] at hxy
    have hL := (sum3ToProdEquiv N).symm.sum_comp
      (fun k ↦ (A.map (algebraMap ℝ ℂ)) ((sum3ToProdEquiv N).symm x) k * fullDFTPerm N k y)
    rw [hL]
    exact hxy
  have hsim : Ar = P * B * Q := by
    calc
      Ar = Ar * (P * Q) := by rw [hQP, Matrix.mul_one]
      _ = (Ar * P) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = (P * B) * Q := by rw [hArP]
  have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = B.charpoly := by
    have h1 : Ar.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly :=
      Matrix.charpoly_reindex (sum3ToProdEquiv N) (A.map (algebraMap ℝ ℂ))
    rw [← h1, hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (thinWaveJacCLM N J K₁ K₂).toLinearMap (thinWaveBaseBasis N),
    ← Matrix.charpoly_map, hchar]
  have hB : B.charpoly = (Matrix.blockDiagonal (dftBlockDiagMatrix N J K₁ K₂)).charpoly :=
    Matrix.charpoly_reindex _ _
  rw [hB, Matrix.charpoly]
  have hcharmat : (Matrix.blockDiagonal (dftBlockDiagMatrix N J K₁ K₂)).charmatrix =
      Matrix.blockDiagonal (fun m ↦ (dftBlockDiagMatrix N J K₁ K₂ m).charmatrix) := by
    ext ⟨r, m⟩ ⟨c, m'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply,
      Prod.ext_iff]
    by_cases hmm : m = m'
    · subst hmm
      by_cases hrc : r = c <;> simp [hrc]
    · simp [hmm]
  rw [hcharmat, Matrix.det_blockDiagonal]
  rfl

end Papers.arxiv_2504_16599
