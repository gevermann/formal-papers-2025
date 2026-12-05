module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16368.PositiveUnitalMaps
public import PaperLib.Analysis.Matrix.CompactSVD

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Characterization of Unital Kadison–Schwarz Qubit Maps

Formalization of the first half of Section 4 of *Unital Kadison-Schwarz Maps*
(`arXiv:2509.16368v1`): the exact Pauli-coordinate necessary and sufficient characterization of
unital Kadison–Schwarz maps on $M_2(\mathbb{C})$ (Theorem 4.1, Eqs. 4.1–4.2), its bistochastic
($\boldsymbol{\lambda} = 0$) specialization (Remark 4.2), and the two-sided King–Ruskai
singular-value reduction to diagonal Bloch parameters $\mathbf{k} = (k_1, k_2, k_3)$.

## Main declarations

- `Papers.arxiv_2509_16368.isKadisonSchwarz_realUnitalPauliMap_iff`: Theorem 4.1 (Eqs. 4.1–4.2),
  the general Pauli-coordinate iff characterization of real-parameterized unital Kadison–Schwarz
  maps on $M_2(\mathbb{C})$.
- `Papers.arxiv_2509_16368.isKadisonSchwarz_unital_iff`: full unital map version including
  reality of $\boldsymbol{\lambda}$ and $T$.
- `Papers.arxiv_2509_16368.isKadisonSchwarz_bistochastic_iff`: Remark 4.2, the
  $\boldsymbol{\lambda} = 0$ specialization.
- `Papers.arxiv_2509_16368.pauliRotation_conj_realPauli`,
  `Papers.arxiv_2509_16368.realUnitalPauliMap_unitaryConj`: action of unitary conjugation via the
  adjoint $U(2) \to \mathrm{SO}(3)$ homomorphism `TauCeti.pauliRotation`.
- `Papers.arxiv_2509_16368.exists_twoSided_unitaryConj_diagonal`: King–Ruskai two-sided unitary
  SVD normal form $\Phi(x) = U \Phi_{\boldsymbol{\lambda}', \mathbf{k}}(V x V^*) U^*$ with
  preserved $\|\boldsymbol{\lambda}'\| = \|\boldsymbol{\lambda}\|$ and
  `IsKadisonSchwarz Φ ↔ IsKadisonSchwarz Φ'`.

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 4, Theorem 4.1 / `\label{KS1}`, Eqs. (4.1)–(4.8) (lines 343–379):
    `isKadisonSchwarz_realUnitalPauliMap_iff`, `isKadisonSchwarz_unital_iff`.
  - Section 4, Remark 4.2 (lines 381–382): `isKadisonSchwarz_bistochastic_iff`.
  - Section 4, SVD diagonalization (lines 384–408): `exists_twoSided_unitaryConj_diagonal`.

## Formalization Notes

- In Section 4, lines 388–403, the text writes one-sided unitary conjugation $U \Phi U^*$ to
  diagonalize a general real $3 \times 3$ matrix $T$; diagonalizing an arbitrary real matrix $T$
  via singular value decomposition requires two-sided unitary conjugation
  $x \mapsto U \Phi(V x V^*) U^*$ (proven in `exists_twoSided_unitaryConj_diagonal`; the symmetry
  obstruction to one-sided conjugation is proved in `ExamplesAndErrata.lean`).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_16368

/-! ### Theorem 4.1: General Pauli-coordinate characterization of unital KS maps -/

section Theorem41

/-- Hermitian norm squared $\sum_{i=1}^3 |v_i|^2 = \sum_{i=1}^3 \overline{v_i} v_i$. -/
def cvecNormSq (v : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, ‖v i‖ ^ 2

/-- Definitional unfolding of `cvecNormSq`. -/
theorem cvecNormSq_def (v : Fin 3 → ℂ) : cvecNormSq v = ∑ i : Fin 3, ‖v i‖ ^ 2 := rfl

private lemma complex_mul_conj_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_cvecNormSq_eq (v : Fin 3 → ℂ) :
    (cvecNormSq v : ℂ) = dotProduct (fun i ↦ star (v i)) v := by
  rw [cvecNormSq_def, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (complex_mul_conj_eq_norm_sq (v i)).symm

private lemma crossProduct_conj_pair {u v : Fin 3 → ℂ} (huv : ∀ a : Fin 3, star (u a) = v a)
    (i : Fin 3) :
    star (crossProduct u v i) = -crossProduct u v i := by
  have hvu (a : Fin 3) : star (v a) = u a := by rw [← huv a, star_star]
  fin_cases i <;>
    simp [cross_apply, huv, hvu] <;>
    ring

private lemma crossProduct_swap {u v : Fin 3 → ℂ} (i : Fin 3) :
    crossProduct v u i = -crossProduct u v i := by
  fin_cases i <;>
    simp [cross_apply] <;>
    ring

private lemma vC_im_eq_zero (lam : EuclideanSpace ℝ (Fin 3)) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (w : Fin 3 → ℂ) (i : Fin 3) :
    let lamC : Fin 3 → ℂ := fun a ↦ (lam a : ℂ)
    let wbar : Fin 3 → ℂ := fun a ↦ star (w a)
    let Tw : Fin 3 → ℂ := fun a ↦ ∑ j : Fin 3, (T a j : ℂ) * w j
    let Twbar : Fin 3 → ℂ := fun a ↦ ∑ j : Fin 3, (T a j : ℂ) * wbar j
    (Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) -
      dotProduct lamC wbar * Tw i - dotProduct lamC w * Twbar i).im = 0 := by
  intro lamC wbar Tw Twbar
  have hTw_conj (a : Fin 3) : star (Tw a) = Twbar a := by
    simp only [Tw, Twbar, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, wbar]
  have hTwbar_conj (a : Fin 3) : star (Twbar a) = Tw a := by
    rw [← hTw_conj a, star_star]
  have hdot_conj : star (dotProduct lamC w) = dotProduct lamC wbar := by
    simp only [dotProduct, star_sum, star_mul', lamC, Complex.star_def, Complex.conj_ofReal, wbar]
  have hdotbar_conj : star (dotProduct lamC wbar) = dotProduct lamC w := by
    rw [← hdot_conj, star_star]
  have hc1 : star (crossProduct Tw Twbar i) = -crossProduct Tw Twbar i :=
    crossProduct_conj_pair hTw_conj i
  have hc2 : star (∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) =
      -(∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', crossProduct_conj_pair (u := w) (v := wbar) (fun _ ↦ rfl) j,
      Complex.star_def, Complex.conj_ofReal]
    ring
  have hI : star (Complex.I : ℂ) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have hconj : star (Complex.I * (crossProduct Tw Twbar i -
      ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) -
      dotProduct lamC wbar * Tw i - dotProduct lamC w * Twbar i) =
      Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) -
        dotProduct lamC wbar * Tw i - dotProduct lamC w * Twbar i := by
    rw [star_sub, star_sub, star_mul', star_sub, hc1, hc2, hI,
      star_mul', hTw_conj, hdotbar_conj, star_mul', hTwbar_conj, hdot_conj]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- Algebraic expansion of $\Phi(x^* x) - \Phi(x)^* \Phi(x)$ in Pauli coordinates for
$\Phi = \mathrm{realUnitalPauliMap}\,\boldsymbol{\lambda}\,T$. -/
theorem realUnitalPauliMap_ks_diff (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (w₀ : ℂ) (w : Fin 3 → ℂ) :
    let Φ := realUnitalPauliMap lam T
    let lamC : Fin 3 → ℂ := fun i ↦ (lam i : ℂ)
    let wbar : Fin 3 → ℂ := fun i ↦ star (w i)
    let Tw : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j
    let Twbar : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * wbar j
    let lamDotW : ℂ := dotProduct lamC w
    let lamDotWbar : ℂ := dotProduct lamC wbar
    let sR : ℝ :=
      ‖w₀‖ ^ 2 + cvecNormSq w - ‖w₀ + lamDotW‖ ^ 2 - cvecNormSq Tw +
        (dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
          Complex.I * crossProduct w wbar i)).re
    let vC : Fin 3 → ℂ := fun i ↦
      Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) -
        lamDotWbar * Tw i - lamDotW * Twbar i
    let vR : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (vC i).re)
    Φ (star (pauliCombine w₀ w) * pauliCombine w₀ w) -
      star (Φ (pauliCombine w₀ w)) * Φ (pauliCombine w₀ w) = realPauli sR vR := by
  intro Φ lamC wbar Tw Twbar lamDotW lamDotWbar sR vC vR
  have hΦx : Φ (pauliCombine w₀ w) = pauliCombine (w₀ + lamDotW) Tw := by
    simp only [Φ, realUnitalPauliMap_pauliCombine, lamDotW, dotProduct, lamC, Tw]
  have hΦsx : star (Φ (pauliCombine w₀ w)) = pauliCombine (star w₀ + lamDotWbar) Twbar := by
    rw [hΦx, star_pauliCombine]
    congr 1
    · simp only [star_add, lamDotW, lamDotWbar, dotProduct, star_sum, star_mul', lamC,
        Complex.star_def, Complex.conj_ofReal, wbar]
    · ext i
      simp only [Tw, Twbar, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, wbar]
  have hTw_conj (i : Fin 3) : star (Tw i) = Twbar i := by
    simp only [Tw, Twbar, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, wbar]
  have hdot_conj : star lamDotW = lamDotWbar := by
    simp only [lamDotW, lamDotWbar, dotProduct, star_sum, star_mul', lamC,
      Complex.star_def, Complex.conj_ofReal, wbar]
  have hs_real : (dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
      Complex.I * crossProduct w wbar i)).im = 0 := by
    have hconj : star (dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
        Complex.I * crossProduct w wbar i)) =
        dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
          Complex.I * crossProduct w wbar i) := by
      simp only [dotProduct]
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul']
      have hlam_s : star (lamC i) = lamC i := by
        simp [lamC]
      have hterm_s : star (star w₀ * w i + w₀ * wbar i - Complex.I * crossProduct w wbar i) =
          star w₀ * w i + w₀ * wbar i - Complex.I * crossProduct w wbar i := by
        have hwbar : star (wbar i) = w i := star_star (w i)
        have hI : star (Complex.I : ℂ) = -Complex.I := by
          rw [Complex.star_def, Complex.conj_I]
        rw [star_sub, star_add, star_mul', star_mul', star_mul', star_star, hwbar, hI,
          crossProduct_conj_pair (u := w) (v := wbar) (fun _ ↦ rfl) i]
        ring
      rw [hlam_s, hterm_s, mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hv_real (i : Fin 3) : (vC i).im = 0 := vC_im_eq_zero lam T w i
  have hs_cast : (sR : ℂ) =
      (star w₀ * w₀ + dotProduct (fun i ↦ star (w i)) w +
        ∑ i : Fin 3, lamC i * (star w₀ * w i + w₀ * wbar i - Complex.I * crossProduct w wbar i)) -
      ((star w₀ + lamDotWbar) * (w₀ + lamDotW) + dotProduct Twbar Tw) := by
    have hsC : ((dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
        Complex.I * crossProduct w wbar i)).re : ℂ) =
        dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
          Complex.I * crossProduct w wbar i) :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hs_real)
    dsimp only [sR]
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_add, hsC,
      ← complex_mul_conj_eq_norm_sq w₀, ← complex_mul_conj_eq_norm_sq (w₀ + lamDotW),
      complex_cvecNormSq_eq w, complex_cvecNormSq_eq Tw]
    have hprod1 : star (w₀ + lamDotW) * (w₀ + lamDotW) =
        (star w₀ + lamDotWbar) * (w₀ + lamDotW) := by
      rw [star_add, hdot_conj]
    have hprod2 : dotProduct (fun i ↦ star (Tw i)) Tw = dotProduct Twbar Tw := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hTw_conj]
    rw [hprod1, hprod2]
    dsimp only [dotProduct]
    ring
  have hv_cast (i : Fin 3) : (vR i : ℂ) = vC i := by
    change ((vC i).re : ℂ) = vC i
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hv_real i))
  rw [star_pauliCombine_mul_pauliCombine, realUnitalPauliMap_pauliCombine]
  rw [hΦsx, hΦx, pauliCombine_mul_pauliCombine, realPauli_def]
  have hsub : ∀ (a₀ b₀ : ℂ) (a b : Fin 3 → ℂ),
      pauliCombine a₀ a - pauliCombine b₀ b = pauliCombine (a₀ - b₀) (a - b) := by
    intro a₀ b₀ a b
    simp [pauliCombine_def, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hsub]
  congr 1
  · rw [hs_cast]
  · ext i
    rw [hv_cast i]
    dsimp only [Pi.sub_apply, vC]
    rw [crossProduct_swap (u := Tw) (v := Twbar) i]
    dsimp only [lamDotW, lamDotWbar, dotProduct, lamC, wbar, Tw, Twbar]
    simp only [Fin.sum_univ_three]
    ring

/-- **Pauli Characterization of Unital Kadison–Schwarz Maps**:
a real-parameterized unital qubit map `Φ = realUnitalPauliMap lam T` is a Kadison–Schwarz map if and
only if for all `w₀ : ℂ` and `w : Fin 3 → ℂ`, both the trace-component inequality `0 ≤ sRHS` and the
Bloch-vector norm inequality `√(cvecNormSq vC) ≤ sRHS` hold. -/
theorem isKadisonSchwarz_realUnitalPauliMap_iff (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsKadisonSchwarz (realUnitalPauliMap lam T) ↔
      ∀ (w₀ : ℂ) (w : Fin 3 → ℂ),
        let lamC : Fin 3 → ℂ := fun i ↦ (lam i : ℂ)
        let wbar : Fin 3 → ℂ := fun i ↦ star (w i)
        let Tw : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j
        let Twbar : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * wbar j
        let lamDotW : ℂ := dotProduct lamC w
        let lamDotWbar : ℂ := dotProduct lamC wbar
        let sRHS : ℝ :=
          ‖w₀‖ ^ 2 + cvecNormSq w - ‖w₀ + lamDotW‖ ^ 2 - cvecNormSq Tw +
            (dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
              Complex.I * crossProduct w wbar i)).re
        let vC : Fin 3 → ℂ := fun i ↦
          Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j) -
            lamDotWbar * Tw i - lamDotW * Twbar i
        0 ≤ sRHS ∧ √(cvecNormSq vC) ≤ sRHS := by
  constructor
  · intro hKS w₀ w
    have hdiff := realUnitalPauliMap_ks_diff lam T w₀ w
    have hnonneg : (0 : QubitMat) ≤
        realUnitalPauliMap lam T (star (pauliCombine w₀ w) * pauliCombine w₀ w) -
        star (realUnitalPauliMap lam T (pauliCombine w₀ w)) *
          realUnitalPauliMap lam T (pauliCombine w₀ w) :=
      sub_nonneg.mpr (hKS.schwarz (pauliCombine w₀ w))
    rw [hdiff, realPauli_nonneg_iff] at hnonneg
    dsimp only at hnonneg ⊢
    set vC : Fin 3 → ℂ := fun i ↦
      Complex.I * (crossProduct (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j)
        (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * star (w j)) i -
        ∑ j : Fin 3, (T i j : ℂ) * crossProduct w (fun k ↦ star (w k)) j) -
        dotProduct (fun i ↦ (lam i : ℂ)) (fun k ↦ star (w k)) *
          (∑ j : Fin 3, (T i j : ℂ) * w j) -
        dotProduct (fun i ↦ (lam i : ℂ)) w * (∑ j : Fin 3, (T i j : ℂ) * star (w j))
    have hv_real (i : Fin 3) : (vC i).im = 0 := vC_im_eq_zero lam T w i
    have hnorm_eq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (vC i).re)‖ =
        √(cvecNormSq vC) := by
      rw [EuclideanSpace.norm_eq, cvecNormSq_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
      have hre : ‖vC i‖ ^ 2 = (vC i).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hv_real i, mul_zero, add_zero, sq]
      exact hre.symm
    rw [hnorm_eq] at hnonneg
    exact ⟨le_trans (Real.sqrt_nonneg _) hnonneg, hnonneg⟩
  · intro hcond
    refine ⟨isUnitalMap_realUnitalPauliMap lam T, fun X ↦ ?_⟩
    obtain ⟨⟨w₀, w⟩, rfl⟩ := pauliEquiv.surjective X
    rw [pauliEquiv_apply, ← sub_nonneg, realUnitalPauliMap_ks_diff, realPauli_nonneg_iff]
    have hbound := (hcond w₀ w).2
    dsimp only at hbound ⊢
    set vC : Fin 3 → ℂ := fun i ↦
      Complex.I * (crossProduct (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j)
        (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * star (w j)) i -
        ∑ j : Fin 3, (T i j : ℂ) * crossProduct w (fun k ↦ star (w k)) j) -
        dotProduct (fun i ↦ (lam i : ℂ)) (fun k ↦ star (w k)) *
          (∑ j : Fin 3, (T i j : ℂ) * w j) -
        dotProduct (fun i ↦ (lam i : ℂ)) w * (∑ j : Fin 3, (T i j : ℂ) * star (w j))
    have hle : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (vC i).re)‖ ≤ √(cvecNormSq vC) := by
      rw [EuclideanSpace.norm_eq, cvecNormSq_def]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
      have habs : |(vC i).re| ≤ ‖vC i‖ := Complex.abs_re_le_norm (vC i)
      have hsq : |(vC i).re| ^ 2 ≤ ‖vC i‖ ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (vC i).re, norm_nonneg (vC i)]) habs
      simpa [sq_abs] using hsq
    exact le_trans hle hbound

/-- A unital linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is a Kadison–Schwarz map if and
only if its Bloch shift $\boldsymbol{\lambda}$ and Bloch matrix $T$ have real entries and satisfy
the Pauli-coordinate trace and Bloch-norm inequalities for all
$w_0 \in \mathbb{C}, \mathbf{w} \in \mathbb{C}^3$. -/
theorem isKadisonSchwarz_unital_iff {Φ : QubitMat →ₗ[ℂ] QubitMat} (h1 : IsUnitalMap Φ) :
    IsKadisonSchwarz Φ ↔
      (∀ i : Fin 3, (pauliLambda Φ i).im = 0) ∧
      (∀ i j : Fin 3, (pauliMatrix Φ i j).im = 0) ∧
      ∀ (w₀ : ℂ) (w : Fin 3 → ℂ),
        let lamC : Fin 3 → ℂ := fun i ↦ ((pauliLambda Φ i).re : ℂ)
        let wbar : Fin 3 → ℂ := fun i ↦ star (w i)
        let Tw : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, ((pauliMatrix Φ i j).re : ℂ) * w j
        let Twbar : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, ((pauliMatrix Φ i j).re : ℂ) * wbar j
        let lamDotW : ℂ := dotProduct lamC w
        let lamDotWbar : ℂ := dotProduct lamC wbar
        let sRHS : ℝ :=
          ‖w₀‖ ^ 2 + cvecNormSq w - ‖w₀ + lamDotW‖ ^ 2 - cvecNormSq Tw +
            (dotProduct lamC (fun i ↦ star w₀ * w i + w₀ * wbar i -
              Complex.I * crossProduct w wbar i)).re
        let vC : Fin 3 → ℂ := fun i ↦
          Complex.I * (crossProduct Tw Twbar i -
            ∑ j : Fin 3, ((pauliMatrix Φ i j).re : ℂ) * crossProduct w wbar j) -
            lamDotWbar * Tw i - lamDotW * Twbar i
        0 ≤ sRHS ∧ √(cvecNormSq vC) ≤ sRHS := by
  let lam : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (pauliLambda Φ i).re)
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (pauliMatrix Φ i j).re
  constructor
  · intro hKS
    obtain ⟨hlam, hT⟩ := real_params_of_adjointPreserving_unital h1 hKS.map_star
    have hΦ : Φ = realUnitalPauliMap lam T := by
      conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
      rw [realUnitalPauliMap_def]
      congr 1
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hlam i))).symm
      · ext i j
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hT i j))).symm
    have hiff := (isKadisonSchwarz_realUnitalPauliMap_iff lam T).mp (hΦ ▸ hKS)
    exact ⟨hlam, hT, fun w₀ w ↦ hiff w₀ w⟩
  · rintro ⟨hlam, hT, hcond⟩
    have hΦ : Φ = realUnitalPauliMap lam T := by
      conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
      rw [realUnitalPauliMap_def]
      congr 1
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hlam i))).symm
      · ext i j
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hT i j))).symm
    rw [hΦ, isKadisonSchwarz_realUnitalPauliMap_iff]
    exact fun w₀ w ↦ hcond w₀ w

/-- **Bistochastic Reduction ($\boldsymbol{\lambda} = 0$)**: when $\boldsymbol{\lambda} = 0$, the
Pauli-coordinate Kadison–Schwarz characterization specializes to the bistochastic condition
$\|T \mathbf{w}\|^2 \le \|\mathbf{w}\|^2$ and
$\|[T\mathbf{w}, T\overline{\mathbf{w}}] - T[\mathbf{w}, \overline{\mathbf{w}}]\| \le
\|\mathbf{w}\|^2 - \|T\mathbf{w}\|^2$. -/
theorem isKadisonSchwarz_bistochastic_iff (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsKadisonSchwarz (realUnitalPauliMap 0 T) ↔
      ∀ w : Fin 3 → ℂ,
        let wbar : Fin 3 → ℂ := fun i ↦ star (w i)
        let Tw : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j
        let Twbar : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * wbar j
        let diffCross : Fin 3 → ℂ := fun i ↦
          Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j)
        cvecNormSq Tw ≤ cvecNormSq w ∧
          √(cvecNormSq diffCross) ≤ cvecNormSq w - cvecNormSq Tw := by
  rw [isKadisonSchwarz_realUnitalPauliMap_iff]
  simp only [PiLp.zero_apply, Complex.ofReal_zero, dotProduct, zero_mul, Finset.sum_const_zero,
    add_zero, Complex.zero_re, sub_zero]
  constructor
  · intro h w
    have h0 := h 0 w
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      sub_zero] at h0
    exact ⟨sub_nonneg.mp h0.1, h0.2⟩
  · intro h w₀ w
    have hw := h w
    refine ⟨?_, ?_⟩
    · have : ‖w₀‖ ^ 2 + cvecNormSq w - ‖w₀‖ ^ 2 -
          cvecNormSq (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j) =
          cvecNormSq w - cvecNormSq (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j) := by
        ring
      rw [this]
      exact sub_nonneg.mpr hw.1
    · have : ‖w₀‖ ^ 2 + cvecNormSq w - ‖w₀‖ ^ 2 -
          cvecNormSq (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j) =
          cvecNormSq w - cvecNormSq (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j) := by
        ring
      rw [this]
      exact hw.2

end Theorem41

/-! ### King–Ruskai two-sided unitary singular-value diagonalization -/

section SVDDiagonalization

private lemma realPauli_zero_eq_pauli (r : Fin 3 → ℝ) :
    realPauli 0 ((WithLp.equiv 2 (Fin 3 → ℝ)).symm r) = CStarMatrix.ofMatrix (TauCeti.pauli r) :=
  realPauli_zero_eq_ofMatrix_pauli ((WithLp.equiv 2 (Fin 3 → ℝ)).symm r)

private lemma realPauli_eq_one_add_pauli (r₀ : ℝ) (r : Fin 3 → ℝ) :
    realPauli r₀ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm r) =
      (r₀ : ℂ) • (1 : QubitMat) + CStarMatrix.ofMatrix (TauCeti.pauli r) := by
  rw [← realPauli_zero_eq_pauli r, realPauli_def, realPauli_def, pauliCombine_def,
    pauliCombine_def]
  simp

/-- Every element of `unitary QubitMat` maps to a $2 \times 2$ unitary matrix. -/
theorem mem_unitaryGroup_ofMatrix_symm (U : unitary QubitMat) :
    CStarMatrix.ofMatrix.symm (U : QubitMat) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h := Unitary.mul_star_self_of_mem U.2
  have hsymm := congrArg CStarMatrix.ofMatrix.symm h
  rwa [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at hsymm

/-- Conjugating `realPauli r₀ r` by a qubit unitary `U` rotates the Bloch vector `r` by
`TauCeti.pauliRotation`. -/
theorem pauliRotation_conj_realPauli (U : unitary QubitMat) (r₀ : ℝ) (r : Fin 3 → ℝ) :
    let RU : Matrix (Fin 3) (Fin 3) ℝ :=
      TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (U : QubitMat),
        mem_unitaryGroup_ofMatrix_symm U⟩
    (U : QubitMat) * realPauli r₀ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm r) * star (U : QubitMat) =
      realPauli r₀ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (RU.mulVec r)) := by
  intro RU
  let Um : Matrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix.symm (U : QubitMat)
  have hUm : Um ∈ Matrix.unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_ofMatrix_symm U
  rw [realPauli_eq_one_add_pauli, realPauli_eq_one_add_pauli, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, Unitary.mul_star_self_of_mem U.2]
  congr 1
  have h1 : (U : QubitMat) = CStarMatrix.ofMatrix Um :=
    (CStarMatrix.ofMatrix.apply_symm_apply (U : QubitMat)).symm
  have h2 : star (U : QubitMat) = CStarMatrix.ofMatrix (star Um) := by
    have hsymm : CStarMatrix.ofMatrix.symm (star (U : QubitMat)) = star Um :=
      CStarMatrix.ofMatrix_symm_star (U : QubitMat)
    rw [← hsymm]
    exact (CStarMatrix.ofMatrix.apply_symm_apply (star (U : QubitMat))).symm
  have hlhs : (U : QubitMat) * CStarMatrix.ofMatrix (TauCeti.pauli r) * star (U : QubitMat) =
      CStarMatrix.ofMatrix Um * CStarMatrix.ofMatrix (TauCeti.pauli r) *
        CStarMatrix.ofMatrix (star Um) := by
    rw [← h2, ← h1]
  rw [hlhs]
  change CStarMatrix.ofMatrix (Um * TauCeti.pauli r * star Um) =
    CStarMatrix.ofMatrix (TauCeti.pauli (RU.mulVec r))
  exact congrArg CStarMatrix.ofMatrix (TauCeti.pauli_pauliRotation_mulVec ⟨Um, hUm⟩ r).symm

/-- Two-sided unitary conjugation `x ↦ U Φ(V x V*) U*` transforms Bloch parameters `(lam, T)` to
`(RVᵀ lam, RU * T * RV)` where `RU` and `RV` are the adjoint `SO(3)` rotations of `U` and `V`. -/
theorem realUnitalPauliMap_unitaryConj (U : unitary QubitMat) (V : unitary QubitMat)
    (lam : EuclideanSpace ℝ (Fin 3)) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    let RU : Matrix (Fin 3) (Fin 3) ℝ :=
      TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (U : QubitMat),
        mem_unitaryGroup_ofMatrix_symm U⟩
    let RV : Matrix (Fin 3) (Fin 3) ℝ :=
      TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (V : QubitMat),
        mem_unitaryGroup_ofMatrix_symm V⟩
    let lam' : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((Matrix.transpose RV).mulVec lam)
    unitaryConjMap U V (realUnitalPauliMap lam T) = realUnitalPauliMap lam' (RU * T * RV) := by
  intro RU RV lam'
  refine LinearMap.ext fun X ↦ ?_
  have hre : X = (1 / 2 : ℂ) • (X + star X) + (-(Complex.I / 2)) • (Complex.I • (X - star X)) := by
    have hI2 : Complex.I ^ 2 = -1 := by norm_num
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [hI2]
    ring
  have hmap_sa (A : QubitMat) (hA : IsSelfAdjoint A) :
      unitaryConjMap U V (realUnitalPauliMap lam T) A =
        realUnitalPauliMap lam' (RU * T * RV) A := by
    obtain ⟨r₀, r, rfl⟩ := (isSelfAdjoint_iff_exists_realPauli A).mp hA
    let rVec : Fin 3 → ℝ := r
    have hr_eq : r = (WithLp.equiv 2 (Fin 3 → ℝ)).symm rVec := rfl
    rw [hr_eq, unitaryConjMap_apply]
    have hVrot := pauliRotation_conj_realPauli V r₀ rVec
    dsimp only at hVrot
    rw [hVrot]
    have hlhs_arg :
        realUnitalPauliMap lam T
            (realPauli r₀ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (RV.mulVec rVec))) =
          realPauli (r₀ + dotProduct lam (RV.mulVec rVec))
            ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (T.mulVec (RV.mulVec rVec))) := by
      rw [realPauli_def, realUnitalPauliMap_pauliCombine, realPauli_def]
      congr 1
      · simp only [WithLp.equiv_symm_apply, dotProduct, Fin.sum_univ_three]
        push_cast
        ring
      · ext i
        simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        push_cast
        ring
    rw [hlhs_arg]
    have hUrot := pauliRotation_conj_realPauli U (r₀ + dotProduct lam (RV.mulVec rVec))
      (T.mulVec (RV.mulVec rVec))
    dsimp only at hUrot
    rw [hUrot, realPauli_def, realPauli_def, realUnitalPauliMap_pauliCombine]
    congr 1
    · have hinner : ∑ i : Fin 3, ((Matrix.transpose RV).mulVec lam) i * rVec i =
          dotProduct lam (RV.mulVec rVec) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
        ring
      change ((r₀ + dotProduct lam (RV.mulVec rVec) : ℝ) : ℂ) =
        (r₀ : ℂ) + ∑ i : Fin 3, (((Matrix.transpose RV).mulVec lam) i : ℂ) * (rVec i : ℂ)
      rw [Complex.ofReal_add]
      refine congrArg ((r₀ : ℂ) + ·) ?_
      have hcast : (((∑ i : Fin 3, ((Matrix.transpose RV).mulVec lam) i * rVec i : ℝ) : ℂ)) =
          ∑ i : Fin 3, (((Matrix.transpose RV).mulVec lam) i : ℂ) * (rVec i : ℂ) := by
        push_cast
        rfl
      rw [← hcast, hinner]
    · ext i
      have hvec : RU.mulVec (T.mulVec (RV.mulVec rVec)) i = ((RU * T * RV).mulVec rVec) i := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change ((RU.mulVec (T.mulVec (RV.mulVec rVec)) i : ℝ) : ℂ) =
        ∑ j : Fin 3, (((RU * T * RV) i j : ℝ) : ℂ) * (rVec j : ℂ)
      rw [hvec, Matrix.mulVec, dotProduct]
      push_cast
      rfl
  have hsa1 : IsSelfAdjoint (X + star X) := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have hsa2 : IsSelfAdjoint (Complex.I • (X - star X)) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I]
    ext i j
    simp [smul_eq_mul]
    ring
  let L := unitaryConjMap U V (realUnitalPauliMap lam T)
  let R := realUnitalPauliMap lam' (RU * T * RV)
  change L X = R X
  conv_lhs => rw [hre]
  conv_rhs => rw [hre]
  rw [L.map_add, L.map_smul, L.map_smul, R.map_add, R.map_smul, R.map_smul,
    hmap_sa _ hsa1, hmap_sa _ hsa2]

private noncomputable def unitaryOfSU2 (g : TauCeti.SU2) : unitary QubitMat :=
  ⟨CStarMatrix.ofMatrix (g : Matrix (Fin 2) (Fin 2) ℂ), by
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup g.2
    rw [Unitary.mem_iff]
    constructor
    · change CStarMatrix.ofMatrix (star (g : Matrix (Fin 2) (Fin 2) ℂ) *
          (g : Matrix (Fin 2) (Fin 2) ℂ)) = 1
      rw [Matrix.mem_unitaryGroup_iff'.mp hg]
      rfl
    · change CStarMatrix.ofMatrix ((g : Matrix (Fin 2) (Fin 2) ℂ) *
          star (g : Matrix (Fin 2) (Fin 2) ℂ)) = 1
      rw [Matrix.mem_unitaryGroup_iff.mp hg]
      rfl⟩

private lemma pauliRotation_unitaryOfSU2 (g : TauCeti.SU2) :
    TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (unitaryOfSU2 g : QubitMat),
      mem_unitaryGroup_ofMatrix_symm (unitaryOfSU2 g)⟩ =
      (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [TauCeti.SU2.coe_toSO3]
  rfl

/-- **King–Ruskai Two-Sided Unitary SVD Reduction**: every real-parameterized unital qubit map
$\Phi_{\boldsymbol{\lambda}, T}$ can be expressed as a two-sided unitary conjugation
$x \mapsto U \Phi_{\boldsymbol{\lambda}', D_{\mathbf{k}}}(V x V^*) U^*$ with a diagonal Bloch
matrix $D_{\mathbf{k}}$ (singular values up to the third sign), preserving
$\|\boldsymbol{\lambda}'\| = \|\boldsymbol{\lambda}\|$ and the Kadison–Schwarz property. -/
theorem exists_twoSided_unitaryConj_diagonal (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (U V : unitary QubitMat) (lam' : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℝ),
      ‖lam'‖ = ‖lam‖ ∧
      (|k 0| ≥ |k 1|) ∧ (|k 1| ≥ |k 2|) ∧
      realUnitalPauliMap lam T = unitaryConjMap U V (realUnitalPauliMap lam' (Matrix.diagonal k)) ∧
      (IsKadisonSchwarz (realUnitalPauliMap lam T) ↔
        IsKadisonSchwarz (realUnitalPauliMap lam' (Matrix.diagonal k))) := by
  let D := Matrix.canonicalFullSVD T
  have hD := Matrix.isFullSVD_canonicalFullSVD T
  have hU_mem : D.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := hD.1
  have hV_mem : D.V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := hD.2.1
  have hs_nn : ∀ i, 0 ≤ D.s i := hD.2.2.1
  have hs_anti : Antitone D.s := hD.2.2.2.1
  have hT_eq : T = D.eval := hD.2.2.2.2
  let i0 : Fin (min 3 3) := ⟨0, by decide⟩
  let i1 : Fin (min 3 3) := ⟨1, by decide⟩
  let i2 : Fin (min 3 3) := ⟨2, by decide⟩
  let sU : ℝ := D.U.det
  let sV : ℝ := D.V.det
  have hsU : sU = 1 ∨ sU = -1 := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU_mem
  have hsV : sV = 1 ∨ sV = -1 := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hV_mem
  let JU : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, sU]
  let JV : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, sV]
  have hJU_orth : JU ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> rcases hsU with h | h <;> simp [h]
  have hJV_orth : JV ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> rcases hsV with h | h <;> simp [h]
  let RU : Matrix (Fin 3) (Fin 3) ℝ := D.U * JU
  let RV : Matrix (Fin 3) (Fin 3) ℝ := JV * Matrix.transpose D.V
  have hRU_so3 : RU ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine ⟨Submonoid.mul_mem _ hU_mem hJU_orth, ?_⟩
    change RU.det = 1
    dsimp only [RU, JU]
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    rcases hsU with h | h <;> simp [sU, h]
  have hRV_so3 : RV ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have hVt : Matrix.transpose D.V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      rwa [← Matrix.mem_orthogonalGroup_iff']
    refine ⟨Submonoid.mul_mem _ hJV_orth hVt, ?_⟩
    change RV.det = 1
    dsimp only [RV, JV]
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.det_transpose]
    rcases hsV with h | h <;> simp [sV, h]
  obtain ⟨gU, hgU⟩ := TauCeti.SU2.toSO3_surjective ⟨RU, hRU_so3⟩
  obtain ⟨gV, hgV⟩ := TauCeti.SU2.toSO3_surjective ⟨RV, hRV_so3⟩
  let U := unitaryOfSU2 gU
  let V := unitaryOfSU2 gV
  let k : Fin 3 → ℝ := ![D.s i0, D.s i1, sU * sV * D.s i2]
  let lam' : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (RV.mulVec lam)
  have hRU_eq : TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (U : QubitMat),
      mem_unitaryGroup_ofMatrix_symm U⟩ = RU := by
    rw [pauliRotation_unitaryOfSU2, hgU]
  have hRV_eq : TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (V : QubitMat),
      mem_unitaryGroup_ofMatrix_symm V⟩ = RV := by
    rw [pauliRotation_unitaryOfSU2, hgV]
  have hT_svd : RU * Matrix.diagonal k * RV = T := by
    rw [hT_eq, Matrix.FullSVD.eval_def]
    have hsU2 : sU ^ 2 = 1 := by rcases hsU with h | h <;> simp [h]
    have hsV2 : sV ^ 2 = 1 := by rcases hsV with h | h <;> simp [h]
    have hmid : JU * Matrix.diagonal k * JV = D.sigmaMatrix := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [JU, JV, k, i0, i1, i2, Matrix.FullSVD.sigmaMatrix_apply]
      linear_combination D.s i2 * hsV2 + sV ^ 2 * D.s i2 * hsU2
    calc (D.U * JU) * Matrix.diagonal k * (JV * Matrix.transpose D.V)
        = D.U * (JU * Matrix.diagonal k * JV) * Matrix.transpose D.V := by
          simp only [Matrix.mul_assoc]
      _ = D.U * D.sigmaMatrix * Matrix.transpose D.V := by rw [hmid]
  have hRV_orth : RV ∈ Matrix.orthogonalGroup (Fin 3) ℝ := hRV_so3.1
  have hlam'_norm : ‖lam'‖ = ‖lam‖ := by
    have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hRV_orth lam lam
    have h1 : ‖lam'‖ ^ 2 = dotProduct (RV.mulVec lam) (RV.mulVec lam) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [lam', dotProduct, Fin.sum_univ_three, sq]
    have h2 : ‖lam‖ ^ 2 = dotProduct lam lam := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [dotProduct, Fin.sum_univ_three, sq]
    have hsq : ‖lam'‖ ^ 2 = ‖lam‖ ^ 2 := by rw [h1, hdot, ← h2]
    nlinarith [norm_nonneg lam', norm_nonneg lam]
  have hk_eq0 : |k 0| = D.s i0 := abs_of_nonneg (hs_nn i0)
  have hk_eq1 : |k 1| = D.s i1 := abs_of_nonneg (hs_nn i1)
  have hk_eq2 : |k 2| = D.s i2 := by
    change |sU * sV * D.s i2| = D.s i2
    rw [abs_mul, abs_mul]
    have hs2 : |D.s i2| = D.s i2 := abs_of_nonneg (hs_nn i2)
    rw [hs2]
    rcases hsU with hu | hu <;> rcases hsV with hv | hv <;> simp [hu, hv]
  have hPhi_eq : realUnitalPauliMap lam T =
      unitaryConjMap U V (realUnitalPauliMap lam' (Matrix.diagonal k)) := by
    have hconj := realUnitalPauliMap_unitaryConj U V lam' (Matrix.diagonal k)
    dsimp only at hconj
    rw [hconj, hRU_eq, hRV_eq, hT_svd]
    congr 1
    ext i
    simp only [lam', WithLp.equiv_symm_apply, Matrix.mulVec_mulVec]
    have hRV_T : Matrix.transpose RV * RV = 1 := by
      rwa [← Matrix.mem_orthogonalGroup_iff']
    rw [hRV_T, Matrix.one_mulVec]
  refine ⟨U, V, lam', k, hlam'_norm, ?_, ?_, hPhi_eq, ?_⟩
  · rw [hk_eq0, hk_eq1]
    exact hs_anti (by decide : i0 ≤ i1)
  · rw [hk_eq1, hk_eq2]
    exact hs_anti (by decide : i1 ≤ i2)
  · constructor
    · intro hKS
      have hconj := isKadisonSchwarz_unitaryConj (star U) (star V) (hPhi_eq ▸ hKS)
      have hid : unitaryConjMap (star U) (star V)
          (unitaryConjMap U V (realUnitalPauliMap lam' (Matrix.diagonal k))) =
          realUnitalPauliMap lam' (Matrix.diagonal k) := by
        refine LinearMap.ext fun X ↦ ?_
        simp only [unitaryConjMap_apply, Unitary.coe_star, star_star]
        have hVarg : (V : QubitMat) * (star (V : QubitMat) * X * (V : QubitMat)) *
            star (V : QubitMat) = X := by
          simp only [mul_assoc]
          rw [← mul_assoc (V : QubitMat) (star (V : QubitMat)),
            Unitary.mul_star_self_of_mem V.2, one_mul, mul_one]
        rw [hVarg]
        simp only [mul_assoc]
        rw [← mul_assoc (star (U : QubitMat)) (U : QubitMat),
          Unitary.star_mul_self_of_mem U.2, one_mul, mul_one]
      exact hid ▸ hconj
    · intro hKS'
      rw [hPhi_eq]
      exact isKadisonSchwarz_unitaryConj U V hKS'

end SVDDiagonalization

end Papers.arxiv_2509_16368
