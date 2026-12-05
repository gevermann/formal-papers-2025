module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.BlochHamiltonians
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity

/-!
# Cylinder Skin-Depth Intertwining and GBZ Similarity

This module re-exports `Papers.arxiv_2507_17295.BlochHamiltonians` and formalizes the cylinder
tight-binding Chern Hamiltonian (`cylinderChernHam`), skin-depth translation symmetry (main text
lines 177–180), positive-definite skin-depth intertwining and spectral reality in the
$|\gamma| < m - 1$ regime (Supplemental Material Section S3), and exact similarity equivalence to
a Hermitian cylinder Hamiltonian with complex GBZ onset at $k_y = \pi$ (main text lines 183–184 &
Fig. 1(a3)) under standard Lean axioms.

## Main declarations

1. **Skin-depth ratio & translation symmetry (lines 177–180)**:
   - `skinDepthRatio`, `skinDepthRatio_pos`, `skinDepthRatio_shift_pi`,
     `sqrt_skinDepthRatio_pos_and_shift_pi`.
2. **Cylinder Chern Hamiltonian, skin-depth metric & spectral reality (Supp. Mat. Section S3)**:
   - `cylinderChernHam`, `cylinderSkinMetric`, `cylinderSkinMetric_inv`,
     `cylinderChernHam_skinMetric_conjTranspose`,
     `cylinderChernHam_skinMetric_conjTranspose_of_lt`, `cylinderChernHam_eigenvalues_real`,
     `cylinderChernHam_eigenvalues_real_of_lt`, `cylinderChernHam_charpoly_root_real`.
3. **Hermitian cylinder gauge similarity & complex GBZ hopping at $k_y = \pi$ (lines 183–184)**:
   - `hermitianCylinderChernHam`, `isHermitian_hermitianCylinderChernHam`,
     `cylinderSimilarityGauge`, `cylinderChernHam_similarity_hermitian`,
     `gbzHoppingSq`, `gbzHoppingSq_pi_neg`, `cylinderChernHam_one_pi_charpoly`,
     `cylinderChernHam_one_pi_eigenvalues_imag`.

## Source correspondence

* `arxiv_v3.tex`:
  * Skin-depth $\pi$-shift (lines 177–180): `skinDepthRatio`, `skinDepthRatio_pos`,
    `skinDepthRatio_shift_pi`, `sqrt_skinDepthRatio_pos_and_shift_pi`.
  * GBZ hopping (lines 183–184) & Fig. 1(a3): `hermitianCylinderChernHam`,
    `cylinderSimilarityGauge`, `cylinderChernHam_similarity_hermitian`, `gbzHoppingSq_pi_neg`,
    `cylinderChernHam_one_pi_eigenvalues_imag`.
  * Supplemental Material Section S3 (lines 1250–1273): `cylinderChernHam`, `cylinderSkinMetric`,
    `cylinderChernHam_skinMetric_conjTranspose_of_lt`, `cylinderChernHam_eigenvalues_real_of_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Skin-Depth Translation Symmetry and Cylinder Quasi-Hermiticity -/

section CylinderQuasiHermiticity

/-- Non-Hermitian skin-depth ratio $\frac{m + \cos k_y + \gamma}{m + \cos k_y - \gamma}$
appearing in lines 177–180 of `arXiv:2507.17295v3`. -/
noncomputable def skinDepthRatio (ky m γ : ℝ) : ℝ :=
  (m + Real.cos ky + γ) / (m + Real.cos ky - γ)

/-- Definitional expansion of `skinDepthRatio`. -/
theorem skinDepthRatio_def (ky m γ : ℝ) :
    skinDepthRatio ky m γ = (m + Real.cos ky + γ) / (m + Real.cos ky - γ) := by
  rfl

/-- Strict positivity of `skinDepthRatio ky m γ` in the real-spectrum regime
$|\gamma| < |m + \cos k_y|$. -/
theorem skinDepthRatio_pos {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    0 < skinDepthRatio ky m γ := by
  set M : ℝ := m + Real.cos ky
  have hM2 : γ ^ 2 < M ^ 2 := sq_lt_sq.mpr hγ
  have hdiff_pos : 0 < M ^ 2 - γ ^ 2 := sub_pos.mpr hM2
  have hsub_ne : M - γ ≠ 0 := fun h ↦ by
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, zero_mul] at hfac
    linarith
  have hadd_ne : M + γ ≠ 0 := fun h ↦ by
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, mul_zero] at hfac
    linarith
  rw [skinDepthRatio_def]
  have heq : (M + γ) / (M - γ) = (M + γ) ^ 2 / (M ^ 2 - γ ^ 2) := by
    field_simp [hsub_ne, hadd_ne]
    ring
  rw [heq]
  exact div_pos (sq_pos_of_ne_zero hadd_ne) hdiff_pos

/-- **Main text lines 177–180 (Common $x$-NHSE direction inside each QSH bilayer)**:
Under $(k_y, m, \gamma) \mapsto (k_y + \pi, -m, -\gamma)$, the skin-depth ratio is invariant. -/
theorem skinDepthRatio_shift_pi (ky m γ : ℝ) :
    skinDepthRatio (ky + Real.pi) (-m) (-γ) = skinDepthRatio ky m γ := by
  simp only [skinDepthRatio_def, Real.cos_add_pi]
  have hnum : -m + -Real.cos ky + -γ = -(m + Real.cos ky + γ) := by ring
  have hden : -m + -Real.cos ky - -γ = -(m + Real.cos ky - γ) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- **Main text lines 177–180 (Positive equal square-root skin depths under
$k_y \mapsto k_y + \pi$)**:
Whenever $|\gamma| < |m + \cos k_y|$, both denominators and radicands are strictly positive and
the two opposite-chirality Chern layers $H_{\mathrm{Ch}}(m, +\gamma)$ and
$H_{\mathrm{Ch}}(-m, -\gamma)$ share the same positive skin depth
$\sqrt{\frac{m + \cos k_y + \gamma}{m + \cos k_y - \gamma}} > 0$ up to $k_y \mapsto k_y + \pi$. -/
theorem sqrt_skinDepthRatio_pos_and_shift_pi {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    0 < Real.sqrt (skinDepthRatio ky m γ) ∧
      Real.sqrt (skinDepthRatio (ky + Real.pi) (-m) (-γ)) =
        Real.sqrt (skinDepthRatio ky m γ) :=
  ⟨Real.sqrt_pos.mpr (skinDepthRatio_pos hγ), by rw [skinDepthRatio_shift_pi]⟩

/-- Cylinder tight-binding Hamiltonian ($x$-OBC of length $L_x$, $y$-PBC at Bloch momentum $k_y$)
of a single non-Hermitian Chern insulator layer. -/
noncomputable def cylinderChernHam (Lx : ℕ) (ky m γ : ℝ) :
    Matrix (Fin Lx × Fin 2) (Fin Lx × Fin 2) ℂ :=
  Matrix.of fun (x, s) (x', s') ↦
    if x' = x then
      QuantumInformation.pauliVecMat
        ((m + Real.cos ky : ℝ) : ℂ) (Complex.I * γ) ((Real.sin ky : ℝ) : ℂ) s s'
    else if x'.val = x.val + 1 then
      chernHopPlusX s s'
    else if x.val = x'.val + 1 then
      chernHopMinusX s s'
    else 0

/-- Entrywise evaluation of `cylinderChernHam`. -/
@[simp]
theorem cylinderChernHam_apply (Lx : ℕ) (ky m γ : ℝ) (x x' : Fin Lx) (s s' : Fin 2) :
    cylinderChernHam Lx ky m γ (x, s) (x', s') =
      if x' = x then
        QuantumInformation.pauliVecMat
          ((m + Real.cos ky : ℝ) : ℂ) (Complex.I * γ) ((Real.sin ky : ℝ) : ℂ) s s'
      else if x'.val = x.val + 1 then
        chernHopPlusX s s'
      else if x.val = x'.val + 1 then
        chernHopMinusX s s'
      else 0 := by
  rfl

/-- Positive-definite diagonal skin-depth similarity metric on the cylinder `Fin Lx × Fin 2`,
with diagonal weight
$\eta_{(x, s), (x, s)} = \left(\frac{m + \cos k_y + \gamma}{m + \cos k_y - \gamma}\right)^{x + s}$.
-/
noncomputable def cylinderSkinMetric (Lx : ℕ) (ky m γ : ℝ) :
    Matrix (Fin Lx × Fin 2) (Fin Lx × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦ ((skinDepthRatio ky m γ ^ (p.1.val + p.2.val) : ℝ) : ℂ)

/-- Diagonal entry evaluation for `cylinderSkinMetric`. -/
@[simp, grind =]
theorem cylinderSkinMetric_apply_diag (Lx : ℕ) (ky m γ : ℝ) (p : Fin Lx × Fin 2) :
    cylinderSkinMetric Lx ky m γ p p =
      ((skinDepthRatio ky m γ ^ (p.1.val + p.2.val) : ℝ) : ℂ) :=
  Matrix.diagonal_apply_eq _ p

private lemma cylinderSkinMetric_posDef {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) :
    (cylinderSkinMetric Lx ky m γ).PosDef := by
  rw [cylinderSkinMetric, Matrix.posDef_diagonal_iff]
  intro p
  rw [← Complex.ofReal_zero, Complex.real_lt_real]
  exact pow_pos (skinDepthRatio_pos hγ) _

/-- Explicit inverse formula for `cylinderSkinMetric Lx ky m γ` in terms of the reciprocal
skin-depth factor $\left(\frac{m + \cos k_y - \gamma}{m + \cos k_y + \gamma}\right)^{x + s}$. -/
theorem cylinderSkinMetric_inv {Lx : ℕ} {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    (cylinderSkinMetric Lx ky m γ)⁻¹ =
      Matrix.diagonal fun p ↦
        ((((m + Real.cos ky - γ) / (m + Real.cos ky + γ)) ^ (p.1.val + p.2.val) : ℝ) : ℂ) := by
  set M : ℝ := m + Real.cos ky
  have hM2 : γ ^ 2 < M ^ 2 := sq_lt_sq.mpr hγ
  have hsub_ne : M - γ ≠ 0 := fun h ↦ by
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, zero_mul] at hfac
    linarith
  have hadd_ne : M + γ ≠ 0 := fun h ↦ by
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, mul_zero] at hfac
    linarith
  apply Matrix.inv_eq_right_inv
  rw [cylinderSkinMetric, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℂ) (n := Fin Lx × Fin 2) using 2
  ext p
  rw [← Complex.ofReal_mul, ← mul_pow, skinDepthRatio_def]
  have h1 : (M + γ) / (M - γ) * ((M - γ) / (M + γ)) = 1 := by
    field_simp [hsub_ne, hadd_ne]
  rw [h1, one_pow, Complex.ofReal_one]

/-- Whenever $|\gamma| < |m + \cos k_y|$, `cylinderSkinMetric Lx ky m γ` is positive definite and
intertwines `cylinderChernHam Lx ky m γ` with its conjugate transpose:
$H^\dagger \eta = \eta H$. -/
theorem cylinderChernHam_skinMetric_conjTranspose {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) :
    (cylinderSkinMetric Lx ky m γ).PosDef ∧
      (cylinderChernHam Lx ky m γ)ᴴ * cylinderSkinMetric Lx ky m γ =
        cylinderSkinMetric Lx ky m γ * cylinderChernHam Lx ky m γ := by
  refine ⟨cylinderSkinMetric_posDef hγ, ?_⟩
  let M₀ : ℝ := m + Real.cos ky
  have hM2 : γ ^ 2 < M₀ ^ 2 := sq_lt_sq.mpr hγ
  have hsub_ne_real : M₀ - γ ≠ 0 := fun h ↦ by
    have hfac : M₀ ^ 2 - γ ^ 2 = (M₀ - γ) * (M₀ + γ) := by ring
    rw [h, zero_mul] at hfac
    linarith
  let M : ℂ := (M₀ : ℂ)
  let G : ℂ := (γ : ℂ)
  have hsub_ne : M - G ≠ 0 := by
    dsimp only [M, G]
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hsub_ne_real
  let r : ℂ := (M + G) / (M - G)
  have hr_mul : (M - G) * r = M + G := mul_div_cancel₀ _ hsub_ne
  have hη_eq : cylinderSkinMetric Lx ky m γ = Matrix.diagonal fun p ↦ r ^ (p.1.val + p.2.val) := by
    ext p q
    by_cases hpq : p = q <;> simp [cylinderSkinMetric, skinDepthRatio_def, r, M, M₀, G, hpq]
  rw [hη_eq]
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.conjTranspose_apply, cylinderChernHam_apply]
  by_cases hxx : x' = x
  · subst hxx
    simp only [↓reduceIte]
    have hIneg : Complex.I * G * Complex.I = -G := by
      calc
        Complex.I * G * Complex.I = G * (Complex.I * Complex.I) := by ring
        _ = -G := by rw [Complex.I_mul_I]; ring
    fin_cases s <;> fin_cases s'
    · simp [-Complex.ofReal_sin, mul_comm]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        QuantumInformation.pauliVecMat_apply_one_zero,
        QuantumInformation.pauliVecMat_apply_zero_one, add_zero]
      change star (M + Complex.I * (Complex.I * G)) * r ^ ((x' : ℕ) + 1) =
        r ^ (x' : ℕ) * (M - Complex.I * (Complex.I * G))
      have h1 : Complex.I * (Complex.I * G) = -G := by
        calc
          Complex.I * (Complex.I * G) = (Complex.I * Complex.I) * G := by ring
          _ = -G := by rw [Complex.I_mul_I]; ring
      rw [h1, sub_neg_eq_add, ← sub_eq_add_neg]
      have hst : star (M - G) = M - G := by simp [M, G]
      rw [hst]
      calc
        (M - G) * r ^ ((x' : ℕ) + 1) = ((M - G) * r) * r ^ (x' : ℕ) := by rw [pow_succ]; ring
        _ = r ^ (x' : ℕ) * (M + G) := by rw [hr_mul, mul_comm]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        QuantumInformation.pauliVecMat_apply_zero_one,
        QuantumInformation.pauliVecMat_apply_one_zero, add_zero]
      change star (M - Complex.I * (Complex.I * G)) * r ^ (x' : ℕ) =
        r ^ ((x' : ℕ) + 1) * (M + Complex.I * (Complex.I * G))
      have h1 : Complex.I * (Complex.I * G) = -G := by
        calc
          Complex.I * (Complex.I * G) = (Complex.I * Complex.I) * G := by ring
          _ = -G := by rw [Complex.I_mul_I]; ring
      rw [h1, sub_neg_eq_add, ← sub_eq_add_neg]
      have hst : star (M + G) = M + G := by simp [M, G]
      rw [hst]
      calc
        (M + G) * r ^ (x' : ℕ) = ((M - G) * r) * r ^ (x' : ℕ) := by rw [hr_mul]
        _ = r ^ ((x' : ℕ) + 1) * (M - G) := by rw [pow_succ]; ring
    · simp [-Complex.ofReal_sin, mul_comm]
  · have hxx' : ¬ (x = x') := fun h ↦ hxx h.symm
    by_cases hxp : x'.val = x.val + 1
    · have hxm : ¬ (x.val = x'.val + 1) := by omega
      simp only [hxx, hxx', hxm, ↓reduceIte]
      split_ifs
      rw [hxp]
      fin_cases s <;> fin_cases s' <;> simp [mul_comm]
    · by_cases hxm : x.val = x'.val + 1
      · simp only [hxx, hxx', hxp, ↓reduceIte]
        split_ifs
        rw [hxm]
        fin_cases s <;> fin_cases s' <;> simp [mul_comm]
      · simp [hxx, hxx', hxp, hxm]

/-- **Supplemental Material Section S3 (lines 1250–1273)**:
When $|\gamma| < m - 1$, `cylinderSkinMetric Lx ky m γ` is positive definite and intertwines
`cylinderChernHam Lx ky m γ` with its conjugate transpose at every transverse momentum
$k_y \in \mathbb{R}$. -/
theorem cylinderChernHam_skinMetric_conjTranspose_of_lt {Lx : ℕ} {m γ : ℝ}
    (hγ : |γ| < m - 1) (ky : ℝ) :
    (cylinderSkinMetric Lx ky m γ).PosDef ∧
      (cylinderChernHam Lx ky m γ)ᴴ * cylinderSkinMetric Lx ky m γ =
        cylinderSkinMetric Lx ky m γ * cylinderChernHam Lx ky m γ := by
  have hcos : -1 ≤ Real.cos ky := Real.neg_one_le_cos ky
  have hM_pos : 0 < m + Real.cos ky := by linarith [abs_nonneg γ]
  have habs : |γ| < |m + Real.cos ky| := by
    rw [abs_of_pos hM_pos]
    linarith
  exact cylinderChernHam_skinMetric_conjTranspose habs

private lemma im_eigenvalue_eq_zero_of_posDef_intertwine
    {n : Type*} [Fintype n] {H η : Matrix n n ℂ}
    (hpos : η.PosDef) (hinter : Hᴴ * η = η * H)
    {v : n → ℂ} {E : ℂ} (hv : v ≠ 0) (heig : H *ᵥ v = E • v) :
    E.im = 0 := by
  have hw_pos : (0 : ℂ) < star v ⬝ᵥ (η *ᵥ v) := hpos.dotProduct_mulVec_pos hv
  have hw_ne : star v ⬝ᵥ (η *ᵥ v) ≠ 0 := ne_of_gt hw_pos
  have h1 : star (H *ᵥ v) ⬝ᵥ (η *ᵥ v) = star E * (star v ⬝ᵥ (η *ᵥ v)) := by
    rw [heig, star_smul, smul_dotProduct, smul_eq_mul]
  have h2 : star (H *ᵥ v) ⬝ᵥ (η *ᵥ v) = E * (star v ⬝ᵥ (η *ᵥ v)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hinter,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hconj : star E = E := mul_right_cancel₀ hw_ne (h1.symm.trans h2)
  exact Complex.conj_eq_iff_im.mp hconj

/-- Whenever $|\gamma| < |m + \cos k_y|$, every eigenvalue of `cylinderChernHam Lx ky m γ` is
purely real ($\mathrm{Im}(E) = 0$). -/
theorem cylinderChernHam_eigenvalues_real {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) {v : Fin Lx × Fin 2 → ℂ} {E : ℂ}
    (hv : v ≠ 0) (heig : cylinderChernHam Lx ky m γ *ᵥ v = E • v) :
    E.im = 0 :=
  let ⟨hpos, hinter⟩ := cylinderChernHam_skinMetric_conjTranspose hγ
  im_eigenvalue_eq_zero_of_posDef_intertwine hpos hinter hv heig

/-- **Supplemental Material Section S3 (lines 1250–1273)**:
When $|\gamma| < m - 1$, every eigenvalue of `cylinderChernHam Lx ky m γ` is purely real
($\mathrm{Im}(E) = 0$) for all $k_y \in \mathbb{R}$. -/
theorem cylinderChernHam_eigenvalues_real_of_lt {Lx : ℕ} {m γ : ℝ}
    (hγ : |γ| < m - 1) (ky : ℝ) {v : Fin Lx × Fin 2 → ℂ} {E : ℂ}
    (hv : v ≠ 0) (heig : cylinderChernHam Lx ky m γ *ᵥ v = E • v) :
    E.im = 0 :=
  let ⟨hpos, hinter⟩ := cylinderChernHam_skinMetric_conjTranspose_of_lt hγ ky
  im_eigenvalue_eq_zero_of_posDef_intertwine hpos hinter hv heig

/-- Characteristic-root form of spectral reality for `cylinderChernHam Lx ky m γ`. -/
theorem cylinderChernHam_charpoly_root_real {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) {E : ℂ}
    (hroot : Polynomial.IsRoot (cylinderChernHam Lx ky m γ).charpoly E) :
    E.im = 0 := by
  have hdet : (Matrix.scalar (Fin Lx × Fin 2) E - cylinderChernHam Lx ky m γ).det = 0 := by
    simpa [Polynomial.IsRoot.def, Matrix.eval_charpoly] using hroot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : cylinderChernHam Lx ky m γ *ᵥ v = E • v := by
    have hsub : E • v - cylinderChernHam Lx ky m γ *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv0
    exact (sub_eq_zero.mp hsub).symm
  exact cylinderChernHam_eigenvalues_real hγ hv_ne heig

end CylinderQuasiHermiticity

/-! ### Section 3: Hermitian Cylinder Gauge Similarity and Complex GBZ Onset -/

section CylinderSimilarity

private noncomputable def cylinderEffMass (ky m γ : ℝ) : ℝ :=
  (if 0 ≤ m + Real.cos ky then (1 : ℝ) else -1) *
    Real.sqrt ((m + Real.cos ky) ^ 2 - γ ^ 2)

/-- Hermitian cylinder Chern Hamiltonian (main text lines 183–184) obtained by gauge-transforming
`cylinderChernHam Lx ky m γ` in the regime $|\gamma| < |m + \cos k_y|$: its onsite $\sigma_x$
mass becomes $\mathrm{sgn}(m + \cos k_y)\sqrt{(m + \cos k_y)^2 - \gamma^2}$ while its $\pm x$
hoppings $\frac{1}{2}(\sigma_x \mp i\sigma_y)$ remain Hermitian conjugates. -/
noncomputable def hermitianCylinderChernHam (Lx : ℕ) (ky m γ : ℝ) :
    Matrix (Fin Lx × Fin 2) (Fin Lx × Fin 2) ℂ :=
  Matrix.of fun (x, s) (x', s') ↦
    if x' = x then
      QuantumInformation.pauliVecMat (cylinderEffMass ky m γ : ℂ) 0 ((Real.sin ky : ℝ) : ℂ) s s'
    else if x'.val = x.val + 1 then
      chernHopPlusX s s'
    else if x.val = x'.val + 1 then
      chernHopMinusX s s'
    else 0

/-- `hermitianCylinderChernHam Lx ky m γ` is strictly Hermitian for all parameters. -/
theorem isHermitian_hermitianCylinderChernHam (Lx : ℕ) (ky m γ : ℝ) :
    (hermitianCylinderChernHam Lx ky m γ).IsHermitian := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  simp only [Matrix.conjTranspose_apply, hermitianCylinderChernHam, Matrix.of_apply]
  by_cases hxx : x' = x
  · subst hxx
    simp only [↓reduceIte]
    fin_cases s <;> fin_cases s' <;> simp [-Complex.ofReal_sin]
  · have hxx' : ¬ (x = x') := fun h ↦ hxx h.symm
    by_cases hxp : x'.val = x.val + 1
    · have hxm : ¬ (x.val = x'.val + 1) := by omega
      simp only [hxx, hxx', hxm, ↓reduceIte]
      split_ifs
      fin_cases s <;> fin_cases s' <;> simp
    · by_cases hxm : x.val = x'.val + 1
      · simp only [hxx, hxx', hxp, ↓reduceIte]
        split_ifs
        fin_cases s <;> fin_cases s' <;> simp
      · simp [hxx, hxx', hxp, hxm]

/-- Diagonal similarity gauge matrix
$S_{(x, s), (x, s)} =
 \left(\sqrt{\frac{m + \cos k_y + \gamma}{m + \cos k_y - \gamma}}\right)^{x + s}$
mapping `cylinderChernHam Lx ky m γ` to `hermitianCylinderChernHam Lx ky m γ`. -/
noncomputable def cylinderSimilarityGauge (Lx : ℕ) (ky m γ : ℝ) :
    Matrix (Fin Lx × Fin 2) (Fin Lx × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦
    ((Real.sqrt (skinDepthRatio ky m γ) ^ (p.1.val + p.2.val) : ℝ) : ℂ)

private lemma mul_beta_eq_effMass {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    (m + Real.cos ky - γ) * Real.sqrt (skinDepthRatio ky m γ) = cylinderEffMass ky m γ := by
  let M : ℝ := m + Real.cos ky
  have hM2 : γ ^ 2 < M ^ 2 := sq_lt_sq.mpr hγ
  have hsub_ne : M - γ ≠ 0 := fun h ↦ by
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, zero_mul] at hfac
    linarith
  have hprod : (M - γ) ^ 2 * ((M + γ) / (M - γ)) = M ^ 2 - γ ^ 2 := by
    field_simp [hsub_ne]
    ring
  change (M - γ) * Real.sqrt (skinDepthRatio ky m γ) =
    (if 0 ≤ M then (1 : ℝ) else -1) * Real.sqrt (M ^ 2 - γ ^ 2)
  have hratio : skinDepthRatio ky m γ = (M + γ) / (M - γ) := rfl
  rw [hratio]
  by_cases hM_nonneg : 0 ≤ M
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (fun h ↦ by
      rw [← h] at hM2
      nlinarith [sq_nonneg γ])
    have hsub_pos : 0 < M - γ := by linarith [abs_lt.mp (by rwa [abs_of_pos hM_pos] at hγ)]
    simp only [hM_nonneg, ↓reduceIte, one_mul]
    calc
      (M - γ) * Real.sqrt ((M + γ) / (M - γ))
          = Real.sqrt ((M - γ) ^ 2) * Real.sqrt ((M + γ) / (M - γ)) := by
              rw [Real.sqrt_sq (le_of_lt hsub_pos)]
      _ = Real.sqrt ((M - γ) ^ 2 * ((M + γ) / (M - γ))) := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (M ^ 2 - γ ^ 2) := by rw [hprod]
  · have hM_neg : M < 0 := lt_of_not_ge hM_nonneg
    have hsub_neg : M - γ < 0 := by
      have habs : |γ| < -M := by rwa [abs_of_neg hM_neg] at hγ
      linarith [abs_lt.mp habs]
    simp only [hM_nonneg, ↓reduceIte, neg_one_mul]
    have hneg_pos : 0 < -(M - γ) := neg_pos.mpr hsub_neg
    calc
      (M - γ) * Real.sqrt ((M + γ) / (M - γ))
          = -((-(M - γ)) * Real.sqrt ((M + γ) / (M - γ))) := by ring
      _ = -(Real.sqrt ((-(M - γ)) ^ 2) * Real.sqrt ((M + γ) / (M - γ))) := by
            rw [Real.sqrt_sq (le_of_lt hneg_pos)]
      _ = -Real.sqrt ((-(M - γ)) ^ 2 * ((M + γ) / (M - γ))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = -Real.sqrt (M ^ 2 - γ ^ 2) := by
            have hsq : (-(M - γ)) ^ 2 * ((M + γ) / (M - γ)) = M ^ 2 - γ ^ 2 := by
              field_simp [hsub_ne]
              ring
            rw [hsq]

private lemma div_beta_eq_effMass {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    (m + Real.cos ky + γ) / Real.sqrt (skinDepthRatio ky m γ) = cylinderEffMass ky m γ := by
  let M : ℝ := m + Real.cos ky
  have hratio_pos : 0 < skinDepthRatio ky m γ := skinDepthRatio_pos hγ
  have hsqrt_pos : 0 < Real.sqrt (skinDepthRatio ky m γ) := Real.sqrt_pos.mpr hratio_pos
  have hsub_ne : M - γ ≠ 0 := fun h ↦ by
    have hM2 : γ ^ 2 < M ^ 2 := sq_lt_sq.mpr hγ
    have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
    rw [h, zero_mul] at hfac
    linarith
  rw [← mul_beta_eq_effMass hγ]
  have hsq : Real.sqrt (skinDepthRatio ky m γ) * Real.sqrt (skinDepthRatio ky m γ) =
      (M + γ) / (M - γ) :=
    Real.mul_self_sqrt (le_of_lt hratio_pos)
  change (M + γ) / Real.sqrt (skinDepthRatio ky m γ) =
    (M - γ) * Real.sqrt (skinDepthRatio ky m γ)
  rw [div_eq_iff (ne_of_gt hsqrt_pos), mul_assoc, hsq]
  field_simp [hsub_ne]

/-- Squaring `cylinderSimilarityGauge` recovers `cylinderSkinMetric` whenever
$|\gamma| < |m + \cos k_y|$. -/
theorem cylinderSimilarityGauge_mul_self {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) :
    cylinderSimilarityGauge Lx ky m γ * cylinderSimilarityGauge Lx ky m γ =
      cylinderSkinMetric Lx ky m γ := by
  rw [cylinderSimilarityGauge, cylinderSkinMetric, Matrix.diagonal_mul_diagonal]
  congr 1
  ext p
  rw [← Complex.ofReal_mul, ← mul_pow,
    Real.mul_self_sqrt (le_of_lt (skinDepthRatio_pos hγ))]

/-- **Main text lines 183–184 (Exact similarity equivalence to a Hermitian cylinder Hamiltonian)**:
Whenever $|\gamma| < |m + \cos k_y|$, the positive diagonal gauge
$S = \mathrm{cylinderSimilarityGauge}(L_x, k_y, m, \gamma)$ satisfies
$S \, H_{\mathrm{cyl}} \, S^{-1} = H_{\mathrm{cyl}}^{\mathrm{Herm}}$. In particular, the $\pm x$
hoppings $\frac{1}{2}(\sigma_x \mp i\sigma_y)$ are invariant because they shift $x$ and $s$ in
opposite directions, preserving $x + s$. -/
theorem cylinderChernHam_similarity_hermitian {Lx : ℕ} {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) :
    cylinderSimilarityGauge Lx ky m γ * cylinderChernHam Lx ky m γ *
        (cylinderSimilarityGauge Lx ky m γ)⁻¹ =
      hermitianCylinderChernHam Lx ky m γ := by
  set β : ℝ := Real.sqrt (skinDepthRatio ky m γ)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (skinDepthRatio_pos hγ)
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ_pos)
  have hD_eq : cylinderSimilarityGauge Lx ky m γ =
      Matrix.diagonal fun p ↦ (β : ℂ) ^ (p.1.val + p.2.val) := by
    ext p q
    by_cases hpq : p = q <;> simp [cylinderSimilarityGauge, β, hpq]
  have hD_inv : (cylinderSimilarityGauge Lx ky m γ)⁻¹ =
      Matrix.diagonal fun p ↦ ((β : ℂ) ^ (p.1.val + p.2.val))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hD_eq, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := ℂ) (n := Fin Lx × Fin 2) using 2
    ext p
    exact mul_inv_cancel₀ (pow_ne_zero _ hβ_ne)
  rw [hD_inv, hD_eq]
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [cylinderChernHam_apply, hermitianCylinderChernHam, Matrix.of_apply]
  have hmul_eff : (((m + Real.cos ky - γ : ℝ) : ℂ)) * (β : ℂ) =
      (cylinderEffMass ky m γ : ℂ) := by
    rw [← Complex.ofReal_mul, mul_beta_eq_effMass hγ]
  have hdiv_eff : (((m + Real.cos ky + γ : ℝ) : ℂ)) * (β : ℂ)⁻¹ =
      (cylinderEffMass ky m γ : ℂ) := by
    rw [← div_eq_mul_inv, ← Complex.ofReal_div, div_beta_eq_effMass hγ]
  by_cases hxx : x' = x
  · subst hxx
    simp only [↓reduceIte]
    have hI : Complex.I * (Complex.I * (γ : ℂ)) = -(γ : ℂ) := by
      calc
        Complex.I * (Complex.I * (γ : ℂ)) = (Complex.I * Complex.I) * (γ : ℂ) := by ring
        _ = -(γ : ℂ) := by rw [Complex.I_mul_I]; ring
    fin_cases s <;> fin_cases s'
    · simp only [Fin.isValue, Fin.zero_eta, QuantumInformation.pauliVecMat_apply_zero_zero,
        add_zero]
      rw [← mul_assoc, mul_comm ((β : ℂ) ^ (x' : ℕ)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hβ_ne), mul_one]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        QuantumInformation.pauliVecMat_apply_zero_one, mul_zero, sub_zero, add_zero]
      rw [hI, sub_neg_eq_add]
      have hadd : ((m + Real.cos ky : ℝ) : ℂ) + γ = ((m + Real.cos ky + γ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hadd]
      calc
        (β : ℂ) ^ (x' : ℕ) * (((m + Real.cos ky + γ : ℝ) : ℂ) *
            ((β : ℂ) ^ ((x' : ℕ) + 1))⁻¹)
            = ((β : ℂ) ^ (x' : ℕ) * ((β : ℂ) ^ (x' : ℕ))⁻¹) *
                (((m + Real.cos ky + γ : ℝ) : ℂ) * (β : ℂ)⁻¹) := by
              rw [pow_succ, mul_inv]
              ring
        _ = (cylinderEffMass ky m γ : ℂ) := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hβ_ne), one_mul, hdiv_eff]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        QuantumInformation.pauliVecMat_apply_one_zero, mul_zero, add_zero]
      rw [hI, ← sub_eq_add_neg]
      have hsub : ((m + Real.cos ky : ℝ) : ℂ) - γ = ((m + Real.cos ky - γ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub]
      calc
        (β : ℂ) ^ ((x' : ℕ) + 1) * (((m + Real.cos ky - γ : ℝ) : ℂ) *
            ((β : ℂ) ^ (x' : ℕ))⁻¹)
            = ((β : ℂ) ^ (x' : ℕ) * ((β : ℂ) ^ (x' : ℕ))⁻¹) *
                (((m + Real.cos ky - γ : ℝ) : ℂ) * (β : ℂ)) := by
              rw [pow_succ]
              ring
        _ = (cylinderEffMass ky m γ : ℂ) := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hβ_ne), one_mul, hmul_eff]
    · simp only [Fin.isValue, Fin.mk_one, QuantumInformation.pauliVecMat_apply_one_one]
      rw [← mul_assoc, mul_comm ((β : ℂ) ^ ((x' : ℕ) + 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hβ_ne), mul_one]
  · by_cases hxp : x'.val = x.val + 1
    · simp only [hxx, ↓reduceIte]
      split_ifs
      fin_cases s <;> fin_cases s'
      · simp
      · simp
      · have hexp : (x : ℕ) + 1 = (x' : ℕ) + 0 := by omega
        simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, chernHopPlusX_apply_one_zero, one_mul]
        rw [hexp, mul_inv_cancel₀ (pow_ne_zero _ hβ_ne)]
      · simp
    · by_cases hxm : x.val = x'.val + 1
      · simp only [hxx, hxp, ↓reduceIte]
        split_ifs
        fin_cases s <;> fin_cases s'
        · simp
        · have hexp : (x : ℕ) + 0 = (x' : ℕ) + 1 := by omega
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, chernHopMinusX_apply_zero_one, one_mul]
          rw [hexp, mul_inv_cancel₀ (pow_ne_zero _ hβ_ne)]
        · simp
        · simp
      · simp [hxx, hxp, hxm]

/-- Generalized Brillouin zone (GBZ) effective squared hopping amplitude
$(m + \cos k_y)^2 - \gamma^2$ (main text lines 183–184). -/
noncomputable def gbzHoppingSq (ky m γ : ℝ) : ℝ :=
  (m + Real.cos ky) ^ 2 - γ ^ 2

/-- Definitional expansion of `gbzHoppingSq`. -/
theorem gbzHoppingSq_def (ky m γ : ℝ) :
    gbzHoppingSq ky m γ = (m + Real.cos ky) ^ 2 - γ ^ 2 := by
  rfl

/-- **Main text lines 183–184 (Imaginary effective GBZ hopping at $m = 1, k_y = \pi$)**:
For $m = 1$ and $\gamma \ne 0$, at $k_y = \pi$ the GBZ discriminant
$(1 + \cos \pi)^2 - \gamma^2 = -\gamma^2 < 0$, so the effective hopping
$\sqrt{(1 + \cos k_y)^2 - \gamma^2}$ over $\mathbb{C}$ becomes purely imaginary. -/
theorem gbzHoppingSq_pi_neg {γ : ℝ} (hγ : γ ≠ 0) :
    gbzHoppingSq Real.pi 1 γ < 0 := by
  rw [gbzHoppingSq_def, Real.cos_pi]
  have hsq : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  linarith

/-- Characteristic polynomial of the $L_x = 1$ cylinder Chern Hamiltonian at $k_y = \pi, m = 1$:
$\chi_{H_{\mathrm{cyl}}(1, \pi, 1, \gamma)}(X) = X^2 + \gamma^2$. -/
theorem cylinderChernHam_one_pi_charpoly (γ : ℝ) :
    (cylinderChernHam 1 Real.pi 1 γ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C ((γ : ℂ) ^ 2) := by
  let e : Fin 1 × Fin 2 ≃ Fin 2 :=
    { toFun := fun p ↦ p.2
      invFun := fun s ↦ (0, s)
      left_inv := fun ⟨x, s⟩ ↦ by fin_cases x; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.charpoly_reindex e]
  have hmat : Matrix.reindex e e (cylinderChernHam 1 Real.pi 1 γ) =
      QuantumInformation.pauliVecMat 0 (Complex.I * γ) 0 := by
    ext s s'
    fin_cases s <;> fin_cases s' <;>
      simp [e, Real.cos_pi, Real.sin_pi]
  rw [hmat, QuantumInformation.pauliVecMat_charpoly]
  have hid : (0 : ℂ) ^ 2 + (Complex.I * (γ : ℂ)) ^ 2 + 0 ^ 2 = -((γ : ℂ) ^ 2) := by
    calc
      (0 : ℂ) ^ 2 + (Complex.I * (γ : ℂ)) ^ 2 + 0 ^ 2
          = (Complex.I * Complex.I) * (γ : ℂ) ^ 2 := by ring
      _ = -((γ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [hid, map_neg, sub_neg_eq_add]

/-- **Fig. 1(a3) & lines 183–184 (Complex cylinder eigenvalues at $k_y = \pi$)**:
For $m = 1, k_y = \pi$, and any $\gamma \ne 0$, `cylinderChernHam 1 Real.pi 1 γ` possesses the
purely imaginary eigenvalue $i\gamma$ with nonzero imaginary part $\mathrm{Im}(i\gamma) = \gamma$.
-/
theorem cylinderChernHam_one_pi_eigenvalues_imag {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ v : Fin 1 × Fin 2 → ℂ, v ≠ 0 ∧
      cylinderChernHam 1 Real.pi 1 γ *ᵥ v = (Complex.I * γ) • v ∧
      (Complex.I * (γ : ℂ)).im ≠ 0 := by
  have hroot : (cylinderChernHam 1 Real.pi 1 γ).charpoly.IsRoot (Complex.I * γ) := by
    rw [Polynomial.IsRoot.def, cylinderChernHam_one_pi_charpoly, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    calc
      (Complex.I * (γ : ℂ)) ^ 2 + (γ : ℂ) ^ 2
          = (Complex.I * Complex.I + 1) * (γ : ℂ) ^ 2 := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  have hdet : (Matrix.scalar (Fin 1 × Fin 2) (Complex.I * γ) -
      cylinderChernHam 1 Real.pi 1 γ).det = 0 := by
    simpa [Polynomial.IsRoot.def, Matrix.eval_charpoly] using hroot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : cylinderChernHam 1 Real.pi 1 γ *ᵥ v = (Complex.I * γ) • v := by
    have hsub : (Complex.I * γ) • v - cylinderChernHam 1 Real.pi 1 γ *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv0
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨v, hv_ne, heig, by simp [hγ]⟩

end CylinderSimilarity

end Papers.arxiv_2507_17295
