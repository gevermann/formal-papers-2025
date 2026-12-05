module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_09979.GL2Cosets
public import Papers.arxiv_2507_09979.GL2Eisenstein

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Compactness.Compact

/-!
# $\mathrm{GL}_2(\mathbb{Z})$-Invariant Distribution and Borel-Quotient Eisenstein Series

This module formalizes the Borel-quotient presentation of the $\mathrm{GL}_2$-Eisenstein series
$\Phi_\gamma$ on $\mathrm{GL}_2(\mathbb{Z}) / B(\mathbb{Z})$, the
$\mathrm{GL}_2(\mathbb{Z})$-invariant distribution $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}$ on
principal series representations, its cusp-plus-delta decomposition (Corollary 3.1), divergence
witnesses when $\mathrm{Im}(\gamma_1 - \gamma_2) \le 1$, and the invariant Lebesgue functional at
the boundary parameter $\gamma = (\imath/2, -\imath/2)$ from Section 3 of Anton A. Gerasimov,
Dmitry R. Lebedev, and Sergey V. Oblezin, *Global $\mathrm{GL}_2$ Hecke-Baxter operator*
(`arXiv:2507.09979v2`). All declarations are verified under standard Lean axioms.

## Main declarations

- **Borel-quotient Eisenstein series**: `HeckeBaxter.borelChar_borelGL2Z`,
  `HeckeBaxter.sphericalInduced_borelGL2Z_mul`, `HeckeBaxter.sphericalInduced_borelGL2Z_inv_mul`,
  `HeckeBaxter.gl2BorelCosetTerm`, `HeckeBaxter.summable_gl2BorelCosetTerm`,
  `HeckeBaxter.gl2Eisenstein_eq_tsum_borelQuot`.
- **$\mathrm{GL}_2(\mathbb{Z})$-invariant distribution $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}$**:
  `HeckeBaxter.gl2ZDistTermQuot`, `HeckeBaxter.gl2ZDist`,
  `HeckeBaxter.isInPrincipalSeries_right_mul`, `HeckeBaxter.gl2ZDist_right_mul`,
  `HeckeBaxter.gl2ZDist_sphericalInduced_right_mul`,
  `HeckeBaxter.tendsto_cusp_of_isInPrincipalSeries`, `HeckeBaxter.summable_gl2ZDistTermQuot`,
  `HeckeBaxter.gl2ZDist_eq_cusp_add_tsum`.
- **Divergence witness and boundary invariant functional**:
  `HeckeBaxter.not_summable_gl2ZDistTermQuot_half_I`,
  `HeckeBaxter.lebesguePrincipalFunctional`,
  `HeckeBaxter.lebesguePrincipalFunctional_sphericalInduced_ne_zero`,
  `HeckeBaxter.lebesguePrincipalFunctional_right_mul`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3, Lemma 3.1, Corollary 3.1, & Proposition 3.1 (`\label{SphVect2}`, `\label{Dec45}`,
    `\label{SphVect3}`, eq. `(3.31)`): `HeckeBaxter.gl2ZDistTermQuot`, `HeckeBaxter.gl2ZDist`,
    `HeckeBaxter.gl2ZDist_right_mul`, `HeckeBaxter.summable_gl2ZDistTermQuot`,
    `HeckeBaxter.gl2ZDist_eq_cusp_add_tsum`, `HeckeBaxter.gl2BorelCosetTerm`,
    `HeckeBaxter.gl2Eisenstein_eq_tsum_borelQuot`.

## Formalization notes

- In Lemma 3.1 (`HBGL2Qv2.tex:1119-1142`, `\label{SphVect2}`), the series
  $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}(x) = \sum_{(m,n)\in\mathcal{P}}
  |n|^{-\imath(\bar\gamma_1-\bar\gamma_2)} \delta(m+nx)$ is stated without repeating the
  convergence condition $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$ (stated in Proposition 3.1,
  line 1386, while line 1104 requires $\mathrm{Im}(\gamma_1), \mathrm{Im}(\gamma_2) \neq 0$).
  At the in-domain boundary parameter $\gamma = (\imath/2, -\imath/2)$, the series diverges on
  the spherical vector (`HeckeBaxter.not_summable_gl2ZDistTermQuot_half_I`), whereas the
  Lebesgue integral functional $F \mapsto \int_{\mathbb{R}} F(n_x)\,\mathrm{d}x$ provides a
  convergent nonzero $\mathrm{GL}_2(\mathbb{R})$-invariant (hence
  $\mathrm{GL}_2(\mathbb{Z})$-invariant) functional
  (`HeckeBaxter.lebesguePrincipalFunctional_right_mul`,
  `HeckeBaxter.lebesguePrincipalFunctional_sphericalInduced_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix MeasureTheory
open scoped Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Borel-quotient presentation of $\Phi_\gamma$ and invariant distribution -/

private lemma abs_int_unit_cast (ε : ℤˣ) : |((ε : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private lemma map_gl2Z_det_abs (γ : GL (Fin 2) ℤ) :
    |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  change |((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).det| = 1
  rw [Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
    ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, ← Matrix.det_fin_two,
    ← Matrix.GeneralLinearGroup.val_det_apply]
  exact abs_int_unit_cast γ.det

private lemma gl2R_mul_entries (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The spherical Borel character `borelChar γ₁ γ₂` is trivial on the integral Borel subgroup
`borelGL2Z` since diagonal entries in `borelGL2Z` are `±1`. -/
theorem borelChar_borelGL2Z (γ₁ γ₂ : ℂ) (b : borelGL2Z) :
    borelChar γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 : GL (Fin 2) ℝ) =
      1 := by
  obtain ⟨ε₁, ε₂, r, hbm⟩ := (mem_borelGL2Z_iff_exists b.1).mp b.2
  have h00 : |(Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 1 := by
    change |(((b.1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)| = 1
    rw [hbm]; exact abs_int_unit_cast ε₁
  have h11 : |(Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1| = 1 := by
    change |(((b.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)| = 1
    rw [hbm]; exact abs_int_unit_cast ε₂
  rw [borelChar_def, h00, h11, Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow, one_mul]

/-- Left invariance of `sphericalInduced` under the integral Borel subgroup `borelGL2Z`. -/
theorem sphericalInduced_borelGL2Z_mul (γ₁ γ₂ : ℂ) (b : borelGL2Z) (g : GL (Fin 2) ℝ) :
    sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 * g) =
      sphericalInduced γ₁ γ₂ g := by
  have hb01 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    change (((b.1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) = 0
    rw [(mem_borelGL2Z_iff b.1).mp b.2, Int.cast_zero]
  rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ _ hb01 g, borelChar_borelGL2Z, one_mul]

/-- Left invariance of `sphericalInduced` under inverses of elements in `borelGL2Z`. -/
theorem sphericalInduced_borelGL2Z_inv_mul (γ₁ γ₂ : ℂ) (b : borelGL2Z) (g : GL (Fin 2) ℝ) :
    sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1⁻¹ * g) =
      sphericalInduced γ₁ γ₂ g :=
  sphericalInduced_borelGL2Z_mul γ₁ γ₂ ⟨b.1⁻¹, borelGL2Z.inv_mem b.2⟩ g

/-- Matrix-element summand $\langle \pi^\vee_\gamma(\alpha)\delta, \pi_\gamma(g)\phi_{O_2}\rangle$
descended to the genuine coset space `GL (Fin 2) ℤ ⧸ borelGL2Z`. -/
def gl2BorelCosetTerm (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) : GL (Fin 2) ℤ ⧸ borelGL2Z → ℂ :=
  Quotient.lift (fun α : GL (Fin 2) ℤ ↦
    sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹ * g))
    (fun α β hαβ ↦ by
      rw [show β⁻¹ = (α⁻¹ * β)⁻¹ * α⁻¹ by group, map_mul, mul_assoc]
      exact (sphericalInduced_borelGL2Z_inv_mul γ₁ γ₂
        ⟨α⁻¹ * β, QuotientGroup.leftRel_apply.mp hαβ⟩ _).symm)

/-- Defining equation for `gl2BorelCosetTerm`. -/
theorem gl2BorelCosetTerm_def (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2BorelCosetTerm γ₁ γ₂ g = Quotient.lift (fun α : GL (Fin 2) ℤ ↦
      sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹ * g))
      (fun α β hαβ ↦ by
        rw [show β⁻¹ = (α⁻¹ * β)⁻¹ * α⁻¹ by group, map_mul, mul_assoc]
        exact (sphericalInduced_borelGL2Z_inv_mul γ₁ γ₂
          ⟨α⁻¹ * β, QuotientGroup.leftRel_apply.mp hαβ⟩ _).symm) := by rfl

/-- Evaluation of `gl2BorelCosetTerm` on the coset of `α : GL (Fin 2) ℤ`. -/
@[simp]
theorem gl2BorelCosetTerm_mk (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) (α : GL (Fin 2) ℤ) :
    gl2BorelCosetTerm γ₁ γ₂ g (α : GL (Fin 2) ℤ ⧸ borelGL2Z) =
      sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹ * g) := by
  rfl

private lemma gl2Z_inv_row0 (α : GL (Fin 2) ℤ) :
    ((α⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
        (α.det : ℤ) * (α : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ∧
      ((α⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
        -((α.det : ℤ) * (α : Matrix (Fin 2) (Fin 2) ℤ) 0 1) := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := (α : Matrix (Fin 2) (Fin 2) ℤ); set ε : ℤ := (α.det : ℤ)
  set A : Matrix (Fin 2) (Fin 2) ℤ := !![ε * M 1 1, -(ε * M 0 1); -(ε * M 1 0), ε * M 0 0]
  have hε2 : ε * ε = 1 := HeckeBaxter.int_unit_sq α.det
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ε := by
    dsimp [M, ε]; rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
  have hmul : M * A = 1 := by
    rw [HeckeBaxter.matrix_fin_two_eq_of M, HeckeBaxter.mul_fin_two_entries]
    ext i j; fin_cases i <;> fin_cases j
    · change M 0 0 * (ε * M 1 1) + M 0 1 * -(ε * M 1 0) = 1; linear_combination ε * hdet + hε2
    · change M 0 0 * -(ε * M 0 1) + M 0 1 * (ε * M 0 0) = 0; ring
    · change M 1 0 * (ε * M 1 1) + M 1 1 * -(ε * M 1 0) = 0; ring
    · change M 1 0 * -(ε * M 0 1) + M 1 1 * (ε * M 0 0) = 1; linear_combination ε * hdet + hε2
  have h1 := HeckeBaxter.gl2Z_cancel_left (g := α) (A := 1) (B := A) hmul.symm
  rw [Matrix.mul_one] at h1; rw [h1]; exact ⟨rfl, rfl⟩

private def primitivePairEquiv : PrimitivePair ≃ { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } where
  toFun u := ⟨u.1, (isPrimitiveRep_iff u.1.1 u.1.2).mpr u.2⟩
  invFun p := ⟨p.1, (isPrimitiveRep_iff p.1.1 p.1.2).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def negFstPrimitivePair (u : PrimitivePair) : PrimitivePair :=
  primitivePairOfCoprime (-u.1.1) u.1.2 (by simpa [Int.gcd] using u.gcd_eq_one)

private lemma negFstPrimitivePair_involutive (u : PrimitivePair) :
    negFstPrimitivePair (negFstPrimitivePair u) = u := by
  dsimp only [negFstPrimitivePair]
  set v := primitivePairOfCoprime (-u.1.1) u.1.2 (by simpa [Int.gcd] using u.gcd_eq_one)
  obtain ⟨h1a, h1b⟩ := primitivePairOfCoprime_spec (-u.1.1) u.1.2
    (by simpa [Int.gcd] using u.gcd_eq_one)
  obtain ⟨h2a, h2b⟩ := primitivePairOfCoprime_spec (-v.1.1) v.1.2
    (by simpa [Int.gcd] using v.gcd_eq_one)
  refine (u.eq_of_unit_smul
    (ε := primitivePairSign (-u.1.1) u.1.2 * primitivePairSign (-v.1.1) v.1.2) ?_ ?_).1.symm
  · push_cast; linear_combination -h1a + (primitivePairSign (-u.1.1) u.1.2 : ℤ) * h2a
  · push_cast; linear_combination h1b + (primitivePairSign (-u.1.1) u.1.2 : ℤ) * h2b

private def negFstPrimitiveEquiv : PrimitivePair ≃ { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } :=
  (Equiv.ofBijective negFstPrimitivePair
    (Function.Involutive.bijective negFstPrimitivePair_involutive)).trans primitivePairEquiv

private lemma gl2BorelCosetTerm_borelCosetRep (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) (u : PrimitivePair) :
    gl2BorelCosetTerm γ₁ γ₂ g (borelCosetRep u : GL (Fin 2) ℤ ⧸ borelGL2Z) =
      gl2EisensteinTerm γ₁ γ₂ g (negFstPrimitiveEquiv u).1.2 (negFstPrimitiveEquiv u).1.1 := by
  obtain ⟨h00, h01⟩ := gl2Z_inv_row0 (borelCosetRep u)
  rw [borelCosetRep_one_one] at h00; rw [borelCosetRep_zero_one] at h01
  rw [gl2BorelCosetTerm_mk,
    sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm γ₁ γ₂ g (borelCosetRep u)⁻¹ h00 h01]
  have hdet_eq : gl2EisensteinTerm γ₁ γ₂ g (((borelCosetRep u).det : ℤ) * u.1.2)
      (-(((borelCosetRep u).det : ℤ) * u.1.1)) = gl2EisensteinTerm γ₁ γ₂ g u.1.2 (-u.1.1) := by
    rcases Int.units_eq_one_or (borelCosetRep u).det with hdet | hdet
    · simp [hdet]
    · simp only [hdet, Units.val_neg, Units.val_one, neg_mul, one_mul]
      simpa using gl2EisensteinTerm_neg γ₁ γ₂ g u.1.2 (-u.1.1)
  rw [hdet_eq]
  set v : PrimitivePair := negFstPrimitivePair u
  set ε : ℤˣ := primitivePairSign (-u.1.1) u.1.2
  have hspec : -u.1.1 = (ε : ℤ) * v.1.1 ∧ u.1.2 = (ε : ℤ) * v.1.2 :=
    primitivePairOfCoprime_spec (-u.1.1) u.1.2 (by simpa [Int.gcd] using u.gcd_eq_one)
  change gl2EisensteinTerm γ₁ γ₂ g u.1.2 (-u.1.1) = gl2EisensteinTerm γ₁ γ₂ g v.1.2 v.1.1
  rw [hspec.1, hspec.2]
  rcases Int.units_eq_one_or ε with hε | hε
  · simp [hε]
  · simp only [hε, Units.val_neg, Units.val_one, neg_mul, one_mul]
    exact gl2EisensteinTerm_neg γ₁ γ₂ g _ _

/-- Absolute convergence of `gl2BorelCosetTerm` over `GL (Fin 2) ℤ ⧸ borelGL2Z` when
`1 < (γ₁ - γ₂).im`. -/
theorem summable_gl2BorelCosetTerm {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) (g : GL (Fin 2) ℝ) :
    Summable (gl2BorelCosetTerm γ₁ γ₂ g) := by
  rw [← (gl2ZBorelQuotEquiv.trans negFstPrimitiveEquiv).symm.summable_iff]
  refine (summable_gl2EisensteinTerm γ₁ γ₂ hγ g).congr fun p ↦ ?_
  change gl2EisensteinTerm γ₁ γ₂ g p.1.2 p.1.1 =
    gl2BorelCosetTerm γ₁ γ₂ g (gl2ZBorelQuotEquiv.symm (negFstPrimitiveEquiv.symm p))
  rw [gl2ZBorelQuotEquiv_symm_apply, gl2BorelCosetTerm_borelCosetRep, Equiv.apply_symm_apply]

/-- Presentation of the $\mathrm{GL}_2$-Eisenstein series as a sum over the genuine Borel coset
space `GL (Fin 2) ℤ ⧸ borelGL2Z`. -/
theorem gl2Eisenstein_eq_tsum_borelQuot (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ g =
      ∑' q : GL (Fin 2) ℤ ⧸ borelGL2Z, gl2BorelCosetTerm γ₁ γ₂ g q := by
  rw [← gl2ZBorelQuotEquiv.symm.tsum_eq]
  simp only [gl2ZBorelQuotEquiv_symm_apply, gl2BorelCosetTerm_borelCosetRep]
  rw [gl2Eisenstein_def, ← negFstPrimitiveEquiv.tsum_eq]

/-- Single coset summand `F (α⁻¹)` of the `GL₂(ℤ)`-invariant distribution `φ^∨_{GL₂(ℤ)}`
evaluated on `F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B`, descended to `GL (Fin 2) ℤ ⧸ borelGL2Z`. -/
def gl2ZDistTermQuot (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ)
    (hF : IsInPrincipalSeries γ₁ γ₂ F) : GL (Fin 2) ℤ ⧸ borelGL2Z → ℂ :=
  Quotient.lift (fun α : GL (Fin 2) ℤ ↦
    F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹))
    (fun α β hαβ ↦ by
      rw [show β⁻¹ = (α⁻¹ * β)⁻¹ * α⁻¹ by group, map_mul]
      have hb : (α⁻¹ * β)⁻¹ ∈ borelGL2Z :=
        borelGL2Z.inv_mem (QuotientGroup.leftRel_apply.mp hαβ)
      have hb01 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (α⁻¹ * β)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
        change ((((α⁻¹ * β)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) = 0
        rw [(mem_borelGL2Z_iff _).mp hb, Int.cast_zero]
      rw [hF _ hb01 _, borelChar_borelGL2Z γ₁ γ₂ ⟨(α⁻¹ * β)⁻¹, hb⟩, one_mul])

/-- Defining equation for `gl2ZDistTermQuot`. -/
theorem gl2ZDistTermQuot_def (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ)
    (hF : IsInPrincipalSeries γ₁ γ₂ F) :
    gl2ZDistTermQuot γ₁ γ₂ F hF =
      Quotient.lift (fun α : GL (Fin 2) ℤ ↦
        F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹))
        (fun α β hαβ ↦ by
          rw [show β⁻¹ = (α⁻¹ * β)⁻¹ * α⁻¹ by group, map_mul]
          have hb : (α⁻¹ * β)⁻¹ ∈ borelGL2Z :=
            borelGL2Z.inv_mem (QuotientGroup.leftRel_apply.mp hαβ)
          have hb01 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (α⁻¹ * β)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
            change ((((α⁻¹ * β)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) = 0
            rw [(mem_borelGL2Z_iff _).mp hb, Int.cast_zero]
          rw [hF _ hb01 _, borelChar_borelGL2Z γ₁ γ₂ ⟨(α⁻¹ * β)⁻¹, hb⟩, one_mul]) := by rfl

/-- Evaluation of `gl2ZDistTermQuot` at the coset of `α : GL (Fin 2) ℤ`. -/
@[simp]
theorem gl2ZDistTermQuot_mk (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ)
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (α : GL (Fin 2) ℤ) :
    gl2ZDistTermQuot γ₁ γ₂ F hF (α : GL (Fin 2) ℤ ⧸ borelGL2Z) =
      F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹) := by rfl

/-- The `GL₂(ℤ)`-invariant distribution `φ^∨_{GL₂(ℤ)}` acting on `F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B`
via the Borel-coset sum `∑_{α ∈ GL₂(ℤ) / B(ℤ)} F(α⁻¹)` (Corollary 3.1, `\label{Dec45}`). -/
def gl2ZDist (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ)
    (hF : IsInPrincipalSeries γ₁ γ₂ F) : ℂ :=
  ∑' q : GL (Fin 2) ℤ ⧸ borelGL2Z, gl2ZDistTermQuot γ₁ γ₂ F hF q

/-- Defining equation for `gl2ZDist`. -/
theorem gl2ZDist_def (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ)
    (hF : IsInPrincipalSeries γ₁ γ₂ F) :
    gl2ZDist γ₁ γ₂ F hF =
      ∑' q : GL (Fin 2) ℤ ⧸ borelGL2Z, gl2ZDistTermQuot γ₁ γ₂ F hF q := by rfl

/-- Right translation preserves `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_right_mul (γ₁ γ₂ : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (g : GL (Fin 2) ℝ) :
    IsInPrincipalSeries γ₁ γ₂ (fun h ↦ F (h * g)) := fun b hb01 h ↦ by
  dsimp only; rw [mul_assoc, hF b hb01 (h * g)]

private def borelQuotMulLeft (γ : GL (Fin 2) ℤ) : Equiv.Perm (GL (Fin 2) ℤ ⧸ borelGL2Z) where
  toFun := Quotient.map' (γ * ·) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [_root_.mul_inv_rev, mul_assoc] using hab
  invFun := Quotient.map' (γ⁻¹ * ·) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [_root_.mul_inv_rev, mul_assoc] using hab
  left_inv q := Quotient.inductionOn' q fun a ↦ by simp [inv_mul_cancel_left]
  right_inv q := Quotient.inductionOn' q fun a ↦ by simp [mul_inv_cancel_left]

/-- `GL₂(ℤ)`-invariance of the distribution `φ^∨_{GL₂(ℤ)}` on `Ind_B^{GL₂(ℝ)} χ_γ^B`:
pairing `φ^∨_{GL₂(ℤ)}` with `g ↦ F (g * γ)` equals pairing with `F` for every `γ ∈ GL₂(ℤ)`. -/
theorem gl2ZDist_right_mul (γ₁ γ₂ : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (γ : GL (Fin 2) ℤ) :
    gl2ZDist γ₁ γ₂ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ))
      (isInPrincipalSeries_right_mul γ₁ γ₂ hF _) =
      gl2ZDist γ₁ γ₂ F hF := by
  rw [gl2ZDist_def, gl2ZDist_def, ← (borelQuotMulLeft γ).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn' with
  | h α =>
    change gl2ZDistTermQuot γ₁ γ₂ _ _ ((γ * α : GL (Fin 2) ℤ) : GL (Fin 2) ℤ ⧸ borelGL2Z) =
      gl2ZDistTermQuot γ₁ γ₂ F hF (α : GL (Fin 2) ℤ ⧸ borelGL2Z)
    rw [gl2ZDistTermQuot_mk, gl2ZDistTermQuot_mk, _root_.mul_inv_rev, map_mul, mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Pairing `φ^∨_{GL₂(ℤ)}` with `π_γ(g) φ_{O₂}` reproduces the `GL₂`-Eisenstein function
`Φ_γ(g)` (eq. `(3.33)`). -/
theorem gl2ZDist_sphericalInduced_right_mul (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2ZDist γ₁ γ₂ (fun h ↦ sphericalInduced γ₁ γ₂ (h * g))
      (isInPrincipalSeries_right_mul γ₁ γ₂ (isInPrincipalSeries_sphericalInduced γ₁ γ₂) g) =
      gl2Eisenstein γ₁ γ₂ g := by
  rw [gl2Eisenstein_eq_tsum_borelQuot, gl2ZDist_def]
  refine tsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn' with
  | h _ => rfl

private lemma gl2Z_inv_all_entries (α : GL (Fin 2) ℤ) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := (α : Matrix (Fin 2) (Fin 2) ℤ)
    let ε : ℤ := (α.det : ℤ)
    ((α⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![ε * M 1 1, -(ε * M 0 1)], ![-(ε * M 1 0), ε * M 0 0]] := by
  intro M ε
  set A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of ![![ε * M 1 1, -(ε * M 0 1)], ![-(ε * M 1 0), ε * M 0 0]]
  have hε2 : ε * ε = 1 := HeckeBaxter.int_unit_sq α.det
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ε := by
    dsimp [M, ε]; rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
  have hmul : M * A = 1 := by
    rw [HeckeBaxter.matrix_fin_two_eq_of M, HeckeBaxter.mul_fin_two_entries]
    ext i j; fin_cases i <;> fin_cases j
    · change M 0 0 * (ε * M 1 1) + M 0 1 * -(ε * M 1 0) = 1; linear_combination ε * hdet + hε2
    · change M 0 0 * -(ε * M 0 1) + M 0 1 * (ε * M 0 0) = 0; ring
    · change M 1 0 * (ε * M 1 1) + M 1 1 * -(ε * M 1 0) = 0; ring
    · change M 1 0 * -(ε * M 0 1) + M 1 1 * (ε * M 0 0) = 1; linear_combination ε * hdet + hε2
  simpa only [Matrix.mul_one] using
    HeckeBaxter.gl2Z_cancel_left (g := α) (A := 1) (B := A) hmul.symm

private lemma gl2ZDistTermQuot_eq_gl2ZDistTerm_of_snd_ne_zero (γ₁ γ₂ : ℂ)
    {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F) (α : GL (Fin 2) ℤ)
    (hn : (α : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0) :
    gl2ZDistTermQuot γ₁ γ₂ F hF (α : GL (Fin 2) ℤ ⧸ borelGL2Z) =
      gl2ZDistTerm γ₁ γ₂ ((α : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
        ((α : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (fun x ↦ F (unipotentGL2R x)) := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := (α : Matrix (Fin 2) (Fin 2) ℤ)
  set k : ℤ := M 0 0; set m : ℤ := M 0 1; set l : ℤ := M 1 0; set n : ℤ := M 1 1
  set ε : ℤ := (α.det : ℤ)
  have hε2 : ε * ε = 1 := HeckeBaxter.int_unit_sq α.det
  have hdet : k * n - l * m = ε := by
    have hdet_raw : (α : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (α : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (α : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (α : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (α.det : ℤ) := by
      rw [← Matrix.det_fin_two, Matrix.GeneralLinearGroup.val_det_apply]
    dsimp [k, m, l, n, ε, M]
    linear_combination hdet_raw
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hεR : (ε : ℝ) * (ε : ℝ) = 1 := by exact_mod_cast hε2
  let b : GL (Fin 2) ℝ :=
    { val := Matrix.of ![![(ε : ℝ) * (n : ℝ), 0], ![-((ε : ℝ) * (l : ℝ)), (n : ℝ)⁻¹]]
      inv := Matrix.of ![![(ε : ℝ) * (n : ℝ)⁻¹, 0], ![(l : ℝ), (n : ℝ)]]
      val_inv := by
        change Matrix.of ![![(ε : ℝ) * (n : ℝ), 0], ![-((ε : ℝ) * (l : ℝ)), (n : ℝ)⁻¹]] *
          Matrix.of ![![(ε : ℝ) * (n : ℝ)⁻¹, 0], ![(l : ℝ), (n : ℝ)]] = 1
        rw [gl2R_mul_entries]
        ext i j; fin_cases i <;> fin_cases j
        · change (ε : ℝ) * (n : ℝ) * ((ε : ℝ) * (n : ℝ)⁻¹) + 0 * (l : ℝ) = 1
          calc (ε : ℝ) * (n : ℝ) * ((ε : ℝ) * (n : ℝ)⁻¹) + 0 * (l : ℝ)
              = ((ε : ℝ) * (ε : ℝ)) * ((n : ℝ) * (n : ℝ)⁻¹) := by ring
            _ = 1 := by rw [hεR, mul_inv_cancel₀ hnR, mul_one]
        · change (ε : ℝ) * (n : ℝ) * 0 + 0 * (n : ℝ) = 0; ring
        · change -((ε : ℝ) * (l : ℝ)) * ((ε : ℝ) * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * (l : ℝ) = 0
          have hrow : -((ε : ℝ) * (l : ℝ)) * ((ε : ℝ) * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * (l : ℝ) =
              (1 - (ε : ℝ) * (ε : ℝ)) * ((l : ℝ) * (n : ℝ)⁻¹) := by ring
          rw [hrow, hεR, sub_self, zero_mul]
        · change -((ε : ℝ) * (l : ℝ)) * 0 + (n : ℝ)⁻¹ * (n : ℝ) = 1
          rw [mul_zero, zero_add, inv_mul_cancel₀ hnR]
      inv_val := by
        change Matrix.of ![![(ε : ℝ) * (n : ℝ)⁻¹, 0], ![(l : ℝ), (n : ℝ)]] *
          Matrix.of ![![(ε : ℝ) * (n : ℝ), 0], ![-((ε : ℝ) * (l : ℝ)), (n : ℝ)⁻¹]] = 1
        rw [gl2R_mul_entries]
        ext i j; fin_cases i <;> fin_cases j
        · change (ε : ℝ) * (n : ℝ)⁻¹ * ((ε : ℝ) * (n : ℝ)) + 0 * -((ε : ℝ) * (l : ℝ)) = 1
          calc (ε : ℝ) * (n : ℝ)⁻¹ * ((ε : ℝ) * (n : ℝ)) + 0 * -((ε : ℝ) * (l : ℝ))
              = ((ε : ℝ) * (ε : ℝ)) * ((n : ℝ)⁻¹ * (n : ℝ)) := by ring
            _ = 1 := by rw [hεR, inv_mul_cancel₀ hnR, mul_one]
        · change (ε : ℝ) * (n : ℝ)⁻¹ * 0 + 0 * (n : ℝ)⁻¹ = 0; ring
        · change (l : ℝ) * ((ε : ℝ) * (n : ℝ)) + (n : ℝ) * -((ε : ℝ) * (l : ℝ)) = 0; ring
        · change (l : ℝ) * 0 + (n : ℝ) * (n : ℝ)⁻¹ = 1
          rw [mul_zero, zero_add, mul_inv_cancel₀ hnR] }
  have hmul : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α⁻¹ =
      b * unipotentGL2R (-(m : ℝ) / n) := by
    apply Units.ext
    change ((α⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
      (b : Matrix (Fin 2) (Fin 2) ℝ) * (unipotentGL2R (-(m : ℝ) / n) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [gl2Z_inv_all_entries α, unipotentGL2R_coe]
    dsimp [b]
    rw [gl2R_mul_entries]
    ext i j; fin_cases i <;> fin_cases j
    · change ((ε * n : ℤ) : ℝ) = (ε : ℝ) * (n : ℝ) * 1 + 0 * 0; push_cast; ring
    · change ((-(ε * m) : ℤ) : ℝ) = (ε : ℝ) * (n : ℝ) * (-(m : ℝ) / (n : ℝ)) + 0 * 1
      push_cast; field_simp [hnR]; ring
    · change ((-(ε * l) : ℤ) : ℝ) = -((ε : ℝ) * (l : ℝ)) * 1 + (n : ℝ)⁻¹ * 0
      push_cast; ring
    · change ((ε * k : ℤ) : ℝ) = -((ε : ℝ) * (l : ℝ)) * (-(m : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ * 1
      push_cast
      have hk_eq : (l : ℝ) * (m : ℝ) + (ε : ℝ) = (k : ℝ) * (n : ℝ) := by
        have : l * m + ε = k * n := by linarith
        exact_mod_cast this
      calc (ε : ℝ) * (k : ℝ)
          = (ε : ℝ) * ((k : ℝ) * (n : ℝ)) / (n : ℝ) := by field_simp [hnR]
        _ = ((ε : ℝ) * ((l : ℝ) * (m : ℝ)) + (ε : ℝ) * (ε : ℝ)) / (n : ℝ) := by
            rw [← hk_eq, mul_add]
        _ = -((ε : ℝ) * (l : ℝ)) * (-(m : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ * 1 := by
            rw [hεR]; field_simp [hnR]
  have hb01 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have habs_ε : |(ε : ℝ)| = 1 := by
    rcases Int.units_eq_one_or α.det with h1 | h1 <;> simp only [ε, h1] <;> norm_num
  have habs_n : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  have habs_n_ne : ((|(n : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_n.ne'
  have hchar : borelChar γ₁ γ₂ b = ((|(n : ℝ)| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) := by
    rw [borelChar_def]
    change ((|(ε : ℝ) * (n : ℝ)| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
      ((|(n : ℝ)⁻¹| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) = _
    rw [abs_mul, habs_ε, one_mul, abs_inv, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg habs_n.le, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ habs_n_ne]
    congr 1; ring
  rw [gl2ZDistTermQuot_mk, hmul, hF b hb01 _, hchar, gl2ZDistTerm_def]

private noncomputable def lowerUnipotentGL2R (t : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of ![![1, 0], ![t, 1]]
  inv := Matrix.of ![![1, 0], ![-t, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma continuous_lowerUnipotentGL2R : Continuous lowerUnipotentGL2R := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;>
    dsimp [Function.comp_apply, lowerUnipotentGL2R] <;> fun_prop

private lemma lowerUnipotentGL2R_zero : lowerUnipotentGL2R 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentGL2R]

private lemma cusp_identity_of_isInPrincipalSeries (γ₁ γ₂ : ℂ)
    {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F) {x : ℝ} (hx : x ≠ 0) :
    ((|x| : ℝ) : ℂ) ^ (1 - Complex.I * (γ₁ - γ₂)) * F (unipotentGL2R x) =
      F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z *
        lowerUnipotentGL2R x⁻¹) := by
  let b : GL (Fin 2) ℝ :=
    { val := Matrix.of ![![x⁻¹, 0], ![1, -x]]
      inv := Matrix.of ![![x, 0], ![1, -x⁻¹]]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx] }
  have hmul : b * unipotentGL2R x =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z *
        lowerUnipotentGL2R x⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, unipotentGL2R_coe, lowerUnipotentGL2R, HeckeBaxter.swapGL2Z_coe,
        Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hx]
  have hb01 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have habs_ne : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_pos.ne'
  have hchar : borelChar γ₁ γ₂ b = ((|x| : ℝ) : ℂ) ^ (1 - Complex.I * (γ₁ - γ₂)) := by
    rw [borelChar_def]
    change ((|x⁻¹| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
      ((|-x| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) = _
    rw [abs_inv, abs_neg, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg habs_pos.le,
      ← Complex.cpow_neg, ← Complex.cpow_add _ _ habs_ne]
    congr 1; ring
  rw [← hchar, ← hF b hb01 (unipotentGL2R x), hmul]

/-- Cusp asymptotic for any continuous function `F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B`: as `x → +∞`,
`|x|^{1 - i(γ₁ - γ₂)} F(n_x)` converges to `F(w₀)` where `w₀ = [[0, 1], [1, 0]]`. -/
theorem tendsto_cusp_of_isInPrincipalSeries (γ₁ γ₂ : ℂ)
    {F : GL (Fin 2) ℝ → ℂ} (hF_cont : Continuous F) (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) :
    Filter.Tendsto
      (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - Complex.I * (γ₁ - γ₂)) * F (unipotentGL2R x))
      Filter.atTop
      (nhds (F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z))) := by
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z *
        lowerUnipotentGL2R x⁻¹))
      Filter.atTop
      (nhds (F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z))) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hu : Filter.Tendsto (fun x : ℝ ↦ lowerUnipotentGL2R x⁻¹) Filter.atTop (nhds 1) := by
      simpa only [lowerUnipotentGL2R_zero, Function.comp_def] using
        (continuous_lowerUnipotentGL2R.tendsto 0).comp h0
    simpa only [mul_one, Function.comp_def] using
      (hF_cont.tendsto _).comp (Filter.Tendsto.const_mul _ hu)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (cusp_identity_of_isInPrincipalSeries γ₁ γ₂ hF_ps hx.ne').symm

private lemma continuous_unipotentGL2R : Continuous unipotentGL2R := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩ <;>
  · simp only [Function.comp_def, unipotentGL2R_inv, unipotentGL2R_coe, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

private lemma exists_norm_unipotent_le_of_isInPrincipalSeries {γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) {F : GL (Fin 2) ℝ → ℂ} (hF_cont : Continuous F)
    (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      ‖F (unipotentGL2R x)‖ ≤ C * (1 + x ^ 2) ^ (-(1 + (γ₁ - γ₂).im) / 2) := by
  set σ : ℝ := (γ₁ - γ₂).im
  have hσ_pos : 0 < 1 + σ := by linarith
  have hcont0 : Continuous (fun x : ℝ ↦ ‖F (unipotentGL2R x)‖ * (1 + x ^ 2) ^ ((1 + σ) / 2)) :=
    (hF_cont.comp continuous_unipotentGL2R).norm.mul
      ((continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0.continuousOn
  have hcont1 : Continuous (fun t : ℝ ↦
      ‖F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z *
        lowerUnipotentGL2R t)‖) :=
    (hF_cont.comp (continuous_const.mul continuous_lowerUnipotentGL2R)).norm
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
  let C : ℝ := max (max C₀ 0) (max C₁ 0 * (2 : ℝ) ^ ((1 + σ) / 2))
  refine ⟨C, le_trans (le_max_right C₀ 0) (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : |x| ≤ 1
  · have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
    have hb := (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by positivity) _))).symm.trans_le (hC₀ x hx_mem)
    have hbase : 0 < 1 + x ^ 2 := by positivity
    have hmul_rpow : (1 + x ^ 2) ^ ((1 + σ) / 2) * (1 + x ^ 2) ^ (-(1 + σ) / 2) = 1 := by
      rw [← Real.rpow_add hbase]; ring_nf; exact Real.rpow_zero _
    calc ‖F (unipotentGL2R x)‖
        = (‖F (unipotentGL2R x)‖ * (1 + x ^ 2) ^ ((1 + σ) / 2)) *
            (1 + x ^ 2) ^ (-(1 + σ) / 2) := by rw [mul_assoc, hmul_rpow, mul_one]
      _ ≤ max C₀ 0 * (1 + x ^ 2) ^ (-(1 + σ) / 2) :=
          mul_le_mul_of_nonneg_right (hb.trans (le_max_left C₀ 0)) (Real.rpow_nonneg hbase.le _)
      _ ≤ C * (1 + x ^ 2) ^ (-(1 + σ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hbase.le _)
  · push Not at hx
    have hx_ne : x ≠ 0 := by rintro rfl; norm_num at hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
    have hinv_mem : x⁻¹ ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (by rw [abs_inv]; exact inv_le_one_of_one_le₀ hx.le)
    have hid := congrArg norm (cusp_identity_of_isInPrincipalSeries γ₁ γ₂ hF_ps hx_ne)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos] at hid
    have hre : (1 - Complex.I * (γ₁ - γ₂)).re = 1 + σ := by simp [σ]; ring
    rw [hre] at hid
    have hbound1 : |x| ^ (1 + σ) * ‖F (unipotentGL2R x)‖ ≤ max C₁ 0 := by
      rw [hid]
      exact ((Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le (hC₁ x⁻¹ hinv_mem)).trans
        (le_max_left C₁ 0)
    have hbase : 0 < 1 + x ^ 2 := by positivity
    have hsq_le : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by
      have h1 : 1 ≤ |x| ^ 2 := by nlinarith
      rw [← sq_abs x]; linarith
    have hrpow_le : (1 + x ^ 2) ^ ((1 + σ) / 2) ≤ (2 : ℝ) ^ ((1 + σ) / 2) * |x| ^ (1 + σ) := by
      calc (1 + x ^ 2) ^ ((1 + σ) / 2)
          ≤ (2 * |x| ^ 2) ^ ((1 + σ) / 2) :=
            Real.rpow_le_rpow hbase.le hsq_le (by positivity)
        _ = (2 : ℝ) ^ ((1 + σ) / 2) * (|x| ^ (2 : ℝ)) ^ ((1 + σ) / 2) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg _),
              show |x| ^ (2 : ℕ) = |x| ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm]
        _ = (2 : ℝ) ^ ((1 + σ) / 2) * |x| ^ (1 + σ) := by
            rw [← Real.rpow_mul hx_pos.le]; ring_nf
    have hmul_rpow : (1 + x ^ 2) ^ ((1 + σ) / 2) * (1 + x ^ 2) ^ (-(1 + σ) / 2) = 1 := by
      rw [← Real.rpow_add hbase]; ring_nf; exact Real.rpow_zero _
    have hprod_le : ‖F (unipotentGL2R x)‖ * (1 + x ^ 2) ^ ((1 + σ) / 2) ≤
        max C₁ 0 * (2 : ℝ) ^ ((1 + σ) / 2) := by
      calc ‖F (unipotentGL2R x)‖ * (1 + x ^ 2) ^ ((1 + σ) / 2)
          ≤ ‖F (unipotentGL2R x)‖ * ((2 : ℝ) ^ ((1 + σ) / 2) * |x| ^ (1 + σ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
        _ = (|x| ^ (1 + σ) * ‖F (unipotentGL2R x)‖) * (2 : ℝ) ^ ((1 + σ) / 2) := by ring
        _ ≤ max C₁ 0 * (2 : ℝ) ^ ((1 + σ) / 2) :=
            mul_le_mul_of_nonneg_right hbound1 (Real.rpow_nonneg (by positivity) _)
    calc ‖F (unipotentGL2R x)‖
        = (‖F (unipotentGL2R x)‖ * (1 + x ^ 2) ^ ((1 + σ) / 2)) *
            (1 + x ^ 2) ^ (-(1 + σ) / 2) := by rw [mul_assoc, hmul_rpow, mul_one]
      _ ≤ (max C₁ 0 * (2 : ℝ) ^ ((1 + σ) / 2)) * (1 + x ^ 2) ^ (-(1 + σ) / 2) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hbase.le _)
      _ ≤ C * (1 + x ^ 2) ^ (-(1 + σ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hbase.le _)

/-- Absolute convergence of `gl2ZDistTermQuot γ₁ γ₂ F hF` over `GL (Fin 2) ℤ ⧸ borelGL2Z` for
every continuous `F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B` when `1 < (γ₁ - γ₂).im`. -/
theorem summable_gl2ZDistTermQuot {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {F : GL (Fin 2) ℝ → ℂ} (hF_cont : Continuous F) (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) :
    Summable (gl2ZDistTermQuot γ₁ γ₂ F hF_ps) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_unipotent_le_of_isInPrincipalSeries hγ hF_cont hF_ps
  rw [← gl2ZBorelQuotEquiv.symm.summable_iff]
  let u₀ : PrimitivePair := ⟨(1, 0), isPrimitiveRep_one_zero⟩
  rw [← Finset.summable_compl_iff ({u₀} : Finset PrimitivePair)]
  have hinj : Function.Injective
      (fun u : ↥((↑({u₀} : Finset PrimitivePair) : Set PrimitivePair)ᶜ) ↦
        primitivePairEquiv u.1) := fun _ _ h ↦ Subtype.ext (primitivePairEquiv.injective h)
  have hsum_eis : Summable (fun u : ↥((↑({u₀} : Finset PrimitivePair) : Set PrimitivePair)ᶜ) ↦
      C * ‖gl2EisensteinTerm γ₁ γ₂ (1 : GL (Fin 2) ℝ) u.1.1.2 u.1.1.1‖) :=
    ((summable_gl2EisensteinTerm γ₁ γ₂ hγ 1).norm.mul_left C).comp_injective hinj
  have hbound : ∀ u : ↥((↑({u₀} : Finset PrimitivePair) : Set PrimitivePair)ᶜ),
      ‖gl2ZDistTermQuot γ₁ γ₂ F hF_ps (gl2ZBorelQuotEquiv.symm u.1)‖ ≤
        C * ‖gl2EisensteinTerm γ₁ γ₂ (1 : GL (Fin 2) ℝ) u.1.1.2 u.1.1.1‖ := fun u ↦ by
    have hu_ne : u.1 ≠ u₀ := by simpa using u.2
    have hn_ne : u.1.1.2 ≠ 0 := fun h0 ↦ hu_ne (by
      ext; · exact u.1.fst_eq_one_of_snd_eq_zero h0
      · exact h0)
    rw [gl2ZBorelQuotEquiv_symm_apply,
      gl2ZDistTermQuot_eq_gl2ZDistTerm_of_snd_ne_zero γ₁ γ₂ hF_ps (borelCosetRep u.1)
        (by simpa using hn_ne)]
    simp only [borelCosetRep_zero_one, borelCosetRep_one_one]
    set m : ℤ := u.1.1.1; set n : ℤ := u.1.1.2
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
    have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr hnR
    set σ : ℝ := (γ₁ - γ₂).im
    rw [gl2ZDistTerm_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre1 : (Complex.I * (γ₁ - γ₂) - 1).re = -(1 + σ) := by simp [σ]; ring
    rw [hre1]
    have hterm_eis : ‖gl2EisensteinTerm γ₁ γ₂ (1 : GL (Fin 2) ℝ) n m‖ =
        ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ^ (-(1 + σ) / 2) := by
      have h1 : gl2EisensteinTerm γ₁ γ₂ (1 : GL (Fin 2) ℝ) n m =
          (((n : ℝ) ^ 2 + (m : ℝ) ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) := by
        simp [gl2EisensteinTerm_def]
      have hnm_pos : (0 : ℝ) < (n : ℝ) ^ 2 + (m : ℝ) ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hnR) (sq_nonneg _)
      rw [h1, Complex.norm_cpow_eq_rpow_re_of_pos hnm_pos]
      have hre2 : ((Complex.I * (γ₁ - γ₂) - 1) / 2).re = -(1 + σ) / 2 := by simp [σ]; ring
      rw [hre2]
    rw [hterm_eis]
    calc |(n : ℝ)| ^ (-(1 + σ)) * ‖F (unipotentGL2R (-(m : ℝ) / (n : ℝ)))‖
        ≤ |(n : ℝ)| ^ (-(1 + σ)) * (C * (1 + (-(m : ℝ) / (n : ℝ)) ^ 2) ^ (-(1 + σ) / 2)) :=
          mul_le_mul_of_nonneg_left (hC _) (Real.rpow_nonneg hn_pos.le _)
      _ = C * (((n : ℝ) ^ 2) ^ (-(1 + σ) / 2) *
            (1 + (-(m : ℝ) / (n : ℝ)) ^ 2) ^ (-(1 + σ) / 2)) := by
          have hsq : |(n : ℝ)| ^ (-(1 + σ)) = ((n : ℝ) ^ 2) ^ (-(1 + σ) / 2) := by
            rw [← sq_abs, show |(n : ℝ)| ^ (2 : ℕ) = |(n : ℝ)| ^ (2 : ℝ) from
              (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul hn_pos.le]
            ring_nf
          rw [hsq]; ring
      _ = C * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ^ (-(1 + σ) / 2) := by
          rw [← Real.mul_rpow (sq_nonneg _) (by positivity)]
          congr 2; field_simp [hnR]
  exact hsum_eis.of_norm_bounded hbound

/-- **Corollary 3.1 (`\label{Dec45}`)**: on any continuous principal series vector
`F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B` with `1 < (γ₁ - γ₂).im`, the `GL₂(ℤ)`-invariant distribution
`φ^∨_{GL₂(ℤ)}(F)` decomposes into the cusp term `F(w₀)` (which equals
`lim_{x → +∞} |x|^{1 - i(γ₁ - γ₂)} F(n_x)`) plus the primitive-pair delta sum over
`n > 0`. -/
theorem gl2ZDist_eq_cusp_add_tsum {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {F : GL (Fin 2) ℝ → ℂ} (hF_cont : Continuous F) (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) :
    gl2ZDist γ₁ γ₂ F hF_ps =
      F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) +
        ∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
          gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x)) := by
  let u₀ : PrimitivePair := ⟨(1, 0), isPrimitiveRep_one_zero⟩
  have hsum : Summable (fun u : PrimitivePair ↦
      gl2ZDistTermQuot γ₁ γ₂ F hF_ps (gl2ZBorelQuotEquiv.symm u)) :=
    gl2ZBorelQuotEquiv.symm.summable_iff.mpr (summable_gl2ZDistTermQuot hγ hF_cont hF_ps)
  rw [gl2ZDist_def, ← gl2ZBorelQuotEquiv.symm.tsum_eq,
    ← hsum.sum_add_tsum_compl (s := {u₀}), Finset.sum_singleton]
  have hcusp : gl2ZDistTermQuot γ₁ γ₂ F hF_ps (gl2ZBorelQuotEquiv.symm u₀) =
      F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) := by
    rw [gl2ZBorelQuotEquiv_symm_apply, gl2ZDistTermQuot_mk, borelCosetRep_def,
      dite_eq_left rfl, show HeckeBaxter.swapGL2Z⁻¹ = HeckeBaxter.swapGL2Z by
        ext i j; fin_cases i <;> fin_cases j <;> rfl]
  rw [hcusp]
  congr 1
  let e : ↥((↑({u₀} : Finset PrimitivePair) : Set PrimitivePair)ᶜ) ≃
      { u : PrimitivePair // u.1.2 ≠ 0 } :=
    Equiv.subtypeEquivRight fun u ↦ by
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hne h0; exact hne (Subtype.ext (Prod.ext (u.fst_eq_one_of_snd_eq_zero h0) h0))
      · intro h0 heq; exact h0 (congrArg (fun z : PrimitivePair ↦ z.1.2) heq)
  have htsum_rhs :
      (∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
        gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x))) =
      ∑' u : ↥((↑({u₀} : Finset PrimitivePair) : Set PrimitivePair)ᶜ),
        gl2ZDistTerm γ₁ γ₂ (e u).1.1.1 (e u).1.1.2 (fun x ↦ F (unipotentGL2R x)) :=
    (e.tsum_eq _).symm
  rw [htsum_rhs]
  refine tsum_congr fun u ↦ ?_
  have hn : u.1.1.2 ≠ 0 := (e u).2
  rw [gl2ZBorelQuotEquiv_symm_apply,
    gl2ZDistTermQuot_eq_gl2ZDistTerm_of_snd_ne_zero γ₁ γ₂ hF_ps (borelCosetRep u.1)
      (by simpa using hn)]
  simp only [borelCosetRep_zero_one, borelCosetRep_one_one, e, Equiv.subtypeEquivRight_apply]

private def posPairToPrim (ab : ℕ × ℕ) : PrimitivePair × ℕ :=
  let a : ℤ := (ab.1 + 1 : ℤ)
  let b : ℤ := (ab.2 + 1 : ℤ)
  let d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left b (by positivity)
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hd_dvd_b : (d : ℤ) ∣ b := Int.gcd_dvd_right a b
  let m : ℤ := a / (d : ℤ)
  let n : ℤ := b / (d : ℤ)
  have hn_pos : 0 < n := Int.ediv_pos_of_pos_of_dvd (by positivity) (by positivity) hd_dvd_b
  have hcop : Int.gcd m n = 1 := by
    have hgcd := Int.gcd_mul_left (d : ℤ) m n
    rw [Int.mul_ediv_cancel' hd_dvd_a, Int.mul_ediv_cancel' hd_dvd_b,
      Int.natAbs_natCast] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hgcd.symm.trans (mul_one d).symm)
  (⟨(m, n), ⟨hcop, Or.inl hn_pos⟩⟩, d - 1)

private lemma posPairToPrim_fst_mul (ab : ℕ × ℕ) :
    (((posPairToPrim ab).2 : ℤ) + 1) * (posPairToPrim ab).1.1.1 = (ab.1 + 1 : ℤ) := by
  dsimp only [posPairToPrim]
  set a : ℤ := (ab.1 + 1 : ℤ); set b : ℤ := (ab.2 + 1 : ℤ)
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left b (by positivity)
  have hd_sub : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
  rw [hd_sub, Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)]

private lemma posPairToPrim_snd_mul (ab : ℕ × ℕ) :
    (((posPairToPrim ab).2 : ℤ) + 1) * (posPairToPrim ab).1.1.2 = (ab.2 + 1 : ℤ) := by
  dsimp only [posPairToPrim]
  set a : ℤ := (ab.1 + 1 : ℤ); set b : ℤ := (ab.2 + 1 : ℤ)
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left b (by positivity)
  have hd_sub : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
  rw [hd_sub, Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)]

private lemma posPairToPrim_injective : Function.Injective posPairToPrim := fun ab₁ ab₂ h ↦ by
  have hu : (posPairToPrim ab₁).1 = (posPairToPrim ab₂).1 := congrArg Prod.fst h
  have hd : (posPairToPrim ab₁).2 = (posPairToPrim ab₂).2 := congrArg Prod.snd h
  have h1 : (ab₁.1 + 1 : ℤ) = (ab₂.1 + 1 : ℤ) := by
    rw [← posPairToPrim_fst_mul ab₁, ← posPairToPrim_fst_mul ab₂, hu, hd]
  have h2 : (ab₁.2 + 1 : ℤ) = (ab₂.2 + 1 : ℤ) := by
    rw [← posPairToPrim_snd_mul ab₁, ← posPairToPrim_snd_mul ab₂, hu, hd]
  exact Prod.ext (by omega) (by omega)

private lemma posPairToPrim_snd_pos (ab : ℕ × ℕ) : 0 < (posPairToPrim ab).1.1.2 := by
  dsimp only [posPairToPrim]
  exact Int.ediv_pos_of_pos_of_dvd (by positivity) (by positivity) (Int.gcd_dvd_right _ _)

/-- Divergence of `\eqref{SphVect2}` at the boundary parameter `γ = (i/2, -i/2)` (where
`Im(γ₁ - γ₂) = 1 ≤ 1`): the series defining `φ^∨_{GL₂(ℤ)}` is not summable on
`sphericalInduced (I/2) (-I/2)`. -/
theorem not_summable_gl2ZDistTermQuot_half_I :
    ¬ Summable (gl2ZDistTermQuot (Complex.I / 2) (-Complex.I / 2)
      (sphericalInduced (Complex.I / 2) (-Complex.I / 2))
      (isInPrincipalSeries_sphericalInduced (Complex.I / 2) (-Complex.I / 2))) := by
  intro hsum
  have hsum_prim : Summable (fun u : PrimitivePair ↦
      (gl2ZDistTermQuot (Complex.I / 2) (-Complex.I / 2)
        (sphericalInduced (Complex.I / 2) (-Complex.I / 2))
        (isInPrincipalSeries_sphericalInduced (Complex.I / 2) (-Complex.I / 2))
        (gl2ZBorelQuotEquiv.symm u)).re) :=
    Complex.reCLM.summable (gl2ZBorelQuotEquiv.symm.summable_iff.mpr hsum)
  have hsum_d : Summable (fun d : ℕ ↦ ((d + 1 : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun d : ℕ ↦ (1 : ℝ) / |((d : ℝ) + 1)| ^ (2 : ℝ)) :=
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h2.congr fun d ↦ ?_
    rw [abs_of_nonneg (by positivity), one_div,
      show ((d : ℝ) + 1) ^ (2 : ℝ) = ((d : ℝ) + 1) ^ (2 : ℕ) from Real.rpow_natCast _ 2]
  have hprod : Summable (fun p : PrimitivePair × ℕ ↦
      (gl2ZDistTermQuot (Complex.I / 2) (-Complex.I / 2)
        (sphericalInduced (Complex.I / 2) (-Complex.I / 2))
        (isInPrincipalSeries_sphericalInduced (Complex.I / 2) (-Complex.I / 2))
        (gl2ZBorelQuotEquiv.symm p.1)).re * ((p.2 + 1 : ℝ) ^ 2)⁻¹) :=
    Summable.mul_of_nonneg hsum_prim hsum_d
      (fun u ↦ by
        change 0 ≤ (gl2ZDistTermQuot (Complex.I / 2) (-Complex.I / 2)
          (sphericalInduced (Complex.I / 2) (-Complex.I / 2))
          (isInPrincipalSeries_sphericalInduced (Complex.I / 2) (-Complex.I / 2))
          (gl2ZBorelQuotEquiv.symm u)).re
        rw [gl2ZBorelQuotEquiv_symm_apply, gl2ZDistTermQuot_mk, sphericalInduced_def]
        have hdet : |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
            (borelCosetRep u)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 :=
          map_gl2Z_det_abs (borelCosetRep u)⁻¹
        have hexp1 : Complex.I * (-Complex.I / 2) + 1 / 2 = (1 : ℂ) := by
          calc Complex.I * (-Complex.I / 2) + 1 / 2
              = -(Complex.I * Complex.I) / 2 + 1 / 2 := by ring
            _ = 1 := by rw [Complex.I_mul_I]; norm_num
        have hexp2 : (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2 = (-1 : ℂ) := by
          calc (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2
              = (Complex.I * Complex.I - 1) / 2 := by ring
            _ = -1 := by rw [Complex.I_mul_I]; norm_num
        rw [hdet, Complex.ofReal_one, hexp1, Complex.one_cpow, hexp2, Complex.cpow_neg_one,
          _root_.one_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_nonneg.mpr (by positivity))
      (fun _ ↦ by positivity)
  have hsum_ab : Summable (fun ab : ℕ × ℕ ↦
      (((ab.1 + 1 : ℝ) ^ 2 + (ab.2 + 1 : ℝ) ^ 2)⁻¹ : ℝ)) := by
    refine (hprod.comp_injective posPairToPrim_injective).congr fun ab ↦ ?_
    dsimp only [Function.comp_def]
    set u : PrimitivePair := (posPairToPrim ab).1
    set k : ℕ := (posPairToPrim ab).2
    set m : ℤ := u.1.1; set n : ℤ := u.1.2
    have hn_pos : 0 < n := posPairToPrim_snd_pos ab
    have hn_ne : (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
      rw [borelCosetRep_one_one]; exact hn_pos.ne'
    rw [gl2ZBorelQuotEquiv_symm_apply,
      gl2ZDistTermQuot_eq_gl2ZDistTerm_of_snd_ne_zero _ _ _ (borelCosetRep u) hn_ne]
    simp only [borelCosetRep_zero_one, borelCosetRep_one_one, gl2ZDistTerm_def,
      sphericalInduced_def, unipotentGL2R_coe, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, abs_one, Complex.ofReal_one,
      Complex.one_cpow, one_mul]
    have hexp2 : (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2 = (-1 : ℂ) := by
      calc (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2
          = (Complex.I * Complex.I - 1) / 2 := by ring
        _ = -1 := by rw [Complex.I_mul_I]; norm_num
    have hexp0 : Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1 = ((-2 : ℝ) : ℂ) := by
      calc Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1
          = Complex.I * Complex.I - 1 := by ring
        _ = ((-2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    rw [hexp2, hexp0, Complex.cpow_neg_one, ← Complex.ofReal_inv,
      abs_of_pos hnR_pos, ← Complex.ofReal_cpow hnR_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hmul_fst : ((k : ℝ) + 1) * (m : ℝ) = (ab.1 : ℝ) + 1 := by
      exact_mod_cast posPairToPrim_fst_mul ab
    have hmul_snd : ((k : ℝ) + 1) * (n : ℝ) = (ab.2 : ℝ) + 1 := by
      exact_mod_cast posPairToPrim_snd_mul ab
    rw [← hmul_fst, ← hmul_snd]
    have hpow2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnR_pos.le,
        Real.rpow_natCast]
    rw [hpow2]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hu2 : ((u.1.2 : ℤ) : ℝ) ≠ 0 := hnR_pos.ne'
    dsimp only [m, n]
    field_simp [hu2, hk_ne]
    ring
  have hprod_split := (summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hsum_ab
  have hsum_a : Summable (fun a : ℕ ↦ ∑' b : ℕ, (((a + 1 : ℝ) ^ 2 + (b + 1 : ℝ) ^ 2)⁻¹ : ℝ)) :=
    hprod_split.2
  have hle : ∀ a : ℕ, (1 / 2 : ℝ) * (a + 1 : ℝ)⁻¹ ≤
      ∑' b : ℕ, (((a + 1 : ℝ) ^ 2 + (b + 1 : ℝ) ^ 2)⁻¹ : ℝ) := fun a ↦ by
    have hrow : Summable (fun b : ℕ ↦ (((a + 1 : ℝ) ^ 2 + (b + 1 : ℝ) ^ 2)⁻¹ : ℝ)) :=
      hprod_split.1 a
    calc (1 / 2 : ℝ) * (a + 1 : ℝ)⁻¹
        = ∑ _ ∈ Finset.range (a + 1), (2 * (a + 1 : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          field_simp [ha_pos.ne']; push_cast; ring
      _ ≤ ∑ b ∈ Finset.range (a + 1), (((a + 1 : ℝ) ^ 2 + (b + 1 : ℝ) ^ 2)⁻¹ : ℝ) :=
          Finset.sum_le_sum fun b hb ↦ by
            have hb_le : (b : ℝ) ≤ (a : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            exact inv_anti₀ (by positivity) (by nlinarith)
      _ ≤ _ := hrow.sum_le_tsum (Finset.range (a + 1)) (fun _ _ ↦ by positivity)
  have hinv_sum : Summable (fun a : ℕ ↦ (a + 1 : ℝ)⁻¹) := by
    have := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum_a).mul_left 2
    refine this.congr fun a ↦ by ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun a : ℕ ↦ (a : ℝ)⁻¹) 1).mp
    (hinv_sum.congr fun a ↦ by push_cast; rfl))

/-- The Lebesgue integral functional `F ↦ ∫ x : ℝ, F (unipotentGL2R x)` on the principal
series `V_{(i/2, -i/2)}`. -/
def lebesguePrincipalFunctional (F : GL (Fin 2) ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, F (unipotentGL2R x)

/-- Defining equation for `lebesguePrincipalFunctional`. -/
theorem lebesguePrincipalFunctional_def (F : GL (Fin 2) ℝ → ℂ) :
    lebesguePrincipalFunctional F = ∫ x : ℝ, F (unipotentGL2R x) := by rfl

private lemma sphericalInduced_half_I_unipotent (x : ℝ) :
    sphericalInduced (Complex.I / 2) (-Complex.I / 2) (unipotentGL2R x) =
      (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [sphericalInduced_def, unipotentGL2R_coe, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, abs_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul, one_pow]
  have hexp : (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2 = (-1 : ℂ) := by
    calc (Complex.I * (Complex.I / 2 - -Complex.I / 2) - 1) / 2
        = (Complex.I * Complex.I - 1) / 2 := by ring
      _ = -1 := by rw [Complex.I_mul_I]; norm_num
  rw [hexp, Complex.cpow_neg_one, Complex.ofReal_inv]

/-- Non-vanishing of `lebesguePrincipalFunctional` on the spherical vector at `γ = (i/2, -i/2)`. -/
theorem lebesguePrincipalFunctional_sphericalInduced_ne_zero :
    lebesguePrincipalFunctional (sphericalInduced (Complex.I / 2) (-Complex.I / 2)) =
      (Real.pi : ℂ) ∧
    lebesguePrincipalFunctional (sphericalInduced (Complex.I / 2) (-Complex.I / 2)) ≠ 0 := by
  have heq : lebesguePrincipalFunctional (sphericalInduced (Complex.I / 2) (-Complex.I / 2)) =
      (Real.pi : ℂ) := by
    rw [lebesguePrincipalFunctional_def]
    simp_rw [sphericalInduced_half_I_unipotent]
    change (∫ x : ℝ, Complex.ofRealCLM ((1 + x ^ 2)⁻¹ : ℝ)) = _
    rw [Complex.ofRealCLM.integral_comp_comm integrable_inv_one_add_sq,
      Complex.ofRealCLM_apply, integral_univ_inv_one_add_sq]
  exact ⟨heq, heq ▸ Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private noncomputable def diagGL2R (p r : ℝ) (hp : p ≠ 0) (hr : r ≠ 0) : GL (Fin 2) ℝ where
  val := Matrix.of ![![p, 0], ![0, r]]
  inv := Matrix.of ![![p⁻¹, 0], ![0, r⁻¹]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr]

private lemma lebesgue_right_mul_unipotent {F : GL (Fin 2) ℝ → ℂ}
    (hF_int : Integrable (fun x : ℝ ↦ F (unipotentGL2R x))) (t : ℝ) :
    Integrable (fun x : ℝ ↦ F (unipotentGL2R x * unipotentGL2R t)) ∧
      lebesguePrincipalFunctional (fun h ↦ F (h * unipotentGL2R t)) =
        lebesguePrincipalFunctional F := by
  have hcongr : (fun x : ℝ ↦ F (unipotentGL2R x * unipotentGL2R t)) =
      fun x : ℝ ↦ F (unipotentGL2R (x + t)) := funext fun x ↦ by rw [unipotentGL2R_add]
  refine ⟨by rw [hcongr]; exact hF_int.comp_add_right t, ?_⟩
  rw [lebesguePrincipalFunctional_def, lebesguePrincipalFunctional_def, hcongr]
  exact MeasureTheory.integral_add_right_eq_self (fun x : ℝ ↦ F (unipotentGL2R x)) t

private lemma lebesgue_right_mul_diag {F : GL (Fin 2) ℝ → ℂ}
    (hF_ps : IsInPrincipalSeries (Complex.I / 2) (-Complex.I / 2) F)
    (hF_int : Integrable (fun x : ℝ ↦ F (unipotentGL2R x)))
    {p r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    Integrable (fun x : ℝ ↦ F (unipotentGL2R x * diagGL2R p r hp hr)) ∧
      lebesguePrincipalFunctional (fun h ↦ F (h * diagGL2R p r hp hr)) =
        lebesguePrincipalFunctional F := by
  have hmul : ∀ x : ℝ, unipotentGL2R x * diagGL2R p r hp hr =
      diagGL2R p r hp hr * unipotentGL2R ((r / p) * x) := fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagGL2R, unipotentGL2R_coe, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hp]
  have hb01 : (diagGL2R p r hp hr : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have hchar : borelChar (Complex.I / 2) (-Complex.I / 2) (diagGL2R p r hp hr) =
      ((|r / p| : ℝ) : ℂ) := by
    rw [borelChar_def]
    change ((|p| : ℝ) : ℂ) ^ (Complex.I * (Complex.I / 2) - 1 / 2) *
      ((|r| : ℝ) : ℂ) ^ (Complex.I * (-Complex.I / 2) + 1 / 2) = _
    have hexp1 : Complex.I * (Complex.I / 2) - 1 / 2 = (-1 : ℂ) := by
      calc Complex.I * (Complex.I / 2) - 1 / 2
          = (Complex.I * Complex.I) / 2 - 1 / 2 := by ring
        _ = -1 := by rw [Complex.I_mul_I]; norm_num
    have hexp2 : Complex.I * (-Complex.I / 2) + 1 / 2 = (1 : ℂ) := by
      calc Complex.I * (-Complex.I / 2) + 1 / 2
          = -(Complex.I * Complex.I) / 2 + 1 / 2 := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    rw [hexp1, hexp2, Complex.cpow_neg_one, Complex.cpow_one, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, abs_div, div_eq_inv_mul]
  have hcongr : (fun x : ℝ ↦ F (unipotentGL2R x * diagGL2R p r hp hr)) =
      fun x : ℝ ↦ ((|r / p| : ℝ) : ℂ) * F (unipotentGL2R ((r / p) * x)) := funext fun x ↦ by
    rw [hmul x, hF_ps (diagGL2R p r hp hr) hb01 _, hchar]
  have hrp_ne : r / p ≠ 0 := div_ne_zero hr hp
  have habs_ne : |r / p| ≠ 0 := abs_ne_zero.mpr hrp_ne
  refine ⟨by rw [hcongr]; exact (hF_int.comp_mul_left' hrp_ne).const_mul _, ?_⟩
  rw [lebesguePrincipalFunctional_def, lebesguePrincipalFunctional_def, hcongr, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ F (unipotentGL2R x)) (r / p),
    Complex.real_smul, abs_inv, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr habs_ne), one_mul]

private lemma lebesgue_right_mul_swap {F : GL (Fin 2) ℝ → ℂ}
    (hF_ps : IsInPrincipalSeries (Complex.I / 2) (-Complex.I / 2) F)
    (hF_int : Integrable (fun x : ℝ ↦ F (unipotentGL2R x))) :
    Integrable (fun x : ℝ ↦ F (unipotentGL2R x *
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z)) ∧
    lebesguePrincipalFunctional (fun h ↦ F (h *
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z)) =
      lebesguePrincipalFunctional F := by
  let w₀ : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z
  have hpoint : ∀ x : ℝ, x ≠ 0 →
      F (unipotentGL2R x * w₀) = (((x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * F (unipotentGL2R x⁻¹) :=
    fun x hx ↦ by
    let b : GL (Fin 2) ℝ :=
      { val := Matrix.of ![![x, 0], ![1, -x⁻¹]]
        inv := Matrix.of ![![x⁻¹, 0], ![1, -x]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hx]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hx] }
    have hmul : unipotentGL2R x * w₀ = b * unipotentGL2R x⁻¹ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [b, w₀, unipotentGL2R_coe, HeckeBaxter.swapGL2Z_coe, Matrix.mul_apply,
          Fin.sum_univ_two, hx]
    have hb01 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
    have hchar : borelChar (Complex.I / 2) (-Complex.I / 2) b = (((x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [borelChar_def]
      change ((|x| : ℝ) : ℂ) ^ (Complex.I * (Complex.I / 2) - 1 / 2) *
        ((|-x⁻¹| : ℝ) : ℂ) ^ (Complex.I * (-Complex.I / 2) + 1 / 2) = _
      have hexp1 : Complex.I * (Complex.I / 2) - 1 / 2 = (-1 : ℂ) := by
        calc Complex.I * (Complex.I / 2) - 1 / 2
            = (Complex.I * Complex.I) / 2 - 1 / 2 := by ring
          _ = -1 := by rw [Complex.I_mul_I]; norm_num
      have hexp2 : Complex.I * (-Complex.I / 2) + 1 / 2 = (1 : ℂ) := by
        calc Complex.I * (-Complex.I / 2) + 1 / 2
            = -(Complex.I * Complex.I) / 2 + 1 / 2 := by ring
          _ = 1 := by rw [Complex.I_mul_I]; norm_num
      rw [hexp1, hexp2, Complex.cpow_neg_one, Complex.cpow_one, abs_neg, abs_inv,
        Complex.ofReal_inv, Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul, ← sq, sq_abs]
    rw [hmul, hF_ps b hb01 _, hchar]
  have himg_ioi : (fun t : ℝ ↦ t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact inv_pos.mpr hx
    · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
  have himg_iio : (fun t : ℝ ↦ t⁻¹) '' Set.Iio (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact inv_lt_zero.mpr hx
    · intro hy; exact ⟨y⁻¹, inv_lt_zero.mpr hy, inv_inv y⟩
  have hderiv : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ t⁻¹) (-x ^ (-2 : ℤ)) x := fun x hx ↦ hasDerivAt_inv hx
  have habs_deriv : ∀ x : ℝ, |-x ^ (-2 : ℤ)| = (x ^ 2 : ℝ)⁻¹ := fun x ↦ by
    rw [abs_neg, _root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      abs_inv, abs_of_nonneg (sq_nonneg x)]
  have hint_ioi : IntegrableOn (fun x : ℝ ↦ F (unipotentGL2R x * w₀)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ |-x ^ (-2 : ℤ)| • F (unipotentGL2R x⁻¹))
        (Set.Ioi 0) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x hx ↦ (hderiv x (ne_of_gt hx)).hasDerivWithinAt) inv_injective.injOn
        (fun x ↦ F (unipotentGL2R x)), himg_ioi]
      exact hF_int.integrableOn
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [habs_deriv, Complex.real_smul, hpoint x (ne_of_gt hx)]
  have hint_iio : IntegrableOn (fun x : ℝ ↦ F (unipotentGL2R x * w₀)) (Set.Iio 0) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ |-x ^ (-2 : ℤ)| • F (unipotentGL2R x⁻¹))
        (Set.Iio 0) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio
        (fun x hx ↦ (hderiv x (ne_of_lt hx)).hasDerivWithinAt) inv_injective.injOn
        (fun x ↦ F (unipotentGL2R x)), himg_iio]
      exact hF_int.integrableOn
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    dsimp only; rw [habs_deriv, Complex.real_smul, hpoint x (ne_of_lt hx)]
  have hint_all : Integrable (fun x : ℝ ↦ F (unipotentGL2R x * w₀)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hint_ioi⟩
    rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
    exact hint_iio
  have heq_ioi : ∫ x in Set.Ioi (0 : ℝ), F (unipotentGL2R x * w₀) =
      ∫ x in Set.Ioi (0 : ℝ), F (unipotentGL2R x) := by
    calc ∫ x in Set.Ioi (0 : ℝ), F (unipotentGL2R x * w₀)
        = ∫ x in Set.Ioi (0 : ℝ), |-x ^ (-2 : ℤ)| • F (unipotentGL2R x⁻¹) :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            rw [habs_deriv, Complex.real_smul, hpoint x (ne_of_gt hx)]
      _ = ∫ x in (fun t : ℝ ↦ t⁻¹) '' Set.Ioi (0 : ℝ), F (unipotentGL2R x) :=
          (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
            (fun x hx ↦ (hderiv x (ne_of_gt hx)).hasDerivWithinAt) inv_injective.injOn
            (fun x ↦ F (unipotentGL2R x))).symm
      _ = ∫ x in Set.Ioi (0 : ℝ), F (unipotentGL2R x) := by rw [himg_ioi]
  have heq_iio : ∫ x in Set.Iio (0 : ℝ), F (unipotentGL2R x * w₀) =
      ∫ x in Set.Iio (0 : ℝ), F (unipotentGL2R x) := by
    calc ∫ x in Set.Iio (0 : ℝ), F (unipotentGL2R x * w₀)
        = ∫ x in Set.Iio (0 : ℝ), |-x ^ (-2 : ℤ)| • F (unipotentGL2R x⁻¹) :=
          setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
            rw [habs_deriv, Complex.real_smul, hpoint x (ne_of_lt hx)]
      _ = ∫ x in (fun t : ℝ ↦ t⁻¹) '' Set.Iio (0 : ℝ), F (unipotentGL2R x) :=
          (integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
            (fun x hx ↦ (hderiv x (ne_of_lt hx)).hasDerivWithinAt) inv_injective.injOn
            (fun x ↦ F (unipotentGL2R x))).symm
      _ = ∫ x in Set.Iio (0 : ℝ), F (unipotentGL2R x) := by rw [himg_iio]
  refine ⟨hint_all, ?_⟩
  rw [lebesguePrincipalFunctional_def, lebesguePrincipalFunctional_def,
    ← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all,
    ← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hF_int, Set.compl_Ioi,
    setIntegral_congr_set Iio_ae_eq_Iic.symm,
    setIntegral_congr_set Iio_ae_eq_Iic.symm, heq_iio, heq_ioi]

/-- Full $\mathrm{GL}_2(\mathbb{R})$-invariance (and hence $\mathrm{GL}_2(\mathbb{Z})$-invariance)
of `lebesguePrincipalFunctional` on integrable vectors in `Ind_B^{GL₂(ℝ)} χ_{(i/2, -i/2)}^B`.
Combined with `not_summable_gl2ZDistTermQuot_half_I`, this witnesses the boundary resonance at
`γ = (i/2, -i/2)` (`Im(γ₁ - γ₂) = 1 ≤ 1`) where `\eqref{SphVect2}` diverges while a nonzero
`GL₂(ℤ)`-invariant functional exists. -/
theorem lebesguePrincipalFunctional_right_mul {F : GL (Fin 2) ℝ → ℂ}
    (hF_ps : IsInPrincipalSeries (Complex.I / 2) (-Complex.I / 2) F)
    (hF_int : Integrable (fun x : ℝ ↦ F (unipotentGL2R x))) (g : GL (Fin 2) ℝ) :
    lebesguePrincipalFunctional (fun h ↦ F (h * g)) = lebesguePrincipalFunctional F := by
  set a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet_ne : a * d - b * c ≠ 0 := by
    rw [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ)]
    exact g.det_ne_zero
  by_cases hc : c = 0
  · have ha : a ≠ 0 := fun ha0 ↦ hdet_ne (by simp [ha0, hc])
    have hd : d ≠ 0 := fun hd0 ↦ hdet_ne (by simp [hd0, hc])
    have hg : g = diagGL2R a d ha hd * unipotentGL2R (b / a) := by
      apply Units.ext
      change (g : Matrix (Fin 2) (Fin 2) ℝ) =
        (diagGL2R a d ha hd : Matrix (Fin 2) (Fin 2) ℝ) *
          (unipotentGL2R (b / a) : Matrix (Fin 2) (Fin 2) ℝ)
      rw [unipotentGL2R_coe]
      dsimp [diagGL2R]
      rw [gl2R_mul_entries]
      have hc' : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hc
      have ha' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := ha
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply] <;> dsimp [a, b, c, d]
      · ring
      · field_simp [ha']; ring
      · simp [hc']
      · ring
    rw [hg]
    have h1 := lebesgue_right_mul_unipotent hF_int (b / a)
    have hF1_ps := isInPrincipalSeries_right_mul (Complex.I / 2) (-Complex.I / 2) hF_ps
      (unipotentGL2R (b / a))
    have h2 := lebesgue_right_mul_diag (F := fun h ↦ F (h * unipotentGL2R (b / a)))
      hF1_ps h1.1 ha hd
    simpa only [← mul_assoc] using h2.2.trans h1.2
  · set r : ℝ := -(a * d - b * c) / c
    have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet_ne) hc
    let w₀ : GL (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z
    have hg : g = unipotentGL2R (a / c) * w₀ * diagGL2R c r hc hr * unipotentGL2R (d / c) := by
      apply Units.ext
      have hw₀ : (w₀ : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, HeckeBaxter.swapGL2Z_coe]
      change (g : Matrix (Fin 2) (Fin 2) ℝ) =
        (unipotentGL2R (a / c) : Matrix (Fin 2) (Fin 2) ℝ) * (w₀ : Matrix (Fin 2) (Fin 2) ℝ) *
          (diagGL2R c r hc hr : Matrix (Fin 2) (Fin 2) ℝ) *
          (unipotentGL2R (d / c) : Matrix (Fin 2) (Fin 2) ℝ)
      rw [unipotentGL2R_coe, hw₀, unipotentGL2R_coe]
      dsimp [diagGL2R]
      rw [gl2R_mul_entries, gl2R_mul_entries, gl2R_mul_entries]
      have hc' : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := hc
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply] <;> dsimp [a, b, c, d, r] <;> field_simp [hc'] <;> ring
    rw [hg]
    have h1 := lebesgue_right_mul_unipotent hF_int (d / c)
    have hF1_ps := isInPrincipalSeries_right_mul (Complex.I / 2) (-Complex.I / 2) hF_ps
      (unipotentGL2R (d / c))
    have h2 := lebesgue_right_mul_diag (F := fun h ↦ F (h * unipotentGL2R (d / c)))
      hF1_ps h1.1 hc hr
    have hF2_ps := isInPrincipalSeries_right_mul (Complex.I / 2) (-Complex.I / 2) hF1_ps
      (diagGL2R c r hc hr)
    have h3 := lebesgue_right_mul_swap
      (F := fun h ↦ F ((h * diagGL2R c r hc hr) * unipotentGL2R (d / c))) hF2_ps h2.1
    have hF3_ps := isInPrincipalSeries_right_mul (Complex.I / 2) (-Complex.I / 2) hF2_ps w₀
    have h4 := lebesgue_right_mul_unipotent
      (F := fun h ↦ F (((h * w₀) * diagGL2R c r hc hr) * unipotentGL2R (d / c))) h3.1 (a / c)
    simpa only [← mul_assoc] using h4.2.trans (h3.2.trans (h2.2.trans h1.2))

end HeckeBaxter
end Papers.arxiv_2507_09979
